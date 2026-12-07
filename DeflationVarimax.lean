import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true

open scoped BigOperators InnerProductSpace

namespace DeflationVarimax

variable {E E' ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Fintype ι]

/-- The sphere objective in arXiv:2310.10545v4, Eq. (2.3). -/
noncomputable def objective (y : ι → E) (q : E) : ℝ :=
  -(1 / (12 * (Fintype.card ι : ℝ))) * ∑ i, ⟪q, y i⟫_ℝ ^ 4

noncomputable def euclideanGradient (y : ι → E) (q : E) : E :=
  (-(1 / (3 * (Fintype.card ι : ℝ)))) • ∑ i, (⟪q, y i⟫_ℝ ^ 3) • y i

noncomputable def tangentProjection (q v : E) : E :=
  v - ⟪q, v⟫_ℝ • q

/-- Eq. (2.4): the gradient on the unit sphere. -/
noncomputable def sphereGradient (y : ι → E) (q : E) : E :=
  tangentProjection q (euclideanGradient y q)

noncomputable def normalize (v : E) : E :=
  ‖v‖⁻¹ • v

noncomputable def step (y : ι → E) (γ : ℝ) (q : E) : E :=
  normalize (q - γ • sphereGradient y q)

theorem gradient_tangent (y : ι → E) {q : E} (hq : ‖q‖ = 1) :
    ⟪q, sphereGradient y q⟫_ℝ = 0 := by
  simp [sphereGradient, tangentProjection, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hq]

/-- Denominator identity in the proof of Lemma 1, Appendix B.3. -/
theorem step_denominator_squared (y : ι → E) (γ : ℝ) {q : E} (hq : ‖q‖ = 1) :
    ‖q - γ • sphereGradient y q‖ ^ 2 = 1 + γ ^ 2 * ‖sphereGradient y q‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, gradient_tangent y hq, hq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem quartic_line_derivative (b c : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, (b i + t * c i) ^ 4)
      (∑ i, 4 * b i ^ 3 * c i) 0 := by
  apply HasDerivAt.sum
  intro i _
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (b i)).pow 4
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

private theorem sum_quartic_derivative (b c : ι → ℝ) :
    (∑ i, 4 * b i ^ 3 * c i) = 4 * ∑ i, b i ^ 3 * c i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

/-- The derivative along a line through `q` has the negative sign of Eq. (2.4). -/
theorem objective_line_derivative (y : ι → E) (q v : E) :
    HasDerivAt (fun t : ℝ => objective y (q + t • v))
      ⟪euclideanGradient y q, v⟫_ℝ 0 := by
  have hsum := quartic_line_derivative (fun i => ⟪q, y i⟫_ℝ) (fun i => ⟪v, y i⟫_ℝ)
  have hscaled := hsum.const_mul (-(1 / (12 * (Fintype.card ι : ℝ))))
  convert hscaled using 1
  · funext t
    simp [objective, inner_add_left, real_inner_smul_left]
  · simp only [euclideanGradient, real_inner_smul_left, sum_inner]
    rw [sum_quartic_derivative]
    simp only [real_inner_comm v]
    by_cases hn : (Fintype.card ι : ℝ) = 0
    · simp [hn]
    · field_simp [hn]
      ring

theorem tangent_direction_derivative (y : ι → E) (q v : E) (hv : ⟪q, v⟫_ℝ = 0) :
    HasDerivAt (fun t : ℝ => objective y (q + t • v)) ⟪sphereGradient y q, v⟫_ℝ 0 := by
  simpa [sphereGradient, tangentProjection, inner_sub_left, real_inner_smul_left, hv]
    using objective_line_derivative y q v

/-- Differentiate the polynomial in (B.14) in a tangent direction at a unit vector.
Here b,c are the mixing coordinates of q,v and s,u,w are the three coefficients
qᵀΣq, qᵀΣv, vᵀΣv of the noise quadratic form along that line. The derivative
matches the right-hand side of (B.15). -/
theorem population_polynomial_derivative (b c : ι → ℝ) (κ s u w : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / 4 : ℝ) *
      (κ * (∑ i, (b i + t * c i) ^ 4) + (1 + s + 2 * u * t + w * t ^ 2) ^ 2))
      (-κ * (∑ i, b i ^ 3 * c i) - (1 + s) * u) 0 := by
  have ht := hasDerivAt_id (0 : ℝ)
  have hnoise : HasDerivAt (fun t : ℝ => 1 + s + 2 * u * t + w * t ^ 2) (2 * u) 0 := by
    simpa using (((ht.const_mul (2 * u)).const_add (1 + s)).add ((ht.pow 2).const_mul w))
  have h := (((quartic_line_derivative b c).const_mul κ).add (hnoise.pow 2)).const_mul
    (-(1 / 4 : ℝ))
  convert h using 1
  rw [sum_quartic_derivative]
  norm_num
  ring

theorem sphereGradient_map (R : E ≃ₗᵢ[ℝ] E') (y : ι → E) (q : E) :
    sphereGradient (fun i => R (y i)) (R q) = R (sphereGradient y q) := by
  have h : euclideanGradient (fun i => R (y i)) (R q) = R (euclideanGradient y q) := by
    simp [euclideanGradient, R.inner_map_map, map_sum]
  simp only [sphereGradient, h, tangentProjection, map_sub, map_smul, R.inner_map_map]

theorem step_map (R : E ≃ₗᵢ[ℝ] E') (y : ι → E) (γ : ℝ) (q : E) :
    step (fun i => R (y i)) γ (R q) = R (step y γ q) := by
  simp [step, normalize, sphereGradient_map, ← map_smul, ← map_sub]

/-- Lemma 1. Rotate all observations and the starting point by the same isometry. -/
theorem pgd_rotation_equivariance (R : E ≃ₗᵢ[ℝ] E') (y : ι → E) (γ : ℝ)
    (q : E) (k : ℕ) :
    (step (fun i => R (y i)) γ)^[k] (R q) = R ((step y γ)^[k] q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_map]

/-- The last inequality in Appendix B.7. For the Frobenius norm, `target` is the
aligned orthogonal matrix and `projected` is a closest orthogonal matrix. -/
theorem orthogonalization_error {M : Type*} [NormedAddCommGroup M]
    (estimate projected target : M)
    (hclosest : ‖estimate - projected‖ ≤ ‖estimate - target‖) :
    ‖projected - target‖ ≤ 2 * ‖estimate - target‖ := by
  have h := dist_triangle projected estimate target
  simp only [dist_eq_norm, norm_sub_rev projected estimate] at h
  linarith

/-- Accumulation of the squared column errors into squared Frobenius error. -/
theorem squared_column_errors {M : Type*} [NormedAddCommGroup M] (estimate target : ι → M)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ j, ‖estimate j - target j‖ ≤ ε) :
    (∑ j, ‖estimate j - target j‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
  calc
    _ ≤ ∑ _j : ι, ε ^ 2 := Finset.sum_le_sum (fun j _ => by
      nlinarith only [h j, mul_nonneg (sub_nonneg.mpr (h j))
        (add_nonneg hε (norm_nonneg (estimate j - target j)))])
    _ = _ := by simp

/-- On the unit sphere and in the mixing basis, the noiseless quartic contrast
reaches its maximal value exactly at a signed coordinate vector. -/
theorem quartic_eq_one_iff_signed_axis [DecidableEq ι] (q : ι → ℝ)
    (hq : ∑ i, q i ^ 2 = 1) :
    (∑ i, q i ^ 4 = 1) ↔ ∃ j, (q j = 1 ∨ q j = -1) ∧ ∀ i ≠ j, q i = 0 := by
  have hs (i : ι) : q i ^ 2 ≤ 1 := by
    rw [← hq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
  have hnonneg (i : ι) : 0 ≤ q i ^ 2 - q i ^ 4 := by
    have h := mul_nonneg (sq_nonneg (q i)) (sub_nonneg.mpr (hs i))
    nlinarith only [h]
  constructor
  · intro hfour
    have hzero : ∑ i, (q i ^ 2 - q i ^ 4) = 0 := by
      rw [Finset.sum_sub_distrib, hq, hfour, sub_self]
    have hcoord (i : ι) : q i ^ 2 - q i ^ 4 = 0 :=
      le_antisymm (hzero ▸ Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))
        (hnonneg i)
    have hex : ∃ i, q i ≠ 0 := by
      by_contra! hn
      simp [hn] at hq
    obtain ⟨j, hj⟩ := hex
    have hj2 : q j ^ 2 = 1 := by
      have hprod : q j ^ 2 * (1 - q j ^ 2) = 0 := by nlinarith only [hcoord j]
      rcases mul_eq_zero.mp hprod with hz | hz
      · exact (hj (pow_eq_zero hz)).elim
      · linarith
    refine ⟨j, ?_, ?_⟩
    · have hprod : (q j - 1) * (q j + 1) = 0 := by nlinarith only [hj2]
      exact (mul_eq_zero.mp hprod).imp (fun h => by linarith) (fun h => by linarith)
    · intro i hij
      have hle : q i ^ 2 + q j ^ 2 ≤ ∑ k, q k ^ 2 := by
        simpa [hij] using
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset ι))
            (fun k _ _ => sq_nonneg (q k)))
      rw [hj2, hq] at hle
      have hqi : q i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg (q i))
      exact pow_eq_zero hqi
  · rintro ⟨j, hj, hother⟩
    rw [Finset.sum_eq_single j (fun i _ h => by simp [hother i h]) (by simp)]
    rcases hj with h | h <;> norm_num [h]

#print axioms objective_line_derivative
#print axioms population_polynomial_derivative
#print axioms pgd_rotation_equivariance
#print axioms orthogonalization_error
#print axioms squared_column_errors
#print axioms quartic_eq_one_iff_signed_axis

end DeflationVarimax
