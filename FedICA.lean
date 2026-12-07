import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true

open scoped BigOperators InnerProductSpace

namespace FedICA

section Affinity

variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq α]

/-- Eq. (11), entrywise: the ideal absolute Gram matrix is the assignment Gram matrix. -/
theorem ideal_absolute_gram (a : α → E) (label : ι → α) (sign : ι → ℝ)
    (ha : ∀ i j, ⟪a i, a j⟫_ℝ = if i = j then 1 else 0)
    (hs : ∀ i, |sign i| = 1) (i j : ι) :
    |⟪sign i • a (label i), sign j • a (label j)⟫_ℝ| =
      if label i = label j then 1 else 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, ha, abs_mul, abs_mul, hs, hs]
  split <;> simp

/-- Sign flips do not affect the absolute affinity, even away from the ideal model. -/
theorem absolute_gram_sign_invariant (x : ι → E) (sign : ι → ℝ)
    (hs : ∀ i, |sign i| = 1) (i j : ι) :
    |⟪sign i • x i, sign j • x j⟫_ℝ| = |⟪x i, x j⟫_ℝ| := by
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, hs, hs, one_mul, one_mul]

end Affinity

section KMeans

variable {E E' ι α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [Fintype ι]

noncomputable def kmeansCost (x : ι → E) (σ : ι → α) (c : α → E) : ℝ :=
  ∑ i, ‖x i - c (σ i)‖ ^ 2

/-- The assignment and the objective value are preserved under isometric embedding. -/
theorem kmeans_cost_isometric [NormedSpace ℝ E] [NormedSpace ℝ E']
    (U : E →ₗᵢ[ℝ] E') (x : ι → E) (σ : ι → α) (c : α → E) :
    kmeansCost (U ∘ x) σ (U ∘ c) = kmeansCost x σ c := by
  simp [kmeansCost, Function.comp_def, ← map_sub]

/-- If a center is replaced by its component in the data subspace, its squared objective
cannot increase. `u` is the component in that subspace and `v` the orthogonal residual. -/
theorem kmeans_projection_decreases [InnerProductSpace ℝ E]
    (x : ι → E) (σ : ι → α) (u v : α → E)
    (h : ∀ i, ⟪x i - u (σ i), v (σ i)⟫_ℝ = 0) :
    kmeansCost x σ u ≤ kmeansCost x σ (fun a => u a + v a) := by
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_sub, norm_sub_sq_real (x i - u (σ i)) (v (σ i)), h i]
  nlinarith [sq_nonneg ‖v (σ i)‖]

/-- Appendix A.1 with the labels coupled: an optimum can be transported in either
direction. `P` gives coordinates of the orthogonal projection onto the range of `U`. -/
theorem kmeans_optima_transport [NormedSpace ℝ E] [InnerProductSpace ℝ E']
    (U : E →ₗᵢ[ℝ] E') (P : E' → E) (x : ι → E)
    (horth : ∀ z w, ⟪U z, w - U (P w)⟫_ℝ = 0) (σ : ι → α) :
    (∃ c, ∀ (τ : ι → α) (b : α → E), kmeansCost x σ c ≤ kmeansCost x τ b) ↔
      (∃ c, ∀ (τ : ι → α) (b : α → E'), kmeansCost (U ∘ x) σ c ≤ kmeansCost (U ∘ x) τ b) := by
  have hproject (τ : ι → α) (c : α → E') :
      kmeansCost x τ (P ∘ c) ≤ kmeansCost (U ∘ x) τ c := by
    rw [← kmeans_cost_isometric U]
    have h := kmeans_projection_decreases (U ∘ x) τ (U ∘ P ∘ c)
      (fun a => c a - U (P (c a))) (by
        intro i
        simpa [Function.comp_apply, map_sub] using horth (x i - P (c (τ i))) (c (τ i)))
    simpa [Function.comp_apply] using h
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨U ∘ c, fun τ b => ?_⟩
    rw [kmeans_cost_isometric U]
    exact (hc τ (P ∘ b)).trans (hproject τ b)
  · rintro ⟨c, hc⟩
    refine ⟨P ∘ c, fun τ b => ?_⟩
    rw [← kmeans_cost_isometric U x τ b]
    exact (hproject σ c).trans (hc τ (U ∘ b))

end KMeans

section GeometricMedian

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

noncomputable def medianCost (x : ι → E) (m : E) : ℝ := ∑ i, ‖m - x i‖

/-- Lemma 3's fixed-radius inequality before division by the majority margin. -/
theorem median_majority_inequality (x : ι → E) (a m : E) (g : Finset ι) (q : ℝ)
    (hm : medianCost x m ≤ medianCost x a) (hg : ∀ i ∈ g, ‖a - x i‖ ≤ q) :
    (2 * (g.card : ℝ) - Fintype.card ι) * ‖m - a‖ ≤ 2 * (g.card : ℝ) * q := by
  classical
  let d := ‖m - a‖
  let loss (i : ι) := ‖m - x i‖ - ‖a - x i‖
  have hb (i : ι) : -d ≤ loss i := by
    have h := dist_triangle a m (x i)
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev a m] at h
    dsimp [loss, d]
    linarith
  have hgood (i : ι) (hi : i ∈ g) : d - 2 * q ≤ loss i := by
    have h := dist_triangle m (x i) a
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev (x i) a] at h
    dsimp [loss, d]
    linarith [hg i hi]
  have hsum : (∑ i, (if i ∈ g then d - 2 * q else -d)) ≤ ∑ i, loss i := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact hgood i hi
    · exact hb i
  have hdecomp : (∑ i, (if i ∈ g then d - 2 * q else -d)) =
      (g.card : ℝ) * (2 * d - 2 * q) - (Fintype.card ι : ℝ) * d := by
    calc
      _ = ∑ i, ((if i ∈ g then 2 * d - 2 * q else 0) - d) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
        simp [mul_sub]
  rw [hdecomp, Finset.sum_sub_distrib] at hsum
  dsimp [medianCost, loss] at hm hsum
  change (2 * (g.card : ℝ) - Fintype.card ι) * d ≤ 2 * (g.card : ℝ) * q
  nlinarith only [hsum, hm]

/-- For every p > 1/2, if at least p of the sample is within radius q, a geometric median
is within (2p)/(2p-1) times q. Insert the sample p-quantile for q as in Lemma 3. -/
theorem median_quantile_bound [Nonempty ι] (x : ι → E) (a m : E) (g : Finset ι)
    (p q : ℝ) (hp : 1 / 2 < p) (hq : 0 ≤ q)
    (hcard : p * (Fintype.card ι : ℝ) ≤ (g.card : ℝ))
    (hm : ∀ z, medianCost x m ≤ medianCost x z)
    (hg : ∀ i ∈ g, ‖a - x i‖ ≤ q) :
    ‖m - a‖ ≤ (2 * p) / (2 * p - 1) * q := by
  let n : ℝ := Fintype.card ι
  let c : ℝ := g.card
  let d := ‖m - a‖
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hc : p * n ≤ c := hcard
  have hbound : (2 * c - n) * d ≤ 2 * c * q :=
    median_majority_inequality x a m g q (hm a) hg
  have hpos : 0 < 2 * p - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  change d * (2 * p - 1) ≤ 2 * p * q
  by_cases hd : d ≤ q
  · have h := mul_le_mul_of_nonneg_right hd (le_of_lt hpos)
    nlinarith only [h, hq]
  · have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ d - q by linarith)
    have hn' : n * (d * (2 * p - 1) - 2 * p * q) ≤ 0 := by
      nlinarith only [h, hbound]
    apply le_of_not_gt
    intro hfalse
    exact (not_lt_of_ge hn') (mul_pos hn (sub_pos.mpr hfalse))

/-- Lemma 3, including the infimum. `hQ` is the defining coverage property of
the order statistic in Definition 1 of the paper. -/
theorem median_quantile_infimum [Nonempty ι] (x : ι → E) (a m : E) (Q : ℝ → ℝ)
    (hm : ∀ z, medianCost x m ≤ medianCost x z)
    (hQ : ∀ p ∈ Set.Ioc (1 / 2 : ℝ) 1,
      0 ≤ Q p ∧ ∃ g : Finset ι, p * (Fintype.card ι : ℝ) ≤ (g.card : ℝ) ∧
        ∀ i ∈ g, ‖a - x i‖ ≤ Q p) :
    ‖m - a‖ ≤ sInf ((fun p : ℝ => (2 * p) / (2 * p - 1) * Q p) '' Set.Ioc (1 / 2) 1) := by
  apply le_csInf
  · exact ⟨_, 1, by norm_num, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hq, g, hcard, hg⟩ := hQ p hp
    exact median_quantile_bound x a m g p (Q p) hp.1 hq hcard hm hg

/-- Theorem 1, Eq. (38), conditional on the reliable fraction in the aligned
cluster supplied by Lemma 5. The target `a` already includes the common sign. -/
theorem aligned_median_bound [Nonempty ι] (x : ι → E) (a m : E) (g : Finset ι)
    (p δ q : ℝ) (hδ : 0 ≤ δ) (hp : (1 + δ) / 2 < p) (hq : 0 ≤ q)
    (hm : ∀ z, medianCost x m ≤ medianCost x z) (hg : ∀ i ∈ g, ‖a - x i‖ ≤ q)
    (hcard : (p / (1 + δ)) * (Fintype.card ι : ℝ) ≤ (g.card : ℝ)) :
    ‖m - a‖ ≤ (2 * p) / (2 * p - 1 - δ) * q := by
  have hδ' : 0 < 1 + δ := by linarith
  have hp' : 1 / 2 < p / (1 + δ) := (lt_div_iff₀ hδ').2 (by linarith)
  have hden : 0 < 2 * p - 1 - δ := by linarith
  have hden' : 0 < 2 * (p / (1 + δ)) - 1 := by linarith
  have heq : 2 * (p / (1 + δ)) / (2 * (p / (1 + δ)) - 1) =
      (2 * p) / (2 * p - 1 - δ) := by
    apply (div_eq_div_iff (ne_of_gt hden') (ne_of_gt hden)).2
    field_simp [ne_of_gt hδ']
    ring_nf
    simp
  simpa only [heq] using median_quantile_bound x a m g (p / (1 + δ)) q hp' hq hcard hm hg

end GeometricMedian

#print axioms ideal_absolute_gram
#print axioms kmeans_cost_isometric
#print axioms kmeans_projection_decreases
#print axioms kmeans_optima_transport
#print axioms median_quantile_infimum
#print axioms aligned_median_bound

end FedICA
