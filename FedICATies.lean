import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option warningAsError true

noncomputable section

open scoped BigOperators

namespace FedICA.Ties

/-- Three unit atoms, one from each client, in a two-component model. -/
def atom : Fin 3 → Fin 2 → ℝ :=
  ![![0, 1], ![3 / 5, 4 / 5], ![24 / 25, 7 / 25]]

theorem atom_unit (i : Fin 3) : ∑ k, atom i k ^ 2 = 1 := by
  fin_cases i <;> norm_num [atom, Fin.sum_univ_two]

def gram : Fin 3 → Fin 3 → ℝ := ![![1, 4 / 5, 7 / 25], ![4 / 5, 1, 4 / 5], ![7 / 25, 4 / 5, 1]]

/-- The matrix is an actual positive-entry Gram matrix. The rank-at-most-two
factorization is the displayed sum over the two atom coordinates. -/
theorem gram_factorization (i j : Fin 3) :
    gram i j = ∑ k, atom i k * atom j k := by
  fin_cases i <;> fin_cases j <;> norm_num [atom, gram, Fin.sum_univ_two]

theorem absolute_gram_eq (i j : Fin 3) : gram i j = |∑ k, atom i k * atom j k| := by
  rw [← gram_factorization]
  apply (abs_of_nonneg _).symm
  fin_cases i <;> fin_cases j <;> norm_num [gram]

def nearestComponent : Fin 3 → Fin 2 := ![1, 1, 0]

/-- With A⋆ = I₂ the best signed match maximizes the absolute coordinate.
Both target columns occur, as required by FedICA Eq. (9). -/
theorem all_components_covered :
    Function.Surjective nearestComponent ∧
      ∀ i k, |atom i k| ≤ |atom i (nearestComponent i)| := by
  constructor
  · intro k
    fin_cases k
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [atom, nearestComponent, abs_div]

/-- Eq. (26) for the three unit atoms, where n̄ = 3/2. -/
def oracleError : ℝ := (∑ i, (2 - 2 * |atom i (nearestComponent i)|)) / (3 / 2)

/-- The tie counterexample is outside the small-error regime used in Eq. (54),
where n_min = 1 and n_max = 2 for this witness. -/
theorem exceeds_small_error_regime : (1 : ℝ) / (2048 * (3 / 2) * 2) < oracleError := by
  norm_num [oracleError, atom, nearestComponent, Fin.sum_univ_three, abs_div,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

def sqDist (x y : Fin 3 → ℝ) : ℝ := ∑ k, (x k - y k) ^ 2

def cost (σ : Fin 3 → Fin 2) (center : Fin 2 → Fin 3 → ℝ) : ℝ :=
  ∑ j, sqDist (gram j) (center (σ j))

private theorem pair_bound (x y c : Fin 3 → ℝ) :
    sqDist x y / 2 ≤ sqDist x c + sqDist y c := by
  simp only [sqDist, Fin.sum_univ_three]
  nlinarith only [sq_nonneg (x 0 + y 0 - 2 * c 0), sq_nonneg (x 1 + y 1 - 2 * c 1),
    sq_nonneg (x 2 + y 2 - 2 * c 2)]

private theorem minimum_pair_dist (i j : Fin 3) (h : i ≠ j) :
    (219 : ℝ) / 625 ≤ sqDist (gram i) (gram j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sqDist, gram, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail] at h ⊢

private theorem lower_bound (σ : Fin 3 → Fin 2) (c : Fin 2 → Fin 3 → ℝ) :
    (219 : ℝ) / 1250 ≤ cost σ c := by
  have hno : ¬ Function.Injective σ := by
    intro hi
    have h := Fintype.card_le_of_injective σ hi
    norm_num at h
  unfold Function.Injective at hno
  push_neg at hno
  obtain ⟨i, j, hij, hne⟩ := hno
  have hpair : sqDist (gram i) (gram j) / 2 ≤
      sqDist (gram i) (c (σ i)) + sqDist (gram j) (c (σ j)) := by
    rw [hij]
    exact pair_bound _ _ _
  have hsubset : sqDist (gram i) (c (σ i)) + sqDist (gram j) (c (σ j)) ≤ cost σ c := by
    simpa [cost, hne] using (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l => sqDist (gram l) (c (σ l)))
      (Finset.subset_univ ({i, j} : Finset (Fin 3)))
      (fun l _ _ => Finset.sum_nonneg (fun k _ => sq_nonneg (gram l k - c (σ l) k))))
  linarith only [minimum_pair_dist i j hne, hpair, hsubset]

def labelsLeft : Fin 3 → Fin 2 := ![0, 0, 1]
def labelsRight : Fin 3 → Fin 2 := ![0, 1, 1]

def centersLeft : Fin 2 → Fin 3 → ℝ :=
  ![fun k => (gram 0 k + gram 1 k) / 2, gram 2]

def centersRight : Fin 2 → Fin 3 → ℝ :=
  ![gram 0, fun k => (gram 1 k + gram 2 k) / 2]

theorem left_minimizes (σ : Fin 3 → Fin 2) (c : Fin 2 → Fin 3 → ℝ) :
    cost labelsLeft centersLeft ≤ cost σ c := by
  have heq : cost labelsLeft centersLeft = (219 : ℝ) / 1250 := by
    norm_num [cost, sqDist, labelsLeft, centersLeft, gram, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [heq]
  exact lower_bound σ c

theorem right_minimizes (σ : Fin 3 → Fin 2) (c : Fin 2 → Fin 3 → ℝ) :
    cost labelsRight centersRight ≤ cost σ c := by
  have heq : cost labelsRight centersRight = (219 : ℝ) / 1250 := by
    norm_num [cost, sqDist, labelsRight, centersRight, gram, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [heq]
  exact lower_bound σ c

theorem not_related_by_relabeling : ¬ ∃ π : Fin 2 ≃ Fin 2, ∀ i,
    π (labelsLeft i) = labelsRight i := by
  rintro ⟨π, h⟩
  have h0 : π 0 = 0 := h 0
  have h1 : π 0 = 1 := h 1
  have h01 := h0.symm.trans h1
  omega

/-- A counterexample to the assertion that arbitrary independent choices of global
k-means minimizers are related by relabeling. Isometric transport gives a
corresponding minimizer for each choice; it does not make minimizers unique. -/
theorem independent_argmins_can_disagree :
    (∀ σ c, cost labelsLeft centersLeft ≤ cost σ c) ∧
    (∀ σ c, cost labelsRight centersRight ≤ cost σ c) ∧
    ¬ ∃ π : Fin 2 ≃ Fin 2, ∀ i, π (labelsLeft i) = labelsRight i :=
  ⟨left_minimizes, right_minimizes, not_related_by_relabeling⟩

#print axioms absolute_gram_eq
#print axioms all_components_covered
#print axioms exceeds_small_error_regime
#print axioms independent_argmins_can_disagree

end FedICA.Ties
