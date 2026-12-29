import KSPermutationCounting
import Mathlib.Algebra.BigOperators.Field

namespace KSPaper.Permutation

open KSSelection (avg rowLength normalized selectedLength)

variable {n : ℕ}

private theorem rowLength_sq (a : Fin n → Fin n → ℝ) (i : Fin n) :
    rowLength a i ^ 2 = ∑ j, a i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (a i j))

private theorem sum_normalized_sq_le_one (a : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, normalized a i j ^ 2 ≤ 1 := by
  by_cases h : rowLength a i = 0
  · simp [normalized, h]
  · simp only [normalized, div_pow, ← Finset.sum_div, ← rowLength_sq]
    rw [div_self (pow_ne_zero _ h)]

private theorem normalized_sq_le_one (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    normalized a i j ^ 2 ≤ 1 :=
  (Finset.single_le_sum (fun k _ => sq_nonneg (normalized a i k)) (Finset.mem_univ j)).trans
    (sum_normalized_sq_le_one a i)

private theorem normalized_mul (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    normalized a i j * a i j = a i j ^ 2 / rowLength a i := by
  unfold normalized
  ring

private theorem sum_normalized_mul (a : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, normalized a i j * a i j = rowLength a i := by
  simp only [normalized_mul, ← Finset.sum_div, ← rowLength_sq]
  by_cases h : rowLength a i = 0
  · simp [h]
  · field_simp

private theorem avg_complement (j : Fin n) (f : Fin n → ℝ) :
    avg (fun t : {x : Fin n // x ≠ j} => f t.val) =
      (∑ t ∈ Finset.univ.erase j, f t) / ((n - 1 : ℕ) : ℝ) := by
  have he (t : Fin n) : t ∈ Finset.univ.erase j ↔ t ≠ j := by simp
  unfold avg
  rw [Finset.sum_subtype _ he, Fintype.card_of_subtype _ he, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- The conditional law with the n−1 equally likely choices displayed as a
normalized finite sum. It applies only when a distinct second index exists. -/
theorem conditional_law (i j k : Fin n) (hki : k ≠ i) (f : Fin n → ℝ) :
    avg (fun σ : Fiber i j => f (σ.val k)) =
      (∑ t ∈ Finset.univ.erase j, f t) / ((n - 1 : ℕ) : ℝ) :=
  (avg_image_conditioned i j k hki f).trans (avg_complement j f)

/-- The off-diagonal conditional second moment for a uniform permutation. -/
theorem conditional_second_moment (a : Fin n → Fin n → ℝ) (i j k : Fin n) (hki : k ≠ i) :
    avg (fun σ : Fiber i j => normalized a k (σ.val k) ^ 2) =
      (∑ t ∈ Finset.univ.erase j, normalized a k t ^ 2) / ((n - 1 : ℕ) : ℝ) :=
  conditional_law i j k hki (fun t => normalized a k t ^ 2)

private noncomputable def mass (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k, normalized a k (σ k) ^ 2

private theorem conditional_mass_le_two (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    avg (fun σ : Fiber i j => mass a σ.val) ≤ 2 := by
  let : Nonempty (Fiber i j) := ⟨⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩⟩
  let d : ℝ := ((n - 1 : ℕ) : ℝ)
  have hcard : ((Finset.univ.erase i).card : ℝ) = d := by
    simp [d, Finset.card_erase_of_mem]
  have hrest :
      (∑ k ∈ Finset.univ.erase i, avg (fun σ : Fiber i j => normalized a k (σ.val k) ^ 2)) ≤ 1 := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) / d := by
        apply Finset.sum_le_sum
        intro k hk
        rw [conditional_second_moment a i j k (Finset.mem_erase.mp hk).1]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun t _ _ => sq_nonneg (normalized a k t))).trans (sum_normalized_sq_le_one a k)
      _ = d / d := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_div_assoc, mul_one]
      _ ≤ 1 := by
        by_cases hd : d = 0
        · simp [hd]
        · rw [div_self hd]
  unfold mass
  rw [avg_finset, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [show ∀ σ : Fiber i j, σ.val i = j from fun σ => σ.property, avg_constant]
  linarith [normalized_sq_le_one a i j]

private noncomputable def good (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  if mass a σ ≤ 4 then 1 else 0

private theorem conditional_good_ge_half (a : Fin n → Fin n → ℝ) (i j : Fin n) :
    1 / 2 ≤ avg (fun σ : Fiber i j => good a σ.val) := by
  let : Nonempty (Fiber i j) := ⟨⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩⟩
  have h := avg_mono (Ω := Fiber i j)
    (f := fun σ => 1 - good a σ.val)
    (g := fun σ => (1 / 4) * mass a σ.val) (by
      intro σ
      unfold good
      split_ifs with hs
      · have : 0 ≤ mass a σ.val := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      · linarith)
  rw [avg_mul] at h
  have he : avg (fun σ : Fiber i j => 1 - good a σ.val) =
      1 - avg (fun σ : Fiber i j => good a σ.val) := by
    calc
      _ = avg (fun _ : Fiber i j => (1 : ℝ)) - avg (fun σ : Fiber i j => good a σ.val) := by
        unfold avg
        rw [Finset.sum_sub_distrib, sub_div]
      _ = _ := by rw [avg_constant]
  rw [he] at h
  linarith [conditional_mass_le_two a i j]

private theorem good_weighted_row (a : Fin n → Fin n → ℝ) (i : Fin n) :
    (1 / 2) * (rowLength a i / n) ≤
      avg (fun σ : Equiv.Perm (Fin n) => good a σ * (normalized a i (σ i) * a i (σ i))) := by
  rw [avg_split i]
  simp only [show ∀ (j : Fin n) (σ : Fiber i j), σ.val i = j from fun _ σ => σ.property]
  have h := avg_mono (Ω := Fin n)
    (f := fun j => (1 / 2) * (normalized a i j * a i j))
    (g := fun j => avg (fun σ : Fiber i j => good a σ.val * (normalized a i j * a i j))) (by
      intro j
      have he : avg (fun σ : Fiber i j => good a σ.val * (normalized a i j * a i j)) =
          avg (fun σ : Fiber i j => good a σ.val) * (normalized a i j * a i j) := by
        simpa only [mul_comm] using avg_mul (normalized a i j * a i j) (fun σ : Fiber i j => good a σ.val)
      rw [he]
      apply mul_le_mul_of_nonneg_right (conditional_good_ge_half a i j)
      rw [normalized_mul]
      exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  rw [avg_mul] at h
  simpa only [avg, Fintype.card_fin, sum_normalized_mul] using h

private theorem good_weighted_sum_le (a : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    good a σ * (∑ i, normalized a i (σ i) * a i (σ i)) ≤
      2 * selectedLength a σ := by
  have hv : 0 ≤ selectedLength a σ := Real.sqrt_nonneg _
  unfold good
  split_ifs with h
  · rw [one_mul]
    exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => normalized a i (σ i)) (fun i => a i (σ i))).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])) hv)
  · rw [zero_mul]
    linarith

/-- Scalar selection for a uniform random permutation. The estimate includes
zero rows and size one. At size one the off-diagonal sum in the proof is empty,
so no positivity assumption on n−1 is needed. -/
theorem scalar_selection_perm (_hn : 0 < n) (a : Fin n → Fin n → ℝ) :
    (∑ i, rowLength a i) / n ≤ 4 * avg (fun σ : Equiv.Perm (Fin n) => selectedLength a σ) := by
  have lower := Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => good_weighted_row a i)
  rw [← Finset.mul_sum, ← Finset.sum_div, ← avg_finset] at lower
  simp only [← Finset.mul_sum] at lower
  have upper := avg_mono (good_weighted_sum_le a)
  rw [avg_mul] at upper
  linarith

/-- The size-one permutation space gives exact equality before the factor four. -/
theorem scalar_perm_one (a : Fin 1 → Fin 1 → ℝ) :
    avg (fun σ : Equiv.Perm (Fin 1) => selectedLength a σ) = rowLength a 0 := by
  have h (σ : Equiv.Perm (Fin 1)) : selectedLength a σ = rowLength a 0 := by
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simp only [selectedLength, rowLength, hu, Finset.sum_singleton, Subsingleton.elim (σ 0) 0]
  simp only [h, avg_constant]

end KSPaper.Permutation

#print axioms KSPaper.Permutation.conditional_law
#print axioms KSPaper.Permutation.conditional_second_moment
#print axioms KSPaper.Permutation.scalar_selection_perm
#print axioms KSPaper.Permutation.scalar_perm_one
