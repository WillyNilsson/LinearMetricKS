import KSGreedy

open scoped BigOperators

namespace KSPaper

/-- A finite geometric sum over any set of exponents is bounded by the usual
geometric series. -/
theorem sum_powers_le (S : Finset ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ∑ k ∈ S, q ^ k ≤ (1 - q)⁻¹ := by
  let m := S.sup id + 1
  have hsub : S ⊆ Finset.range m := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc
    _ ≤ ∑ k ∈ Finset.range m, q ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hq k)
    _ = (1 - q ^ m) / (1 - q) := by
      rw [geom_sum_eq hq1.ne]
      have h : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
      have h' : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      field_simp
      ring
    _ ≤ _ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq m)) (by linarith)

private theorem shifted_budget_range (m : ℕ) :
    ∑ k ∈ Finset.range m, min 1 (6 * (1 / 2 : ℝ) ^ k) ≤ 5 := by
  have hexpand := Finset.sum_range_add (fun k => min 1 (6 * (1 / 2 : ℝ) ^ k)) 3 m
  have htail : (∑ k ∈ Finset.range m, min 1 (6 * (1 / 2 : ℝ) ^ (3 + k))) ≤ 3 / 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range m, (3 / 4) * (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [pow_add]
        exact (min_le_right _ _).trans_eq (by ring)
      _ = (3 / 4) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have h := sum_powers_le (Finset.range m) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        norm_num at h
        linarith
  have hhead : (∑ k ∈ Finset.range 3, min 1 (6 * (1 / 2 : ℝ) ^ k)) ≤ 3 := by
    rw [show (3 : ℝ) = ∑ _k ∈ Finset.range 3, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hsub : Finset.range m ⊆ Finset.range (3 + m) :=
    Finset.range_mono (Nat.le_add_left _ _)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => min 1 (6 * (1 / 2 : ℝ) ^ k))
    hsub (fun k _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
  linarith

/-- The dyadic budget in the common Hilbert estimate, for arbitrary finite
truncations of scales. -/
theorem dyadic_budget (S : Finset ℕ) (r : ℝ) :
    ∑ l ∈ S, (if r ≤ 6 * radius l then min 1 (r / radius l) else 0) ≤ 5 := by
  classical
  let T := S.filter fun l => r ≤ 6 * radius l
  rw [← Finset.sum_filter]
  change (∑ l ∈ T, min 1 (r / radius l)) ≤ 5
  by_cases hT : T.Nonempty
  · let l₀ := T.min' hT
    have hl₀ : l₀ ∈ T := Finset.min'_mem _ _
    have hr₀ : r ≤ 6 * radius l₀ := (Finset.mem_filter.mp hl₀).2
    have hmin (l : ℕ) (hl : l ∈ T) : l₀ ≤ l := Finset.min'_le _ _ hl
    have hcompare (l : ℕ) (hl : l ∈ T) :
        min 1 (r / radius l) ≤ min 1 (6 * (1 / 2 : ℝ) ^ (l - l₀)) := by
      apply min_le_min le_rfl
      have he : l₀ + (l - l₀) = l := Nat.add_sub_of_le (hmin l hl)
      conv_lhs => rw [← he, radius_add]
      rw [div_mul_eq_div_div]
      have hdiv : r / radius l₀ ≤ 6 := (div_le_iff₀ (radius_pos _)).mpr hr₀
      apply (div_le_div_of_nonneg_right hdiv (radius_pos _).le).trans_eq
      simp only [radius, div_eq_mul_inv, one_mul, inv_pow]
    let image := T.image fun l => l - l₀
    let m := image.sup id + 1
    have hsub : image ⊆ Finset.range m := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc
      _ ≤ ∑ l ∈ T, min 1 (6 * (1 / 2 : ℝ) ^ (l - l₀)) :=
        Finset.sum_le_sum hcompare
      _ = ∑ k ∈ image, min 1 (6 * (1 / 2 : ℝ) ^ k) := by
        symm
        apply Finset.sum_image
        intro a ha b hb hab
        change a - l₀ = b - l₀ at hab
        exact (Nat.sub_add_cancel (hmin a ha)).symm.trans
          ((congrArg (· + l₀) hab).trans (Nat.sub_add_cancel (hmin b hb)))
      _ ≤ ∑ k ∈ Finset.range m, min 1 (6 * (1 / 2 : ℝ) ^ k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)))
      _ ≤ 5 := shifted_budget_range m
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
    norm_num

end KSPaper

#print axioms KSPaper.dyadic_budget
