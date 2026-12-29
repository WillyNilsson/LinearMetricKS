import KSNorm

open scoped BigOperators

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M] [Nonempty M]

omit [Nonempty M] in
private theorem scale_atom_uniform (P : Packing M) (l : ℕ) (x y : M) :
    (∑ c ∈ P.centers l, (tent l c x - tent l c y) ^ 2) ≤ 4 := by
  have ht (z : M) : (∑ c ∈ P.centers l, tent l c z ^ 2) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) (sum_tent_le_one l _ (P.sep l) z)
    have h := mul_nonneg (tent_nonneg l c z) (sub_nonneg.mpr (tent_le_one l c z))
    nlinarith
  calc
    _ ≤ ∑ c ∈ P.centers l, (2 * tent l c x ^ 2 + 2 * tent l c y ^ 2) :=
      Finset.sum_le_sum fun c _ => by nlinarith [sq_nonneg (tent l c x + tent l c y)]
    _ ≤ 4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [ht x, ht y]

/-- The logarithmic upper bound, parametrized by any covering dyadic radius. -/
theorem atomTest_dyadic_upper (P : Packing M) (x y : M) (m : ℕ)
    (hd : dist x y ≤ radius m) :
    P.atomTest x y ≤ Real.sqrt (4 * m + 8 / 3) := by
  let f := fun l => ∑ c ∈ P.centers l, (tent l c x - tent l c y) ^ 2
  let A := P.scales.filter (fun l => l < m)
  let B := P.scales.filter (fun l => m ≤ l)
  have ha : ∑ l ∈ A, f l ≤ 4 * (m : ℝ) := by
    have hc : A.card ≤ m := (Finset.card_le_card (show A ⊆ Finset.range m from
      fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)).trans_eq (Finset.card_range _)
    calc
      _ ≤ ∑ _l ∈ A, (4 : ℝ) := Finset.sum_le_sum fun l _ => scale_atom_uniform _ _ _ _
      _ = 4 * (A.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)
  have hb (l : ℕ) (hl : l ∈ B) :
      f l ≤ 2 * (1 / 4 : ℝ) ^ (l - m) := by
    have hml : m ≤ l := (Finset.mem_filter.mp hl).2
    have hdiv : dist x y / radius l ≤ 1 / radius (l - m) := by
      conv_lhs => rw [← Nat.add_sub_of_le hml, radius_add, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (radius_pos m)).mpr (by simpa using hd))
        (radius_pos _).le
    apply (P.atom_scale_bound l x y).trans
    have hh := pow_le_pow_left₀ (div_nonneg dist_nonneg (radius_pos l).le) hdiv 2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine hh.trans_eq ?_
    unfold radius
    rw [div_pow, ← pow_mul, Nat.mul_comm (l - m) 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, one_pow, one_div]
    conv_rhs => rw [one_div]
    exact (inv_pow (4 : ℝ) _).symm
  have hb' : (∑ l ∈ B, f l) ≤ 8 / 3 := by
    let U := B.image (fun l => l - m)
    have hgeom := sum_powers_le U (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have hinj : Set.InjOn (fun l => l - m) (↑B : Set ℕ) := by
      intro a ha b hb hab
      change a - m = b - m at hab
      have hma : m ≤ a := (Finset.mem_filter.mp ha).2
      have hmb : m ≤ b := (Finset.mem_filter.mp hb).2
      exact (Nat.sub_add_cancel hma).symm.trans ((congrArg (· + m) hab).trans (Nat.sub_add_cancel hmb))
    calc
      _ ≤ ∑ l ∈ B, 2 * (1 / 4 : ℝ) ^ (l - m) := Finset.sum_le_sum hb
      _ = ∑ k ∈ U, 2 * (1 / 4 : ℝ) ^ k := (Finset.sum_image (f := fun k : ℕ => 2 * (1 / 4 : ℝ) ^ k) hinj).symm
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        norm_num at hgeom
        linarith
  have hsplit : (∑ l ∈ A, f l) + (∑ l ∈ B, f l) = ∑ l ∈ P.scales, f l := by
    simpa only [A, B, not_lt] using Finset.sum_filter_add_sum_filter_not P.scales (· < m) f
  rw [Packing.atomTest, Packing.testNorm_eq]
  apply Real.sqrt_le_sqrt
  change (∑ l ∈ P.scales, f l) ≤ 4 * (m : ℝ) + 8 / 3
  linarith

theorem norm_atom_dyadic_upper (x y : M) (m : ℕ) (hd : dist x y ≤ radius m) :
    ‖atom x y‖ ≤ max 2 (Real.sqrt (4 * m + 8 / 3)) := by
  apply packingNorm_le
  · by_cases he : x = y
    · subst y
      simp [atom, tv]
    · rw [tv_atom he]
      exact le_max_left _ _
  · intro P
    rw [packingMap_atom]
    exact (atomTest_dyadic_upper P x y m hd).trans (le_max_right _ _)

end KSPaper

#print axioms KSPaper.norm_atom_dyadic_upper
