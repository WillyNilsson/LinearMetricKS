import KSDyadic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Normed.Lp.PiLp

open scoped BigOperators

namespace KSPaper

/-- Only the specified finite set of scales contributes to a packing test. -/
structure Packing (M : Type*) [PseudoMetricSpace M] where
  scales : Finset ℕ
  centers : ℕ → Finset M
  sep : ∀ l, Separated (4 * radius l) (centers l)

namespace Packing

variable {M : Type*} [PseudoMetricSpace M]

/-- The finite list of tests contributing to the packing. -/
def tests (P : Packing M) : Finset (Σ _ : ℕ, M) := P.scales.sigma P.centers

noncomputable def testNorm (P : Packing M) (f : (Σ _ : ℕ, M) → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun p : P.tests => f p.val)‖

theorem testNorm_eq (P : Packing M) (f : (Σ _ : ℕ, M) → ℝ) :
    P.testNorm f = Real.sqrt (∑ l ∈ P.scales, ∑ c ∈ P.centers l, (f ⟨l, c⟩) ^ 2) := by
  rw [testNorm, PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  exact (Finset.sum_coe_sort P.tests (fun p => (f p) ^ 2)).trans (by
    rw [tests, Finset.sum_sigma'])

/-- The tent observations of a difference of two atoms. -/
noncomputable def atomTest (P : Packing M) (x y : M) : ℝ :=
  P.testNorm fun p => tent p.1 p.2 x - tent p.1 p.2 y

private theorem card_pos_tents (P : Packing M) (l : ℕ) (x : M) :
    ((P.centers l).filter (fun c => 0 < tent l c x)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha', ha''⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb', hb''⟩ := Finset.mem_filter.mp hb
  exact tent_unique l _ (P.sep l) ha' hb' ha'' hb''

/-- At each scale at most two tests can see a difference of two atoms. -/
theorem atom_scale_bound (P : Packing M) (l : ℕ) (x y : M) :
    ∑ c ∈ P.centers l, (tent l c x - tent l c y) ^ 2 ≤
      2 * (dist x y / radius l) ^ 2 := by
  classical
  let A := (P.centers l).filter (fun c => 0 < tent l c x)
  let B := (P.centers l).filter (fun c => 0 < tent l c y)
  have hc : (A ∪ B).card ≤ 2 :=
    (Finset.card_union_le A B).trans (Nat.add_le_add (card_pos_tents P l x) (card_pos_tents P l y))
  have hs : A ∪ B ⊆ P.centers l := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.sum_subset hs (fun c hc h => by
    have hx : ¬ 0 < tent l c x := fun hx => h (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hx⟩))
    have hy : ¬ 0 < tent l c y := fun hy => h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hy⟩))
    rw [le_antisymm (not_lt.mp hx) (tent_nonneg _ _ _), le_antisymm (not_lt.mp hy) (tent_nonneg _ _ _)]
    simp)]
  calc
    _ ≤ ∑ _c ∈ A ∪ B, (dist x y / radius l) ^ 2 := by
      apply Finset.sum_le_sum
      intro c _
      rw [← sq_abs (tent l c x - tent l c y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (tent_lipschitz l c x y) _
    _ = ((A ∪ B).card : ℝ) * (dist x y / radius l) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

/-- A bound uniform over every finite packing. The sharper scale-dependent
estimate is retained in atom_scale_bound. -/
theorem atomTest_le (P : Packing M) (x y : M) :
    P.atomTest x y ≤ Real.sqrt (8 / 3) * dist x y := by
  unfold atomTest
  rw [testNorm_eq, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)]
  have he (l : ℕ) : 2 * (dist x y / radius l) ^ 2 =
      (2 * dist x y ^ 2) * (1 / 4 : ℝ) ^ l := by
    rw [radius, div_pow, ← pow_mul, Nat.mul_comm l 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, one_div]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  calc
    _ ≤ ∑ l ∈ P.scales, (2 * dist x y ^ 2) * (1 / 4 : ℝ) ^ l :=
      Finset.sum_le_sum fun l _ => (atom_scale_bound P l x y).trans_eq (he l)
    _ = (2 * dist x y ^ 2) * ∑ l ∈ P.scales, (1 / 4 : ℝ) ^ l := by
      rw [Finset.mul_sum]
    _ ≤ (Real.sqrt (8 / 3) * dist x y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3)]
      have h := sum_powers_le P.scales (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (dist x y))]

/-- Use a single center at every scale in the specified finite range. -/
def atCenter (c : M) (m : ℕ) : Packing M where
  scales := Finset.range m
  centers := fun _ => {c}
  sep := by
    classical
    intro l p hp q hq hne
    simp only [Finset.mem_singleton] at hp hq
    exact False.elim (hne (hp.trans hq.symm))

theorem atomTest_atCenter (x y : M) (m : ℕ)
    (h : ∀ l < m, radius l ≤ dist x y) :
    (atCenter x m).atomTest x y = Real.sqrt m := by
  unfold atomTest
  rw [testNorm_eq]
  change Real.sqrt (∑ l ∈ Finset.range m, ∑ c ∈ ({x} : Finset M),
    (tent l c x - tent l c y) ^ 2) = Real.sqrt m
  congr 1
  calc
    _ = ∑ _l ∈ Finset.range m, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro l hl
      simp only [Finset.sum_singleton, tent_self, tent_eq_zero l x y (h l (Finset.mem_range.mp hl)),
        sub_zero, one_pow]
    _ = _ := by simp

theorem atomTest_log_lower (x y : M) {n : ℕ} (hn : 0 < n) (hd : (n : ℝ) ≤ dist x y) :
    (atCenter x (1 + Nat.log 2 n)).atomTest x y = Real.sqrt (1 + Nat.log 2 n) := by
  rw [atomTest_atCenter]
  · push_cast
    rfl
  · intro l hl
    have hl' : l ≤ Nat.log 2 n := by omega
    apply le_trans _ hd
    unfold radius
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hl').trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))

end Packing

end KSPaper

#print axioms KSPaper.Packing.atomTest_le
#print axioms KSPaper.Packing.atomTest_log_lower
