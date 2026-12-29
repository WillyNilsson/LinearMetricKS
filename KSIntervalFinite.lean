import KSUniversal
import Mathlib.Topology.UnitInterval

open scoped BigOperators
open Set

namespace KSPaper

/-- The paper's ambient Banach space, with the supremum distance. -/
abbrev IntervalAmbient := C(Set.Icc (0 : ℝ) 1, ℝ)

private noncomputable def intervalNode {n : ℕ} (i : Fin n) : Set.Icc (0 : ℝ) 1 :=
  ⟨((i.val : ℝ) + 1) / (n + 1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      linarith⟩

private noncomputable def intervalTent {n : ℕ} (i : Fin n)
    (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 0 (1 - 2 * (n + 1) * |t.val - (intervalNode i).val|)

private theorem intervalTent_nonneg {n : ℕ} (i : Fin n) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ intervalTent i t := le_max_left _ _

private theorem intervalTent_le_one {n : ℕ} (i : Fin n) (t : Set.Icc (0 : ℝ) 1) :
    intervalTent i t ≤ 1 := by
  apply max_le (by norm_num)
  exact sub_le_self _ (by positivity)

private theorem intervalTent_continuous {n : ℕ} (i : Fin n) : Continuous (intervalTent i) := by
  unfold intervalTent
  exact continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_subtype_val.sub continuous_const).abs))

private theorem intervalTent_self {n : ℕ} (i : Fin n) : intervalTent i (intervalNode i) = 1 := by
  simp [intervalTent]

private theorem intervalTent_disjoint {n : ℕ} {i j : Fin n} {t : Set.Icc (0 : ℝ) 1}
    (hi : 0 < intervalTent i t) (hj : 0 < intervalTent j t) : i = j := by
  have hscale : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hclose (k : Fin n) (h : 0 < intervalTent k t) :
      2 * ((n : ℝ) + 1) * |t.val - (intervalNode k).val| < 1 := by
    unfold intervalTent at h
    rcases lt_max_iff.mp h with h | h <;> linarith
  have hdist : |(intervalNode i).val - (intervalNode j).val| ≤
      |t.val - (intervalNode i).val| + |t.val - (intervalNode j).val| := by
    have h := dist_triangle (intervalNode i).val t.val (intervalNode j).val
    rwa [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (intervalNode i).val t.val] at h
  have hsmall : 2 * ((n : ℝ) + 1) * |(intervalNode i).val - (intervalNode j).val| < 2 := by
    have h := mul_le_mul_of_nonneg_left hdist hscale.le
    rw [mul_add] at h
    linarith [hclose i hi, hclose j hj]
  change 2 * ((n : ℝ) + 1) *
    |((i.val : ℝ) + 1) / (n + 1) - ((j.val : ℝ) + 1) / (n + 1)| < 2 at hsmall
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [← sub_div, show (i.val : ℝ) + 1 - ((j.val : ℝ) + 1) = i.val - j.val by ring,
    abs_div, abs_of_pos hn,
    mul_assoc, mul_div_cancel₀ _ hn.ne'] at hsmall
  apply Fin.ext
  have hnlt : |(i.val : ℝ) - (j.val : ℝ)| < 1 := by linarith
  have hij := abs_lt.mp hnlt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hij.1]
  · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hij.2]

private theorem intervalTent_sum_le_one {n : ℕ} (t : Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin n, intervalTent i t ≤ 1 := by
  classical
  by_cases h : ∃ i : Fin n, 0 < intervalTent i t
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => le_antisymm
      (le_of_not_gt (fun h => hj (intervalTent_disjoint h hi))) (intervalTent_nonneg j t))
      (by simp)]
    exact intervalTent_le_one _ _
  · have hz (i : Fin n) : intervalTent i t = 0 :=
      le_antisymm (le_of_not_gt (fun hi => h ⟨i, hi⟩)) (intervalTent_nonneg i t)
    simp [hz]

/-- Finite distance coordinates represented by continuous piecewise linear tents
with disjoint positive supports, as in the paper. -/
theorem finite_isometry_interval (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ f : X → IntervalAmbient, Isometry f := by
  classical
  let e := Fintype.equivFin X
  let f (x : X) : IntervalAmbient := ⟨fun t => ∑ i, intervalTent i t * dist x (e.symm i),
    continuous_finsetSum _ (fun i _ => (intervalTent_continuous i).mul continuous_const)⟩
  refine ⟨f, Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_⟩
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    change dist (∑ i, intervalTent i t * dist x (e.symm i))
      (∑ i, intervalTent i t * dist y (e.symm i)) ≤ dist x y
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ i, (intervalTent i t * dist x (e.symm i) - intervalTent i t * dist y (e.symm i))| ≤
          ∑ i, |intervalTent i t * dist x (e.symm i) - intervalTent i t * dist y (e.symm i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, intervalTent i t * dist x y := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (intervalTent_nonneg i t)]
        exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y _) (intervalTent_nonneg i t)
      _ ≤ dist x y := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (intervalTent_sum_le_one t) (dist_nonneg : 0 ≤ dist x y))
  · have he (z : X) : f z (intervalNode (e y)) = dist z y := by
      change ∑ i, intervalTent i (intervalNode (e y)) * dist z (e.symm i) = _
      rw [Finset.sum_eq_single (e y) (fun j _ hj => ?_) (by simp)]
      · simp [intervalTent_self]
      · have hz : intervalTent j (intervalNode (e y)) = 0 := by
          apply le_antisymm _ (intervalTent_nonneg _ _)
          apply le_of_not_gt
          intro h
          exact hj (intervalTent_disjoint h (by rw [intervalTent_self]; norm_num))
        simp [hz]
    have h := ContinuousMap.dist_apply_le_dist (f := f x) (g := f y) (intervalNode (e y))
    rwa [he, he, dist_self y, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h

end KSPaper

#print axioms KSPaper.finite_isometry_interval
