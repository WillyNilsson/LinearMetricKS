import KSFullSchur
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter
open scoped Topology

namespace KSPaper

section LocalAverage

variable {X E : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The nonnegative dyadic weight times a tent of radius one quarter. -/
noncomputable def localWeight (p : ℕ → X) (x : X) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k * max (1 / 4 - dist x (p k)) 0

theorem localWeight_nonneg (p : ℕ → X) (x : X) (k : ℕ) : 0 ≤ localWeight p x k := by
  unfold localWeight
  exact mul_nonneg (by positivity) (le_max_right _ _)

theorem localWeight_pos_iff (p : ℕ → X) (x : X) (k : ℕ) :
    0 < localWeight p x k ↔ dist x (p k) < 1 / 4 := by
  unfold localWeight
  rw [mul_pos_iff_of_pos_left (by positivity : 0 < (1 / 2 : ℝ) ^ k), lt_max_iff]
  simp [sub_pos]

theorem localWeight_le (p : ℕ → X) (x : X) (k : ℕ) : localWeight p x k ≤ (1 / 2 : ℝ) ^ k := by
  unfold localWeight
  apply mul_le_of_le_one_right (by positivity)
  exact max_le (by linarith [dist_nonneg (x := x) (y := p k)]) zero_le_one

theorem localWeight_dist_le (p : ℕ → X) (x y : X) (k : ℕ) :
    |localWeight p x k - localWeight p y k| ≤ (1 / 2 : ℝ) ^ k * dist x y := by
  unfold localWeight
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (1 / 4 - dist x (p k)) - (1 / 4 - dist y (p k)) =
    -(dist x (p k) - dist y (p k)) by ring, abs_neg]
  exact abs_dist_sub_le _ _ _

theorem localWeight_summable (p : ℕ → X) (x : X) : Summable (localWeight p x) :=
  Summable.of_nonneg_of_le (localWeight_nonneg p x) (localWeight_le p x) summable_geometric_two

/-- The local convex combination of the sampled values. -/
noncomputable def localAverage (p : ℕ → X) (w : ℕ → E) (x : X) : E :=
  (∑' k, localWeight p x k)⁻¹ • (∑' k, localWeight p x k • w k)

private theorem localMass_pos (p : ℕ → X) (hp : DenseRange p) (x : X) :
    0 < ∑' k, localWeight p x k := by
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hp x (1 / 4) (by norm_num)
  exact ((localWeight_pos_iff p x k).mpr hk).trans_le
    ((localWeight_summable p x).le_tsum k (fun j _ => localWeight_nonneg p x j))

private theorem tsum_sub_norm_le_geom {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (a b : ℕ → F) (ha : Summable a) (hb : Summable b) {C : ℝ}
    (h : ∀ k, ‖a k - b k‖ ≤ (1 / 2 : ℝ) ^ k * C) :
    ‖(∑' k, a k) - ∑' k, b k‖ ≤ 2 * C := by
  have hc := summable_geometric_two.mul_right C
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (a k - b k)) h hc
  rw [← ha.tsum_sub hb]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum h hc).trans_eq
    (by rw [summable_geometric_two.tsum_mul_right, tsum_geometric_two]))

private theorem localMass_dist_le (p : ℕ → X) (x y : X) :
    |(∑' k, localWeight p x k) - ∑' k, localWeight p y k| ≤ 2 * dist x y := by
  simpa only [Real.norm_eq_abs] using tsum_sub_norm_le_geom _ _
    (localWeight_summable p x) (localWeight_summable p y)
    (fun k => by simpa only [Real.norm_eq_abs] using localWeight_dist_le p x y k)

/-- Local boundedness of the sampled values on the active tents. -/
def ActiveBound (p : ℕ → X) (w : ℕ → E) : Prop :=
  ∀ x, ∃ K : ℝ, 0 ≤ K ∧
    ∀ y, dist y x < 1 → ∀ k, 0 < localWeight p y k → ‖w k‖ ≤ K

private theorem localCoeff_summable_of_bound {w : ℕ → E} {p : ℕ → X} {x : X} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ k, 0 < localWeight p x k → ‖w k‖ ≤ K) :
    Summable (fun k => localWeight p x k • w k) := by
  apply Summable.of_norm_bounded (summable_geometric_two.mul_right K)
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (localWeight_nonneg p x k)]
  by_cases hk : 0 < localWeight p x k
  · exact mul_le_mul (localWeight_le p x k) (h k hk) (norm_nonneg _) (by positivity)
  · rw [le_antisymm (not_lt.mp hk) (localWeight_nonneg p x k), zero_mul]
    positivity

theorem localCoeff_summable {w : ℕ → E} {p : ℕ → X}
    (h : ActiveBound p w) (x : X) : Summable (fun k => localWeight p x k • w k) := by
  obtain ⟨K, hK, hloc⟩ := h x
  exact localCoeff_summable_of_bound hK (hloc x (by simp))

omit [CompleteSpace E] in
private theorem localNumerator_norm_le {w : ℕ → E} {p : ℕ → X} {x : X} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ k, 0 < localWeight p x k → ‖w k‖ ≤ K) :
    ‖∑' k, localWeight p x k • w k‖ ≤ 2 * K := by
  have hab (k : ℕ) : ‖localWeight p x k • w k‖ ≤ (1 / 2 : ℝ) ^ k * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (localWeight_nonneg p x k)]
    by_cases hk : 0 < localWeight p x k
    · exact mul_le_mul (localWeight_le p x k) (h k hk) (norm_nonneg _) (by positivity)
    · rw [le_antisymm (not_lt.mp hk) (localWeight_nonneg p x k), zero_mul]
      positivity
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hab (summable_geometric_two.mul_right K)
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hab (summable_geometric_two.mul_right K)).trans_eq
      (by rw [summable_geometric_two.tsum_mul_right, tsum_geometric_two]))

private theorem localNumerator_dist_le {w : ℕ → E} {p : ℕ → X} {x y : X} {K : ℝ}
    (hK : 0 ≤ K) (hx : ∀ k, 0 < localWeight p x k → ‖w k‖ ≤ K)
    (hy : ∀ k, 0 < localWeight p y k → ‖w k‖ ≤ K) :
    ‖(∑' k, localWeight p x k • w k) - ∑' k, localWeight p y k • w k‖ ≤ 2 * (K * dist x y) := by
  apply tsum_sub_norm_le_geom _ _ (localCoeff_summable_of_bound hK hx) (localCoeff_summable_of_bound hK hy)
  intro k
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  by_cases ha : 0 < localWeight p x k ∨ 0 < localWeight p y k
  · have hb := ha.elim (hx k) (hy k)
    calc
      _ ≤ ((1 / 2 : ℝ) ^ k * dist x y) * K :=
        mul_le_mul (localWeight_dist_le p x y k) hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · push Not at ha
    rw [le_antisymm ha.1 (localWeight_nonneg p x k), le_antisymm ha.2 (localWeight_nonneg p y k),
      sub_self, abs_zero, zero_mul]
    positivity

private theorem inv_dist_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a - b| / δ ^ 2 := by
  have ha' := hδ.trans_le ha
  have hb' := hδ.trans_le hb
  rw [show a⁻¹ - b⁻¹ = -(a - b) / (a * b) by field_simp [ha'.ne', hb'.ne']; ring,
    abs_div, abs_neg, abs_of_pos (mul_pos ha' hb')]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hδ)
    (by rw [pow_two]; exact mul_le_mul ha hb hδ.le ha'.le)

/-- Averaging the sampled values by the normalized dyadic tents is locally Lipschitz.
Only values at sample points within one quarter of the input are used. -/
theorem localAverage_locallyLipschitz (p : ℕ → X) (hp : DenseRange p) (w : ℕ → E)
    (h : ActiveBound p w) : LocallyLipschitz (localAverage p w) := by
  intro x
  let D := fun y => ∑' k, localWeight p y k
  let N := fun y => ∑' k, localWeight p y k • w k
  obtain ⟨K, hK, hloc⟩ := h x
  let δ := D x / 2
  have hδ : 0 < δ := div_pos (localMass_pos p hp x) (by norm_num)
  let r := min 1 (D x / 4)
  have hr : 0 < r := lt_min zero_lt_one (div_pos (localMass_pos p hp x) (by norm_num))
  let C := δ⁻¹ * (2 * K) + (2 / δ ^ 2) * (2 * K)
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨C, hC⟩, Metric.ball x r, Metric.ball_mem_nhds _ hr, ?_⟩
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro y hy z hz
  have hdy : δ ≤ D y := by
    have hh := localMass_dist_le p y x
    have hdist : dist y x < D x / 4 := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    change |D y - D x| ≤ 2 * dist y x at hh
    dsimp [δ]
    linarith [(abs_le.mp hh).1]
  have hdz : δ ≤ D z := by
    have hh := localMass_dist_le p z x
    have hdist : dist z x < D x / 4 := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    change |D z - D x| ≤ 2 * dist z x at hh
    dsimp [δ]
    linarith [(abs_le.mp hh).1]
  have hBy := hloc y ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
  have hBz := hloc z ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  have hdist : ‖N y - N z‖ ≤ 2 * (K * dist y z) :=
    localNumerator_dist_le hK hBy hBz
  have hNz : ‖N z‖ ≤ 2 * K := localNumerator_norm_le hK hBz
  have hInv : |(D y)⁻¹ - (D z)⁻¹| ≤ 2 * dist y z / δ ^ 2 :=
    (inv_dist_le hδ hdy hdz).trans
      (div_le_div_of_nonneg_right (localMass_dist_le p y z) (sq_nonneg _))
  have hyinv : (D y)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hdy
  rw [dist_eq_norm]
  change ‖(D y)⁻¹ • N y - (D z)⁻¹ • N z‖ ≤ C * dist y z
  rw [show (D y)⁻¹ • N y - (D z)⁻¹ • N z =
      (D y)⁻¹ • (N y - N z) + ((D y)⁻¹ - (D z)⁻¹) • N z by simp only [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hδ.le.trans hdy))]
  have h₁ := mul_le_mul hyinv hdist (norm_nonneg _) (inv_nonneg.mpr hδ.le)
  have h₂ := mul_le_mul hInv hNz (norm_nonneg _) (by positivity : 0 ≤ 2 * dist y z / δ ^ 2)
  dsimp [C]
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- If all active samples are within C of a reference vector, so is their
normalized local average. -/
theorem localAverage_close (p : ℕ → X) (hp : DenseRange p) (w : ℕ → E)
    (h : ActiveBound p w) (x : X) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k, 0 < localWeight p x k → ‖w k - v‖ ≤ C) :
    ‖localAverage p w x - v‖ ≤ C := by
  let a := localWeight p x
  let D := ∑' k, a k
  have ha := localWeight_summable p x
  have hD : 0 < D := localMass_pos p hp x
  have hw := localCoeff_summable h x
  have he : localAverage p w x - v = D⁻¹ • (∑' k, a k • (w k - v)) := by
    simp only [smul_sub]
    rw [hw.tsum_sub (ha.smul_const v), ha.tsum_smul_const, smul_sub, smul_smul,
      inv_mul_cancel₀ hD.ne', one_smul]
    rfl
  have hb (k : ℕ) : ‖a k • (w k - v)‖ ≤ a k * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (localWeight_nonneg p x k)]
    by_cases hₖ : 0 < a k
    · exact mul_le_mul_of_nonneg_left (hc k hₖ) (localWeight_nonneg p x k)
    · have hzero : localWeight p x k = 0 := le_antisymm (not_lt.mp hₖ) (localWeight_nonneg p x k)
      simp [a, hzero]
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb (ha.mul_right C)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)]
  calc
    _ ≤ D⁻¹ * (D * C) := by
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans
        ((hs.tsum_le_tsum hb (ha.mul_right C)).trans_eq (ha.tsum_mul_right C))) (inv_nonneg.mpr hD.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]

theorem functional_localAverage (p : ℕ → X) (hp : DenseRange p) (w : ℕ → E)
    (h : ActiveBound p w) (x : X) (f : E →L[ℝ] ℝ) (c : ℝ)
    (hc : ∀ k, 0 < localWeight p x k → f (w k) = c) :
    f (localAverage p w x) = c := by
  let a := localWeight p x
  let D := ∑' k, a k
  have hD : 0 < D := localMass_pos p hp x
  have hw := localCoeff_summable h x
  have he (k : ℕ) : f (a k • w k) = a k * c := by
    rw [map_smul, smul_eq_mul]
    by_cases hₖ : 0 < a k
    · rw [hc k hₖ]
    · have hzero : localWeight p x k = 0 := le_antisymm (not_lt.mp hₖ) (localWeight_nonneg p x k)
      simp [a, hzero]
  change f (D⁻¹ • (∑' k, a k • w k)) = _
  rw [map_smul, f.map_tsum hw, tsum_congr he, (localWeight_summable p x).tsum_mul_right]
  change D⁻¹ * (D * c) = c
  rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]

end LocalAverage

end KSPaper

#print axioms KSPaper.localAverage_locallyLipschitz
#print axioms KSPaper.localAverage_close
