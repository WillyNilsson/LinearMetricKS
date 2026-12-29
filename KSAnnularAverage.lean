import KSAnnularLift
import KSLocalAverage
import KSBoundedAtomTest

open Filter Set TopologicalSpace

namespace KSPaper

/-- Dense samples in an ambient space with the same pairwise distances in the
metric space used to form the packing norm. -/
structure AnnularSamples (A M : Type*) [MetricSpace A] [PseudoMetricSpace M] where
  ambient : ℕ → A
  point : ℕ → M
  dense : DenseRange ambient
  dist_eq : ∀ k l, dist (point k) (point l) = dist (ambient k) (ambient l)

section

variable {A M : Type*} [MetricSpace A] [PseudoMetricSpace M] [Nonempty M]
  (o : M) (s : AnnularSamples A M)

omit [Nonempty M] in
private theorem nearby_sample (x : A) :
    ∃ k, dist x (s.ambient k) < 1 / 4 :=
  Metric.denseRange_iff.mp s.dense x _ (by norm_num)

private noncomputable def sampleLift (k : ℕ) : SchurSum o :=
  annularLift o (s.point k)

/-- Smooth the annular lift by normalized tent weights on dense samples. -/
noncomputable def smoothAnnular : A → SchurSum o :=
  localAverage s.ambient (sampleLift o s)

private theorem sqrt_bound : Real.sqrt (8 / 3) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

omit [Nonempty M] in
private theorem atom_le_two_of_dist_le_one (x y : M) (h : dist x y ≤ 1) :
    ‖atom x y‖ ≤ 2 := by
  apply (norm_atom_le_dist_bound _ _).trans
  exact max_le le_rfl ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (by simpa using sqrt_bound))

private theorem sampleLift_activeBound : ActiveBound s.ambient (sampleLift o s) := by
  intro x
  obtain ⟨l, hl⟩ := nearby_sample s x
  refine ⟨‖sampleLift o s l‖ + 15, by positivity, ?_⟩
  intro y hy k hk
  have ha := (localWeight_pos_iff s.ambient y k).mp hk
  have hb : dist (s.ambient k) (s.ambient l) ≤ 3 / 2 := by
    have ht := dist_triangle4 (s.ambient k) y x (s.ambient l)
    rw [dist_comm (s.ambient k) y] at ht
    linarith
  have ht : ‖atom (s.point k) (s.point l)‖ ≤ 3 := by
    apply (norm_atom_le_dist_bound _ _).trans
    apply max_le (by norm_num)
    rw [s.dist_eq]
    exact (mul_le_mul sqrt_bound hb dist_nonneg (by norm_num)).trans_eq (by norm_num)
  have hk' := (annularLift_bounds o (s.point k) (s.point l)).2
  change ‖sampleLift o s k - sampleLift o s l‖ ≤ _ at hk'
  have he := norm_add_le (sampleLift o s k - sampleLift o s l) (sampleLift o s l)
  rw [sub_add_cancel] at he
  linarith

theorem smoothAnnular_locallyLipschitz : LocallyLipschitz (smoothAnnular o s) :=
  localAverage_locallyLipschitz _ s.dense _ (sampleLift_activeBound o s)

/-- Smoothing moves any sample within one quarter of the input by at most ten
in the Schur norm. -/
theorem smoothAnnular_close (x : A) (l : ℕ)
    (hl : dist x (s.ambient l) < 1 / 4) :
    ‖smoothAnnular o s x - sampleLift o s l‖ ≤ 10 := by
  apply localAverage_close _ s.dense _ (sampleLift_activeBound o s) _ _ (by norm_num)
  intro k hk
  have ht := dist_triangle_left (s.ambient k) (s.ambient l) x
  have hq := (localWeight_pos_iff s.ambient x k).mp hk
  have hd : dist (s.point k) (s.point l) ≤ 1 := by rw [s.dist_eq]; linarith
  exact ((annularLift_bounds o (s.point k) (s.point l)).2.trans
    (mul_le_mul_of_nonneg_left (atom_le_two_of_dist_le_one _ _ hd) (by norm_num))).trans_eq (by norm_num)

private noncomputable def signOnSamples (x : A) (z : M) : ℝ :=
  by
  classical
  exact if ∃ k, s.point k = z ∧ dist x (s.ambient k) < 1 / 4 then 1 else -1

omit [Nonempty M] in
private theorem signOnSamples_bound (x : A) (z : M) :
    |signOnSamples s x z| ≤ 1 := by
  unfold signOnSamples
  split_ifs <;> norm_num

omit [Nonempty M] in
private theorem signOnSamples_point (x : A) (k : ℕ) :
    signOnSamples s x (s.point k) = if dist x (s.ambient k) < 1 / 4 then 1 else -1 := by
  classical
  unfold signOnSamples
  congr 1
  apply propext
  constructor
  · rintro ⟨l, hl, hd⟩
    have he : s.ambient l = s.ambient k := by
      apply dist_eq_zero.mp
      rw [← s.dist_eq, hl, dist_self]
    simpa only [he] using hd
  · exact fun h => ⟨k, rfl, h⟩

private noncomputable def sampleTest (x : A) : SchurSum o →L[ℝ] ℝ :=
  (boundedAtomTest (signOnSamples s x)).comp (collapseAnnuli o)

private theorem sampleTest_apply (x : A) (k : ℕ) :
    sampleTest o s x (sampleLift o s k) = signOnSamples s x (s.point k) - signOnSamples s x o := by
  change boundedAtomTest (signOnSamples s x) (collapseAnnuli o
    (annularLift o (s.point k))) = _
  rw [collapseAnnuli_lift]
  exact boundedAtomTest_atom _ (signOnSamples_bound s x) _ _

private theorem sampleTest_bound (x : A) (w : SchurSum o) :
    ‖sampleTest o s x w‖ ≤ ‖w‖ :=
  (boundedAtomTest_bound _ (signOnSamples_bound s x) _).trans (collapseAnnuli_norm_le _ _)

/-- Beyond distance one the two normalized weight distributions have
disjoint supports, and a single bounded sign test separates their lifts. -/
theorem smoothAnnular_sep (x y : A) (hxy : 1 ≤ dist x y) :
    2 ≤ ‖smoothAnnular o s x - smoothAnnular o s y‖ := by
  have h₁ : sampleTest o s x (smoothAnnular o s x) = 1 - signOnSamples s x o := by
    apply functional_localAverage _ s.dense _ (sampleLift_activeBound o s)
    intro k hk
    rw [sampleTest_apply, signOnSamples_point]
    have h := (localWeight_pos_iff s.ambient x k).mp hk
    change (if dist x (s.ambient k) < (1 / 4 : ℝ) then (1 : ℝ) else -1) -
      signOnSamples s x o = _
    rw [ite_eq_left h]
  have h₂ : sampleTest o s x (smoothAnnular o s y) = -1 - signOnSamples s x o := by
    apply functional_localAverage _ s.dense _ (sampleLift_activeBound o s)
    intro k hk
    have hh := (localWeight_pos_iff s.ambient y k).mp hk
    have ht := dist_triangle_right x y (s.ambient k)
    have h : ¬dist x (s.ambient k) < 1 / 4 := by
      intro hx
      linarith
    rw [sampleTest_apply, signOnSamples_point]
    change (if dist x (s.ambient k) < (1 / 4 : ℝ) then (1 : ℝ) else -1) -
      signOnSamples s x o = _
    rw [ite_eq_right h]
  have hb := sampleTest_bound o s x (smoothAnnular o s x - smoothAnnular o s y)
  rw [map_sub, h₁, h₂] at hb
  have he : (1 - signOnSamples s x o) - (-1 - signOnSamples s x o) = 2 := by ring
  simpa only [he, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hb

omit [Nonempty M] in
private theorem net_dist_perturbed (x y : A) (k l : ℕ)
    (hk : dist x (s.ambient k) < 1 / 4) (hl : dist y (s.ambient l) < 1 / 4) :
    |dist (s.point k) (s.point l) - dist x y| ≤ 1 / 2 := by
  rw [s.dist_eq]
  have ha := dist_triangle4 (s.ambient k) x y (s.ambient l)
  have hb := dist_triangle4 x (s.ambient k) (s.ambient l) y
  rw [dist_comm (s.ambient k) x] at ha
  rw [dist_comm (s.ambient l) y] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem near_norm_comparisons (x y : A) (k l : ℕ)
    (hk : dist x (s.ambient k) < 1 / 4) (hl : dist y (s.ambient l) < 1 / 4) :
    ‖smoothAnnular o s x - smoothAnnular o s y‖ ≤ 5 * ‖atom (s.point k) (s.point l)‖ + 20 ∧
    ‖atom (s.point k) (s.point l)‖ ≤ ‖smoothAnnular o s x - smoothAnnular o s y‖ + 20 := by
  obtain ⟨hlo, hhi⟩ := annularLift_bounds o (s.point k) (s.point l)
  change ‖atom (s.point k) (s.point l)‖ ≤ ‖sampleLift o s k - sampleLift o s l‖ at hlo
  change ‖sampleLift o s k - sampleLift o s l‖ ≤ 5 * ‖atom (s.point k) (s.point l)‖ at hhi
  have hx := smoothAnnular_close o s x k hk
  have hy := smoothAnnular_close o s y l hl
  have h₁ := dist_triangle4 (smoothAnnular o s x) (sampleLift o s k) (sampleLift o s l) (smoothAnnular o s y)
  rw [dist_comm (sampleLift o s l) (smoothAnnular o s y)] at h₁
  simp only [dist_eq_norm] at h₁
  have h₂ := dist_triangle4 (sampleLift o s k) (smoothAnnular o s x) (smoothAnnular o s y) (sampleLift o s l)
  rw [dist_comm (sampleLift o s k) (smoothAnnular o s x)] at h₂
  simp only [dist_eq_norm] at h₂
  exact ⟨by linarith, by linarith⟩

theorem smoothAnnular_bornologous (R : ℝ) (_hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖smoothAnnular o s x - smoothAnnular o s y‖ ≤ B := by
  refine ⟨5 * max 2 (Real.sqrt (8 / 3) * (R + 1 / 2)) + 20, ?_⟩
  intro x y he
  obtain ⟨k, hk⟩ := nearby_sample s x
  obtain ⟨l, hl⟩ := nearby_sample s y
  have hnear := (near_norm_comparisons o s x y k l hk hl).1
  have ht := (abs_le.mp (net_dist_perturbed s x y k l hk hl)).2
  have hd : dist (s.point k) (s.point l) ≤ R + 1 / 2 := by linarith
  have ha := (norm_atom_le_dist_bound (s.point k) (s.point l)).trans
    (max_le_max_left 2 (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)))
  linarith

/-- The locally Lipschitz map on the universal ambient space has the stated
two-sided logarithmic growth at every distance at least two. -/
theorem smoothAnnular_log_bounds (x y : A) (hd : 2 ≤ dist x y) :
    Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖smoothAnnular o s x - smoothAnnular o s y‖ ∧
    ‖smoothAnnular o s x - smoothAnnular o s y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) := by
  obtain ⟨k, hk⟩ := nearby_sample s x
  obtain ⟨l, hl⟩ := nearby_sample s y
  obtain ⟨hlo, hhi⟩ := atom_perturbed_log (s.point k) (s.point l) (dist x y) hd
    (net_dist_perturbed s x y k l hk hl)
  obtain ⟨hupper, hlower⟩ := near_norm_comparisons o s x y k l hk hl
  have h2 := smoothAnnular_sep o s x y (by linarith)
  have hlog : (1 / 2 : ℝ) ≤ Real.log (1 + dist x y) := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h₁
    exact h₁.trans ((Real.log_le_log_iff (by norm_num) (by positivity)).mpr (by linarith))
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (1 + dist x y)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨by linarith, by linarith⟩

end

end KSPaper
