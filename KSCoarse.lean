import KSSeparation
import KSCompression
import KSUniversal

namespace KSPaper

open Set TopologicalSpace

theorem log_le_log2_steps (n : ℕ) :
    Real.log (1 + n) ≤ Real.log 2 * (1 + Nat.log 2 n) := by
  have hp : (1 + (n : ℝ)) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (show 1 + n ≤ 2 ^ (Nat.log 2 n + 1) from by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      omega)
  have he := (Real.log_le_log_iff (by positivity : 0 < 1 + (n : ℝ))
    (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 n + 1))).mpr hp
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, show ((Nat.log 2 n : ℕ) : ℝ) + 1 = 1 + Nat.log 2 n by ring, mul_comm _ (Real.log 2)] at he
  exact he

/-- Two-sided logarithmic estimates for point masses after an additive error
of at most one half in the input distance. -/
theorem atom_perturbed_log {M : Type*} [PseudoMetricSpace M] [Nonempty M]
    (x y : M) (d : ℝ) (hd : 2 ≤ d) (he : |dist x y - d| ≤ 1 / 2) :
    Real.sqrt (Real.log (1 + d)) ≤ 2 * ‖atom x y‖ ∧
      ‖atom x y‖ ≤ 6 * Real.sqrt (Real.log (1 + d)) := by
  have hdpos : 0 ≤ d := by linarith
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hu₂ : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hl : (1 / 2 : ℝ) ≤ Real.log (1 + d) :=
    hl₂.trans ((Real.log_le_log_iff (by norm_num) (by linarith)).mpr (by linarith))
  have hl' : 0 ≤ Real.log (1 + d) := by linarith
  have ⟨hlower, hupper⟩ := abs_le.mp he
  constructor
  · let n := ⌊d⌋₊ - 1
    have hd₀ : (2 : ℕ) ≤ ⌊d⌋₊ := (Nat.le_floor_iff hdpos).mpr (by exact_mod_cast hd)
    have hn : 0 < n := by dsimp [n]; omega
    have hcast : ((n : ℕ) : ℝ) + 1 = ⌊d⌋₊ := by
      dsimp [n]
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ ⌊d⌋₊))
    have hfloor := Nat.floor_le hdpos
    have hceil := Nat.lt_floor_add_one d
    have hnd : (n : ℝ) ≤ dist x y := by linarith
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hpow : 1 + d ≤ (1 + (n : ℝ)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (by positivity : 0 ≤ (n : ℝ) + 2)]
    have hlog := (Real.log_le_log_iff (by linarith : 0 < 1 + d)
      (by positivity : 0 < (1 + (n : ℝ)) ^ 2)).mpr hpow
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hstep := log_le_log2_steps n
    have hrough : Real.log (1 + d) ≤ 4 * (1 + Nat.log 2 n) := by
      have hm := mul_le_mul_of_nonneg_right hu₂
        (by positivity : (0 : ℝ) ≤ 1 + Nat.log 2 n)
      linarith
    have hr := Real.sqrt_le_sqrt hrough
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (norm_atom_log_lower x y hn hnd) (by norm_num))
  · let n := ⌈d + 1 / 2⌉₊
    let m := Nat.log 2 n + 1
    have hnceil : d + 1 / 2 ≤ (n : ℝ) := Nat.le_ceil _
    have hnupper : (n : ℝ) < d + 1 / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hnd : dist x y ≤ radius m := by
      have ht : (n : ℝ) ≤ radius m := by
        unfold radius m
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
      linarith
    have hM : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact (Real.log_le_log_iff (by positivity) (by exact_mod_cast hn)).mpr
        (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
    have hlogn : Real.log n ≤ 2 * Real.log (1 + d) := by
      calc
        _ ≤ Real.log ((1 + d) ^ 2) :=
          (Real.log_le_log_iff (by exact_mod_cast hn) (by positivity)).mpr (by nlinarith)
        _ = _ := by rw [Real.log_pow]; norm_num
    have hm : (m : ℝ) ≤ 6 * Real.log (1 + d) := by
      dsimp [m]
      push_cast
      have h := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (Nat.log 2 n))
      linarith
    have hnorm := norm_atom_dyadic_upper x y m hnd
    apply hnorm.trans
    apply max_le
    · have hh := Real.le_sqrt_of_sq_le (show (1 / 3 : ℝ) ^ 2 ≤ Real.log (1 + d) by linarith)
      linarith
    · apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr
      rw [mul_pow, Real.sq_sqrt hl']
      linarith

noncomputable def denseNet : Set UniversalAmbient := Set.range (denseSeq UniversalAmbient)

instance : Countable denseNet := (Set.countable_range (denseSeq UniversalAmbient)).to_subtype
instance : Nonempty denseNet := ⟨⟨denseSeq UniversalAmbient 0, Set.mem_range_self 0⟩⟩

abbrev LargeBase := Base ⊕ ↥denseNet
noncomputable instance : MetricSpace LargeBase := Metric.metricSpaceSum
abbrev LargeTarget := UniformSpace.Completion (Measure₀ LargeBase)

private noncomputable def includeMatrix {n : ℕ} (x : MatrixBits n) : LargeBase :=
  .inl (⟨n, x⟩ : Base)

private theorem includeMatrix_isometry (n : ℕ) : Isometry (@includeMatrix n) :=
  Metric.isometry_inl.comp (base_inclusion_isometry n)

private noncomputable def massMap (x : LargeBase) : LargeTarget :=
  (atom x (includeMatrix (n := 0) (fun _ _ => false)) : Measure₀ LargeBase)

private theorem massMap_dist (x y : LargeBase) :
    ‖massMap x - massMap y‖ = ‖atom x y‖ := by
  unfold massMap
  rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, atom_sub]

theorem large_target_metric_witness {n : ℕ} (hn : 0 < n) :
    ∃ F : MatrixBits n → LargeTarget,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  refine ⟨massMap ∘ includeMatrix, metric_witness hn (massMap ∘ includeMatrix) ?_ ?_⟩
  · intro x y he
    rw [Function.comp_apply, Function.comp_apply, massMap_dist]
    exact norm_atom_log_lower _ _ hn (((includeMatrix_isometry n).dist_eq x y).trans he).ge
  · intro x y he
    rw [Function.comp_apply, Function.comp_apply, massMap_dist]
    exact (norm_atom_one (((includeMatrix_isometry n).dist_eq x y).trans he)).le

/-- Every separable metric space admits a coarse embedding into the same
completed packing space. The displayed estimates also give the corresponding
logarithmic growth at all input distances of at least two. -/
theorem large_target_coarse_universal {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → LargeTarget,
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 2 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 6 * Real.sqrt (Real.log (1 + dist x y)) := by
  classical
  obtain ⟨e, he⟩ := exists_isometry_universal (X := X)
  have hnet (x : X) : ∃ p : denseNet, dist (e x) p.val < 1 / 4 := by
    obtain ⟨i, hi⟩ := (Metric.denseRange_iff.mp (denseRange_denseSeq UniversalAmbient))
      (e x) (1 / 4) (by norm_num)
    exact ⟨⟨denseSeq UniversalAmbient i, Set.mem_range_self i⟩, hi⟩
  choose p hp using hnet
  let q : X → LargeBase := fun x => .inr (p x)
  have hdist (x y : X) : |dist (q x) (q y) - dist x y| ≤ 1 / 2 := by
    change |dist (p x).val (p y).val - dist x y| ≤ 1 / 2
    rw [← he.dist_eq x y]
    have h₁ := dist_triangle4 (p x).val (e x) (e y) (p y).val
    have h₂ := dist_triangle4 (e x) (p x).val (p y).val (e y)
    rw [dist_comm (p x).val (e x)] at h₁
    rw [dist_comm (p y).val (e y)] at h₂
    exact abs_le.mpr ⟨by linarith [hp x, hp y], by linarith [hp x, hp y]⟩
  refine ⟨massMap ∘ q, ?_, ?_⟩
  · intro R hR
    refine ⟨max 2 (Real.sqrt (8 / 3) * (R + 1 / 2)), ?_⟩
    intro x y hd
    rw [Function.comp_apply, Function.comp_apply, massMap_dist]
    apply packingNorm_le
    · by_cases h : q x = q y
      · rw [h]; simp [atom, tv]
      · rw [tv_atom h]; exact le_max_left _ _
    · intro P
      rw [packingMap_atom]
      have hle : dist (q x) (q y) ≤ R + 1 / 2 := by linarith [(abs_le.mp (hdist x y)).2]
      exact ((P.atomTest_le _ _).trans
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))).trans (le_max_right _ _)
  · intro x y hd
    rw [Function.comp_apply, Function.comp_apply, massMap_dist]
    exact atom_perturbed_log _ _ _ hd (hdist x y)

example : CompleteSpace LargeTarget := inferInstance
example : SeparableSpace LargeTarget := inferInstance
noncomputable example : NormedSpace ℝ LargeTarget := inferInstance

end KSPaper

#print axioms KSPaper.large_target_coarse_universal
