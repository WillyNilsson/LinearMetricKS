import KSIntervalUniversal
import KSAnnularAverage
import KSFullSchur

open Filter Set TopologicalSpace UniformSpace

namespace KSPaper

noncomputable def intervalMatrix (n : ℕ) : MatrixBits n → IntervalAmbient :=
  (finite_isometry_interval (MatrixBits n)).choose

theorem intervalMatrix_isometry (n : ℕ) : Isometry (intervalMatrix n) :=
  (finite_isometry_interval (MatrixBits n)).choose_spec

/-- A countable dense subset of C[0,1] containing the isometric matrix copies.
The base metric is the supremum distance inherited from C[0,1]. -/
noncomputable def intervalNet : Set IntervalAmbient :=
  range (denseSeq IntervalAmbient) ∪ ⋃ n : ℕ, range (intervalMatrix n)

theorem intervalNet_countable : intervalNet.Countable := by
  exact (countable_range _).union (countable_iUnion fun n => countable_range (intervalMatrix n))

theorem intervalNet_dense : Dense intervalNet :=
  (denseRange_denseSeq IntervalAmbient).mono subset_union_left

abbrev IntervalBase := ↥intervalNet

instance : Countable IntervalBase := intervalNet_countable.to_subtype

noncomputable def intervalOrigin : IntervalBase :=
  ⟨denseSeq IntervalAmbient 0, Or.inl (mem_range_self 0)⟩

instance : Nonempty IntervalBase := ⟨intervalOrigin⟩

/-- Enumerate the whole dense set, including the matrix copies. -/
noncomputable def intervalEnumeration : ℕ → IntervalBase :=
  (countable_iff_exists_surjective.mp (inferInstance : Countable IntervalBase)).choose

theorem intervalEnumeration_surjective : Function.Surjective intervalEnumeration :=
  (countable_iff_exists_surjective.mp (inferInstance : Countable IntervalBase)).choose_spec

noncomputable def intervalSamples : AnnularSamples IntervalAmbient IntervalBase where
  ambient k := (intervalEnumeration k).val
  point := intervalEnumeration
  dense := by
    change DenseRange (Subtype.val ∘ intervalEnumeration)
    rw [DenseRange, range_comp, intervalEnumeration_surjective.range_eq, image_univ,
      Subtype.range_val]
    exact intervalNet_dense
  dist_eq _ _ := rfl

abbrev IntervalTarget := Completion (Measure₀ IntervalBase)
noncomputable abbrev IntervalSchurTarget := SchurSum intervalOrigin

example : CompleteSpace IntervalTarget := inferInstance
example : SeparableSpace IntervalTarget := inferInstance
example : CompleteSpace IntervalSchurTarget := inferInstance
instance : SeparableSpace IntervalSchurTarget := l1_separable

private noncomputable def intervalMatrixPoint {n : ℕ} (a : MatrixBits n) : IntervalBase :=
  ⟨intervalMatrix n a, Or.inr (mem_iUnion.mpr ⟨n, mem_range_self a⟩)⟩

private theorem intervalMatrixPoint_isometry (n : ℕ) : Isometry (@intervalMatrixPoint n) :=
  Isometry.of_dist_eq (intervalMatrix_isometry n).dist_eq

private theorem interval_witness_of_dist {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (hn : 0 < n) (F : MatrixBits n → E)
    (hF : ∀ x y, ‖F x - F y‖ = ‖atom (intervalMatrixPoint x) (intervalMatrixPoint y)‖) :
    Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  apply metric_witness hn
  · intro x y he
    rw [hF]
    exact norm_atom_log_lower _ _ hn (((intervalMatrixPoint_isometry n).dist_eq x y).trans he).ge
  · intro x y he
    rw [hF]
    exact (norm_atom_one (((intervalMatrixPoint_isometry n).dist_eq x y).trans he)).le

private theorem intervalTarget_witness {n : ℕ} (hn : 0 < n) :
    ∃ F : MatrixBits n → IntervalTarget,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  exact ⟨fun x => basedAtom intervalOrigin (intervalMatrixPoint x),
    interval_witness_of_dist hn _ (fun x y => basedAtom_norm_sub intervalOrigin _ _)⟩

private theorem finite_atom_lift {M I : Type*} [PseudoMetricSpace M] [Nonempty M] [Finite I]
    (o : M) (p : I → M) :
    ∃ F : I → SchurSum o, ∀ x y, ‖F x - F y‖ = ‖atom (p x) (p y)‖ := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun x : I => ‖atom (p x) o‖)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have h (x : I) : ‖atom (p x) o‖ ≤ annularRadius j := by
    refine (hB (mem_range_self x)).trans (hj.le.trans ?_)
    unfold annularRadius
    rw [pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
  let a (x : I) : annulus o j :=
    ⟨basedAtom o (p x), atom_mem_annulus _ _ _ (h x)⟩
  let F (x : I) : SchurSum o := lp.single (E := fun i => annulus o i) 1 j (a x)
  refine ⟨F, ?_⟩
  intro x y
  change ‖lp.single (E := fun i => annulus o i) 1 j (a x) - lp.single 1 j (a y)‖ = _
  rw [← lp.single_sub, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  change ‖basedAtom o (p x) -
    basedAtom o (p y)‖ = _
  exact basedAtom_norm_sub o _ _

private theorem intervalSchur_witness {n : ℕ} (hn : 0 < n) :
    ∃ F : MatrixBits n → IntervalSchurTarget,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2 := by
  obtain ⟨F, hF⟩ := finite_atom_lift intervalOrigin (@intervalMatrixPoint n)
  exact ⟨F, interval_witness_of_dist hn F hF⟩

private theorem interval_log_witness {E : Type*} [NormedAddCommGroup E]
    (witness : ∀ n : ℕ, 0 < n → ∃ F : MatrixBits n → E,
      Real.sqrt (1 + Nat.log 2 n) ≤ rowAverage F ∧ selectorAverage F ≤ 2) :
    (¬ ∃ D, MetricKS E D) ∧
    ∀ n : ℕ, 0 < n → Even n → ∃ F : MatrixBits n → E,
      Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧
      selectorAverage F ≤ 2 := by
  refine ⟨not_metricKS_of_witnesses (fun n hn _ => witness n hn), ?_⟩
  intro n hn _
  obtain ⟨F, hF, hs⟩ := witness n hn
  have h := Real.sqrt_le_sqrt (log_le_log2_steps n)
  rw [Real.sqrt_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))] at h
  exact ⟨F, h.trans (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)), hs⟩

/-- The paper's nearest-sample point-mass map, with its two-sided logarithmic bounds. -/
theorem intervalTarget_coarse_universal {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → IntervalTarget,
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 2 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 6 * Real.sqrt (Real.log (1 + dist x y)) := by
  obtain ⟨e, he⟩ := exists_isometry_interval (X := X)
  have hnet (x : X) : ∃ p : IntervalBase, dist (e x) p.val < 1 / 4 := by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp intervalSamples.dense (e x) (1 / 4) (by norm_num)
    exact ⟨intervalEnumeration k, hk⟩
  choose p hp using hnet
  have hdist (x y : X) : |dist (p x) (p y) - dist x y| ≤ 1 / 2 := by
    change |dist (p x).val (p y).val - dist x y| ≤ 1 / 2
    rw [← he.dist_eq x y]
    have h₁ := dist_triangle4 (p x).val (e x) (e y) (p y).val
    have h₂ := dist_triangle4 (e x) (p x).val (p y).val (e y)
    rw [dist_comm (p x).val (e x)] at h₁
    rw [dist_comm (p y).val (e y)] at h₂
    exact abs_le.mpr ⟨by linarith [hp x, hp y], by linarith [hp x, hp y]⟩
  let f : X → IntervalTarget := basedAtom intervalOrigin ∘ p
  have hf (x y : X) : ‖f x - f y‖ = ‖atom (p x) (p y)‖ :=
    basedAtom_norm_sub intervalOrigin _ _
  refine ⟨f, ?_, ?_⟩
  · intro R _
    refine ⟨max 2 (Real.sqrt (8 / 3) * (R + 1 / 2)), fun x y h => ?_⟩
    rw [hf]
    have hd : dist (p x) (p y) ≤ R + 1 / 2 := by linarith [(abs_le.mp (hdist x y)).2]
    exact (norm_atom_le_dist_bound _ _).trans
      (max_le_max_left 2 (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)))
  · intro x y h
    rw [hf]
    exact atom_perturbed_log _ _ _ h (hdist x y)

/-- The smoothed annular map on C[0,1] itself. -/
noncomputable def intervalSchurMap : IntervalAmbient → IntervalSchurTarget :=
  smoothAnnular intervalOrigin intervalSamples

theorem intervalSchurMap_locallyLipschitz : LocallyLipschitz intervalSchurMap :=
  smoothAnnular_locallyLipschitz intervalOrigin intervalSamples

theorem intervalSchurMap_log_bounds (x y : IntervalAmbient) (h : 2 ≤ dist x y) :
    Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖intervalSchurMap x - intervalSchurMap y‖ ∧
    ‖intervalSchurMap x - intervalSchurMap y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) :=
  smoothAnnular_log_bounds intervalOrigin intervalSamples x y h

theorem intervalSchur_coarse_universal {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → IntervalSchurTarget, LocallyLipschitz f ∧
      (∀ R : ℝ, 0 ≤ R → ∃ B : ℝ, ∀ x y, dist x y ≤ R → ‖f x - f y‖ ≤ B) ∧
      ∀ x y, 2 ≤ dist x y →
        Real.sqrt (Real.log (1 + dist x y)) ≤ 22 * ‖f x - f y‖ ∧
        ‖f x - f y‖ ≤ 70 * Real.sqrt (Real.log (1 + dist x y)) := by
  obtain ⟨e, he⟩ := exists_isometry_interval (X := X)
  refine ⟨intervalSchurMap ∘ e,
    intervalSchurMap_locallyLipschitz.comp he.lipschitzWith.locallyLipschitz, ?_, ?_⟩
  · intro R hR
    obtain ⟨B, hB⟩ := smoothAnnular_bornologous intervalOrigin intervalSamples R hR
    exact ⟨B, fun x y h => hB (e x) (e y) ((he.dist_eq x y).trans_le h)⟩
  · intro x y h
    simpa only [Function.comp_apply, he.dist_eq] using
      intervalSchurMap_log_bounds (e x) (e y) ((he.dist_eq x y).trans_ge h)

/-- The paper's target and its Schur refinement built on the same dense subset
of C[0,1]. Both targets have the two linear bounds and fail metric KS. -/
theorem interval_separation :
    (∃ C, LinearKS IntervalTarget C ∧ Permutation.LinearKSPerm IntervalTarget C ∧
      LinearKS IntervalSchurTarget C ∧ Permutation.LinearKSPerm IntervalSchurTarget C) ∧
    HasSchur IntervalSchurTarget ∧
    (¬ ∃ D, MetricKS IntervalTarget D) ∧ (¬ ∃ D, MetricKS IntervalSchurTarget D) ∧
    ∀ n : ℕ, 0 < n → Even n →
      (∃ F : MatrixBits n → IntervalTarget,
        Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧ selectorAverage F ≤ 2) ∧
      (∃ F : MatrixBits n → IntervalSchurTarget,
        Real.sqrt (Real.log (1 + n)) ≤ Real.sqrt (Real.log 2) * rowAverage F ∧ selectorAverage F ≤ 2) := by
  have hlin := linearKS_completion (measure₀_linearKS (M := IntervalBase))
  have hperm := Permutation.linearKSPerm_completion (Permutation.measure₀_linearKSPerm (M := IntervalBase))
  have hslin := l1_linearKS (E := fun j => annulus intervalOrigin j) (fun j n hn z => by
    simpa only [rad_map] using hlin n hn (fun i k => (annulus intervalOrigin j).subtypeₗᵢ (z i k)))
  have hsperm := l1_linearKSPerm (E := fun j => annulus intervalOrigin j) (fun j n hn z => by
    simpa only [rad_map] using hperm n hn (fun i k => (annulus intervalOrigin j).subtypeₗᵢ (z i k)))
  obtain ⟨hb, hbw⟩ := interval_log_witness (fun _ => intervalTarget_witness)
  obtain ⟨hs, hsw⟩ := interval_log_witness (fun _ => intervalSchur_witness)
  exact ⟨⟨_, hlin, hperm, hslin, hsperm⟩, schurSum_hasSchur intervalOrigin, hb, hs,
    fun n hn he => ⟨hbw n hn he, hsw n hn he⟩⟩

end KSPaper

#print axioms KSPaper.interval_separation
#print axioms KSPaper.intervalTarget_coarse_universal
#print axioms KSPaper.intervalSchur_coarse_universal
