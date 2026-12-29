import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

namespace KSPaper

open Set TopologicalSpace

/-- A fixed separable space of continuous functions, used as the universal
ambient metric space. -/
abbrev UniversalAmbient := C(ℕ → Bool, ℝ)

/-- The separable metric-space embedding used for coarse universality. This
realizes distance coordinates on the Cantor space using a compact countable
product and the Hausdorff–Alexandroff theorem. -/
theorem exists_isometry_universal {X : Type*} [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → UniversalAmbient, Isometry f := by
  classical
  by_cases hn : Nonempty X
  · have := hn
    let x := denseSeq X
    let o := x 0
    let R := fun i : ℕ => dist (x i) o
    let ProdSpace := ∀ i : ℕ, Set.Icc (-(R i)) (R i)
    let coords : X → ProdSpace := fun y i =>
      ⟨dist (x i) y - dist o y, abs_le.mp (abs_dist_sub_le (x i) o y)⟩
    let Kset : Set ProdSpace := closure (range coords)
    let K := ↥Kset
    have hc : IsClosed Kset := isClosed_closure
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
    let : Nonempty K := ⟨⟨coords o, subset_closure (mem_range_self o)⟩⟩
    let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
    obtain ⟨q, hqcont, hqsurj⟩ := exists_nat_bool_continuous_surjective_of_compact K
    let G : ℕ → UniversalAmbient := fun i =>
      ⟨fun z => (((q z).val i).val), continuous_subtype_val.comp
        ((continuous_apply i).comp (continuous_subtype_val.comp hqcont))⟩
    have hG (i j : ℕ) : dist (G i) (G j) = dist (x i) (x j) := by
      apply le_antisymm
      · apply (ContinuousMap.dist_le dist_nonneg).mpr
        intro z
        have hclosed : IsClosed {k : ProdSpace | dist ((k i).val) ((k j).val) ≤ dist (x i) (x j)} :=
          isClosed_le ((continuous_subtype_val.comp (continuous_apply i)).dist
            (continuous_subtype_val.comp (continuous_apply j))) continuous_const
        have hsub : range coords ⊆ {k : ProdSpace | dist ((k i).val) ((k j).val) ≤ dist (x i) (x j)} := by
          rintro _ ⟨y, rfl⟩
          change dist (dist (x i) y - dist o y) (dist (x j) y - dist o y) ≤ dist (x i) (x j)
          rw [Real.dist_eq, sub_sub_sub_cancel_right]
          exact abs_dist_sub_le _ _ _
        exact (closure_minimal hsub hclosed (q z).property)
      · obtain ⟨z, hz⟩ := hqsurj ⟨coords (x j), subset_closure (mem_range_self (x j))⟩
        have hr : dist (G i z) (G j z) = dist (x i) (x j) := by
          change dist (((q z).val i).val) (((q z).val j).val) = _
          rw [hz]
          change dist (dist (x i) (x j) - dist o (x j))
            (dist (x j) (x j) - dist o (x j)) = _
          rw [Real.dist_eq, sub_sub_sub_cancel_right, dist_self, sub_zero, abs_of_nonneg dist_nonneg]
        rw [← hr]
        exact ContinuousMap.dist_apply_le_dist z
    let D : Set X := range x
    have hd : Dense D := denseRange_denseSeq X
    let u : D → UniversalAmbient := fun p => G (Classical.choose p.property)
    have hu : Isometry u := Isometry.of_dist_eq fun p r => by
      change dist (G (Classical.choose p.property)) (G (Classical.choose r.property)) =
        dist p.val r.val
      rw [hG, Classical.choose_spec p.property, Classical.choose_spec r.property]
    refine ⟨hd.extend u, Isometry.of_dist_eq fun a b => ?_⟩
    have hcont := (hd.uniformContinuous_extend hu.uniformContinuous).continuous
    exact hd.denseRange_val.induction_on₂
      (isClosed_eq ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd))
        (continuous_fst.dist continuous_snd))
      (fun p r => by rw [hd.extend_of_ind hu.uniformContinuous p,
        hd.extend_of_ind hu.uniformContinuous r, hu.dist_eq]; rfl) a b
  · refine ⟨fun _ => 0, Isometry.of_dist_eq fun x _ => ?_⟩
    exact False.elim (hn ⟨x⟩)

example : SeparableSpace UniversalAmbient := inferInstance

end KSPaper

#print axioms KSPaper.exists_isometry_universal
