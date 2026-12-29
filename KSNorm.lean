import KSPacking
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Basic.Real.Pointwise

open scoped BigOperators

namespace KSPaper

variable {M : Type*}

noncomputable def totalMass (M : Type*) : (M →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun _ => LinearMap.id)

/-- Finitely supported real signed measures of mass zero. -/
abbrev Measure₀ (M : Type*) := ↥(totalMass M).ker

noncomputable def atom (x y : M) : Measure₀ M :=
  ⟨Finsupp.single x 1 - Finsupp.single y 1, by
    change totalMass M (Finsupp.single x 1 - Finsupp.single y 1) = 0
    simp [totalMass, map_sub, Finsupp.lsum_single]⟩

theorem atom_sub (x y o : M) : atom x o - atom y o = atom x y := by
  apply Subtype.ext
  change (Finsupp.single x 1 - Finsupp.single o 1) -
    (Finsupp.single y 1 - Finsupp.single o 1) = Finsupp.single x 1 - Finsupp.single y 1
  abel

theorem atom_decomposition (m : Measure₀ M) (o : M) :
    (∑ x ∈ m.val.support, m.val x • atom x o) = m := by
  apply Subtype.ext
  change (totalMass M).ker.subtype (∑ x ∈ m.val.support, m.val x • atom x o) = m.val
  rw [map_sum]
  change (∑ x ∈ m.val.support,
    m.val x • (Finsupp.single x 1 - Finsupp.single o 1)) = m.val
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hmass : ∑ x ∈ m.val.support, m.val x = 0 := m.property
  rw [hmass, zero_smul, sub_zero]
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using Finsupp.sum_single m.val

noncomputable def tv (f : M →₀ ℝ) : ℝ := f.sum fun _ a => |a|

theorem tv_on (f : M →₀ ℝ) (S : Finset M) (h : f.support ⊆ S) :
    tv f = ∑ y ∈ S, |f y| :=
  Finsupp.sum_of_support_subset f h _ (fun _ _ => abs_zero)

theorem tv_add_le (f g : M →₀ ℝ) : tv (f + g) ≤ tv f + tv g := by
  classical
  rw [tv_on (f + g) _ Finsupp.support_add, tv_on f _ Finset.subset_union_left,
    tv_on g _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => abs_add_le (f y) (g y)

theorem tv_smul (t : ℝ) (f : M →₀ ℝ) : tv (t • f) = |t| * tv f := by
  rw [tv_on (t • f) _ Finsupp.support_smul, tv_on f _ subset_rfl, Finset.mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul]

theorem tv_nonneg (f : M →₀ ℝ) : 0 ≤ tv f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem tv_eq_zero (f : M →₀ ℝ) (h : tv f = 0) : f = 0 := by
  ext x
  by_cases hx : x ∈ f.support
  · have hh : |f x| ≤ tv f := Finset.single_le_sum (fun y _ => abs_nonneg (f y)) hx
    rw [h] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  · exact Finsupp.notMem_support_iff.mp hx

theorem tv_atom {x y : M} (h : x ≠ y) : tv (atom x y).val = 2 := by
  classical
  change tv (Finsupp.single x 1 - Finsupp.single y 1) = 2
  have hs : (Finsupp.single x (1 : ℝ) - Finsupp.single y 1).support ⊆ {x, y} := by
    intro z hz
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact (Finsupp.mem_support_iff.mp hz) (by simp [Ne.symm hn.1, Ne.symm hn.2])
  rw [tv_on _ _ hs, Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  simp [h, Ne.symm h]
  norm_num

variable [PseudoMetricSpace M]

noncomputable def observe (l : ℕ) (c : M) : (M →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun y => LinearMap.lsmul ℝ ℝ (tent l c y)

theorem observe_on (l : ℕ) (c : M) (f : M →₀ ℝ) (S : Finset M) (h : f.support ⊆ S) :
    observe l c f = ∑ y ∈ S, tent l c y * f y :=
  Finsupp.sum_of_support_subset f h _ (fun y _ => mul_zero (tent l c y))

theorem observe_atom (l : ℕ) (c x y : M) :
    observe l c (atom x y).val = tent l c x - tent l c y := by
  change observe l c (Finsupp.single x 1 - Finsupp.single y 1) = _
  rw [map_sub]
  simp [observe, Finsupp.lsum_single, LinearMap.lsmul_apply]

/-- The finite Hilbert-space-valued packing test as a linear map. -/
noncomputable def packingMap (P : Packing M) : Measure₀ M →ₗ[ℝ] PiLp 2 (fun _ : P.tests => ℝ) :=
  (WithLp.linearEquiv 2 ℝ (P.tests → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun p : P.tests => (observe p.val.1 p.val.2).comp (totalMass M).ker.subtype)

theorem packingMap_apply (P : Packing M) (m : Measure₀ M) :
    packingMap P m = WithLp.toLp 2 (fun p : P.tests => observe p.val.1 p.val.2 m.val) := rfl

theorem packingMap_norm (P : Packing M) (m : Measure₀ M) :
    ‖packingMap P m‖ = P.testNorm (fun p => observe p.1 p.2 m.val) := rfl

theorem packingMap_atom (P : Packing M) (x y : M) :
    ‖packingMap P (atom x y)‖ = P.atomTest x y := by
  rw [packingMap_norm]
  unfold Packing.atomTest
  congr 1
  funext p
  exact observe_atom p.1 p.2 x y

theorem packingMap_bound (P : Packing M) (m : Measure₀ M) (o : M) :
    ‖packingMap P m‖ ≤
      ∑ x ∈ m.val.support, |m.val x| * (Real.sqrt (8 / 3) * dist x o) := by
  conv_lhs => rw [← atom_decomposition m o, map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [map_smul, norm_smul, Real.norm_eq_abs, packingMap_atom]
  exact mul_le_mul_of_nonneg_left (P.atomTest_le x o) (abs_nonneg _)

instance : Nonempty (Packing M) := ⟨⟨∅, fun _ => ∅, by simp [Separated]⟩⟩

theorem packing_bddAbove [Nonempty M] (m : Measure₀ M) :
    BddAbove (Set.range fun P : Packing M => ‖packingMap P m‖) := by
  classical
  let o : M := Classical.choice inferInstance
  refine ⟨∑ x ∈ m.val.support, |m.val x| * (Real.sqrt (8 / 3) * dist x o), ?_⟩
  rintro _ ⟨P, rfl⟩
  exact packingMap_bound P m o

/-- The paper's norm before completion. -/
noncomputable def packingNorm (m : Measure₀ M) : ℝ :=
  max (tv m.val) (⨆ P : Packing M, ‖packingMap P m‖)

theorem tv_le_packingNorm (m : Measure₀ M) : tv m.val ≤ packingNorm m := le_max_left _ _

theorem norm_packingMap_le [Nonempty M] (P : Packing M) (m : Measure₀ M) :
    ‖packingMap P m‖ ≤ packingNorm m :=
  (le_ciSup (packing_bddAbove m) P).trans (le_max_right _ _)

theorem packingNorm_le (m : Measure₀ M) (b : ℝ)
    (htv : tv m.val ≤ b) (hP : ∀ P : Packing M, ‖packingMap P m‖ ≤ b) :
    packingNorm m ≤ b :=
  max_le htv (ciSup_le hP)

private theorem packingNorm_add_le [Nonempty M] (m μ : Measure₀ M) :
    packingNorm (m + μ) ≤ packingNorm m + packingNorm μ := by
  apply packingNorm_le
  · exact (tv_add_le _ _).trans (add_le_add (tv_le_packingNorm _) (tv_le_packingNorm _))
  · intro P
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_packingMap_le P _) (norm_packingMap_le P _))

private theorem packingNorm_smul (a : ℝ) (m : Measure₀ M) :
    packingNorm (a • m) = ‖a‖ * packingNorm m := by
  unfold packingNorm
  simp only [Submodule.coe_smul, tv_smul, map_smul, norm_smul, Real.norm_eq_abs,
    ← Real.mul_iSup_of_nonneg (abs_nonneg a)]
  exact (mul_max_of_nonneg _ _ (abs_nonneg a)).symm

noncomputable instance : Norm (Measure₀ M) := ⟨packingNorm⟩

private theorem packingNorm_core [Nonempty M] : NormedSpace.Core ℝ (Measure₀ M) where
  norm_nonneg m := (tv_nonneg _).trans (tv_le_packingNorm _)
  norm_smul := packingNorm_smul
  norm_triangle := packingNorm_add_le
  norm_eq_zero_iff m := by
    constructor
    · intro h
      apply Subtype.ext
      apply tv_eq_zero
      exact le_antisymm ((tv_le_packingNorm m).trans_eq h) (tv_nonneg _)
    · rintro rfl
      change packingNorm 0 = 0
      apply le_antisymm
      · exact packingNorm_le _ _ (by simp [tv]) (fun P => by simp)
      · exact (tv_nonneg _).trans (tv_le_packingNorm _)

noncomputable instance [Nonempty M] : NormedAddCommGroup (Measure₀ M) :=
  NormedAddCommGroup.ofCore packingNorm_core

noncomputable instance [Nonempty M] : NormedSpace ℝ (Measure₀ M) :=
  NormedSpace.ofCore packingNorm_core

theorem norm_atom_one [Nonempty M] {x y : M} (h : dist x y = 1) :
    ‖atom x y‖ = 2 := by
  have hne : x ≠ y := by rintro rfl; simp at h
  change packingNorm (atom x y) = 2
  apply le_antisymm
  · apply packingNorm_le
    · exact (tv_atom hne).le
    · intro P
      rw [packingMap_atom]
      apply (P.atomTest_le x y).trans
      rw [h, mul_one, Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  · exact (tv_atom hne).ge.trans (tv_le_packingNorm _)

theorem norm_atom_log_lower [Nonempty M] (x y : M) {n : ℕ} (hn : 0 < n)
    (hd : (n : ℝ) ≤ dist x y) : Real.sqrt (1 + Nat.log 2 n) ≤ ‖atom x y‖ := by
  let P := Packing.atCenter x (1 + Nat.log 2 n)
  have hp := norm_packingMap_le P (atom x y)
  rw [packingMap_atom, Packing.atomTest_log_lower x y hn hd] at hp
  exact hp

end KSPaper

#print axioms KSPaper.packingNorm_core
#print axioms KSPaper.norm_atom_one
#print axioms KSPaper.norm_atom_log_lower
