import KSSchur
import KSPermutationLinear

open scoped BigOperators Topology
open Filter Set TopologicalSpace UniformSpace
open KSSelection (avg)

namespace KSPaper

private theorem summable_finite_sum {Ω ι : Type*} (s : Finset Ω) (f : Ω → ι → ℝ)
    (hf : ∀ a, Summable (f a)) : Summable (fun i => ∑ a ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

private theorem summable_avg {Ω ι : Type*} [Fintype Ω] (f : Ω → ι → ℝ)
    (hf : ∀ a, Summable (f a)) : Summable (fun i => avg (fun a => f a i)) := by
  simpa only [avg, div_eq_mul_inv] using
    (summable_finite_sum Finset.univ f hf).mul_right
      ((Fintype.card Ω : ℝ)⁻¹)

private theorem avg_tsum {Ω ι : Type*} [Fintype Ω] (f : Ω → ι → ℝ)
    (hf : ∀ a, Summable (f a)) :
    avg (fun a => ∑' i, f a i) = ∑' i, avg (fun a => f a i) := by
  simp only [avg, div_eq_mul_inv]
  rw [(summable_finite_sum Finset.univ f hf).tsum_mul_right,
    Summable.tsum_finsetSum (fun a _ => hf a)]

section L1Transfer

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

private theorem rad_summable {n : ℕ} (v : Fin n → lp E 1) :
    Summable (fun i => rad (fun j => v j i)) := by
  unfold rad
  apply summable_avg
  intro eps
  have hh := (l1_hasSum_norm (∑ j, (if eps j then (1 : ℝ) else -1) • v j)).summable
  simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply] using hh

theorem rad_l1 {n : ℕ} (v : Fin n → lp E 1) :
    rad v = ∑' i, rad (fun j => v j i) := by
  unfold rad
  simp only [l1_norm, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  apply avg_tsum
  intro eps
  have hh := (l1_hasSum_norm (∑ j, (if eps j then (1 : ℝ) else -1) • v j)).summable
  simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply] using hh

private theorem l1_selection_le {n : ℕ} {Ω : Type*} [Fintype Ω]
    (z : Fin n → Fin n → lp E 1) (select : Ω → Fin n → Fin n) (C : ℝ)
    (h : ∀ i, avg (fun r => rad (fun c => z r c i)) ≤
      C * avg (fun a => rad (fun r => z r (select a r) i))) :
    avg (fun r => rad (z r)) ≤ C * avg (fun a => rad (fun r => z r (select a r))) := by
  have hr : ∀ r, Summable (fun i => rad (fun c => z r c i)) := fun r => rad_summable (z r)
  have hs : ∀ a : Ω, Summable (fun i => rad (fun r => z r (select a r) i)) :=
    fun a => rad_summable (fun r => z r (select a r))
  simp only [rad_l1]
  rw [avg_tsum _ hr, avg_tsum _ hs, ← (summable_avg _ hs).tsum_mul_left]
  exact (summable_avg _ hr).tsum_le_tsum h ((summable_avg _ hs).mul_left C)

theorem l1_linearKS {C : ℝ} (h : ∀ i, LinearKS (E i) C) : LinearKS (lp E 1) C := by
  intro n hn z
  exact l1_selection_le z (fun a : Fin n → Fin n => a) C (fun i =>
    h i n hn (fun r c => z r c i))

theorem l1_linearKSPerm {C : ℝ} (h : ∀ i, Permutation.LinearKSPerm (E i) C) :
    Permutation.LinearKSPerm (lp E 1) C := by
  intro n hn z
  exact l1_selection_le z (fun σ : Equiv.Perm (Fin n) => σ) C (fun i =>
    h i n hn (fun r c => z r c i))

/-- The ℓ₁-sum of a countable family of separable spaces is separable. -/
theorem l1_separable [Countable ι] [∀ i, SeparableSpace (E i)] :
    SeparableSpace (lp E 1) := by
  classical
  let d (i : ι) := denseSeq (E i)
  let s : Set (lp E 1) := Set.range (fun p : ι × ℕ => lp.single 1 p.1 (d p.1 p.2))
  have hs : IsSeparable (Submodule.span ℝ s : Set (lp E 1)) :=
    (Set.countable_range _ : s.Countable).isSeparable.span
  let P := (Submodule.span ℝ s).topologicalClosure
  have hsingle (i : ι) (x : E i) : lp.single 1 i x ∈ P := by
    have hc : Continuous (lp.single (E := E) 1 i) := (lp.isometry_single (p := 1) i).continuous
    have hmem : x ∈ closure (Set.range (d i)) := denseRange_denseSeq (E i) x
    have hh := mem_closure_image hc.continuousAt hmem
    apply closure_minimal _ (Submodule.isClosed_topologicalClosure _) hh
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (Submodule.span ℝ s).le_topologicalClosure (Submodule.subset_span ⟨(i, n), rfl⟩)
  have htop : P = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro w
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (lp.hasSum_single (p := 1) (by simp) w) (Eventually.of_forall fun s' =>
        P.sum_mem fun i _ => hsingle i (w i))
  have hp : IsSeparable (P : Set (lp E 1)) := hs.closure
  rw [htop, Submodule.top_coe] at hp
  exact isSeparable_univ_iff.mp hp

end L1Transfer

end KSPaper

#print axioms KSPaper.l1_linearKS
#print axioms KSPaper.l1_linearKSPerm
#print axioms KSPaper.l1_separable
