import KSSchurSeparation
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

open scoped Topology
open Filter TopologicalSpace

namespace KSPaper

/-- The dual-functional formulation of Schur gives sequential convergence
from Mathlib's weak topology to the norm topology. -/
theorem HasSchur.tendsto_weakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : HasSchur E) (u : ℕ → E) (x : E)
    (hu : Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto u atTop (𝓝 x) := by
  apply h.tendsto_of_weak u x
  intro f
  have hc : Continuous (fun w : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip f
  have he : ((fun w : WeakSpace ℝ E => f ((toWeakSpace ℝ E).symm w)) ∘
      (fun n => toWeakSpace ℝ E (u n))) = fun n => f (u n) :=
    funext (fun n => congrArg f ((toWeakSpace ℝ E).symm_apply_apply (u n)))
  have ht := hc.continuousAt.tendsto.comp hu
  rw [he] at ht
  simpa only [LinearEquiv.symm_apply_apply] using ht

/-- Weak sequential convergence in the Schur separation space implies norm
convergence. -/
theorem schurTarget_tendsto_weakSpace (u : ℕ → SchurTarget) (x : SchurTarget)
    (hu : Tendsto (fun n => toWeakSpace ℝ SchurTarget (u n)) atTop
      (𝓝 (toWeakSpace ℝ SchurTarget x))) : Tendsto u atTop (𝓝 x) :=
  (schurSum_hasSchur schurOrigin).tendsto_weakSpace u x hu

end KSPaper

#print axioms KSPaper.schurTarget_tendsto_weakSpace
#print axioms KSPaper.schur_separation
