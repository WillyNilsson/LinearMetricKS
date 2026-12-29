import KSLinear
import Mathlib.Analysis.Normed.Module.Completion

open scoped BigOperators

namespace KSPaper

open KSSelection (avg)

theorem continuous_avg {Y Ω : Type*} [TopologicalSpace Y] [Fintype Ω]
    (f : Ω → Y → ℝ) (hf : ∀ x, Continuous (f x)) :
    Continuous (fun y => avg (fun x => f x y)) := by
  unfold avg
  exact (continuous_finsetSum _ (fun x _ => hf x)).div_const _

theorem continuous_rad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Continuous (rad : (Fin n → E) → ℝ) := by
  unfold rad
  apply continuous_avg
  intro eps
  exact (continuous_finsetSum _ (fun i _ =>
    continuous_const.smul (continuous_apply i))).norm

theorem rad_map {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) {n : ℕ}
    (v : Fin n → E) : rad (fun i => f (v i)) = rad v := by
  unfold rad
  congr 1
  funext eps
  rw [← f.norm_map]
  congr 1
  rw [map_sum]
  simp only [map_smul]

/-- Linear KS passes through any dense linear isometry, with the same constant. -/
theorem linearKS_of_dense_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (hf : DenseRange f)
    {C : ℝ} (h : LinearKS E C) : LinearKS F C := by
  intro n hn z
  have hd : DenseRange (fun a : Fin n → Fin n → E => fun i j => f (a i j)) :=
    DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => hf))
  have hl : Continuous (fun a : Fin n → Fin n → F => avg fun i => rad (a i)) :=
    continuous_avg _ (fun i => (continuous_rad n).comp (continuous_apply i))
  have hr : Continuous (fun a : Fin n → Fin n → F =>
      C * avg (fun J : Fin n → Fin n => rad (fun i => a i (J i)))) :=
    continuous_const.mul (continuous_avg _ fun J => (continuous_rad n).comp
      (continuous_pi fun i => (continuous_apply (J i)).comp (continuous_apply i)))
  exact hd.induction_on z (isClosed_le hl hr) (fun a => by
    simpa only [rad_map] using h n hn a)

theorem linearKS_completion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} (h : LinearKS E C) : LinearKS (UniformSpace.Completion E) C :=
  linearKS_of_dense_isometry UniformSpace.Completion.toComplₗᵢ
    UniformSpace.Completion.denseRange_coe h

end KSPaper

#print axioms KSPaper.linearKS_completion
