import KSLinear
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

namespace KSPaper.Permutation

open KSSelection (avg)

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp f, Fintype.card_congr e]

private theorem avg_product {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    avg (fun p : α × β => f p.1 p.2) = avg (fun x => avg (f x)) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev, mul_assoc]

private theorem avg_uniform_fibers {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] (g : Ω → α) (e : ∀ j, {w // g w = j} ≃ β)
    (f : Ω → ℝ) :
    avg f = avg (fun j => avg (fun w : {w // g w = j} => f w.val)) := by
  let split : (α × β) ≃ Ω :=
    (Equiv.sigmaEquivProdOfEquiv e).symm.trans (Equiv.sigmaFiberEquiv g)
  calc
    avg f = avg (fun p : α × β => f (split p)) := (avg_equiv split f).symm
    _ = avg (fun j => avg (fun v => f ((e j).symm v).val)) :=
      avg_product (fun j v => f ((e j).symm v).val)
    _ = _ := congrArg avg (funext fun j => avg_equiv (e j).symm (fun w => f w.val))

private def fiberEquiv {Ω α : Type*} (e : Ω ≃ Ω) (g : Ω → α) (a b : α)
    (h : ∀ x, g (e x) = b ↔ g x = a) : {x // g x = a} ≃ {x // g x = b} where
  toFun x := ⟨e x.val, (h x.val).mpr x.property⟩
  invFun x := ⟨e.symm x.val, (h (e.symm x.val)).mp (by simpa only [e.apply_symm_apply] using x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

/-- The fiber of permutations with a prescribed image at one index. -/
abbrev Fiber {α : Type*} (i j : α) := {σ : Equiv.Perm α // σ i = j}

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Postcomposition by a transposition identifies the two first-image fibers. -/
private def permFiberEquiv (i s t : α) : Fiber i s ≃ Fiber i t :=
  fiberEquiv (Equiv.equivCongr (Equiv.refl α) (Equiv.swap s t)) (fun σ => σ i) s t
    (fun σ => by
      change Equiv.swap s t (σ i) = t ↔ σ i = s
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right])

/-- Splitting a finite uniform permutation average by the image of one index. -/
theorem avg_split (i : α) (f : Equiv.Perm α → ℝ) :
    avg f = avg (fun j => avg (fun σ : Fiber i j => f σ.val)) :=
  avg_uniform_fibers (fun σ : Equiv.Perm α => σ i) (fun j => permFiberEquiv i j i) f

omit [Fintype α] in
private theorem fiber_nonempty (i j : α) : Nonempty (Fiber i j) :=
  ⟨⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩⟩

/-- Under uniform counting the image of each single index is uniform. -/
theorem avg_image (i : α) (f : α → ℝ) :
    avg (fun σ : Equiv.Perm α => f (σ i)) = avg f := by
  rw [avg_split i]
  congr 1
  funext j
  let : Nonempty (Fiber i j) := fiber_nonempty i j
  exact (congrArg avg (funext fun σ : Fiber i j => congrArg f σ.property)).trans
    (avg_constant (Ω := Fiber i j) (f j))

/-- The second image of a permutation in a fixed first-image fiber. -/
def secondImage (i j k : α) (h : k ≠ i) (σ : Fiber i j) : {t : α // t ≠ j} :=
  ⟨σ.val k, fun he => h (σ.val.injective (he.trans σ.property.symm))⟩

/-- Swap two candidate second images while fixing the prescribed first image. -/
private def swapInFiber (i j : α) (s t : {x : α // x ≠ j}) : Fiber i j ≃ Fiber i j where
  toFun σ := ⟨σ.val.trans (Equiv.swap s.val t.val), by
    change Equiv.swap s.val t.val (σ.val i) = j
    rw [σ.property, Equiv.swap_apply_of_ne_of_ne s.property.symm t.property.symm]⟩
  invFun σ := ⟨σ.val.trans (Equiv.swap s.val t.val), by
    change Equiv.swap s.val t.val (σ.val i) = j
    rw [σ.property, Equiv.swap_apply_of_ne_of_ne s.property.symm t.property.symm]⟩
  left_inv σ := Subtype.ext (Equiv.ext fun x => Equiv.swap_apply_self _ _ (σ.val x))
  right_inv σ := Subtype.ext (Equiv.ext fun x => Equiv.swap_apply_self _ _ (σ.val x))

private def secondFiberEquiv (i j k : α) (h : k ≠ i) (s t : {x : α // x ≠ j}) :
    {σ // secondImage i j k h σ = s} ≃ {σ // secondImage i j k h σ = t} :=
  fiberEquiv (swapInFiber i j s t) (secondImage i j k h) s t (fun σ => by
    simp only [Subtype.ext_iff]
    change Equiv.swap s.val t.val (σ.val k) = t.val ↔ σ.val k = s.val
    constructor
    · intro he
      exact (Equiv.swap s.val t.val).injective (he.trans (Equiv.swap_apply_left _ _).symm)
    · intro he
      rw [he, Equiv.swap_apply_left])

omit [Fintype α] in
private theorem secondFiber_nonempty (i j k : α) (h : k ≠ i) (t : {x : α // x ≠ j}) :
    Nonempty {σ // secondImage i j k h σ = t} := by
  let p : Fiber i j := ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  let s := secondImage i j k h p
  let q := swapInFiber i j s t p
  refine ⟨⟨q, Subtype.ext ?_⟩⟩
  exact Equiv.swap_apply_left s.val t.val

/-- Given σ(i) = j, the image σ(k) of a distinct index is uniform on the
complement of j. Equal fiber cardinalities come from the explicit
first-image-preserving transpositions above. -/
theorem avg_image_conditioned (i j k : α) (h : k ≠ i) (f : α → ℝ) :
    avg (fun σ : Fiber i j => f (σ.val k)) = avg (fun t : {x : α // x ≠ j} => f t.val) := by
  let p : Fiber i j := ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  let t₀ := secondImage i j k h p
  have law := avg_uniform_fibers (secondImage i j k h)
    (fun t => secondFiberEquiv i j k h t t₀) (fun σ => f (secondImage i j k h σ).val)
  change avg (fun σ : Fiber i j => f (secondImage i j k h σ).val) = _
  rw [law]
  congr 1
  funext t
  let : Nonempty {σ // secondImage i j k h σ = t} := secondFiber_nonempty i j k h t
  exact (congrArg avg (funext fun σ : {σ // secondImage i j k h σ = t} =>
    congrArg (fun u : {x : α // x ≠ j} => f u.val) σ.property)).trans
    (avg_constant (Ω := {σ // secondImage i j k h σ = t}) (f t.val))

end Counting

end KSPaper.Permutation

#print axioms KSPaper.Permutation.avg_split
#print axioms KSPaper.Permutation.avg_image_conditioned
