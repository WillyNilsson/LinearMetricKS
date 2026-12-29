import KSLinear
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped BigOperators RealInnerProductSpace

namespace KSPaper

open KSSelection (avg assemble)

/-- The signed sum over a finite set of coordinates. -/
noncomputable def signedOn {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (v : ι → E) (eps : ι → Bool) : E :=
  ∑ i ∈ s, (if eps i then (1 : ℝ) else -1) • v i

section Hilbert

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem avg_bool (f : Bool → ℝ) : avg f = (f false + f true) / 2 := by
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  unfold avg
  rw [hb]
  simp

private theorem avg_signed_insert (s : Finset ι) {i : ι} (hi : i ∉ s) (v : ι → E)
    (φ : E → ℝ) :
    avg (fun eps => φ (signedOn (insert i s) v eps)) =
      avg (fun eps => (φ (signedOn s v eps - v i) + φ (signedOn s v eps + v i)) / 2) := by
  rw [KSSelection.avg_split i (fun eps => φ (signedOn (insert i s) v eps)),
    KSSelection.avg_split i (fun eps => (φ (signedOn s v eps - v i) +
      φ (signedOn s v eps + v i)) / 2)]
  have he (j : Bool) (rest : {k : ι // k ≠ i} → Bool) :
      signedOn s v (assemble i j rest) = signedOn s v (assemble i false rest) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ hk)
    simp only [KSSelection.assemble_other _ _ _ _ hki]
  have hins (j : Bool) (rest : {k : ι // k ≠ i} → Bool) :
      signedOn (insert i s) v (assemble i j rest) =
        (if j then (1 : ℝ) else -1) • v i + signedOn s v (assemble i false rest) := by
    unfold signedOn
    rw [Finset.sum_insert hi, KSSelection.assemble_self]
    congr 1
    exact he j rest
  simp only [hins, he]
  rw [avg_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul, avg_constant]
  simp_rw [add_comm (-v i), ← sub_eq_add_neg, add_comm (v i)]
  rw [← avg_add]
  simp only [div_eq_inv_mul, avg_mul]

/-- Hilbert second moment with actual independent signs. -/
theorem signed_second (s : Finset ι) (v : ι → E) :
    avg (fun eps => ‖signedOn s v eps‖ ^ 2) = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signedOn, avg_constant]
  | insert i s hi ih =>
    rw [avg_signed_insert s hi v (fun z => ‖z‖ ^ 2), Finset.sum_insert hi]
    have h (z : E) : (‖z - v i‖ ^ 2 + ‖z + v i‖ ^ 2) / 2 = ‖z‖ ^ 2 + ‖v i‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    simp only [h, avg_add, avg_constant]
    rw [ih, add_comm]

private theorem fourth_pair (z v : E) :
    (‖z - v‖ ^ 4 + ‖z + v‖ ^ 4) / 2 ≤ ‖z‖ ^ 4 + 6 * ‖v‖ ^ 2 * ‖z‖ ^ 2 + ‖v‖ ^ 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg (inner ℝ z v)) (abs_real_inner_le_norm z v) 2
  rw [sq_abs, mul_pow] at h
  have hexpand :
      (‖z - v‖ ^ 4 + ‖z + v‖ ^ 4) / 2 =
        ‖z‖ ^ 4 + 2 * ‖z‖ ^ 2 * ‖v‖ ^ 2 + ‖v‖ ^ 4 + 4 * (inner ℝ z v) ^ 2 := by
    rw [show ‖z - v‖ ^ 4 = (‖z - v‖ ^ 2) ^ 2 by ring,
      show ‖z + v‖ ^ 4 = (‖z + v‖ ^ 2) ^ 2 by ring, norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hexpand]
  linarith

/-- Hilbert fourth moment with the constant three in the paper. -/
theorem signed_fourth (s : Finset ι) (v : ι → E) :
    avg (fun eps => ‖signedOn s v eps‖ ^ 4) ≤ 3 * (∑ i ∈ s, ‖v i‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [signedOn, avg_constant]
  | insert i s hi ih =>
    rw [avg_signed_insert s hi v (fun z => ‖z‖ ^ 4), Finset.sum_insert hi]
    have h := avg_mono (fun eps => fourth_pair (signedOn s v eps) (v i))
    simp only [avg_add, avg_constant, avg_mul, signed_second] at h
    nlinarith [ih, sq_nonneg (‖v i‖ ^ 2), show ‖v i‖ ^ 4 = (‖v i‖ ^ 2) ^ 2 by ring]

end Hilbert

theorem avg_cauchy {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    (avg (fun x => f x * g x)) ^ 2 ≤
      avg (fun x => f x ^ 2) * avg (fun x => g x ^ 2) := by
  simp only [avg, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem avg_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

/-- Interpolation between the first and fourth moments, by two applications
of Cauchy–Schwarz. -/
theorem first_moment_lower {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h₄ : avg (fun x => f x ^ 4) ≤ 3 * (avg (fun x => f x ^ 2)) ^ 2) :
    Real.sqrt (avg (fun x => f x ^ 2)) / Real.sqrt 3 ≤ avg f := by
  let m₁ := avg f
  let m₂ := avg (fun x => f x ^ 2)
  let m₃ := avg (fun x => f x ^ 3)
  let m₄ := avg (fun x => f x ^ 4)
  have h₁ : 0 ≤ m₁ := avg_nonneg _ hf
  have h₂ : 0 ≤ m₂ := avg_nonneg _ fun _ => sq_nonneg _
  have cs₁ : m₂ ^ 2 ≤ m₁ * m₃ := by
    have s := avg_cauchy (fun x => Real.sqrt (f x)) (fun x => f x * Real.sqrt (f x))
    have ea (x : Ω) : Real.sqrt (f x) * (f x * Real.sqrt (f x)) = f x ^ 2 := by
      rw [show Real.sqrt (f x) * (f x * Real.sqrt (f x)) =
        f x * (Real.sqrt (f x) ^ 2) by ring, Real.sq_sqrt (hf x)]
      ring
    have eb (x : Ω) : (f x * Real.sqrt (f x)) ^ 2 = f x ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (hf x)]
      ring
    simpa only [ea, eb, Real.sq_sqrt (hf _)] using s
  have cs₂ : m₃ ^ 2 ≤ m₂ * m₄ := by
    have s := avg_cauchy f (fun x => f x ^ 2)
    simpa only [show ∀ x, f x * f x ^ 2 = f x ^ 3 from fun x => by ring,
      show ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 from fun x => by ring] using s
  change Real.sqrt m₂ / Real.sqrt 3 ≤ m₁
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  by_cases hz : m₂ = 0
  · rw [hz, Real.sqrt_zero]
    positivity
  have hp : 0 < m₂ := lt_of_le_of_ne h₂ (Ne.symm hz)
  have hsq := pow_le_pow_left₀ (sq_nonneg m₂) cs₁ 2
  rw [mul_pow] at hsq
  have hh : (m₂ ^ 2) ^ 2 ≤ m₁ ^ 2 * (m₂ * (3 * m₂ ^ 2)) :=
    hsq.trans (mul_le_mul_of_nonneg_left (cs₂.trans
      (mul_le_mul_of_nonneg_left h₄ h₂)) (sq_nonneg m₁))
  have hs : m₂ ≤ 3 * m₁ ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    convert hh using 1 <;> ring
  apply (Real.sqrt_le_left (mul_nonneg h₁ (Real.sqrt_nonneg _))).mpr
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  exact hs

theorem hilbert_rad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (v : Fin n → E) :
    Real.sqrt (∑ i, ‖v i‖ ^ 2) / Real.sqrt 3 ≤ rad v ∧
      rad v ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have hrad : rad v = avg (fun eps => ‖signedOn Finset.univ v eps‖) := rfl
  rw [hrad, ← signed_second Finset.univ v]
  constructor
  · apply first_moment_lower _ (fun _ => norm_nonneg _)
    rw [signed_second]
    exact signed_fourth _ _
  · have cs := avg_cauchy (fun eps => ‖signedOn Finset.univ v eps‖) (fun _ => 1)
    simp only [mul_one, one_pow, avg_constant] at cs
    exact Real.le_sqrt_of_sq_le cs

end KSPaper

#print axioms KSPaper.signed_second
#print axioms KSPaper.signed_fourth
#print axioms KSPaper.hilbert_rad
