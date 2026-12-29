import KSLinear
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.GeomSum

open scoped BigOperators

namespace KSPaper

/-- Dyadic radii start at one. -/
noncomputable def radius (l : ℕ) : ℝ := 2 ^ l

theorem radius_pos (l : ℕ) : 0 < radius l := by
  unfold radius
  positivity

theorem radius_add (l k : ℕ) : radius (l + k) = radius l * radius k := by
  simp [radius, pow_add]

/-- The nonnegative dyadic tent. -/
noncomputable def tent {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M) : ℝ :=
  max (1 - dist c y / radius l) 0

theorem tent_nonneg {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M) :
    0 ≤ tent l c y := le_max_right _ _

theorem tent_le_one {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M) :
    tent l c y ≤ 1 := max_le (sub_le_self _ (div_nonneg dist_nonneg (radius_pos l).le)) zero_le_one

theorem tent_pos_iff {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M) :
    0 < tent l c y ↔ dist c y < radius l := by
  unfold tent
  rw [lt_max_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact (div_lt_one (radius_pos l)).mp (sub_pos.mp h)
    · exact False.elim ((lt_irrefl _) h)
  · exact fun h => Or.inl (sub_pos.mpr ((div_lt_one (radius_pos l)).mpr h))

theorem tent_self {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c : M) :
    tent l c c = 1 := by simp [tent]

theorem tent_eq_zero {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M)
    (h : radius l ≤ dist c y) : tent l c y = 0 := by
  have hn := not_lt.mpr h
  rw [← tent_pos_iff] at hn
  exact le_antisymm (not_lt.mp hn) (tent_nonneg _ _ _)

theorem tent_deficit {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c y : M) :
    1 - tent l c y = min 1 (dist c y / radius l) := by
  unfold tent
  rcases le_total (dist c y / radius l) 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
    ring

theorem tent_lipschitz {M : Type*} [PseudoMetricSpace M] (l : ℕ) (c x y : M) :
    |tent l c x - tent l c y| ≤ dist x y / radius l := by
  unfold tent
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show (1 - dist c x / radius l) - (1 - dist c y / radius l) =
    (dist c y - dist c x) / radius l by ring, abs_div, abs_of_pos (radius_pos l)]
  exact div_le_div_of_nonneg_right (by simpa only [dist_comm y c, dist_comm x c, dist_comm y x] using
    (abs_dist_sub_le y x c)) (radius_pos l).le

/-- Separation within a single scale. -/
def Separated {M : Type*} [PseudoMetricSpace M] (R : ℝ) (P : Finset M) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → R ≤ dist p q

/-- The weighted greedy covering property, from finite strong induction. -/
theorem greedy_centers {M : Type*} [PseudoMetricSpace M] (S : Finset M)
    (score : M → ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ P : Finset M, P ⊆ S ∧ Separated R P ∧
      ∀ x ∈ S, ∃ p ∈ P, dist x p < R ∧ score x ≤ score p := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image S score hS
      let S' := S.filter fun x => R ≤ dist p x
      have hsub : S' ⊆ S := Finset.filter_subset _ _
      have hstrict : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
          have hp' : p ∈ S' := he.symm ▸ hp
          exact (not_le_of_gt hR) (by simpa only [dist_self] using (Finset.mem_filter.mp hp').2)⟩
      obtain ⟨P, hP, hsep, hcover⟩ := ih S' hstrict
      refine ⟨insert p P, Finset.insert_subset_iff.mpr ⟨hp, hP.trans hsub⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact False.elim (hxy rfl)
        · exact (Finset.mem_filter.mp (hP hy)).2
        · rw [dist_comm]
          exact (Finset.mem_filter.mp (hP hx)).2
        · exact hsep _ hx _ hy hxy
      · intro x hx
        by_cases hn : R ≤ dist p x
        · obtain ⟨q, hq, hr, hs⟩ := hcover x (Finset.mem_filter.mpr ⟨hx, hn⟩)
          exact ⟨q, Finset.mem_insert_of_mem hq, hr, hs⟩
        · exact ⟨p, Finset.mem_insert_self _ _, dist_comm p x ▸ lt_of_not_ge hn, hpmax x hx⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [Separated],
        fun x hx => False.elim (hS ⟨x, hx⟩)⟩

theorem tent_unique {M : Type*} [PseudoMetricSpace M] (l : ℕ) (P : Finset M)
    (hP : Separated (4 * radius l) P) {p q y : M}
    (hp : p ∈ P) (hq : q ∈ P) (hp' : 0 < tent l p y) (hq' : 0 < tent l q y) : p = q := by
  by_contra hne
  have hd := hP p hp q hq hne
  have htri := dist_triangle p y q
  rw [dist_comm y q] at htri
  rw [tent_pos_iff] at hp' hq'
  linarith [radius_pos l]

theorem sum_tent_le_one {M : Type*} [PseudoMetricSpace M] (l : ℕ) (P : Finset M)
    (hP : Separated (4 * radius l) P) (y : M) :
    ∑ p ∈ P, tent l p y ≤ 1 := by
  classical
  by_cases h : ∃ p ∈ P, 0 < tent l p y
  · obtain ⟨p, hp, hpos⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp]
    · exact tent_le_one l p y
    · intro q hq hne
      exact le_antisymm (not_lt.mp fun hq' => hne (tent_unique l P hP hq hp hq' hpos))
        (tent_nonneg _ _ _)
  · rw [Finset.sum_eq_zero (fun p hp => le_antisymm (not_lt.mp fun hpos => h ⟨p, hp, hpos⟩)
      (tent_nonneg _ _ _))]
    exact zero_le_one

end KSPaper

#print axioms KSPaper.greedy_centers
#print axioms KSPaper.sum_tent_le_one
