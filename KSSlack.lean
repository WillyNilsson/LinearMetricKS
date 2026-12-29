import KSDyadic

open scoped BigOperators

namespace KSPaper

variable {M : Type*} [PseudoMetricSpace M]

noncomputable def tentMass (S : Finset M) (ν : M → ℝ) (l : ℕ) (c : M) : ℝ :=
  ∑ y ∈ S, ν y * tent l c y

noncomputable def slack (l : ℕ) (P : Finset M) (y : M) : ℝ :=
  1 - ∑ p ∈ P, tent l p y

theorem slack_nonneg (l : ℕ) (P : Finset M) (hP : Separated (4 * radius l) P) (y : M) :
    0 ≤ slack l P y :=
  sub_nonneg.mpr (sum_tent_le_one l P hP y)

theorem slack_le_one (l : ℕ) (P : Finset M) (y : M) : slack l P y ≤ 1 :=
  sub_le_self _ (Finset.sum_nonneg fun p _ => tent_nonneg _ _ _)

noncomputable def ballCut (S : Finset M) (l : ℕ) (x : M) : Finset M :=
  S.filter (fun y => dist x y ≤ 6 * radius l)

/-- A kept center covering x with no smaller score gives the local weighted
slack bound in the paper. -/
theorem local_slack (S : Finset M) (ν : M → ℝ) (hν : ∀ y ∈ S, 0 ≤ ν y)
    (l : ℕ) (P : Finset M) (x p : M) (hp : p ∈ P) (hd : dist x p < 4 * radius l)
    (hscore : tentMass S ν l x ≤ tentMass S ν l p) :
    (∑ y ∈ ballCut S l x, ν y * slack l P y) ≤
      ∑ y ∈ ballCut S l x, ν y * min 1 (dist x y / radius l) := by
  classical
  have restrict (c : M) (hc : dist x c < 4 * radius l) :
      tentMass S ν l c = ∑ y ∈ ballCut S l x, ν y * tent l c y := by
    unfold tentMass
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hyn
    have hout : 6 * radius l < dist x y :=
      lt_of_not_ge (fun h => hyn (Finset.mem_filter.mpr ⟨hy, h⟩))
    have htri := dist_triangle x c y
    have hy' : radius l ≤ dist c y := by linarith [radius_pos l]
    simp [tent_eq_zero l c y hy']
  rw [restrict x (by simpa using (mul_pos (by norm_num : (0 : ℝ) < 4) (radius_pos l))),
    restrict p hd] at hscore
  calc
    _ ≤ ∑ y ∈ ballCut S l x, ν y * (1 - tent l p y) := by
      apply Finset.sum_le_sum
      intro y hy
      apply mul_le_mul_of_nonneg_left _ (hν y (Finset.mem_filter.mp hy).1)
      exact sub_le_sub_left (Finset.single_le_sum (fun q _ => tent_nonneg l q y) hp) 1
    _ ≤ _ := by
      simp only [← tent_deficit, mul_sub, mul_one, Finset.sum_sub_distrib]
      exact sub_le_sub_left hscore _

/-- For every finite truncation of scales, the same sequence of greedy packings
obeys the paper's uniform accumulated local cost bound. -/
theorem accumulated_slack (S : Finset M) (ν : M → ℝ)
    (hν : ∀ y ∈ S, 0 ≤ ν y) (hnorm : ∑ y ∈ S, ν y = 1) :
    ∃ P : ℕ → Finset M,
      (∀ l, P l ⊆ S ∧ Separated (4 * radius l) (P l)) ∧
      ∀ (T : Finset ℕ) (x : M), x ∈ S →
      (∑ l ∈ T, ∑ y ∈ ballCut S l x, ν y * slack l (P l) y) ≤ 5 := by
  classical
  have h (l : ℕ) := greedy_centers S (tentMass S ν l)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (radius_pos l))
  choose P hPsub hPsep hcover using h
  refine ⟨P, fun l => ⟨hPsub l, hPsep l⟩, ?_⟩
  intro T x hx
  calc
    _ ≤ ∑ l ∈ T, ∑ y ∈ ballCut S l x, ν y * min 1 (dist x y / radius l) := by
      apply Finset.sum_le_sum
      intro l _
      obtain ⟨p, hp, hd, hs⟩ := hcover l x hx
      exact local_slack S ν hν l (P l) x p hp hd hs
    _ = ∑ y ∈ S, ν y * ∑ l ∈ T,
        (if dist x y ≤ 6 * radius l then min 1 (dist x y / radius l) else 0) := by
      simp only [ballCut, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp
    _ ≤ ∑ y ∈ S, ν y * 5 := Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (dyadic_budget T (dist x y)) (hν y hy)
    _ = 5 := by rw [← Finset.sum_mul, hnorm, one_mul]

end KSPaper

#print axioms KSPaper.local_slack
#print axioms KSPaper.accumulated_slack
