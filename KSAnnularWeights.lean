import KSFullSchur

open scoped BigOperators

namespace KSPaper

/-- Scalar ℓ₁ on the set of annular levels. -/
noncomputable abbrev AnnularWeights := lp (fun _ : ℕ => ℝ) 1

noncomputable def dyadicLevel (j : ℕ) : ℝ := 2 ^ j

theorem dyadicLevel_pos (j : ℕ) : 0 < dyadicLevel j := by unfold dyadicLevel; positivity

theorem dyadicLevel_succ (j : ℕ) : dyadicLevel (j + 1) = 2 * dyadicLevel j := by
  simp [dyadicLevel, pow_succ, mul_comm]

theorem dyadicLevel_mono : Monotone dyadicLevel := by
  intro i j h
  unfold dyadicLevel
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- The lower endpoint index of the dyadic interval containing a height r ≥ 1. -/
noncomputable def annularIndex (r : ℝ) : ℕ := Nat.log 2 ⌊r⌋₊

theorem annularIndex_range {r : ℝ} (hr : 1 ≤ r) :
    dyadicLevel (annularIndex r) ≤ r ∧ r < dyadicLevel (annularIndex r + 1) := by
  have hr₀ : 0 ≤ r := by linarith
  have hn : 1 ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr₀).mpr (by simpa using hr)
  have hlo : (dyadicLevel (annularIndex r)) ≤ (⌊r⌋₊ : ℝ) := by
    unfold dyadicLevel annularIndex
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊r⌋₊ ≠ 0 by omega)
  have hhi : (⌊r⌋₊ : ℝ) + 1 ≤ dyadicLevel (annularIndex r + 1) := by
    unfold dyadicLevel annularIndex
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊r⌋₊)
  exact ⟨hlo.trans (Nat.floor_le hr₀), (Nat.lt_floor_add_one r).trans_le hhi⟩

private theorem index_of_range {r : ℝ} (hr : 1 ≤ r) (j : ℕ)
    (hl : dyadicLevel j ≤ r) (hu : r < dyadicLevel (j + 1)) :
    annularIndex r = j := by
  obtain ⟨hl', hu'⟩ := annularIndex_range hr
  apply le_antisymm
  · by_contra hn
    exact (not_lt_of_ge ((dyadicLevel_mono (Nat.succ_le_of_lt (lt_of_not_ge hn))).trans hl')) hu
  · by_contra hn
    exact (not_lt_of_ge ((dyadicLevel_mono (Nat.succ_le_of_lt (lt_of_not_ge hn))).trans hl)) hu'

/-- The linear interpolation of two adjacent unit vectors. -/
noncomputable def annularBlend (j : ℕ) (t : ℝ) : AnnularWeights :=
  (1 - t) • lp.single 1 j (1 : ℝ) + t • lp.single 1 (j + 1) (1 : ℝ)

noncomputable def annularFraction (r : ℝ) : ℝ :=
  (r - dyadicLevel (annularIndex r)) / dyadicLevel (annularIndex r)

noncomputable def annularWeights (r : ℝ) : AnnularWeights :=
  annularBlend (annularIndex r) (annularFraction r)

theorem annularFraction_mem {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ annularFraction r ∧ annularFraction r ≤ 1 := by
  obtain ⟨hl, hh⟩ := annularIndex_range hr
  rw [dyadicLevel_succ] at hh
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (dyadicLevel_pos _).le,
    (div_le_iff₀ (dyadicLevel_pos _)).mpr (by linarith)⟩

private theorem blend_at_endpoint (j : ℕ) :
    annularBlend j 1 = annularBlend (j + 1) 0 := by simp [annularBlend]

/-- At either endpoint the formula agrees with the adjacent interval. -/
theorem annularWeights_on_interval {r : ℝ} (j : ℕ) (hl : dyadicLevel j ≤ r)
    (hu : r ≤ dyadicLevel (j + 1)) :
    annularWeights r = annularBlend j ((r - dyadicLevel j) / dyadicLevel j) := by
  have hr : 1 ≤ r := (show (1 : ℝ) ≤ dyadicLevel j from
    (show (1 : ℝ) = dyadicLevel 0 by simp [dyadicLevel]) ▸ dyadicLevel_mono (Nat.zero_le j)).trans hl
  rcases hu.lt_or_eq with h | rfl
  · simp only [annularWeights, annularFraction, index_of_range hr j hl h]
  · have hj : annularIndex (dyadicLevel (j + 1)) = j + 1 :=
      index_of_range hr _ le_rfl (by rw [dyadicLevel_succ (j + 1)]; linarith [dyadicLevel_pos (j + 1)])
    simp only [annularWeights, annularFraction, hj, sub_self, zero_div]
    rw [dyadicLevel_succ, show 2 * dyadicLevel j - dyadicLevel j = dyadicLevel j by ring,
      div_self (dyadicLevel_pos j).ne']
    exact (blend_at_endpoint j).symm

theorem annularWeights_nonneg {r : ℝ} (hr : 1 ≤ r) (i : ℕ) :
    0 ≤ annularWeights r i := by
  obtain ⟨ht₀, ht₁⟩ := annularFraction_mem hr
  let j := annularIndex r
  let t := annularFraction r
  change 0 ≤ (1 - t) * (lp.single (E := fun _ : ℕ => ℝ) 1 j 1) i +
    t * (lp.single (E := fun _ : ℕ => ℝ) 1 (j + 1) 1) i
  have hsingle (k : ℕ) : 0 ≤ (lp.single (E := fun _ : ℕ => ℝ) 1 k 1) i := by
    by_cases h : i = k
    · subst i; simp
    · rw [lp.single_apply_ne _ _ _ h]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hsingle j)) (mul_nonneg ht₀ (hsingle (j + 1)))

theorem annularWeights_norm_le_one {r : ℝ} (hr : 1 ≤ r) :
    ‖annularWeights r‖ ≤ 1 := by
  obtain ⟨ht₀, ht₁⟩ := annularFraction_mem hr
  unfold annularWeights annularBlend
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 1), norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg ht₀]
  linarith

theorem annularWeights_sum (r : ℝ) : (∑' i, annularWeights r i) = 1 := by
  let L : AnnularWeights →L[ℝ] ℝ := lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)
  change L (annularWeights r) = 1
  unfold annularWeights annularBlend
  rw [map_add, map_smul, map_smul]
  have h (i : ℕ) : L (lp.single 1 i (1 : ℝ)) = 1 := by
    change (∑' j, (lp.single (E := fun _ : ℕ => ℝ) 1 i 1) j) = 1
    rw [tsum_eq_single i (fun j hj => lp.single_apply_ne _ _ _ hj), lp.single_apply_self]
  rw [h, h]
  simp

private theorem blend_dist_le (j : ℕ) (s t : ℝ) :
    ‖annularBlend j s - annularBlend j t‖ ≤ 2 * |s - t| := by
  let v : AnnularWeights := lp.single 1 j (1 : ℝ)
  let w : AnnularWeights := lp.single 1 (j + 1) (1 : ℝ)
  have he : annularBlend j s - annularBlend j t = (s - t) • (w - v) := by
    change (1 - s) • v + s • w - ((1 - t) • v + t • w) = _
    simp only [sub_smul, smul_sub, one_smul]
    abel
  have hv : ‖v‖ = 1 := lp.norm_single (by norm_num : (0 : ENNReal) < 1) _ _
  have hw : ‖w‖ = 1 := lp.norm_single (by norm_num : (0 : ENNReal) < 1) _ _
  rw [he, norm_smul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith [norm_sub_le w v]

private theorem weights_dist_interval (j : ℕ) {s r : ℝ}
    (hs : dyadicLevel j ≤ s) (hs' : s ≤ dyadicLevel (j + 1))
    (hr : dyadicLevel j ≤ r) (hr' : r ≤ dyadicLevel (j + 1)) (h : s ≤ r) :
    ‖annularWeights r - annularWeights s‖ ≤ 2 * ((r - s) / dyadicLevel j) := by
  rw [annularWeights_on_interval j hr hr', annularWeights_on_interval j hs hs']
  refine (blend_dist_le _ _ _).trans_eq ?_
  rw [← sub_div, show (r - dyadicLevel j) - (s - dyadicLevel j) = r - s by ring,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (dyadicLevel_pos _).le)]

/-- The weighted modulus of continuity of the annular probability vector.
The adjacent-interval case uses their common endpoint. -/
theorem annularWeights_weighted_dist {s r : ℝ} (hs : 1 ≤ s) (h : s ≤ r) :
    s * ‖annularWeights r - annularWeights s‖ ≤ 4 * (r - s) := by
  let i := annularIndex s
  let j := annularIndex r
  obtain ⟨hsl, hsu⟩ : dyadicLevel i ≤ s ∧ s < dyadicLevel (i + 1) := annularIndex_range hs
  obtain ⟨hrl, hru⟩ : dyadicLevel j ≤ r ∧ r < dyadicLevel (j + 1) := annularIndex_range (hs.trans h)
  have hij : i ≤ j := by
    by_contra hn
    exact (not_lt_of_ge (hsl.trans h)) (hru.trans_le (dyadicLevel_mono (by omega)))
  have hs₀ : 0 ≤ s := by linarith
  have hs₂ : s ≤ 2 * dyadicLevel i := by simpa only [dyadicLevel_succ] using hsu.le
  have tame (hd : ‖annularWeights r - annularWeights s‖ ≤ 2 * ((r - s) / dyadicLevel i)) :
      s * ‖annularWeights r - annularWeights s‖ ≤ 4 * (r - s) := by
    calc
      _ ≤ (2 * dyadicLevel i) * (2 * ((r - s) / dyadicLevel i)) :=
        mul_le_mul hs₂ hd (norm_nonneg _) (mul_nonneg (by norm_num) (dyadicLevel_pos _).le)
      _ = _ := by field_simp [dyadicLevel_pos i |>.ne']; ring
  by_cases he : j = i
  · exact tame (weights_dist_interval i hsl hsu.le (he ▸ hrl) (he ▸ hru.le) h)
  by_cases he' : j = i + 1
  · have hq : dyadicLevel (i + 1) ≤ r := he' ▸ hrl
    let q := dyadicLevel (i + 1)
    have hsq : s ≤ q := hsu.le
    have ha := weights_dist_interval j (he' ▸ le_rfl) (dyadicLevel_mono (by omega : i + 1 ≤ j + 1))
      hrl hru.le hq
    have hb := weights_dist_interval i hsl hsu.le (dyadicLevel_mono (Nat.le_succ i)) le_rfl hsq
    have hc : (r - q) / dyadicLevel j ≤ (r - q) / dyadicLevel i :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hq) (dyadicLevel_pos i) (dyadicLevel_mono hij)
    apply tame
    calc
      _ ≤ ‖annularWeights r - annularWeights q‖ + ‖annularWeights q - annularWeights s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ((r - q) / dyadicLevel j) + 2 * ((q - s) / dyadicLevel i) :=
        add_le_add ha hb
      _ ≤ _ := by
        have hadd : (r - q) / dyadicLevel i + (q - s) / dyadicLevel i =
            (r - s) / dyadicLevel i := by rw [← add_div]; congr 1; ring
        linarith
  · have hj' : i + 2 ≤ j := by omega
    have hfar := (dyadicLevel_mono hj').trans hrl
    rw [show i + 2 = (i + 1) + 1 by omega, dyadicLevel_succ] at hfar
    have hd := (norm_sub_le _ _).trans
      (add_le_add (annularWeights_norm_le_one (hs.trans h)) (annularWeights_norm_le_one hs) :
        ‖annularWeights r‖ + ‖annularWeights s‖ ≤ 1 + 1)
    have hb := mul_le_mul_of_nonneg_left hd hs₀
    linarith

end KSPaper

#print axioms KSPaper.annularWeights_on_interval
#print axioms KSPaper.annularWeights_weighted_dist
