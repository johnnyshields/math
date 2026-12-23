/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeadBoards

/-!
# The heads of the mixed (c) mate as boards, with rank, reflection and weight

`subsec:two-mixed-tails-e51`: the forward band of the mate at an interior pin \(j\) and the turned
band at \(M-j\) are read by boards \(Z_1,Z_2\) whose flags are reflected opposite flags
(`pin_boards_reflect`).  The paired interior windows of the mate and of the source have the same
paired normalized sums, so the traces of `board_pair_rank_weight_sum` give the paired rank and the
paired weight of the source's zero boards (`mixed_c_interior_flags`,
`mixed_c_interior_flags_turned`); when the turned band is the same at the two pins, each head has
rank \(\#\beta^Y(W)\) and \(Z_1\) has the weight of the source zero board.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The zero board's row list, and its weight. -/
theorem mfw_zero_board {X Y : Finset ℤ} {s t : ℤ} (hsX : s ∈ X) (htX : t ∉ X) :
    mixedFlagWeight (insert t (X.erase s)) Y = mixedFlagWeight X Y - s + t := by
  have hx := Finset.sum_erase_add X (fun i : ℤ => i) hsX
  have htn : t ∉ X.erase s := fun h => htX (Finset.mem_of_mem_erase h)
  unfold mixedFlagWeight
  rw [Finset.sum_insert htn]
  omega

/-- The interior zero board of the mixed (c) source, forward. -/
theorem mixed_c_interior_flags {F : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false)
    (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hB : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ B.rows ↔ Xw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw F ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) :
    (B.rows.image fun i => (i.val : ℤ)) = insert t ((betaX χ.ω.W).erase s) ∧
      (B.cols.image fun i => (i.val : ℤ)) = betaY χ.ω.W := by
  classical
  revert B
  set w := χ.ω.width with hw'
  intro B hB
  have hD := hχ.1.1
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwz : (w : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hph1 := hph.1
  have hph2 : s ≤ (w : ℤ) := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hYm := fun y => mem_betaY_iff_Yw hWc y
  have hXD : Xw χ.D (j : ℤ) = 0 := by
    unfold ordinarySourceLiveBit at hbit
    have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    rcases h with h | h
    · exact h
    · simp [h] at hbit
  have hYD : Yw χ.D (j : ℤ) = 0 := by rw [ribbon_Yw_eq_Xw hD hI hj hjM]; exact hXD
  have hpin : ∀ k : ℕ, k ≤ w →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        (if (k : ℤ) = s then 0 else if (k : ℤ) = t then 1 else Xw χ.ω.W k) ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := j) hjM.le (k := k) hk
    rw [h.1, hXD, hYD, h.2]
    exact ⟨by simp, rfl⟩
  have hst : s ≠ t := fun e => by rw [e] at hXs; omega
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ),
      x ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [Finset.mem_image]
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hrows : B.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) =
      insert t ((betaX χ.ω.W).erase s) := by
    ext x
    rw [hcast, Finset.mem_insert, Finset.mem_erase, hXm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).1.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).1] at h2
      split_ifs at h2 with e1 e2
      · omega
      · exact Or.inl e2
      · have h1i : 1 ≤ (i.val : ℤ) := by
          by_contra hlt
          have h0 : (i.val : ℤ) = 0 := by omega
          rw [h0, Xw_zero] at h2
          omega
        exact Or.inr ⟨e1, h1i, by omega, h2⟩
    · rintro (rfl | ⟨hne, h1, h2, h3⟩)
      · obtain ⟨i, hix⟩ := finOf x hph3 (by omega)
        refine ⟨i, (hB i).1.mpr ?_, hix⟩
        have hi' := i.isLt
        rw [(hpin i.val (by omega)).1, if_neg (by rw [hix]; exact fun e => hst e.symm),
          if_pos (by rw [hix])]
      · obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
        refine ⟨i, (hB i).1.mpr ?_, hix⟩
        have hi' := i.isLt
        have hit : (i.val : ℤ) ≠ t := fun e => by rw [hix] at e; rw [e] at h3; omega
        rw [(hpin i.val (by omega)).1, if_neg (by rw [hix]; exact hne), if_neg hit, hix]
        exact h3
  have hcols : B.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = betaY χ.ω.W := by
    ext y
    rw [hcast, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := ((hB i).2.mp hi)
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2] at h2
      have hlt : (i.val : ℤ) < (span χ.ω.W : ℤ) := by
        by_contra hge
        have h0 : (i.val : ℤ) = (span χ.ω.W : ℤ) := by omega
        rw [h0, Yw_span (span_pos hWc)] at h2
        omega
      exact ⟨by omega, hlt, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf y h1 (by omega)
      refine ⟨i, (hB i).2.mpr ?_, hix⟩
      have hi' := i.isLt
      rw [(hpin i.val (by omega)).2, hix]
      exact h3
  exact ⟨hrows, hcols⟩

/-- The interior zero board of the half-turn of the mixed (c) source: reflected lists. -/
theorem mixed_c_interior_flags_turned {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = false)
    (B : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hB : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ B.rows ↔ Xw (rotate (χ.ω.compose χ.D))
        ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ B.cols ↔ Yw (rotate (χ.ω.compose χ.D))
        ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) :
    (B.rows.image fun i => (i.val : ℤ)) =
        mixedReflectFlags (χ.ω.width : ℤ) (betaY χ.ω.W) ∧
      (B.cols.image fun i => (i.val : ℤ)) =
        mixedReflectFlags (χ.ω.width : ℤ) (insert t ((betaX χ.ω.W).erase s)) := by
  classical
  revert B
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  intro B hB
  have hD := hχ.1.1
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hspan : (span F₀ : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.widthZ :=
    MarkedInner.span_compose_Z hω.1 hD
  have hsF : (span F₀ : ℤ) = ((M * p + w : ℕ) : ℤ) := by
    rw [hspan]; push_cast; rw [hpZ]; rfl
  have hwz : (w : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hph1 := hph.1
  have hph2 : s ≤ (w : ℤ) := hph.2.1
  have hph3 := hph.2.2.1
  have hph4 : t < (w : ℤ) := hph.2.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hYm := fun y => mem_betaY_iff_Yw hWc y
  have hj' : 0 < M - j := by omega
  have hjM' : M - j < M := by omega
  have hXD : Xw χ.D ((M - j : ℕ) : ℤ) = 0 := by
    unfold ordinarySourceLiveBit at hbit
    have h := Xw_bit hD (by positivity : (0 : ℤ) ≤ ((M - j : ℕ) : ℤ)) (by exact_mod_cast hjM'.le)
    rcases h with h | h
    · exact h
    · exact absurd h (of_decide_eq_false hbit)
  have hYD : Yw χ.D ((M - j : ℕ) : ℤ) = 0 := by rw [ribbon_Yw_eq_Xw hD hI hj' hjM']; exact hXD
  have hpin : ∀ k : ℕ, k ≤ w →
      Xw F₀ (((M - j) * p + k : ℕ) : ℤ) =
        (if (k : ℤ) = s then 0 else if (k : ℤ) = t then 1 else Xw χ.ω.W k) ∧
      Yw F₀ (((M - j) * p + k : ℕ) : ℤ) = Yw χ.ω.W k := by
    intro k hk
    have h := mixed_c_source_pin_words hχ hW hc hph (j := M - j) hjM'.le (k := k) hk
    rw [h.1, hXD, hYD, h.2]
    exact ⟨by simp, rfl⟩
  have hst : s ≠ t := fun e => by rw [e] at hXs; omega
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hsX : s ∈ betaX χ.ω.W := (hXm s).mpr ⟨hph1, by omega, hXs⟩
  have finOf : ∀ x : ℤ, 0 ≤ x → x ≤ w → ∃ i : Fin (w + 1), (i.val : ℤ) = x := fun x h1 h2 =>
    ⟨⟨x.toNat, by omega⟩, by simp; omega⟩
  have hcast : ∀ (S : Finset (Fin (w + 1))) (x : ℤ),
      x ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔ ∃ i ∈ S, (i.val : ℤ) = x := by
    intro S x; simp only [Finset.mem_image]
  -- the position of the turned window in the forward whole
  have hpos : ∀ i : Fin (w + 1), (span F₀ : ℤ) - ((j * p + i.val : ℕ) : ℤ) =
      (((M - j) * p + (w - i.val) : ℕ) : ℤ) := by
    intro i
    have hi := i.isLt
    rw [hsF, Nat.sub_mul]
    have h1 : j * p ≤ M * p := Nat.mul_le_mul_right p hjM.le
    push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : i.val ≤ w)]
    ring
  have hle : ∀ i : Fin (w + 1), ((j * p + i.val : ℕ) : ℤ) ≤ (span F₀ : ℤ) := by
    intro i
    have hi := i.isLt
    rw [hsF]
    have h1 : j * p + p ≤ M * p := by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hwp : w < p := by
      have := hω.width_lt_period
      have h2 := hω.1.period_toNat_cast
      have : (w : ℤ) < (p : ℤ) := by rw [hpZ]; exact this
      exact_mod_cast this
    exact_mod_cast (by omega : j * p + i.val ≤ M * p + w)
  refine ⟨?_, ?_⟩
  · ext x
    rw [hcast, mem_mixedReflectFlags, hYm]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := (hB i).1.mp hi
      have hi' := i.isLt
      rw [Xw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).2] at h2
      have e : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by
        push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e] at h2
      have hlt : (w : ℤ) - i.val < (span χ.ω.W : ℤ) := by
        by_contra hge
        have h0 : (w : ℤ) - i.val = (span χ.ω.W : ℤ) := by omega
        rw [h0, Yw_span (span_pos hWc)] at h2
        omega
      exact ⟨by omega, hlt, h2⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hix⟩ := finOf x (by omega) (by omega)
      have hi' := i.isLt
      refine ⟨i, (hB i).1.mpr ?_, hix⟩
      rw [Xw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).2]
      have e : (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := by
        push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
      rw [e, hix]; exact h3
  · ext x
    rw [hcast, mem_mixedReflectFlags, Finset.mem_insert, Finset.mem_erase, hXm]
    have e : ∀ i : Fin (w + 1), (((w - i.val : ℕ) : ℤ)) = (w : ℤ) - i.val := fun i => by
      have := i.isLt
      push_cast [Nat.cast_sub (by omega : i.val ≤ w)]; ring
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 := (hB i).2.mp hi
      have hi' := i.isLt
      rw [Yw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).1, e i] at h2
      split_ifs at h2 with e1 e2
      · omega
      · exact Or.inl e2
      · refine Or.inr ⟨e1, ?_, by omega, h2⟩
        by_contra hlt
        have h0 : (w : ℤ) - i.val = 0 := by omega
        rw [h0, Xw_zero] at h2
        omega
    · intro hm
      have hxw : x ≤ w ∧ 0 ≤ x := by
        rcases hm with e | ⟨h1, h2, h3, h4⟩ <;> omega
      obtain ⟨i, hix⟩ := finOf x hxw.2 hxw.1
      have hi' := i.isLt
      refine ⟨i, (hB i).2.mpr ?_, hix⟩
      rw [Yw_rotate_eq_one_iff hF (by positivity) (hle i), hpos i, (hpin _ (by omega)).1, e i, hix]
      by_cases e1 : (w : ℤ) - x = s
      · rcases hm with e | ⟨h1, h2, h3, h4⟩
        · exact absurd (e1.symm.trans e) hst
        · exact absurd e1 h1
      · by_cases e2 : (w : ℤ) - x = t
        · rw [if_neg e1, if_pos e2]
        · rw [if_neg e1, if_neg e2]
          rcases hm with e | ⟨h1, h2, h3, h4⟩
          · exact absurd e e2
          · exact h4


/-- The gauge series of the half-turn, with its coefficients stated against the padded whole of the
half-turned profile. -/
theorem gauge_series_rotate {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hrT : (cellProfile (rotate D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hN : N + 1 = M * p + w) (hw : w < p) (hM : 0 < M) :
    ∃ g : (PowerSeries CohField)ˣ,
      (∀ i ≤ w, (paddedWholeCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans hT)).coefficients i =
        PowerSeries.coeff i (g : PowerSeries CohField)) ∧
      ∀ hg : wholeCreationCoefficients (cellProfile (rotate D)).2 hrT 0 = 1,
        capSeriesGauge w g = toeplitzGaugeUnit (w + 1) hg := by
  obtain ⟨g, hg1, hg2⟩ := gauge_series hrT hN hw hM
  refine ⟨g, fun i hi => ?_, hg2⟩
  have hpM : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have e := whole_creation_congr (n := N) ⟨_, (cellProfile D).2.rotate⟩ (cellProfile (rotate D))
    (cellProfile_rotate hD).symm ((profile_rotate_top (cellProfile D).2).trans hT) hrT
  rw [padded_whole_coeff _ _ i (by omega)]
  have := hg1 i hi
  rw [padded_whole_coeff _ _ i (by omega)] at this
  rw [show wholeCreationCoefficients (cellProfile D).2.rotate
    ((profile_rotate_top (cellProfile D).2).trans hT) i =
    wholeCreationCoefficients (cellProfile (rotate D)).2 hrT i from congrFun e i]
  exact this

set_option maxHeartbeats 1600000 in
/-- **The mate's head boards at a reflected pair of interior pins.**  The forward band at pin
\(j\) and the turned band at pin \(M-j\) are read by boards \(Z_1,Z_2\) in the cap gauges of
their wholes; the flags of \(Z_2\) are the reflected opposite flags of \(Z_1\); and, when the
turned band is the same at pins \(j\) and \(M-j\), both have rank \(r=\#\beta^Y(W)\) and \(Z_1\) has
the weight \(\mathrm{wt}(X,Y)-s+t\) of the source zero board. -/
theorem mixed_c_mate_heads {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - j)) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        normalizedInverse (capSeriesGauge χ.ω.width g₁) Z₁.physicalInverse ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - j) =
        normalizedInverse (capSeriesGauge χ.ω.width g₂) Z₂.physicalInverse ∧
      (∀ hg : wholeCreationCoefficients (cellProfile H).2
          (oneTailOriginalRead H hH hNH false).top 0 = 1,
        capSeriesGauge χ.ω.width g₁ = toeplitzGaugeUnit (χ.ω.width + 1) hg) ∧
      (∀ hg : wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top 0 = 1,
        capSeriesGauge χ.ω.width g₂ = toeplitzGaugeUnit (χ.ω.width + 1) hg) ∧
      ((Z₂.rows.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.cols.image fun i => (i.val : ℤ)) ∧
        (Z₂.cols.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.rows.image fun i => (i.val : ℤ))) ∧
      Z₁.rows.card = (betaY χ.ω.W).card ∧ Z₂.rows.card = (betaY χ.ω.W).card ∧
      mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ)) (Z₁.cols.image fun i => (i.val : ℤ)) =
        mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) - s + t := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  have hFc := isConnectedSkew_rotate hF
  obtain ⟨gH, hgH, hgH'⟩ := gauge_series hHT hN hwp hM0
  obtain ⟨gHr, hgHr, hgHr'⟩ := gauge_series_rotate hH hHT hHrT hN hwp hM0
  obtain ⟨gF, -, hgF'⟩ := gauge_series hFT hN hwp hM0
  obtain ⟨gFr, -, hgFr'⟩ := gauge_series hFrT hN hwp hM0
  have hjM' : span χ.D - j < span χ.D := by omega
  have hj' : 0 < span χ.D - j := by omega
  obtain ⟨Z₁, hZ₁f, hZ₁⟩ := pin_board hH hHT hN hwp cH hj hjM gH hgH'
  obtain ⟨Z₂, hZ₂f, hZ₂⟩ := pin_board hHc hHrT hN hwp cHr hj' hjM' gHr hgHr'
  obtain ⟨T₁, hT₁f, hT₁⟩ := pin_board hF hFT hN hwp cF hj hjM gF hgF'
  obtain ⟨T₂, hT₂f, hT₂⟩ := pin_board hFc hFrT hN hwp cFr hj hjM gFr hgFr'
  have hfit : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hpair := cells_head_pair_sum hF hH hs hFT hFrT hHT hHrT (i := j)
    (p := χ.ω.period.toNat) (w := χ.ω.width) (by omega)
  rw [headWin_eq_band hHT hfit, headWin_eq_band hHrT hfit, headWin_eq_band hFT hfit,
    headWin_eq_band hFrT hfit] at hpair
  change oneTailBand (⟨H, hHT⟩ : NoTailRead N) _ _ j + oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) _ _ j = _ at hpair
  have hstat' : oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) χ.ω.period.toNat χ.ω.width
        (span χ.D - j) := hstat
  rw [hstat', hZ₁, hZ₂, hT₁, hT₂] at hpair
  have hWin := pin_boards_reflect hH hHT hHrT hN hwp cH cHr hj hjM gH gHr hgH hgHr Z₁ Z₂ hZ₁ hZ₂
  obtain ⟨hr, hcc⟩ := head_flags_reflect_int Z₁ Z₂ gH gHr hWin
  beta_reduce at hr hcc
  obtain ⟨hrank, -⟩ := board_pair_rank_weight_sum Z₁ Z₂ T₁ T₂ gH gHr gF gFr hpair
  -- the source zero boards
  obtain ⟨f1, f2⟩ := mixed_c_interior_flags hχ hW hc hI hph hj hjM (hAE j hj hjM) T₁ hT₁f
  obtain ⟨f3, f4⟩ := mixed_c_interior_flags_turned hχ hW hc hI hph hF hj hjM
    (by simpa using hAE _ hj' hjM') T₂ hT₂f
  have hph1 := hph.1
  have hph2 : s ≤ (χ.ω.width : ℤ) := hph.2.1
  have hph4 : t < (χ.ω.width : ℤ) := hph.2.2.2.1
  have hph3 := hph.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hwz : (χ.ω.width : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hsX : s ∈ betaX χ.ω.W := (hXm s).mpr ⟨hph1, by omega, hXs⟩
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hcardXY := card_betaX_eq_card_betaY χ.ω.W
  have hcardX' : (insert t ((betaX χ.ω.W).erase s)).card = (betaY χ.ω.W).card := by
    rw [Finset.card_insert_of_notMem (fun h => htX (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hsX, ← hcardXY]
    have := Finset.card_pos.mpr ⟨s, hsX⟩
    omega
  have hinj : Function.Injective (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have hcr : ∀ S : Finset ℤ, (mixedReflectFlags (χ.ω.width : ℤ) S).card = S.card := fun S => by
    unfold mixedReflectFlags
    exact Finset.card_image_of_injective _ (fun a b h => by
      change (χ.ω.width : ℤ) - a = (χ.ω.width : ℤ) - b at h; omega)
  have hcc' : ∀ S : Finset (Fin (χ.ω.width + 1)),
      (S.image fun i => (i.val : ℤ)).card = S.card := fun S =>
    Finset.card_image_of_injective _ hinj
  have hT1r : T₁.rows.card = (betaY χ.ω.W).card := by
    rw [← hcc', f1, hcardX']
  have hT2r : T₂.rows.card = (betaY χ.ω.W).card := by
    rw [← hcc', f3, hcr]
  have hZ2r : Z₂.rows.card = Z₁.rows.card := by
    rw [← hcc', hr, hcr, hcc', Z₁.card_rows_eq_card_cols.symm]
  have hZ1r : Z₁.rows.card = (betaY χ.ω.W).card := by omega
  have hweight := mixed_head_weight_of_pair (XW := betaX χ.ω.W) (YW := betaY χ.ω.W) (s := s)
    (t := t) Z₁ Z₂ T₁ T₂ gH gHr gF gFr hpair hWin
    (by rw [f1, f2]; exact mfw_zero_board hsX htX)
    (by rw [f3, f4, mixedFlagWeight_reflect (by rw [hcardX']) _]; exact mfw_zero_board hsX htX)
  exact ⟨gH, gHr, Z₁, Z₂, hZ₁, hZ₂, hgH', hgHr', ⟨hr, hcc⟩, hZ1r, by omega, hweight⟩

end SkewRestorationBash
