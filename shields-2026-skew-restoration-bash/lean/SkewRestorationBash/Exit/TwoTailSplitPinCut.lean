/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitMateCut
import SkewRestorationBash.Exit.TwoTailSplitCounts
import SkewRestorationBash.Exit.AllEastSeparation
import SkewRestorationBash.Exit.AllEastOneTailChartWords

/-!
# Square cuts of the first interior pin of a split-zero source

A window of a diagram with prefix height one before it and vanishing prefix height at its offset
`K` has a physical square cut before `q + K + 1`.  At the first interior pin of the source the
window words are those of the mark with row `s` and column `t` deleted, whose prefix height
vanishes at the end `b` of the first end component, so the source has a cut before `p + b + 1`;
the turned source has the cut before `p + (w - a) + 1`.  When the two end spans agree the connected
mate of the same whole has both cuts.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **A window of prefix height one before it, closing at its offset, is a square cut.** -/
theorem tts_cut_of_window {F : Diagram} (hF : IsConnectedSkew F) {q K : ℕ} {X Y : Finset ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y)
    (hXw : ∀ k : ℕ, k ≤ K → Xw F ((q + k : ℕ) : ℤ) = if (k : ℤ) ∈ X then 1 else 0)
    (hYw : ∀ k : ℕ, k ≤ K → Yw F ((q + k : ℕ) : ℤ) = if (k : ℤ) ∈ Y then 1 else 0)
    (hq : 0 < q) (hpre : hwd F ((q : ℤ) - 1) = 1)
    (hK : SkewRibbonPeriod.height X Y (K : ℤ) = 0) (hL : q + K + 1 ≤ span F) :
    HasPhysicalSquareCutBefore F (q + K + 1) := by
  have h := hwd_eq_height_add hX hY hXw hYw K le_rfl
  rw [hK, hpre, zero_add] at h
  refine nativeCut_of_hwd_pred hF (by omega) hL ?_
  have e : (((q + K + 1 : ℕ) : ℤ)) - 1 = ((q + K : ℕ) : ℤ) := by push_cast; ring
  rw [e]
  exact h

/-- The heights of the composite at the private positions of its outer grid. -/
theorem tts_private_heights {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : j < span D) :
    hwd (ω.compose D) ((j : ℤ) * (ω.period.toNat : ℤ) + (ω.width : ℤ)) = 1 ∧
      hwd (ω.compose D) ((j : ℤ) * (ω.period.toNat : ℤ) + (ω.period.toNat : ℤ) - 1) = 1 := by
  have hpZ : (ω.period.toNat : ℤ) = ω.period := hω.period_toNat_cast
  have hs := (SkewRibbonPeriod.hasPHeights_ribbon hD hI).2.2.2.2 j (by simpa using hj)
  have hOne := SkewRibbonPeriod.IsSingletonAt.height_eq hs.1
  have hOuter : hwd D (j : ℤ) = 1 := by
    rw [hwd_eq_height hD (k := (j : ℤ)) (by positivity) (by exact_mod_cast hj)]
    simpa using hOne
  rw [hpZ]
  exact ⟨(hω.hwd_compose_private hp hD (by positivity) (by exact_mod_cast hj)).1.trans hOuter,
    (hω.hwd_compose_private hp hD (by positivity) (by exact_mod_cast hj)).2.trans hOuter⟩

/-- The height of the half-turn at a position is the height of the diagram at the reflected one. -/
theorem tts_hwd_rotate {F : Diagram} (hF : IsConnectedSkew F) (c : ℤ) (h0 : 0 ≤ c)
    (hN' : c < (span F : ℤ)) : hwd (rotate F) c = hwd F ((span F : ℤ) - 1 - c) := by
  rw [hwd_eq_height (isConnectedSkew_rotate hF) (k := c) h0
    (by simpa only [span_rotate] using hN'), SkewRibbonPeriod.height_rotate_at hF,
    hwd_eq_height hF (k := (span F : ℤ) - 1 - c) (by omega) (by omega)]

/-- The prefix height of a window word pair below `K` is the difference of its flag counts. -/
theorem tts_window_height {w : ℕ} (P Q : Fin (w + 1) → Prop) [DecidablePred P] [DecidablePred Q]
    (K : ℕ) :
    SkewRibbonPeriod.height ((Finset.univ.filter P).image (fun x : Fin (w + 1) => (x.val : ℤ)))
        ((Finset.univ.filter Q).image (fun x : Fin (w + 1) => (x.val : ℤ))) (K : ℤ) =
      ((Finset.univ.filter (fun x : Fin (w + 1) => x.val < K + 1 ∧ Q x)).card : ℤ) -
        (Finset.univ.filter (fun x : Fin (w + 1) => x.val < K + 1 ∧ P x)).card := by
  have inj : Function.Injective (fun x : Fin (w + 1) => (x.val : ℤ)) := fun x y h => by
    apply Fin.ext; simpa using h
  have key : ∀ R : Fin (w + 1) → Prop, [DecidablePred R] →
      (((Finset.univ.filter R).image (fun x : Fin (w + 1) => (x.val : ℤ))).filter
        (· ≤ (K : ℤ))).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => x.val < K + 1 ∧ R x)).card := by
    intro R _
    rw [Finset.filter_image, Finset.card_image_of_injective _ inj, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  unfold SkewRibbonPeriod.height
  rw [key P, key Q]

/-- **The first interior pin of a split-zero source has the end-component cut in both readings
when the two end spans agree.** -/
theorem tts_split_pin_cuts {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D)
    (hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      (a = (χ.ω.width : ℤ) - b →
        HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.period.toNat + b.toNat + 1) ∧
          HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
            (χ.ω.period.toNat + b.toNat + 1)) := by
  classical
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, hc1, hc2⟩ :=
    tts_split_counts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF
  simp only [one_mul] at hc1 hc2
  refine ⟨b, a, hf, hl, htb, hba, haw, fun hab => ?_⟩
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hb0 : 0 ≤ b := hf.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < χ.ω.period.toNat := by
    have := hω.1.period_toNat_cast
    omega
  have hw0 : χ.ω.width < χ.ω.period.toNat := by
    have h := hχ.1.2.2.2.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  -- the pin words as flag sets
  let Pf : Fin (χ.ω.width + 1) → Prop := fun x =>
    Xw (χ.ω.compose χ.D) ((χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1
  let Qf : Fin (χ.ω.width + 1) → Prop := fun x =>
    Yw (χ.ω.compose χ.D) ((χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1
  let Pt : Fin (χ.ω.width + 1) → Prop := fun x =>
    Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1
  let Qt : Fin (χ.ω.width + 1) → Prop := fun x =>
    Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1
  have hspZ : (span (χ.ω.compose χ.D) : ℤ) =
      ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by rw [hspF]
  have hbit : ∀ (Dg : Diagram), IsConnectedSkew Dg → span Dg = span (χ.ω.compose χ.D) →
      ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw Dg ((χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Xw Dg ((χ.ω.period.toNat + k : ℕ) : ℤ) = 1) ∧
      (Yw Dg ((χ.ω.period.toNat + k : ℕ) : ℤ) = 0 ∨
        Yw Dg ((χ.ω.period.toNat + k : ℕ) : ℤ) = 1) := by
    intro Dg hDg hsp k hk
    have hle : ((χ.ω.period.toNat + k : ℕ) : ℤ) ≤ (span Dg : ℤ) := by
      rw [hsp, hspZ]
      have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := by nlinarith
      push_cast
      omega
    exact ⟨Xw_bit hDg (by positivity) hle, Yw_bit hDg (by positivity) hle⟩
  have hfin : ∀ (x : Fin (χ.ω.width + 1)) (R : Fin (χ.ω.width + 1) → Prop) [DecidablePred R]
      (g : ℤ), (g = 0 ∨ g = 1) → (g = 1 ↔ R x) →
      g = if (x.val : ℤ) ∈
        (Finset.univ.filter R).image (fun y : Fin (χ.ω.width + 1) => (y.val : ℤ))
        then 1 else 0 := by
    intro x R _ g hg hiff
    have hmem : (x.val : ℤ) ∈
        (Finset.univ.filter R).image (fun y : Fin (χ.ω.width + 1) => (y.val : ℤ)) ↔ R x := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := Fin.ext (by exact_mod_cast hyx)
        subst this
        exact hy
      · exact fun h => ⟨x, h, rfl⟩
    by_cases h : R x
    · rw [ite_eq_left (hmem.mpr h)]; exact hiff.mpr h
    · rw [ite_eq_right (fun h' => h (hmem.mp h'))]
      rcases hg with h0 | h1
      · exact h0
      · exact absurd (hiff.mp h1) h
  have hbw : b.toNat ≤ χ.ω.width := by omega
  have hnn : ∀ (R : Fin (χ.ω.width + 1) → Prop) [DecidablePred R],
      ∀ x ∈ (Finset.univ.filter R).image (fun y : Fin (χ.ω.width + 1) => (y.val : ℤ)), 0 ≤ x := by
    intro R _ x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    positivity
  have hLle : χ.ω.period.toNat + b.toNat + 1 ≤ span (χ.ω.compose χ.D) := by
    rw [hspF]
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := by nlinarith
    omega
  have hbF := hbit (χ.ω.compose χ.D) hF rfl
  have hbT := hbit (rotate (χ.ω.compose χ.D)) (isConnectedSkew_rotate hF) span_rotate
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  constructor
  · -- the forward source
    have hpre : hwd (χ.ω.compose χ.D) ((χ.ω.period.toNat : ℤ) - 1) = 1 := by
      have := (tts_private_heights hωL hp2 hD hI (j := 0) (by omega)).2
      simpa using this
    refine tts_cut_of_window hF (q := χ.ω.period.toNat) (K := b.toNat) (hnn Pf) (hnn Qf)
      (fun k hk => hfin ⟨k, by omega⟩ Pf _ (hbF k (by omega)).1 Iff.rfl)
      (fun k hk => hfin ⟨k, by omega⟩ Qf _ (hbF k (by omega)).2 Iff.rfl) hp0 hpre ?_ hLle
    rw [tts_window_height Pf Qf b.toNat]
    exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℤ) hc1.symm)
  · -- the turned source
    have hfr : hwd (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat : ℤ) - 1) = 1 := by
      have h1 := tts_hwd_rotate hF ((χ.ω.period.toNat : ℤ) - 1) (by omega)
        (by rw [hspZ]; push_cast; nlinarith)
      have h2 := (tts_private_heights hωL hp2 hD hI (j := span χ.D - 1) (by omega)).1
      have e : (span (χ.ω.compose χ.D) : ℤ) - 1 - ((χ.ω.period.toNat : ℤ) - 1) =
          ((span χ.D - 1 : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + (χ.ω.width : ℤ) := by
        rw [hspZ, Nat.cast_sub (by omega : 1 ≤ span χ.D)]
        push_cast
        ring
      rw [h1, e]
      exact h2
    have hKa : (b.toNat : ℕ) = ((χ.ω.width : ℤ) - a).toNat := by omega
    rw [hKa]
    have hLle' : χ.ω.period.toNat + ((χ.ω.width : ℤ) - a).toNat + 1 ≤
        span (rotate (χ.ω.compose χ.D)) := by
      rw [span_rotate, ← hKa]; exact hLle
    refine tts_cut_of_window (isConnectedSkew_rotate hF) (q := χ.ω.period.toNat)
      (K := ((χ.ω.width : ℤ) - a).toNat) (hnn Pt) (hnn Qt)
      (fun k hk => hfin ⟨k, by omega⟩ Pt _ (hbT k (by omega)).1 Iff.rfl)
      (fun k hk => hfin ⟨k, by omega⟩ Qt _ (hbT k (by omega)).2 Iff.rfl) hp0 hfr ?_ hLle'
    have hK1 : ((χ.ω.width : ℤ) - a).toNat + 1 = χ.ω.width + 1 - a.toNat := by omega
    rw [tts_window_height Pt Qt, hK1]
    exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → ℤ) hc2.symm)

/-- **The connected mate has the end-component cut at the first interior pin in both readings.** -/
theorem tts_split_mate_pin_cuts {χ : Chart} {H : Diagram} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D)
    (hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      (a = (χ.ω.width : ℤ) - b →
        HasPhysicalSquareCutBefore H (χ.ω.period.toNat + b.toNat + 1) ∧
          HasPhysicalSquareCutBefore (rotate H) (χ.ω.period.toNat + b.toNat + 1)) := by
  obtain ⟨b, a, hf, hl, htb, hba, haw, hc⟩ :=
    tts_split_pin_cuts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF
  refine ⟨b, a, hf, hl, htb, hba, haw, fun hab => ?_⟩
  obtain ⟨c1, c2⟩ := hc hab
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hL : χ.ω.period.toNat + b.toNat + 1 ≤ span (χ.ω.compose χ.D) := by
    have hb0 : 0 ≤ b := hf.ordered
    have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
    rw [hspF]
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := by nlinarith
    omega
  exact paired_physical_square_cut_of_whole hF hH hs hL c1 c2

end SkewRestorationBash
