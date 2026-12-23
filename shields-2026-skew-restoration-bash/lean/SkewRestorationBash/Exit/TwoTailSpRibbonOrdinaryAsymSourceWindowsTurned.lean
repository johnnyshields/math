/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceWindowsTurned
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymSourceWindows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowCreation
import SkewRestorationBash.OrdinaryCapLabels

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymSourceWindowsTurned.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tts_` prefix.
-/

/-!
# The zero window of the turned source is the minor of the live window

The turned source's words at a zero pin are those of the turned mark with the row slot `w` and the
column slot `w - s` deleted; a live pin carries the words of the turned mark.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- Turned source: the zero window is the minor of the live window. -/
theorem tts_source_zero_live_window_turned {χ : Chart} {N : ℕ} {s tp : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s tp) (hTT : TwoTailSectorSp χ.ω s tp)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hXs : Xw χ.ω.W s = 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) k₁ = true)
    (hzero : ordinarySourceLiveBit (rotate χ.D) k₀ = false) :
    ∃ (h₀ : wholeCreationCoefficients (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top 0 = 1)
      (S : Finset (Fin (cellProfile (rotate (χ.ω.compose χ.D))).1))
      (r c : ↥S ↪ Fin (χ.ω.width + 1)) (V : Matrix ↥S ↥S CohField) (t bot : ↥S),
      (r t).val = (χ.ω.width - tp).toNat ∧ (c bot).val = (χ.ω.width - s).toNat ∧ V bot t ≠ 0 ∧
      (∃ κ : CohField, (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
        fun x : Fin (χ.ω.width + 1) => κ * wholeCreationCoefficients
          (cellProfile (rotate (χ.ω.compose χ.D))).2
          (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top x.val) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₁ = normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀) (embeddedNegativeInverse r c V) ∧
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₀ = normalizedInverse (toeplitzGaugeUnit (χ.ω.width + 1) h₀) (embeddedNegativeInverse (rowsWithout r t)
            (colsWithout c bot) (minorInverse V t bot)) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hgrid := ordinary_one_tail_original_grid hχ hW hI (H := χ.ω.compose χ.D) hF rfl
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, -, -, cFr, -⟩ := hgrid
  set p := χ.ω.period.toNat with hpdef
  set w := χ.ω.width with hwdef
  have hp0 : 0 < p := by omega
  have hSpan : span (χ.ω.compose χ.D) = span χ.D * p + w := hSF
  have hfit : ∀ k, k < span χ.D → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have hMul := Nat.mul_le_mul_right p (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hMul
    omega
  have hTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have cut0 : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (k * p) :=
    fun k hk hkM => cFr.1 k hk hkM.le
  have cut1 : ∀ k, k < span χ.D →
      HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (k * p + (w + 1)) := by
    intro k hkM
    have := cFr.2 k hkM
    rwa [← Nat.add_assoc]
  have hpZ : (p : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hs1 : 1 ≤ s := hph.1
  have htp0 : 0 ≤ tp := hph.2.2.1
  have htpw : tp < (w : ℤ) := hph.2.2.2.1
  have hsw : s ≤ (w : ℤ) := hph.2.1
  have hwl := source_turned_live_pin_words hχ hW hHH hI hph hk₁ hk₁M hlive hSpan
  -- the zero pin of the turned source reads the forward zero pin `M - k₀`
  have hb : 0 < span χ.D - k₀ := by omega
  have hbM : span χ.D - k₀ < span χ.D := by omega
  have hbzero : ordinarySourceLiveBit χ.D ((span χ.D - k₀ : ℕ) : ℤ) = false := by
    rw [← turned_bit_eq_forward hD hI hk₀ hk₀M]; exact hzero
  have hbit0 : Xw χ.D ((span χ.D - k₀ : ℕ) : ℤ) = 0 := by
    have h1 : (1 : ℤ) ≤ ((span χ.D - k₀ : ℕ) : ℤ) := by exact_mod_cast hb
    have h2 : ((span χ.D - k₀ : ℕ) : ℤ) < span χ.D := by exact_mod_cast hbM
    have hbt := (words_bits hD h1 h2).2
    rw [Xw_of_mem h1 h2]
    have hne : ¬ wordB χ.D ((span χ.D - k₀ : ℕ) : ℤ) = 1 := by
      have := of_decide_eq_false hbzero
      rwa [Xw_of_mem h1 h2] at this
    omega
  have hwz : ∀ c : ℕ, c ≤ w →
      Xw (rotate (χ.ω.compose χ.D)) ((k₀ * p + c : ℕ) : ℤ) =
        Xw (rotate χ.ω.W) c - (if (c : ℤ) = w - tp then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((k₀ * p + c : ℕ) : ℤ) =
        Yw (rotate χ.ω.W) c - (if (c : ℤ) = w - s then 1 else 0) := by
    intro c hc
    have hd := ordinary_source_interior_driver_words hχ hW hHH hI hph
      (j := ((span χ.D - k₀ : ℕ) : ℤ)) (c := ((w - c : ℕ) : ℤ))
      (by exact_mod_cast hb) (by exact_mod_cast hbM) (by positivity)
      (by change ((w - c : ℕ) : ℤ) ≤ (w : ℤ); omega)
    rw [hbit0, sub_zero] at hd
    have e1 : ((span χ.D - k₀ : ℕ) : ℤ) = (span χ.D : ℤ) - k₀ := Nat.cast_sub hk₀M.le
    have ec : ((w - c : ℕ) : ℤ) = (w : ℤ) - c := Nat.cast_sub hc
    have hx : (span (χ.ω.compose χ.D) : ℤ) - (((span χ.D - k₀) * p + (w - c) : ℕ) : ℤ) =
        ((k₀ * p + c : ℕ) : ℤ) := by
      rw [hSpan]
      push_cast
      rw [e1, ec]
      ring
    have hle : (((span χ.D - k₀) * p + (w - c) : ℕ) : ℤ) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
      have := Nat.mul_le_mul_right p (Nat.sub_le (span χ.D) k₀)
      have : (span χ.D - k₀) * p + (w - c) ≤ span (χ.ω.compose χ.D) := by omega
      exact_mod_cast this
    have tr := terminal_closed_words_rotate hF
      (x := (((span χ.D - k₀) * p + (w - c) : ℕ) : ℤ)) (by positivity) hle
    rw [hx] at tr
    have hpc : (((span χ.D - k₀ : ℕ) : ℤ) * χ.period + ((w - c : ℕ) : ℤ)) =
        (((span χ.D - k₀) * p + (w - c) : ℕ) : ℤ) := by
      push_cast; rw [hpZ]
    rw [hpc] at hd
    have hw1 := terminal_closed_words_rotate hWc (x := ((w - c : ℕ) : ℤ)) (by positivity)
      (by change ((w - c : ℕ) : ℤ) ≤ (w : ℤ); omega)
    have hsp : (span χ.ω.W : ℤ) - ((w - c : ℕ) : ℤ) = (c : ℤ) := by
      change (w : ℤ) - ((w - c : ℕ) : ℤ) = c
      omega
    rw [hsp] at hw1
    refine ⟨?_, ?_⟩
    · rw [tr.1, hd.2, ← hw1.1]
      have : (((w - c : ℕ) : ℤ) = tp) ↔ ((c : ℤ) = w - tp) := by omega
      simp only [this]
    · rw [tr.2, hd.1, ← hw1.2]
      have : (((w - c : ℕ) : ℤ) = s) ↔ ((c : ℤ) = w - s) := by omega
      simp only [this]
  have hXa : Xw (rotate (χ.ω.compose χ.D)) ((k₁ * p + (w - tp).toNat : ℕ) : ℤ) = 1 := by
    have := (hwl (w - tp).toNat (by omega)).1
    rw [this]
    have hp2' : 2 ≤ χ.ω.period := by
      rw [← hω.1.period_toNat_cast]
      exact_mod_cast hχ.1.two_le_period
    have hcontact := (ordinary_source_hh_live_contacts hω hD hHH hp2' hph).2
    have hr := (terminal_closed_words_rotate hWc (x := tp) htp0
      (by change tp ≤ (w : ℤ); omega)).1
    have e : (span χ.ω.W : ℤ) - tp = (w : ℤ) - tp := rfl
    rw [e] at hr
    have hsn : (((w - tp).toNat : ℕ) : ℤ) = (w : ℤ) - tp := by omega
    rw [hsn, hr]
    exact hcontact
  have hYb : Yw (rotate (χ.ω.compose χ.D)) ((k₁ * p + (w - s).toNat : ℕ) : ℤ) = 1 := by
    have := (hwl (w - s).toNat (by omega)).2
    rw [this]
    have hsn : (((w - s).toNat : ℕ) : ℤ) = (w : ℤ) - s := by omega
    have h := (terminal_closed_words_rotate hWc (x := s) (by omega)
      (by change s ≤ (w : ℤ); omega)).2
    have e : (span χ.ω.W : ℤ) - s = (w : ℤ) - s := rfl
    rw [e] at h
    rw [hsn]
    exact h.trans hXs
  have hwin : ∀ x : ℕ, x < w + 1 →
      Xw (rotate (χ.ω.compose χ.D)) ((k₀ * p + x : ℕ) : ℤ) =
        Xw (rotate (χ.ω.compose χ.D)) ((k₁ * p + x : ℕ) : ℤ) - (if x = (w - tp).toNat then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((k₀ * p + x : ℕ) : ℤ) =
        Yw (rotate (χ.ω.compose χ.D)) ((k₁ * p + x : ℕ) : ℤ) -
          (if x = (w - s).toNat then 1 else 0) := by
    intro x hx
    obtain ⟨a1, a2⟩ := hwz x (by omega)
    obtain ⟨b1, b2⟩ := hwl x (by omega)
    have e : ((x : ℤ) = w - tp) ↔ x = (w - tp).toNat := by omega
    have e0 : ((x : ℤ) = w - s) ↔ x = (w - s).toNat := by omega
    rw [b1, b2]
    exact ⟨by rw [a1]; simp only [e], by rw [a2]; simp only [e0]⟩
  have hTop' : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    exact hTop
  obtain ⟨hg, S, r, c, V, t, bot, ht, hb', hne, iAB, hR, hC, h1, h0⟩ := window_minor_board
    (rotate (χ.ω.compose χ.D)) hFr hTop' (t₁ := k₁ * p) (t₀ := k₀ * p) (d := w + 1)
    (Nat.mul_pos hk₁ hp0) (Nat.mul_pos hk₀ hp0) (hfit k₁ hk₁M) (hfit k₀ hk₀M)
    (cut0 k₁ hk₁ hk₁M) (cut1 k₁ hk₁M) (cut0 k₀ hk₀ hk₀M) (cut1 k₀ hk₀M)
    (a := (w - tp).toNat) (b := (w - s).toNat) (by omega) (by omega) hXa hYb hwin
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hpin0 : ∀ k : ℕ, k < w + 1 →
      Xw (rotate (χ.ω.compose χ.D)) (k : ℤ) =
        Xw (rotate χ.ω.W) k - (if (k : ℤ) = w - tp then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) (k : ℤ) = Yw (rotate χ.ω.W) k := by
    intro k hk
    have hn : (w : ℤ) - ((w : ℤ) - k) = k := by ring
    have he := ordinary_turned_first_mark_closed_words hω hHH hp2 hph hD
      (k := (w : ℤ) - k) (by omega) (by change (w : ℤ) - k ≤ w; omega)
    change Xw (rotate (χ.ω.compose χ.D)) ((w : ℤ) - ((w : ℤ) - k)) = _ ∧
      Yw (rotate (χ.ω.compose χ.D)) ((w : ℤ) - ((w : ℤ) - k)) = _ at he
    have hr := terminal_closed_words_rotate hWc (x := (w : ℤ) - k) (by omega)
      (by change (w : ℤ) - k ≤ (w : ℤ); omega)
    have hsp : (span χ.ω.W : ℤ) = w := rfl
    rw [hsp, hn] at hr
    rw [hn, ← hr.1, ← hr.2] at he
    simpa only [show (w : ℤ) - k = tp ↔ (k : ℤ) = w - tp by omega] using he
  have hX0 : ∀ x : ℕ, x < w + 1 → Xw (rotate (χ.ω.compose χ.D)) (x : ℤ) =
      Xw (rotate (χ.ω.compose χ.D)) ((k₁ * p + x : ℕ) : ℤ) - (if x = (w - tp).toNat then 1 else 0) := by
    intro x hx
    rw [(hwl x (by omega)).1, (hpin0 x hx).1]
    have e : ((x : ℤ) = w - tp) ↔ x = (w - tp).toNat := by omega
    simp only [e]
  have hY0 : ∀ x : ℕ, x < w + 1 → Yw (rotate (χ.ω.compose χ.D)) (x : ℤ) =
      Yw (rotate (χ.ω.compose χ.D)) ((k₁ * p + x : ℕ) : ℤ) := by
    intro x hx
    rw [(hwl x (by omega)).2, (hpin0 x hx).2]
  have hc0 : (⟨0, by omega⟩ : Fin (w + 1)) ∈ Set.range c := by
    refine (hC _).mpr ((proper_col_mem_iff_Yw (rotate (χ.ω.compose χ.D)) hFr hTop'
      (p := k₁ * p + 0) (by have := Nat.mul_pos hk₁ hp0; omega) (by have := hfit k₁ hk₁M; omega)
      (by have := hfit k₁ hk₁M; omega)).mpr ?_)
    have := (hwl 0 (by omega)).2
    simp only [Nat.add_zero] at this ⊢
    rw [this, Nat.cast_zero, Yw_zero]
  obtain ⟨c₀, hc₀⟩ := hc0
  have hc₀v : (c c₀).val = 0 := by rw [hc₀]
  obtain ⟨lam, hlam, hcr⟩ := window_creation_column' (rotate (χ.ω.compose χ.D)) hFr hTop'
    (t₁ := k₁ * p) (w := w) (Nat.mul_pos hk₁ hp0) (hfit k₁ hk₁M) r c V iAB hR hC t c₀ ht hc₀v
    hX0 hY0
  have hlam0 : lam ≠ 0 := fun h => by rw [h, mul_zero] at hlam; exact zero_ne_one hlam
  have hcreate : ∃ κ : CohField, (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => κ * wholeCreationCoefficients
        (cellProfile (rotate (χ.ω.compose χ.D))).2
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top x.val := by
    refine ⟨(V bot t * lam)⁻¹, ?_⟩
    funext b
    have := congrFun hcr b
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · field_simp
    · simp
  refine ⟨hg, S, r, c, V, t, bot, ht, hb', hne, hcreate, ?_, ?_⟩
  · rw [show oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p w k₁ =
        (emptyRibbonPhysicalQ (rotate (χ.ω.compose χ.D)) hTop').submatrix
          (strideWindow (hfit k₁ hk₁M)) (strideWindow (hfit k₁ hk₁M)) from
        dite_eq_left (hfit k₁ hk₁M)]
    exact h1
  · rw [show oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p w k₀ =
        (emptyRibbonPhysicalQ (rotate (χ.ω.compose χ.D)) hTop').submatrix
          (strideWindow (hfit k₀ hk₀M)) (strideWindow (hfit k₀ hk₀M)) from
        dite_eq_left (hfit k₀ hk₀M)]
    exact h0

end SkewRestorationBash
