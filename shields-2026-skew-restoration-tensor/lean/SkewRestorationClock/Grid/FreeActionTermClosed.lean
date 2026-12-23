/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermClosed.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermEnds

/-!
# `lem:free-action` for the strip setting with source ends of either kind: the closed form

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "two source ends may belong to an internal link", the terminal ends
included.

`free_action_final_strip_closed_tm` is `free_action_final_strip_closed_er` with the left end `EL`,
the right end `ER` and the child `EY` all of the kind `EndData p a ⊕ TermData fpr p a`: the static
facts of each come from `childStrip`, the half-turn phases from `childStrip_rotate`; the log
derivatives of the three signals on the head are required modulo the prime, and the `Dir`
predicates of the three on the test vectors are one named input `hY`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

variable {p a : ℕ} {fpr : Lambda}

/-- **The directions of `lem:free-action` with source ends of either kind, on letter-free test
vectors.** -/
theorem hdir_of_variation_tm {S : ℕ+} {m mv : ℕ} (hf : Prime fpr) (hmv : m ≤ mv)
    (EL EY ER : EndData p a ⊕ TermData fpr p a) {W : LambdaField⟦X⟧}
    (hD : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
          (lamVec x)))
    (hY : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D mv jtSeries
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
            (lamVec x)) →
        (childOf hf EL).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
            (lamVec x)) ∧
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
            (lamVec x)) ∧
        (childOf hf ER).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL))) W (childω EL).width a p
            (lamVec x))) :
    ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ (childOf hf EL).Dir D f ∧
          (childOf hf EY).Dir D f ∧ (childOf hf ER).Dir D f := by
  intro x hLF hx
  obtain ⟨D, hdir⟩ := hD x hLF hx
  have hvar := hdir.2.2.1
  obtain ⟨h1, h2, h3⟩ := hY x hLF hx D hvar
  exact ⟨D, _, direction_mono hdir hmv, h1, h2, h3⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **`lem:free-action` for the strip setting with source ends of either kind.** -/
theorem free_action_final_strip_closed_tm {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) {m mv : ℕ} (hmv : m ≤ mv) (EL EY ER : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = (childω EL).width)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hR : (childω ER).width = (childω EL).width)
    (hsum : castMat ((childOf_n hf EY).symm.trans hK)
        (neutralHeadTurn (childω EY) (childA EY) p 0) +
      castMat ((childOf_n hf EY).symm.trans hK) (neutralHead (childω EY) (childA EY) p 0) =
      neutralHead (childω EL) (childA EL) p 0 +
        castMat hR (neutralHead (childω ER) (childA ER) p 0))
    (hw : a * p + ((childω EL).width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (c1 : IsCut LH (a * p))
    (cH : IsCut LH (a * p + ((childω EL).width + 1)))
    (haS : a * p ≤ (S : ℕ))
    (hLowL : LowEnds CH IH (childω EL) p (childR EL))
    (hLowK : LowEnds CH IH (childω EY).rotate p (rotate (childR EY)))
    (hloc : LocSeries fpr (a * p + (childω EL).width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf EL).U ∧
      LocSeries fpr (a * p + (childω EL).width) (childOf hf ER).U)
    (hnb : SmallSeries fpr (a * p + (childω EL).width)
      (unitU m LH jtSeries * (childOf hf EY).U - (childOf hf EL).U * (childOf hf ER).U))
    (hD : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
          (lamVec x)))
    (hY : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D mv jtSeries
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
            (lamVec x)) →
        (childOf hf EL).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
            (lamVec x)) ∧
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
            (lamVec x)) ∧
        (childOf hf ER).Dir D
          (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (childω EL).width a p
            (lamVec x))) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram (childω EL).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((childω EL).width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR, hRrowR, ha1R, haNR⟩ := childStrip ER
  obtain ⟨s', t', hph'L⟩ := childStrip_rotate EL
  have hwK : (childω EY).width = (childω EL).width := (childOf_n hf EY).symm.trans hK
  have hwm : (childω EL).width ≤ m := by omega
  have hU : constantCoeff (unitU m LH jtSeries) = 1 := unitU_const hLH h0H
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hLH) h0H'
  have hW0 : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWL := W_low_eq_of_lowEnds hLH h0H lH hωL hpL hf2L hRL hwm hLowL
  have hWK0 := W_low_eq_of_lowEnds hLH h0H lH (MarkedInner.isLegal_rotate hωK)
    ((MarkedInner.period_rotate _).trans hpK) hf2K (SkewGluing.isConnectedSkew_rotate hRK)
    (by rw [MarkedInner.width_rotate]; omega) hLowK
  have hWK : ∀ n ≤ (childω EL).width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))) := fun n hn => by
    have := hWK0 n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (childω EY),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  set W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries with hWdef
  have hGu := isUnit_det_gram (w := (childω EL).width) hW0
  have hGs := gram_symm (w := (childω EL).width) W
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hwK (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
  have cA' := initialCap_strip hωL hpL hf2L hphL hAL hRL hspL hRrowL ha1L haNL
  have cB' := initialCap_castMat hR
    (initialCap_strip hωR hpR hf2R hphR hAR hRR hspR hRrowR ha1R haNR)
  obtain ⟨cTurn, cInit⟩ := capIdentification_strip_pair hωK hpK hf2K hphK hAK hRK hspK hRrowK
    ha1K (a := a) (k := NK - a) (by omega) (by omega)
  have cB := initialCap_castMat hwK cInit.1
  have eA : adj (Operators.gram (childω EL).width W) (castMat hK (childOf hf EY).Bm) =
      castMat hwK (neutralHeadTurn (childω EY) (childR EY) p (NK - a)) := by
    rw [hBm, ← castMat_adj_gram hwK hWK, ← neutralHeadTurn_eq_adj hωK hpK hf2K hRK hspK hRrowK
      (a := a) (k := NK - a) (by omega) ha1K (by omega)]
  have cA : InitialCap (castMat hwK (neutralHeadTurn (childω EY) (childA EY) p 0))
      (adj (Operators.gram (childω EL).width W) (castMat hK (childOf hf EY).Bm)) := by
    rw [eA]; exact initialCap_castMat hwK cTurn
  have hBA' : castMat hR (neutralHead (childω ER) (childR ER) p a) =
      adj (Operators.gram (childω EL).width W) (neutralHead (childω EL) (childR EL) p a) := by
    have key : ∀ (ω₂ : MarkedInner) (R₂ : Diagram) (h1 : ω₂ = (childω EL).rotate)
        (h2 : R₂ = rotate (childR EL)) (h : ω₂.width = (childω EL).width),
        castMat h (neutralHead ω₂ R₂ p a) =
        adj (Operators.gram (childω EL).width
          (jtSeries * gammaPair ((childω EL).compose (childR EL))))
          (neutralHead (childω EL) (childR EL) p a) := by
      intro ω₂ R₂ h1 h2 h
      subst h1; subst h2
      exact neutralHead_rotate_adj hωL hpL hf2L hph'L hRL hspL hRrowL
        (a := a) (k := NL - a) (by omega) ha1L (by omega)
    refine (key _ _ hERω hERR hR).trans ?_
    rw [Strip.gram_congr (fun n hn => (hWL n hn).symm)]
  have hBA : castMat hK (childOf hf EY).Bm =
      adj (Operators.gram (childω EL).width W)
        (adj (Operators.gram (childω EL).width W) (castMat hK (childOf hf EY).Bm)) :=
    (adj_adj hGu hGs _).symm
  have cB2 : InitialCap (castMat hwK (neutralHead (childω EY) (childA EY) p 0))
      (castMat hK (childOf hf EY).Bm) := by
    rw [hBm]; exact cB
  obtain ⟨α, hα⟩ := two_frames_of_caps hW0
    (adj (Operators.gram (childω EL).width W) (castMat hK (childOf hf EY).Bm)) _ _ _ _ _ _ _ hBA
    hBA' hsum cA cB2 cA' cB'
  have hpS : p ≤ (S : ℕ) := le_trans (Nat.le_mul_of_pos_left p ha1L) haS
  have hρ := rho_ratio_strip_letterFree hωL hpL hf2L hRL hpS hWL
  have hw0 := width_lt_of_legal hωL hpL
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1L
  have hR' : (childOf hf ER).n = (childω EL).width := (childOf_n hf ER).trans hR
  have hBL : castMat (childOf_n hf EL) (childOf hf EL).Bm =
      neutralHead (childω EL) (childR EL) p a := childOf_Bm hf EL
  have hBR : castMat hR' (childOf hf ER).Bm =
      castMat hR (neutralHead (childω ER) (childR ER) p a) := by
    rw [← childOf_Bm hf ER, castMat_castMat]
  have hfree : ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 → ∀ j : Fin ((childω EL).width + 1),
      LetterFree S ((castMat (childOf_n hf EL) (childOf hf EL).Bm *ᵥ lamVec x) j +
        (castMat hR' (childOf hf ER).Bm *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((childω EL).width + 1) *ᵥ
          lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j) := by
    intro x hLF _ j
    rw [hBL, hBR]
    have hxl : ∀ i, LetterFree S (lamVec x i) := letterFree_lamVec hLF
    have m1 : ∀ i j, LetterFree S (neutralHead (childω EL) (childR EL) p a i j) :=
      neutralHead_letterFree hωL hpL hf2L hRL hspL hRrowL ha1L haNL haS
    have m2 : ∀ i j, LetterFree S
        (castMat hR (neutralHead (childω ER) (childR ER) p a) i j) :=
      castMat_letterFree hR (neutralHead_letterFree hωR hpR hf2R hRR hspR hRrowR ha1R haNR haS)
    have m3 : ∀ i j, LetterFree S
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((childω EL).width + 1) i j) :=
      fun i j => Cell.blk_projOp_letterFree (S := S) (a := a * p) (w := (childω EL).width)
        (p := a * p) (by omega) haS hLH h0H (by omega) (by omega)
        (bal_of_isCut_padded hLH c1) (by omega) c1 cH i j
    have m4 : ∀ i j, LetterFree S (castMat hK (childOf hf EY).Bm i j) := by
      rw [hBm]
      exact castMat_letterFree hwK (neutralHead_letterFree hωK hpK hf2K hRK hspK hRrowK ha1K haNK
        haS)
    exact Cell.LetterFree.sub (Cell.LetterFree.sub (LetterFree.add (Cell.LetterFree.mulVec m1 hxl j)
      (Cell.LetterFree.mulVec m2 hxl j)) (Cell.LetterFree.mulVec m3 hxl j))
      (Cell.LetterFree.mulVec m4 hxl j)
  refine free_action_of_child_lf_tm hf hfe hc hcS hr (childOf hf EL) (childOf hf EY)
    (childOf hf ER) (childOf_n hf EL) hK hR' hw hW0 hρ hLH h0H lH cH
    (constantCoeff_childU hf EY) (constantCoeff_childU hf EL) (constantCoeff_childU hf ER) hloc hnb
    _ α ?_ (hdir_of_variation_tm hf hmv EL EY ER hD hY) hfree
  rw [hBL, hBR]
  exact hα

end SkewRestorationClock.Grid
