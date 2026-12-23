/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripEndClosed.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionStripEnd

/-!
# `lem:free-action` for the strip setting over `StripEnd`s: the closed form

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`): "two source ends may belong to an internal link", the terminal ends
included.

`free_action_final_strip_closed_se` is `free_action_final_strip_closed_er` with the left end `EL`,
the right end `ER` and the child `EY` all of the kind `StripEnd fpr p a`: the static
facts of each are fields of `StripEnd`; the log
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
theorem hdir_of_variation_se {S : ℕ+} {m mv : ℕ} (hf : Prime fpr) (hmv : m ≤ mv)
    (EL EY ER : StripEnd fpr p a) {W : LambdaField⟦X⟧}
    (hD : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width W ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R))) W (EL.ω).width a p
          (lamVec x)))
    (hY : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction fpr mv (a * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R))) W (EL.ω).width a p
            (lamVec x)) →
        EL.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R))) W (EL.ω).width a p
            (lamVec x)) ∧
        EY.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R))) W (EL.ω).width a p
            (lamVec x)) ∧
        ER.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R))) W (EL.ω).width a p
            (lamVec x))) :
    ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.C.Dir D f ∧
          EY.C.Dir D f ∧ ER.C.Dir D f := by
  intro x hLF hx
  obtain ⟨D, hdir⟩ := hD x hLF hx
  obtain ⟨h1, h2, h3⟩ := hY x hLF hx D hdir
  exact ⟨D, _, direction_mono hdir hmv, h1, h2, h3⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **`lem:free-action` for the strip setting with source ends of either kind.** -/
theorem free_action_final_strip_closed_se {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) {m mv : ℕ} (hmv : m ≤ mv) (EL EY ER : StripEnd fpr p a)
    (hK : EY.C.n = (EL.ω).width)
    (hERω : ER.ω = (EL.ω).rotate) (hERR : ER.R = rotate (EL.R))
    (hR : (ER.ω).width = (EL.ω).width)
    (hsum : castMat ((EY.hn).symm.trans hK)
        (neutralHeadTurn (EY.ω) (EY.A) p 0) +
      castMat ((EY.hn).symm.trans hK) (neutralHead (EY.ω) (EY.A) p 0) =
      neutralHead (EL.ω) (EL.A) p 0 +
        castMat hR (neutralHead (ER.ω) (ER.A) p 0))
    (hw : a * p + ((EL.ω).width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (c1 : IsCut LH (a * p))
    (cH : IsCut LH (a * p + ((EL.ω).width + 1)))
    (haS : a * p ≤ (S : ℕ))
    (hWL : ∀ n ≤ (EL.ω).width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((EL.ω).compose (EL.R))))
    (hLowK : LowEnds CH IH (EY.ω).rotate p (rotate (EY.R)))
    (hloc : LocSeries fpr (a * p + (EL.ω).width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + (EL.ω).width) EY.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) EL.C.U ∧
      LocSeries fpr (a * p + (EL.ω).width) ER.C.U)
    (hnb : SmallSeries fpr (a * p + (EL.ω).width)
      (unitU m LH jtSeries * EY.C.U - EL.C.U * ER.C.U))
    (hD : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr mv (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
          (lamVec x)))
    (hY : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        Direction fpr mv (a * p) (lamVec x) D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
            (lamVec x)) →
        EL.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
            (lamVec x)) ∧
        EY.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
            (lamVec x)) ∧
        ER.C.Dir D
          (fcirc (jtSeries * gammaPair ((EL.ω).compose (EL.R)))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) (EL.ω).width a p
            (lamVec x))) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram (EL.ω).width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK EY.C.Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((EL.ω).width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := EY.facts
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := EL.facts
  obtain ⟨sR, tR, NR, hωR, hpR, hf2R, hphR, hAR, hRR, hspR, hRrowR, ha1R, haNR⟩ := ER.facts
  obtain ⟨s', t', hph'L⟩ := EL.rotate_phases
  have hwK : (EY.ω).width = (EL.ω).width := (EY.hn).symm.trans hK
  have hwm : (EL.ω).width ≤ m := by omega
  have hU : constantCoeff (unitU m LH jtSeries) = 1 := unitU_const hLH h0H
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hLH) h0H'
  have hW0 : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWK0 := W_low_eq_of_lowEnds hLH h0H lH (MarkedInner.isLegal_rotate hωK)
    ((MarkedInner.period_rotate _).trans hpK) hf2K (SkewGluing.isConnectedSkew_rotate hRK)
    (by rw [MarkedInner.width_rotate]; omega) hLowK
  have hWK : ∀ n ≤ (EL.ω).width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((EY.ω).compose (EY.R))) := fun n hn => by
    have := hWK0 n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (EY.ω),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  set W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries with hWdef
  have hGu := isUnit_det_gram (w := (EL.ω).width) hW0
  have hGs := gram_symm (w := (EL.ω).width) W
  have hBm : castMat hK EY.C.Bm =
      castMat hwK (neutralHead (EY.ω) (EY.R) p a) := by
    rw [← EY.hBm, castMat_castMat]
  have cA' := initialCap_strip hωL hpL hf2L hphL hAL hRL hspL hRrowL ha1L haNL
  have cB' := initialCap_castMat hR
    (initialCap_strip hωR hpR hf2R hphR hAR hRR hspR hRrowR ha1R haNR)
  obtain ⟨cTurn, cInit⟩ := capIdentification_strip_pair hωK hpK hf2K hphK hAK hRK hspK hRrowK
    ha1K (a := a) (k := NK - a) (by omega) (by omega)
  have cB := initialCap_castMat hwK cInit.1
  have eA : adj (Operators.gram (EL.ω).width W) (castMat hK EY.C.Bm) =
      castMat hwK (neutralHeadTurn (EY.ω) (EY.R) p (NK - a)) := by
    rw [hBm, ← castMat_adj_gram hwK hWK, ← neutralHeadTurn_eq_adj hωK hpK hf2K hRK hspK hRrowK
      (a := a) (k := NK - a) (by omega) ha1K (by omega)]
  have cA : InitialCap (castMat hwK (neutralHeadTurn (EY.ω) (EY.A) p 0))
      (adj (Operators.gram (EL.ω).width W) (castMat hK EY.C.Bm)) := by
    rw [eA]; exact initialCap_castMat hwK cTurn
  have hBA' : castMat hR (neutralHead (ER.ω) (ER.R) p a) =
      adj (Operators.gram (EL.ω).width W) (neutralHead (EL.ω) (EL.R) p a) := by
    have key : ∀ (ω₂ : MarkedInner) (R₂ : Diagram) (h1 : ω₂ = (EL.ω).rotate)
        (h2 : R₂ = rotate (EL.R)) (h : ω₂.width = (EL.ω).width),
        castMat h (neutralHead ω₂ R₂ p a) =
        adj (Operators.gram (EL.ω).width
          (jtSeries * gammaPair ((EL.ω).compose (EL.R))))
          (neutralHead (EL.ω) (EL.R) p a) := by
      intro ω₂ R₂ h1 h2 h
      subst h1; subst h2
      exact neutralHead_rotate_adj hωL hpL hf2L hph'L hRL hspL hRrowL
        (a := a) (k := NL - a) (by omega) ha1L (by omega)
    refine (key _ _ hERω hERR hR).trans ?_
    rw [Strip.gram_congr (fun n hn => (hWL n hn).symm)]
  have hBA : castMat hK EY.C.Bm =
      adj (Operators.gram (EL.ω).width W)
        (adj (Operators.gram (EL.ω).width W) (castMat hK EY.C.Bm)) :=
    (adj_adj hGu hGs _).symm
  have cB2 : InitialCap (castMat hwK (neutralHead (EY.ω) (EY.A) p 0))
      (castMat hK EY.C.Bm) := by
    rw [hBm]; exact cB
  obtain ⟨α, hα⟩ := two_frames_of_caps hW0
    (adj (Operators.gram (EL.ω).width W) (castMat hK EY.C.Bm)) _ _ _ _ _ _ _ hBA
    hBA' hsum cA cB2 cA' cB'
  have hpS : p ≤ (S : ℕ) := le_trans (Nat.le_mul_of_pos_left p ha1L) haS
  have hρ := rho_ratio_strip_letterFree hωL hpL hf2L hRL hpS hWL
  have hw0 := width_lt_of_legal hωL hpL
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1L
  have hR' : ER.C.n = (EL.ω).width := (ER.hn).trans hR
  have hBL : castMat (EL.hn) EL.C.Bm =
      neutralHead (EL.ω) (EL.R) p a := EL.hBm
  have hBR : castMat hR' ER.C.Bm =
      castMat hR (neutralHead (ER.ω) (ER.R) p a) := by
    rw [← ER.hBm, castMat_castMat]
  have hfree : ∀ x : Fin ((EL.ω).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (EL.ω).width W ⬝ᵥ lamVec x = 0 → ∀ j : Fin ((EL.ω).width + 1),
      LetterFree S ((castMat (EL.hn) EL.C.Bm *ᵥ lamVec x) j +
        (castMat hR' ER.C.Bm *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((EL.ω).width + 1) *ᵥ
          lamVec x) j -
        (castMat hK EY.C.Bm *ᵥ lamVec x) j) := by
    intro x hLF _ j
    rw [hBL, hBR]
    have hxl : ∀ i, LetterFree S (lamVec x i) := letterFree_lamVec hLF
    have m1 : ∀ i j, LetterFree S (neutralHead (EL.ω) (EL.R) p a i j) :=
      neutralHead_letterFree hωL hpL hf2L hRL hspL hRrowL ha1L haNL haS
    have m2 : ∀ i j, LetterFree S
        (castMat hR (neutralHead (ER.ω) (ER.R) p a) i j) :=
      castMat_letterFree hR (neutralHead_letterFree hωR hpR hf2R hRR hspR hRrowR ha1R haNR haS)
    have m3 : ∀ i j, LetterFree S
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) ((EL.ω).width + 1) i j) :=
      fun i j => Cell.blk_projOp_letterFree (S := S) (a := a * p) (w := (EL.ω).width)
        (p := a * p) (by omega) haS hLH h0H (by omega) (by omega)
        (bal_of_isCut_padded hLH c1) (by omega) c1 cH i j
    have m4 : ∀ i j, LetterFree S (castMat hK EY.C.Bm i j) := by
      rw [hBm]
      exact castMat_letterFree hwK (neutralHead_letterFree hωK hpK hf2K hRK hspK hRrowK ha1K haNK
        haS)
    exact Cell.LetterFree.sub (Cell.LetterFree.sub (LetterFree.add (Cell.LetterFree.mulVec m1 hxl j)
      (Cell.LetterFree.mulVec m2 hxl j)) (Cell.LetterFree.mulVec m3 hxl j))
      (Cell.LetterFree.mulVec m4 hxl j)
  refine free_action_of_child_lf_tm hf hfe hc hcS hr EL.C EY.C
    ER.C (EL.hn) hK hR' hw hW0 hρ hLH h0H lH cH
    (EY.constantCoeff_U) (EL.constantCoeff_U) (ER.constantCoeff_U) hloc hnb
    _ α ?_ (hdir_of_variation_se hf hmv EL EY ER hD hY) hfree
  rw [hBL, hBR]
  exact hα

end SkewRestorationClock.Grid
