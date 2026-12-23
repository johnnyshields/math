/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionClosedEr.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionClosedLf
import SkewRestorationClock.Grid.FreeActionSumsEr

/-!
# `lem:free-action` for the strip setting with independent source ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "The two source ends give `-(A' + B') v` on this shifted head.  ... two source
ends may belong to an internal link."

`free_action_final_strip_closed_er` is `free_action_final_strip_closed_lf` with the right end `ER` an
arbitrary `EndData` over the half-turned mark and row outer of the left end (`hERω`, `hERR`): its
outer `ER.A` is unrelated to that of the left end.  The equality of the spans and of the Schur
functions of the child and the left source end (`hm`, `hS`) and the coarse board `hLc'` of the
half-turned outer are not inputs; the common initial sums `hsum` are (`hsum_unequal`
proves them from the end windows of the three boards).  `EndData.Dir_of_rotate` and
`hdir_of_variation_er` replace `EndData.Dir_turn` and `hdir_of_variation_lf`: `EndData.Dir` does
not involve the outer `A`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries Matrix

/-- **The strip hypotheses of a right end over the half-turned inner and row outer.** -/
theorem EndData.Dir_of_rotate {p a : ℕ} (E ER : EndData p a) (hω : ER.ω = E.ω.rotate)
    (hR : ER.R = rotate E.R) {D : DerOn LambdaField} {f : LambdaField⟦X⟧} (h : E.Dir D f) :
    ER.Dir D f := by
  obtain ⟨b, ρ, h1, h2, h3, hv, hΓ⟩ := h
  have hS := E.hω.isConnectedSkew_compose E.hR
  have e : ER.ω.compose ER.R = rotate (E.ω.compose E.R) := by
    rw [hω, hR]; exact MarkedInner.rotate_compose E.hR.2.1 E.ω
  have hN : ER.N = E.N := by
    have h1 := ER.hspR
    rw [hR, SkewGluing.span_rotate, E.hspR] at h1
    exact h1.symm
  have hspan : Prof.span (cellProfile (ER.ω.compose ER.R)).2 =
      Prof.span (cellProfile (E.ω.compose E.R)).2 := by
    rw [e, span_bd (SkewGluing.isConnectedSkew_rotate hS), SkewGluing.span_rotate, span_bd hS]
  have hwid : ER.ω.width = E.ω.width := by rw [hω]; exact MarkedInner.width_rotate E.ω
  refine ⟨b, ρ, fun n hn => h1 n (by rw [← hwid]; exact hn), by rw [hwid]; exact h2, h3, ?_, ?_⟩
  · rw [hspan]; exact hv
  · intro n hn
    have hn' : n < E.N * p + E.ω.width := by
      have : n < ER.N * p + ER.ω.width := hn
      rw [hwid, hN] at this; exact this
    rw [e, gammaPair_rotate hS]
    exact hΓ n hn'

/-- **The directions of `lem:free-action` with an independent right end, on letter-free test
vectors.** -/
theorem hdir_of_variation_er {S : ℕ+} {p : ℕ} {fpr : Lambda} {a m : ℕ} (hf : Prime fpr)
    (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a) (ER : EndData p a)
    (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R) {W : LambdaField⟦X⟧}
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x))) :
    ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ ER.Dir D f := by
  intro x hLF hx
  obtain ⟨D, hdir⟩ := hD x hLF hx
  have hvar := hdir.2.2.1
  have hEL := endDir_fcirc EL (lamVec x) hx (isVariation_mono hvar hspan)
  exact ⟨D, _, hdir, hEL, hY x hLF hx D hvar, EndData.Dir_of_rotate EL ER hERω hERR hEL⟩

/-- **`lem:free-action` for the strip setting with independent source ends.** -/
theorem free_action_final_strip_closed_er {p a : ℕ} {fpr : Lambda} {S : ℕ+} {c r : Lambda}
    (hf : Prime fpr) (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) {m : ℕ} (EL : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width)
    (ER : EndData p a) (hERω : ER.ω = EL.ω.rotate) (hERR : ER.R = rotate EL.R)
    (hR : ER.ω.width = EL.ω.width)
    (hsum : castMat ((childOf_n hf EY).symm.trans hK)
        (neutralHeadTurn (childω EY) (childA EY) p 0) +
      castMat ((childOf_n hf EY).symm.trans hK) (neutralHead (childω EY) (childA EY) p 0) =
      neutralHead EL.ω EL.A p 0 + castMat hR (neutralHead ER.ω ER.A p 0))
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (c1 : IsCut LH (a * p)) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (haS : a * p ≤ (S : ℕ))
    (hLowL : LowEnds CH IH EL.ω p EL.R)
    (hLowK : LowEnds CH IH (childω EY).rotate p (rotate (childR EY)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * ER.signal))
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
          (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
        lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R))
            (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) EL.ω.width a p
            (lamVec x))) :
    AgreesOnR0 (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)
      (adj (Operators.gram EL.ω.width
        (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
        (castMat hK (childOf hf EY).Bm))
      (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  obtain ⟨sK, tK, NK, hωK, hpK, hf2K, hphK, hAK, hRK, hspK, hRrowK, ha1K, haNK⟩ := childStrip EY
  have hwK : (childω EY).width = EL.ω.width := (childOf_n hf EY).symm.trans hK
  have hwm : EL.ω.width ≤ m := by omega
  have hU : constantCoeff (unitU m LH jtSeries) = 1 := unitU_const hLH h0H
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hLH) h0H'
  have hW0 : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']; simp
  have hWL := W_low_eq_of_lowEnds hLH h0H lH EL.hω EL.hp EL.hf2 EL.hR hwm hLowL
  have hWK0 := W_low_eq_of_lowEnds hLH h0H lH (MarkedInner.isLegal_rotate hωK)
    ((MarkedInner.period_rotate _).trans hpK) hf2K (SkewGluing.isConnectedSkew_rotate hRK)
    (by rw [MarkedInner.width_rotate]; omega) hLowK
  have hWK : ∀ n ≤ EL.ω.width,
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
        coeff n (jtSeries * gammaPair ((childω EY).compose (childR EY))) := fun n hn => by
    have := hWK0 n (by rw [MarkedInner.width_rotate, hwK]; exact hn)
    rwa [MarkedInner.rotate_compose hRK.2.1 (childω EY),
      gammaPair_rotate (hωK.isConnectedSkew_compose hRK)] at this
  set W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries with hWdef
  have hGu := isUnit_det_gram (w := EL.ω.width) hW0
  have hGs := gram_symm (w := EL.ω.width) W
  have hBm : castMat hK (childOf hf EY).Bm =
      castMat hwK (neutralHead (childω EY) (childR EY) p a) := by
    rw [← childOf_Bm hf EY, castMat_castMat]
  have haNL : a < EL.N := by have := EL.haM; have := EL.hMN; omega
  have cA' := initialCap_strip EL.hω EL.hp EL.hf2 EL.hph EL.hA EL.hR EL.hspR EL.hRrow EL.ha haNL
  have haNR : a < ER.N := by
    have := ER.haM; have := ER.hMN; omega
  have cB' := initialCap_castMat hR
    (initialCap_strip ER.hω ER.hp ER.hf2 ER.hph
      ER.hA ER.hR ER.hspR ER.hRrow
      ER.ha haNR)
  obtain ⟨cTurn, cInit⟩ := capIdentification_strip_pair hωK hpK hf2K hphK hAK hRK hspK hRrowK
    ha1K (a := a) (k := NK - a) (by omega) (by omega)
  have cB := initialCap_castMat hwK cInit.1
  have eA : adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm) =
      castMat hwK (neutralHeadTurn (childω EY) (childR EY) p (NK - a)) := by
    rw [hBm, ← castMat_adj_gram hwK hWK, ← neutralHeadTurn_eq_adj hωK hpK hf2K hRK hspK hRrowK
      (a := a) (k := NK - a) (by omega) ha1K (by omega)]
  have cA : InitialCap (castMat hwK (neutralHeadTurn (childω EY) (childA EY) p 0))
      (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) := by
    rw [eA]; exact initialCap_castMat hwK cTurn
  have hBA' : castMat hR (neutralHead ER.ω ER.R p a) =
      adj (Operators.gram EL.ω.width W) (neutralHead EL.ω EL.R p a) := by
    have key : ∀ (ω₂ : MarkedInner) (R₂ : Diagram) (h1 : ω₂ = EL.ω.rotate) (h2 : R₂ = rotate EL.R)
        (h : ω₂.width = EL.ω.width), castMat h (neutralHead ω₂ R₂ p a) =
        adj (Operators.gram EL.ω.width (jtSeries * gammaPair (EL.ω.compose EL.R)))
          (neutralHead EL.ω EL.R p a) := by
      intro ω₂ R₂ h1 h2 h
      subst h1; subst h2
      exact neutralHead_rotate_adj EL.hω EL.hp EL.hf2 EL.hph' EL.hR EL.hspR EL.hRrow
        (a := a) (k := EL.N - a) (by omega) EL.ha (by omega)
    refine (key _ _ hERω hERR hR).trans ?_
    rw [Strip.gram_congr (fun n hn => (hWL n hn).symm)]
  have hBA : castMat hK (childOf hf EY).Bm =
      adj (Operators.gram EL.ω.width W)
        (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) :=
    (adj_adj hGu hGs _).symm
  have cB2 : InitialCap (castMat hwK (neutralHead (childω EY) (childA EY) p 0))
      (castMat hK (childOf hf EY).Bm) := by
    rw [hBm]; exact cB
  obtain ⟨α, hα⟩ := two_frames_of_caps hW0
    (adj (Operators.gram EL.ω.width W) (castMat hK (childOf hf EY).Bm)) _ _ _ _ _ _ _ hBA hBA'
    hsum cA cB2 cA' cB'
  -- the letter-freeness of the four head vectors on the test vectors
  have hpS : p ≤ (S : ℕ) := le_trans (Nat.le_mul_of_pos_left p EL.ha) haS
  have hρ := rho_ratio_strip_letterFree EL.hω EL.hp EL.hf2 EL.hR hpS hWL
  have hw0 := width_lt_of_legal EL.hω EL.hp
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p EL.ha
  have hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 → ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j) := by
    intro x hLF _ j
    have hxl : ∀ i, LetterFree S (lamVec x i) := letterFree_lamVec hLF
    have m1 : ∀ i j, LetterFree S (neutralHead EL.ω EL.R p a i j) :=
      neutralHead_letterFree EL.hω EL.hp EL.hf2 EL.hR EL.hspR EL.hRrow EL.ha haNL haS
    have m2 : ∀ i j, LetterFree S
        (castMat hR (neutralHead ER.ω ER.R p a) i j) :=
      castMat_letterFree hR (neutralHead_letterFree ER.hω ER.hp
        ER.hf2 ER.hR ER.hspR ER.hRrow
        ER.ha haNR haS)
    have m3 : ∀ i j, LetterFree S
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) i j) :=
      fun i j => Cell.blk_projOp_letterFree (S := S) (a := a * p) (w := EL.ω.width)
        (p := a * p) (by omega) haS hLH h0H (by omega) (by omega)
        (bal_of_isCut_padded hLH c1) (by omega) c1 cH i j
    have m4 : ∀ i j, LetterFree S (castMat hK (childOf hf EY).Bm i j) := by
      rw [hBm]
      exact castMat_letterFree hwK (neutralHead_letterFree hωK hpK hf2K hRK hspK hRrowK ha1K haNK
        haS)
    exact Cell.LetterFree.sub (Cell.LetterFree.sub (LetterFree.add (Cell.LetterFree.mulVec m1 hxl j)
      (Cell.LetterFree.mulVec m2 hxl j)) (Cell.LetterFree.mulVec m3 hxl j))
      (Cell.LetterFree.mulVec m4 hxl j)
  exact free_action_of_child_lf hf hfe hc hcS hr EL ER (childOf hf EY) hK hR hw hW0 hρ
    hLH h0H lH cH (constantCoeff_childU hf EY) (constantCoeff_diagU _) (constantCoeff_diagU _) hloc
    hnb _ α hα (hdir_of_variation_er hf EL EY ER hERω hERR hspan hD hY) hfree

end SkewRestorationClock.Grid
