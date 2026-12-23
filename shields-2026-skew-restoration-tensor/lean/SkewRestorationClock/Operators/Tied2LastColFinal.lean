/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2LastColFinal.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2LastCol
import SkewRestorationClock.Operators.Tied2SigS
import SkewRestorationClock.Operators.Tied2SigStart
import SkewRestorationClock.Operators.Tied2Oriented

/-!
# `UniqueLastColumn` from the largest signature occurring once

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:lower-entry`): "For distinct top signatures \(D e_w\) indeed starts at \(c\) by the
reflected first signatures at the opposite index."  The `(0, d)` entry of `D = B^+ - B^-` is the difference
of the first-row entries of the two mate readings, whose pair is that of the two source readings
(`d0_entry_ne_of_distinct`); it is nonzero when the two source entries differ (`hFne_of_cases`), which
`LargestOnce` gives for one read with a signature of span `d` (the other read has entry `0` there) as well as
for two distinct corners.  The last column follows by the star duality (`uniqueLastColumn_chart`).

* `readSig_of_entry_ne`: a nonzero first-row entry of a cut window block is below a signature span.
* `incl_all_of_data_nolast`: `incl_all_of_data` without the input `UniqueLastColumn`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem readSig_of_entry_ne {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) :
    ∀ y : Fin (w + 1), 0 < (y : ℕ) → blk L a a (w + 1) 0 y ≠ 0 →
      ∃ σ, (y : ℕ) ≤ σ ∧ σ ≤ w ∧ ReadSig L a σ := by
  classical
  intro y hy hne
  have hne0 : ext L a (a + y) ≠ 0 := by simpa [blk] using hne
  have hlt : a < m + 1 ∧ a + y < m + 1 := by
    by_contra h
    exact hne0 (by unfold ext; rw [dif_neg h])
  have hne' : L ⟨a, hlt.1⟩ ⟨a + y, hlt.2⟩ ≠ 0 := by
    have := ext_fin L ⟨a, hlt.1⟩ ⟨a + y, hlt.2⟩
    rw [← this]; exact hne0
  obtain ⟨hi, hj, hsame⟩ := entry_ne_zero_same_comp hL e (i := ⟨a, hlt.1⟩) (j := ⟨a + y, hlt.2⟩)
    (by simp [Fin.le_def]) hne'
  set c0 : C := ⟨⟨a, hlt.1⟩, hi⟩ with hc0
  set c1 : C := e.symm ⟨⟨a + y, hlt.2⟩, hj⟩ with hc1
  have hb1 := balanced_of_isCut he hweak hL hca
  have hb2 := balanced_of_isCut he hweak hL hcaw
  have hc1row : ((e c1 : Fin (m + 1)) : ℕ) = a + y := by
    rw [hc1, Equiv.apply_symm_apply]
  have hst : IsStart e c0 := fun c hcc => hb1 c hcc
  have hpos : Nonempty (PosBlock e (compIdx e c0)) := by
    rcases block_cases e he hweak (compIdx e c0) ⟨c0, rfl⟩ with ⟨c₀, hk, hone, hee⟩ | hP
    · exfalso
      have h0 : c0 = c₀ := hone c0 rfl
      have h1 : c1 = c₀ := hone c1 hsame.symm
      have : c0 = c1 := h0.trans h1.symm
      have hrow : ((e c0 : Fin (m + 1)) : ℕ) = a + y := by rw [this]; exact hc1row
      have hcol : ((e c0 : Fin (m + 1)) : ℕ) = a := by
        have := hee
        rw [← h0] at this
        simpa [hc0] using this
      omega
    · exact hP
  obtain ⟨P⟩ := hpos
  have hopen : ((P.openC : Fin (m + 1)) : ℕ) = a := by
    have h1 : ((P.openC : Fin (m + 1)) : ℕ) ≤ a := by
      obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c0, rfl⟩
      have := P.φ.monotone (Fin.zero_le i)
      rw [hi'] at this
      have h2 : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((c0 : Fin (m + 1)) : ℕ) := this
      simpa [hc0] using h2
    by_contra hna
    have h2 : ((P.openC : Fin (m + 1)) : ℕ) < a := by omega
    have := compIdx_lt_of_cut (e := e) hb1 h2 (c₀ := c0) (by simp [hc0])
    have h3 : compIdx e P.openC = compIdx e c0 := (P.φ 0).2
    omega
  have hcl : compIdx e P.closeC = compIdx e c0 := (P.φ (Fin.last P.n)).2
  have hge : a + y ≤ ((e P.closeC : Fin (m + 1)) : ℕ) := by
    obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c1, hsame.symm⟩
    have h1 : ((c1 : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) := by
      have := P.φ.monotone (Fin.le_last i)
      rw [hi'] at this
      exact this
    rcases lt_or_eq_of_le h1 with h | h
    · have := he c1 P.closeC h
      omega
    · have : c1 = P.closeC := Subtype.ext (Fin.ext h)
      rw [← this]; omega
  have hcc : ((P.closeC : Fin (m + 1)) : ℕ) < a + (w + 1) := by
    by_contra hnn
    have := compIdx_lt_of_cut (e := e) hb2 (c := c0) (by simp [hc0]) (c₀ := P.closeC) (by omega)
    omega
  have hle : ((e P.closeC : Fin (m + 1)) : ℕ) < a + (w + 1) := hb2 P.closeC hcc
  have hq : ((c0 : Fin (m + 1)) : ℕ) = a := by simp [hc0]
  obtain ⟨-, hsig⟩ := readSig_of_block he hweak hL c0 hq hst P
    (d := ((e P.closeC : Fin (m + 1)) : ℕ) - a) (by omega)
  exact ⟨((e P.closeC : Fin (m + 1)) : ℕ) - a, by omega, by omega, hsig⟩


/-- **The `(0, d)` entries of the two source reads differ.** -/
theorem hFne_of_cases {m a w d : ℕ} {C I C' I' : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) (hca' : IsCut L' a) (hcaw' : IsCut L' (a + (w + 1)))
    (hd0 : 0 < d) (hdw : d ≤ w) (hcar : ReadSig L a d ∨ ReadSig L' a d)
    (hmax : ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d' ∧ ¬ ReadSig L' a d')
    (hnot : ¬ (ReadSig L a d ∧ ReadSig L' a d ∧
      blk L a a (d + 1) 0 (Fin.last d) = blk L' a a (d + 1) 0 (Fin.last d))) :
    blk L a a (w + 1) 0 ⟨d, by omega⟩ ≠ blk L' a a (w + 1) 0 ⟨d, by omega⟩ := by
  have ent : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      blk X a a (d + 1) 0 (Fin.last d) = blk X a a (w + 1) 0 ⟨d, by omega⟩ := by
    intro X; simp [blk, Fin.last]
  have zero_of : ∀ {X : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C₀ I₀ : Finset (Fin (m + 1))}
      {e₀ : C₀ ≃ I₀}, (∀ c d : C₀, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
        ((e₀ c : Fin (m + 1)) : ℕ) < ((e₀ d : Fin (m + 1)) : ℕ)) →
      (∀ c : C₀, ((c : Fin (m + 1)) : ℕ) ≤ ((e₀ c : Fin (m + 1)) : ℕ)) →
      IsPaddedInverse (mulMat m jtSeries) X C₀ I₀ → IsCut X a → IsCut X (a + (w + 1)) →
      (∀ d', d < d' → d' ≤ w → ¬ ReadSig X a d') → ¬ ReadSig X a d →
      blk X a a (w + 1) 0 ⟨d, by omega⟩ = 0 := by
    intro X C₀ I₀ e₀ he₀ hw₀ hX c1 c2 hm hn
    by_contra hne
    obtain ⟨σ, hσ1, hσ2, hσ3⟩ := readSig_of_entry_ne he₀ hw₀ hX c1 c2 ⟨d, by omega⟩ hd0 hne
    rcases lt_or_eq_of_le (show d ≤ σ from hσ1) with h | h
    · exact hm σ h hσ2 hσ3
    · subst h; exact hn hσ3
  by_cases h1 : ReadSig L a d <;> by_cases h2 : ReadSig L' a d
  · intro h
    exact hnot ⟨h1, h2, by rw [ent, ent]; exact h⟩
  · have e2 := zero_of he' hweak' hL' hca' hcaw' (fun d' hd hd' => (hmax d' hd hd').2) h2
    rw [e2]
    have := h1.2
    rw [ent] at this
    exact this
  · have e1 := zero_of he hweak hL hca hcaw (fun d' hd hd' => (hmax d' hd hd').1) h1
    rw [e1]
    have := h2.2
    rw [ent] at this
    exact fun h => this h.symm
  · rcases hcar with h | h
    · exact absurd h h1
    · exact absurd h h2

/-- **`incl_all_of_data` without `UniqueLastColumn`**, from the distinctness of the source entries
at the largest span. -/
theorem incl_all_of_data_nolast {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    {s : Lambda} {d : ℕ} (hprime : Prime s) (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hFne : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩ ≠
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (χ.ω.width + 1) 0 ⟨d, by omega⟩)
    (hor : t * p ∉ startsColor eF s) :
    (χ.ω.width - d ∈ startsColor eH s →
      (∀ t', 1 ≤ t' → t' < span χ.D → ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s s →
        ∀ l, l ≤ χ.ω.width →
          startInd (startsColor eH E.s) p t' l = startInd (startsColor eH E.s) p 0 l) →
      ∀ t', 1 ≤ t' → t' < span χ.D →
        ∀ hws : t' * p + (χ.ω.width + 1) ≤ Prof.span PF + 1,
          Incl χ.ω.width (t' * p) (by omega) hws CH IH ∧
            Incl χ.ω.width (t' * p) (by omega) hws (IH.map Fin.revPerm.toEmbedding)
              (CH.map Fin.revPerm.toEmbedding)) := by
  intro hown hoth
  obtain ⟨-, hrowS, -⟩ := unique_end_loss_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF
    hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0
  have hlast := uniqueLastColumn_chart hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
    ht1 ht hd0 hdw hrowS hFne
  exact incl_all_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht
    hprime hd0 hdw hCS hmax hsrc0 hor hown hoth hlast

end SkewRestorationClock.Operators
