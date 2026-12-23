/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedReturnWordsLive
import SkewRestorationBash.Exit.MixedAllLiveReturn

/-!
# The marked return of the all-live mixed (c) mate from its literal native data

When every head is live, the pole of the live component `U` (the mark) fixes both actual caps and the
literal flags of every occurrence of `U` (`subsec:two-mixed-tails-e50`, `rs:two-mixed-tails`): the
deficient cap is `U` with column zero and one row `s'` removed, the opposite cap has all rows and one
positive column inserted, and every interior head of the case-(d) read is `U`.
`MixedAllLiveNative` states that conclusion as the words of one reading `R` of the mate at the initial
window, at every interior window and in the cap of the half-turn, and
`mixed_all_live_return_of_native` turns it into the data of the marked return gate
(`mixed_gate_of_flags_live`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- **The literal native data of the all-live mate.**  The same as `MixedLiveNative` for a source
whose interior bits are all live: for some reading `R` of the mate, flags `(XU, YU)` of a mark (the live
component of the mate itself, not necessarily the mark of the source) and contacts `t' < s'`, the words
of `R` at every interior window are the reflected flags `(YU, XU)`, those at the initial window are
the reflected column flags with the actual initial cap, and those of the half-turn in its cap window
are the deleting cap `(Xc.erase t', YU.erase 0)` with the candidate zero
`Xc = insert t' (XU.erase s')`. -/
def MixedAllLiveNative : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (_hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (_hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
    ∃ (turn : Bool) (XU YU : Finset ℤ) (t' s' : ℤ) (Cd : Finset ℤ),
      s' ∈ XU ∧ t' ∉ XU ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ 0 ≤ t' ∧
      MixedMarkedFlagProfile (XU) (YU) χ.ω.width ∧
      ((s' = (χ.ω.width : ℤ) ∧
          Cd = mixedReflectFlags χ.ω.width (insert t' ((XU).erase s'))) ∨
        (s' < (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) ∈ insert t' ((XU).erase s') ∧
          Cd = insert ((χ.ω.width : ℤ) - s')
            ((mixedReflectFlags χ.ω.width (insert t' ((XU).erase s'))).erase 0))) ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ∀ x : ℕ, x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (YU)) ∧
          (Yw (mixedCalibratedRead H turn) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (XU))) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags χ.ω.width (YU)) ∧
          (Yw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        (Xw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (insert t' ((XU).erase s')).erase t') ∧
          (Yw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (YU).erase 0))

/-- **The marked return on the all-live shape from the literal native data.** -/
theorem mixed_all_live_return_of_native (hN : MixedAllLiveNative) :
    MixedShapeReturn MixedAllLiveShape := by
  classical
  intro F H χ hχ hH hs hI hmix hshape
  obtain ⟨hc, hM3, hAL⟩ := hshape
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hNH : span H = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).symm.trans hNF
  obtain ⟨hM, hw, hwp, hFspan, hHspan, -⟩ := ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  obtain ⟨turn, XU, YU, t', s', Cd, hs'U, ht'U, hts, hs'w, ht'0, hProf, hcap, hpin, hinit, hcapc⟩ :=
    hN hχ₀ hmix.1 hc hI hph hF₀ hNF hH hEq₀ hNH hAL hM3
  set U := XU with hUdef
  set Xc := insert t' (U.erase s') with hXc
  have hnot : t' ∉ U.erase s' := fun h => ht'U (Finset.mem_of_mem_erase h)
  have hmark : insert s' (Xc.erase t') = U := by
    rw [hXc, Finset.erase_insert hnot]; exact Finset.insert_erase hs'U
  have hRc : IsConnectedSkew (mixedCalibratedRead H turn) := by
    cases turn
    · simpa [mixedCalibratedRead] using hH
    · simpa [mixedCalibratedRead] using isConnectedSkew_rotate hH
  have hRN : span (mixedCalibratedRead H turn) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    cases turn
    · simpa [mixedCalibratedRead] using hHspan
    · simpa [mixedCalibratedRead, span_rotate] using hHspan
  obtain ⟨s'', t'', X', Y', h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_flags_live hRc
    (fun _ => true) hRN (Xc := Xc) (Yc := YU) (Cd := Cd) (t' := t') (s' := s')
    (Finset.mem_insert_self _ _)
    (by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact (Finset.notMem_erase s' U) h)
    hts hs'w ht'0 (by rw [hmark]; exact hProf) hcap
    (fun j hj hjM x hx => by
      have := hpin j hj hjM x hx
      refine ⟨this.1, ?_⟩
      simp only [↓reduceIte, hmark]
      exact this.2)
    hinit hcapc
  exact ⟨turn, s'', t'', X', Y', fun _ => true, h1, h2, h3, h4, h5, h6, h7⟩

end SkewRestorationBash
