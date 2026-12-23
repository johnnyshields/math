/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.PairedBelow
import SkewRestorationClock.Operators.UpperWitnesses
import SkewRestorationClock.Ribbon.WeakHeight

/-!
# `lem:paired`, general reach: no component of span below `d` crosses the boundary

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "Suppose the paired sum of `P` or of `𝒦` vanishes at all
upper entries across the boundary of reach less than `d`, and components of span at least `d` in
either mate reading contribute zero at those entries.  Then no component of span less than `d`
crosses the boundary on the mate."

`Strip.crossing_below_of_sorted(_K)` conclude that the crossing entries vanish.  Here the
conclusion is the sentence's own: a component of the sorted pairing is *crossing* the boundary `i`
when some column of it lies before `i` and some row of it at or after `i`; its span is below `d` when
`¬ CompLarge`.  `comp_extreme_ne_zero`: the extreme entry of a component of `A L B` (columns first,
rows last, `A`, `B` lower triangular with unit diagonal) is the entry of `L`, which is nonzero for a
positive block (`inv_entry_ne_zero`); a crossing component of span below `d` therefore has a nonzero
crossing entry of reach below `d`.

* `no_crossing_below_of_sorted`, `no_crossing_below_of_sorted_K`: the sentence for `P` and for `𝒦`,
  with the hypotheses of `crossing_below_of_sorted(_K)` (the paired sum, the contribution of the
  components of span at least `d`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A component of the sorted pairing `e` *crosses the boundary `i`*: one of its columns is before
`i`, one of its rows is at or after `i`. -/
def CompCrosses (e : C ≃ I) (i : ℕ) (c : C) : Prop :=
  ∃ x y : C, compIdx e x = compIdx e c ∧ compIdx e y = compIdx e c ∧
    ((x : Fin (m + 1)) : ℕ) < i ∧ i ≤ ((e y : Fin (m + 1)) : ℕ)

/-- **The extreme entry of a component of `A L B` is nonzero.**  The first column and the last row of
the component of `c`. -/
theorem comp_extreme_ne_zero {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : ∀ a x : Fin (m + 1), a < x → A a x = 0) (hB : ∀ y b : Fin (m + 1), y < b → B y b = 0)
    (hAd : ∀ a, A a a = 1) (hBd : ∀ a, B a a = 1) (c : C) :
    ∃ c₀ c₁ : C, compIdx e c₀ = compIdx e c ∧ compIdx e c₁ = compIdx e c ∧
      (∀ x : C, compIdx e x = compIdx e c → ((c₀ : Fin (m + 1)) : ℕ) ≤ (x : Fin (m + 1))) ∧
      (∀ x : C, compIdx e x = compIdx e c →
        ((e x : Fin (m + 1)) : ℕ) ≤ ((e c₁ : Fin (m + 1)) : ℕ)) ∧
      (A * L * B) c₀ (e c₁) ≠ 0 := by
  obtain ⟨n, φ, hr, hc', hle, hint⟩ := component_data e he hweak c
  have hmin : ∀ x : C, compIdx e x = compIdx e c → (φ 0).1 ≤ x := by
    intro x hx
    obtain ⟨i, hi⟩ := φ.surjective ⟨x, hx⟩
    have h1 : (φ 0).1 ≤ (φ i).1 := φ.monotone (Fin.zero_le i)
    have h2 : ((φ i).1 : C) = x := by rw [hi]
    rw [h2] at h1
    exact h1
  have hmax : ∀ x : C, compIdx e x = compIdx e c →
      ((e x : Fin (m + 1)) : ℕ) ≤ ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := by
    intro x hx
    obtain ⟨i, hi⟩ := φ.surjective ⟨x, hx⟩
    have h1 : (φ i).1 ≤ (φ (Fin.last n)).1 := φ.monotone (Fin.le_last i)
    have h2 : ((φ i).1 : C) = x := by rw [hi]
    rw [h2] at h1
    rcases h1.lt_or_eq with h | h
    · exact (he x _ h).le
    · rw [h]
  have hmin' : ∀ x : C, compIdx e x = compIdx e (φ 0).1 →
      (((φ 0).1 : C) : Fin (m + 1)).val ≤ (x : Fin (m + 1)) := by
    intro x hx
    rw [(φ 0).2] at hx
    exact hmin x hx
  have hmax' : ∀ x : C, compIdx e x = compIdx e (φ 0).1 →
      ((e x : Fin (m + 1)) : ℕ) ≤ ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := by
    intro x hx
    rw [(φ 0).2] at hx
    exact hmax x hx
  refine ⟨(φ 0).1, (φ (Fin.last n)).1, (φ 0).2, (φ (Fin.last n)).2, hmin, hmax, ?_⟩
  have hne := inv_entry_ne_zero hL e (compIdx e) (fun c c' h => sorted_cut c c' h) (compIdx e c)
    n φ.toEquiv hr hc' hle hint 0 (Fin.last n)
  have hab : (((φ 0).1 : C) : Fin (m + 1)).val ≤ ((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) := by
    have h1 : ((((φ 0).1 : C) : Fin (m + 1)).val : ℤ) ≤ (((e (φ 0).1 : Fin (m + 1)) : ℕ) : ℤ) :=
      hle 0
    have h2 : (((e (φ 0).1 : Fin (m + 1)) : ℕ) : ℤ) ≤
        (((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) : ℤ) := hr.monotone (Fin.zero_le (Fin.last n))
    exact_mod_cast h1.trans h2
  rw [extreme_eq_gen hL A B hA hB hAd hBd (φ 0).1 (φ (Fin.last n)).1
    (by rw [(φ 0).2, (φ (Fin.last n)).2]) hmin' hmax' hab]
  exact hne

/-- **A crossing component of span below `d` has a nonzero crossing entry of reach below `d`.** -/
theorem crossing_entry_of_comp {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hA : ∀ a x : Fin (m + 1), a < x → A a x = 0) (hB : ∀ y b : Fin (m + 1), y < b → B y b = 0)
    (hAd : ∀ a, A a a = 1) (hBd : ∀ a, B a a = 1) (i d : ℕ) (c : C)
    (hcr : CompCrosses e i c) (hsmall : ¬ CompLarge e d c) :
    ∃ a b : Fin (m + 1), (a : ℕ) < i ∧ i ≤ (b : ℕ) ∧ (b : ℕ) < (a : ℕ) + d ∧
      (A * L * B) a b ≠ 0 := by
  obtain ⟨c₀, c₁, h0, h1, hmin, hmax, hne⟩ := comp_extreme_ne_zero hL he hweak A B hA hB hAd hBd c
  obtain ⟨x, y, hx, hy, hxi, hiy⟩ := hcr
  refine ⟨c₀, (e c₁ : Fin (m + 1)), ?_, ?_, ?_, hne⟩
  · have := hmin x hx
    show ((c₀ : Fin (m + 1)) : ℕ) < i
    omega
  · have := hmax y hy
    show i ≤ ((e c₁ : Fin (m + 1)) : ℕ)
    omega
  · by_contra hge
    push Not at hge
    exact hsmall ⟨c₀, c₁, h0, h1, hge⟩

section Sentence

variable {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}

/-- **No component of span below `d` crosses, for `P`.** -/
theorem no_crossing_P {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (hL : IsPaddedInverse (mulMat m jtSeries) LH C I) (h0 : 0 ∉ C)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) (i d : ℕ)
    (hz : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      projOp m LH jtSeries a b = 0) :
    ∀ c : C, CompCrosses e i c → CompLarge e d c := by
  intro c hcr
  by_contra hsm
  have hU : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU LH _ (hL.row_eq_zero 0 h0)
  have hweak := padded_col_le_row hL e he
  obtain ⟨a, b, ha, hb, hd, hne⟩ := crossing_entry_of_comp (e := e) hL he hweak
    (mulMat m (unitU m LH jtSeries)⁻¹) (mulMat m (valueV m LH jtSeries))
    (fun a x hax => mulMat_lower _ a x hax) (fun y b hyb => mulMat_lower _ y b hyb)
    (fun a => by rw [mulMat_diag]; simp [hU])
    (fun a => by rw [mulMat_diag]; simp [valueV, hU, constantCoeff_jtSeries]) i d c hcr hsm
  rw [← projOp_eq] at hne
  exact hne (hz a b ha hb hd)

/-- **No component of span below `d` crosses, for `𝒦`.** -/
theorem no_crossing_K {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (hL : IsPaddedInverse (mulMat m jtSeries) LH C I) (h0 : 0 ∉ C)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    {U' : LambdaField⟦X⟧} (hU' : constantCoeff U' = 1) (i d : ℕ)
    (hz : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      kOp LH (unitU m LH jtSeries) U' a b = 0) :
    ∀ c : C, CompCrosses e i c → CompLarge e d c := by
  intro c hcr
  by_contra hsm
  have hU : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU LH _ (hL.row_eq_zero 0 h0)
  have hU1 : constantCoeff (unitU m LH jtSeries)⁻¹ = 1 := by simp [hU]
  have hU'1 : constantCoeff U'⁻¹ = 1 := by simp [hU']
  have hweak := padded_col_le_row hL e he
  obtain ⟨a, b, ha, hb, hd, hne⟩ := crossing_entry_of_comp (e := e) hL he hweak
    (mulMat m (unitU m LH jtSeries)⁻¹) (mulMat m U'⁻¹)
    (fun a x hax => mulMat_lower _ a x hax) (fun y b hyb => mulMat_lower _ y b hyb)
    (fun a => by rw [mulMat_diag, hU1]) (fun a => by rw [mulMat_diag, hU'1]) i d c hcr hsm
  exact hne (hz a b ha hb hd)

end Sentence

/-- **`lem:paired`, general reach, as stated**: under the hypotheses of the sentence (the paired sum of
`P` across the boundary `i` vanishes at the entries of reach below `d`, and components of span at
least `d` contribute zero at those entries), no component of span below `d` crosses the boundary, in
either mate reading. -/
theorem no_crossing_below_of_sorted {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i d : ℕ)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      projOp m LH jtSeries a b + projOp m (antiT LH) jtSeries a b = 0)
    (hlarge₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : CH, compIdx eH c = compIdx eH c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((eH c' : Fin (m + 1)) : ℕ) → CompLarge eH d c →
          projOp m LH jtSeries a b = 0)
    (hlarge₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : IH.map Fin.revPerm.toEmbedding, compIdx eH' c = compIdx eH' c' →
        ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) → (b : ℕ) ≤ ((eH' c' : Fin (m + 1)) : ℕ) →
          CompLarge eH' d c →
            projOp m (antiT LH) jtSeries a b = 0) :
    (∀ c : CH, CompCrosses eH i c → CompLarge eH d c) ∧
    (∀ c : IH.map Fin.revPerm.toEmbedding, CompCrosses eH' i c → CompLarge eH' d c) := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hz := crossing_below_of_sorted hH h0H hlastH eH heH eH' heH' i d hsum hlarge₁ hlarge₂
  exact ⟨no_crossing_P hH h0H heH i d fun a b ha hb hd => (hz a b ha hb hd).1,
    no_crossing_P hH' h0H' heH' i d fun a b ha hb hd => (hz a b ha hb hd).2⟩

/-- **`lem:paired`, general reach, for `𝒦`, as stated.** -/
theorem no_crossing_below_of_sorted_K {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    (i d : ℕ)
    (hsum : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) a b +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) a b = 0)
    (hlarge₁ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : CH, compIdx eH c = compIdx eH c' → ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) →
        (b : ℕ) ≤ ((eH c' : Fin (m + 1)) : ℕ) → CompLarge eH d c →
          kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) a b = 0)
    (hlarge₂ : ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → (b : ℕ) < (a : ℕ) + d →
      ∀ c c' : IH.map Fin.revPerm.toEmbedding, compIdx eH' c = compIdx eH' c' →
        ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) → (b : ℕ) ≤ ((eH' c' : Fin (m + 1)) : ℕ) →
          CompLarge eH' d c →
            kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) a b = 0) :
    (∀ c : CH, CompCrosses eH i c → CompLarge eH d c) ∧
    (∀ c : IH.map Fin.revPerm.toEmbedding, CompCrosses eH' i c → CompLarge eH' d c) := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU LH _ (hH.row_eq_zero 0 h0H)
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have hz := crossing_below_of_sorted_K hH h0H hlastH eH heH eH' heH' i d hsum hlarge₁ hlarge₂
  exact ⟨no_crossing_K hH h0H heH hU' i d fun a b ha hb hd => (hz a b ha hb hd).1,
    no_crossing_K hH' h0H' heH' hU i d fun a b ha hb hd => (hz a b ha hb hd).2⟩

end SkewRestorationClock.Strip
