/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinInnerEnds

/-!
# The inner of the mate from an occurrence that is the inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "In particular the inners of all the noncell charts and the cell components
themselves are a single literal diagram `K` up to translation."

If the diagram of an occurrence of the mate has the words of `K` (`hK`; for instance it is a
translate of `K`), its span is `s = p + w`, and `span P₂ = M p + w`, then the closed words of `K` are
those of the mate on `[0, p - 1]` and `[M p, M p + w]` (`innerWords_of_occurrence`): the occurrence
agrees with the mate on its first and last `p - 1` positions (`uAgreeBelow_cell`).

`OccurrenceIsInner S i K` is the hypothesis of the literal case: `cellOf (i + 1)` is a translate of
`K`.  `mateEnds_of_occurrence` then gives `LowEnds` and both heights of the mate, for `K = ω.E`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The literal case**: the diagram of the occurrence `i + 1` of the mate is a translate of `K`. -/
def OccurrenceIsInner (S : Setting p w s f P₁ P₂) (i : ℕ) (K : Diagram) : Prop :=
  ∃ u, S.cellOf (i + 1) = translate u K

theorem OccurrenceIsInner.words {S : Setting p w s f P₁ P₂} {i : ℕ} {K : Diagram}
    (h : OccurrenceIsInner S i K) (hK : IsConnectedSkew K) {k : ℕ} (hk : k ≤ span K) :
    wordX K k = wordX (S.cellOf (i + 1)) k ∧ wordY K k = wordY (S.cellOf (i + 1)) k := by
  obtain ⟨u, hu⟩ := h
  rw [hu]
  exact ⟨(wordX_translate hK u hk).symm, (wordY_translate hK u hk).symm⟩

/-- **The reading case**: the occurrence `i + 1` of the mate is a translate of the inner `ω.E` or of
its half-turn.  The paper (remark after `lem:windows`): a noncell occurrence's chart supplies a legal
mark on `K`, and other marks reconcile by the change of reading.  `OccurrenceIsInner S i ω.E` is the
literal case; the half-turn case gives the inner `rotate ω.E`. -/
def OccurrenceReading (S : Setting p w s f P₁ P₂) (i : ℕ) (ω : MarkedInner) : Prop :=
  OccurrenceIsInner S i ω.E ∨ OccurrenceIsInner S i (rotate ω.E)

namespace Setting

/-- **The closed words of the occurrence are the mate's first and last windows.**  `K` has the words
of the occurrence `i + 1` on `[0, s]`, `s = p + w`, `span P₂ = M p + w`; then `K` is the inner of
the mate. -/
theorem innerWords_of_occurrence (S : Setting p w s f P₁ P₂) (hI : S.InputsC) {i : ℕ}
    (hi : i < S.O₂.r) (hwp : w < p) (hs : s = p + w) (hpP : p ≤ Prof.span P₂)
    {M : ℕ} (hM : 1 ≤ M) (hsP : Prof.span P₂ = M * p + w) {K : Diagram}
    (hK : ∀ k, k ≤ s → wordX K k = wordX (S.cellOf (i + 1)) k ∧
      wordY K k = wordY (S.cellOf (i + 1)) k) :
    InnerWords p M w P₂.cells K := by
  have h1 : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [cellOf, dif_pos hi]
  have hsp : Prof.span (compProfile (S.O₂.flags.comp i hi)) = s := by
    rw [span_compProfile]
    have := S.O₂.e_eq i hi
    omega
  have hp0 := S.hp
  have hE : EndSelAgree P₂ (compProfile (S.O₂.flags.comp i hi)) (p - 1) :=
    (endSelAgree_of_uAgree (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (S.uAgreeBelow_cell hI hi)).symm
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  intro k hk
  rw [h1] at hK
  rcases Nat.lt_or_ge k p with hkp | hkp
  · rw [innerSel_lt hkp, innerSel_lt hkp]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [wordX_zero, wordY_zero, wordX_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · have a := hK k (by omega)
      have b := hE.words_first (by omega) (by omega) (k := k) (by omega)
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  · rw [innerSel_ge hkp, innerSel_ge hkp]
    have a := hK k (by omega)
    have b := hE.words_last (by omega) (by omega) (k := p + w - k) (by omega)
    have e1 : (M - 1) * p + k = Prof.span P₂ - (p + w - k) := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul] at hsP
      omega
    have e2 : s - (p + w - k) = k := by omega
    rw [hsp, e2] at b
    rw [e1]
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

/-- **The first and last windows of the mate, selection and cuts, in the literal case**: if the
occurrence `i + 1` of the mate is a translate of the inner `ω.E` of the row strip `ω ∘ R`, then
`LowEnds` and both heights of the mate hold. -/
theorem mateEnds_of_occurrence (S : Setting p w s f P₁ P₂) (hI : S.InputsC) {i : ℕ}
    (hi : i < S.O₂.r) {ω : MarkedInner} {R : Diagram} {N M : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hp2 : 2 ≤ p) (hwid : ω.width = w) (hR : IsConnectedSkew R)
    (hχ : (Chart.mk R ω).IsProperLegal) (hN : 2 ≤ N) (hwp : w < p) (hspR : span R = N)
    (hs : s = p + w) (hpP : p ≤ Prof.span P₂) (hM : 1 ≤ M) (hsP : Prof.span P₂ = M * p + w)
    (hlit : OccurrenceIsInner S i ω.E) :
    LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
        ω p R ∧
      heightB P₂.cells w = 1 ∧ heightB P₂.cells (M * p - 1) = 1 := by
  have hE := hω.1.1
  have hspE : span ω.E = p + w := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp, hwid] at this
    exact_mod_cast this
  have hinner : InnerWords p M w P₂.cells ω.E :=
    S.innerWords_of_occurrence hI hi hwp hs hpP hM hsP (fun k hk => hlit.words hE (by omega))
  have := mateEnds_of_inner (PH := P₂) hω hp hp2 hR hχ hN (by omega) hspR hM (by rw [hwid]; exact hsP)
    (by rw [hwid]; exact hinner)
  rwa [hwid] at this

/-- **The inner of the mate in the half-turn reading**: if the occurrence is a translate of
`rotate K`, the closed words of `rotate K` are the first and last windows of the mate. -/
theorem innerWords_of_occurrence_rotate (S : Setting p w s f P₁ P₂) (hI : S.InputsC) {i : ℕ}
    (hi : i < S.O₂.r) (hwp : w < p) (hs : s = p + w) (hpP : p ≤ Prof.span P₂)
    {M : ℕ} (hM : 1 ≤ M) (hsP : Prof.span P₂ = M * p + w) {K : Diagram}
    (hKc : IsConnectedSkew K) (hspK : span K = p + w) (hlit : OccurrenceIsInner S i (rotate K)) :
    InnerWords p M w P₂.cells (rotate K) :=
  S.innerWords_of_occurrence hI hi hwp hs hpP hM hsP fun k hk =>
    hlit.words (isConnectedSkew_rotate hKc) (by rw [span_rotate, hspK]; omega)

end Setting

end SkewRestorationClock.Windows
