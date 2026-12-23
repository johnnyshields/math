-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamSplit
import SkewRibbonPeriod.Empty.SeamWindowSets
import SkewRibbonPeriod.Empty.ExitAssembly
import SkewRibbonPeriod.Geometry.Propagation

/-!
# Words of rows and columns, and the row factor from periodic words

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`): "Reading successive windows gives
`B_1 = ⋯ = B_B =: B_0`.  Thus `U = Row_B ∘ B_0`."

* `words_row`, `words_column`, `words_bits`: the two boundary words vanish on a row, are both one
  on a column, and are bits on any connected diagram.
* `eq_rowFactor_of_shift`, `nativeLineFactor_of_shift`: if `U` has span `B g`, near joins at every
  `j g`, and words invariant under the shift by `g`, then `U = B_0 ∘_∅ Row_B`, where `B_0` is the
  first body (`firstBody`, the diagram of the words on `[0, g)`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset Contacts

/-- The words of a connected row vanish. -/
theorem words_row {S : Diagram} (hS : IsConnectedSkew S) (hr : IsRowDiagram S) {k : ℤ}
    (h1 : 1 ≤ k) (h2 : k < span S) : wordA S k = 0 ∧ wordB S k = 0 := by
  obtain ⟨r, hr⟩ := hr
  have hsp := span_eq_of_isConnectedSkew hS
  have hc : ∀ {j : ℤ}, j ∈ contents S ↔ minContent S ≤ j ∧ j ≤ maxContent S :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff (k := j)
  have key : ∀ c, minContent S ≤ c → c ≤ maxContent S → diagLo S c = r ∧ diagHi S c = r := by
    intro c h1 h2
    obtain ⟨i, hi⟩ := mem_contents_iff.mp (hc.mpr ⟨h1, h2⟩)
    have hir := hr _ hi
    simp only at hir
    subst hir
    exact ⟨diagLo_eq_of hi fun j hj => (hr _ hj).ge, diagHi_eq_of hi fun j hj => (hr _ hj).le⟩
  unfold wordA wordB bitA bitB
  obtain ⟨a1, b1⟩ := key (minContent S + k - 1) (by omega) (by omega)
  obtain ⟨a2, b2⟩ := key (minContent S + k) (by omega) (by omega)
  rw [a1, a2, b1, b2]; simp

/-- The words of a connected column are both one. -/
theorem words_column {S : Diagram} (hS : IsConnectedSkew S) (hc : IsColumnDiagram S) {k : ℤ}
    (h1 : 1 ≤ k) (h2 : k < span S) : wordA S k = 1 ∧ wordB S k = 1 := by
  have hSa := isConnectedSkew_antitranspose hS
  have hr := isRowDiagram_antitranspose hc
  have h2' : k < span (antitranspose S) := by rw [span_antitranspose]; exact h2
  obtain ⟨a, b⟩ := words_row hSa hr h1 h2'
  have ea := wordA_antitranspose hSa h1 h2'
  have eb := wordB_antitranspose hSa h1 h2'
  rw [antitranspose_antitranspose] at ea eb
  constructor <;> omega

/-- The words of a connected diagram are bits. -/
theorem words_bits {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < span S) :
    (wordA S k = 0 ∨ wordA S k = 1) ∧ (wordB S k = 0 ∨ wordB S k = 1) := by
  obtain ⟨-, hb, -⟩ := isBitData_of_isConnectedSkew hS
  have := hb k.toNat (by omega) (by omega)
  have e : ((k.toNat : ℕ) : ℤ) = k := by omega
  beta_reduce at this
  rw [e] at this
  exact this

/-- The height word of a diagram's own words is its height. -/
theorem heightWord_words {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (hk : k < span S) :
    heightWord (fun j : ℕ => wordA S j) (fun j : ℕ => wordB S j) k =
      SkewGluing.height S (minContent S + k) := by
  induction k with
  | zero =>
    have := Response.height_zero hS
    simp only [Int.add_zero] at this
    simp [heightWord, this]
  | succ k ih =>
    rw [heightWord_succ, ih (by omega)]
    have := height_step_words S ((k + 1 : ℕ) : ℤ)
    have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [e] at this
    linarith

/-- The first `g` diagonals of a connected diagram with singleton at `g - 1`. -/
def firstBody (S : Diagram) (g : ℕ) : Diagram :=
  fromBits g (fun j : ℕ => wordA S j) (fun j : ℕ => wordB S j)

theorem isBitData_firstBody {S : Diagram} (hS : IsConnectedSkew S) {g : ℕ} (hg : 1 ≤ g)
    (hgs : g ≤ span S) (h1 : SkewGluing.height S (minContent S + ((g - 1 : ℕ) : ℤ)) = 1) :
    IsBitData g (fun j : ℕ => wordA S j) (fun j : ℕ => wordB S j) := by
  refine ⟨by omega, fun k hk1 hk2 => words_bits hS (by exact_mod_cast hk1)
    (by exact_mod_cast (show k < span S by omega)), fun k hk => ?_, ?_⟩
  · rw [heightWord_words hS (by omega)]
    exact Response.height_pos_of_mem hS (by positivity) (by exact_mod_cast (by omega : k < span S))
  · rw [heightWord_words hS (by omega)]; exact h1

/-- **Periodic words give the row factor.**  If `U` has span `B g`, near joins at every `j g`,
singleton height at `g - 1`, and words invariant under the shift by `g` (whenever both positions
lie inside), then `U = B_0 ∘_∅ Row_B` up to translation, `B_0` the first body, of span `g`. -/
theorem eq_rowFactor_of_shift {U : Diagram} (hU : IsConnectedSkew U) {B g : ℕ} (hB : 2 ≤ B)
    (hg : 1 ≤ g) (hspan : span U = B * g)
    (h1 : SkewGluing.height U (minContent U + ((g - 1 : ℕ) : ℤ)) = 1)
    (hrow : ∀ j : ℕ, 1 ≤ j → j < B →
      wordA U ((j * g : ℕ) : ℤ) = 0 ∧ wordB U ((j * g : ℕ) : ℤ) = 0)
    (hsh : ∀ k : ℕ, 1 ≤ k → g + k < B * g →
      wordA U ((g + k : ℕ) : ℤ) = wordA U k ∧ wordB U ((g + k : ℕ) : ℤ) = wordB U k) :
    ∃ (B₀ : Diagram) (v : ℤ × ℤ), IsConnectedSkew B₀ ∧ span B₀ = g ∧
      U = SkewGluing.translate v ((emptyMarkH B₀).compose (rowCells 0 (B : ℤ))) := by
  have hgB : g ≤ span U := by rw [hspan]; nlinarith
  have hbd := isBitData_firstBody hU hg hgB h1
  set B₀ := firstBody U g
  have hB₀ : IsConnectedSkew B₀ := isConnectedSkew_fromBits hbd
  have hsB₀ : span B₀ = g := span_fromBits hbd
  have hwB₀ : ∀ k : ℕ, 1 ≤ k → k < g → wordA B₀ k = wordA U k ∧ wordB B₀ k = wordB U k := by
    intro k hk1 hk2
    exact ⟨bitA_fromBits hbd hk1 hk2, bitB_fromBits hbd hk1 hk2⟩
  set V := rowCells 0 (B : ℤ)
  have hV : IsConnectedSkew V := isConnectedSkew_rowCells (by omega)
  have hVB : V.card = B := by have := card_rowCells B; simpa using this
  have hVr : IsRowDiagram V :=
    ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ V from hx)).1⟩
  have hsV : span V = B := by rw [← hVB]; exact (card_eq_span_of_line (Or.inl hVr)).symm
  have hle := isLegalEmpty_emptyMarkH hB₀
  have hper : (emptyMarkH B₀).period.toNat = g := by rw [period_toNat_emptyMarkH hB₀, hsB₀]
  set K := (emptyMarkH B₀).compose V
  have hK : IsConnectedSkew K := hle.1.isConnectedSkew_compose hV
  have hsK : span K = B * g := by rw [span_compose_empty hle hV, hper, hsV]
  -- the shift, iterated
  have hiter : ∀ q r : ℕ, 1 ≤ r → q * g + r < B * g →
      wordA U ((q * g + r : ℕ) : ℤ) = wordA U r ∧ wordB U ((q * g + r : ℕ) : ℤ) = wordB U r := by
    intro q r hr
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hlt
      have e : (q + 1) * g + r = g + (q * g + r) := by ring
      rw [e]
      have hlt' : q * g + r < B * g := by nlinarith
      obtain ⟨a, b⟩ := hsh (q * g + r) (by omega) (by rw [← e]; exact hlt)
      obtain ⟨a', b'⟩ := ih hlt'
      exact ⟨a.trans a', b.trans b'⟩
  have hw : ∀ k : ℕ, 1 ≤ k → k < B * g → wordA K k = wordA U k ∧ wordB K k = wordB U k := by
    intro k hk1 hk2
    have hk0 : k % g < g := Nat.mod_lt _ (by omega)
    have hkq : k = k / g * g + k % g := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k g).symm
    by_cases hr : k % g = 0
    · have hj1 : 1 ≤ k / g := by
        rcases Nat.eq_zero_or_pos (k / g) with h | h
        · rw [h, hr] at hkq; omega
        · exact h
      have hj2 : k / g < B := by
        by_contra hc; push Not at hc
        have : B * g ≤ k / g * g := Nat.mul_le_mul_right _ hc
        omega
      have hkj : k = k / g * g := by omega
      have j1 := word_compose_empty_join hle hV hj1 (by rw [hsV]; exact hj2)
      rw [hper] at j1
      obtain ⟨r1, r2⟩ := words_row (k := ((k / g : ℕ) : ℤ)) hV hVr (by exact_mod_cast hj1)
        (by rw [hsV]; exact_mod_cast hj2)
      obtain ⟨u1, u2⟩ := hrow (k / g) hj1 hj2
      rw [hkj]
      exact ⟨by rw [j1.1, r1, u1], by rw [j1.2, r2, u2]⟩
    · have hkK : k < span K := by rw [hsK]; exact hk2
      have hkp : k % (emptyMarkH B₀).period.toNat ≠ 0 := by rw [hper]; exact hr
      have hr1 : 1 ≤ k % g := Nat.pos_of_ne_zero hr
      obtain ⟨i1, i2⟩ := hiter (k / g) (k % g) hr1 (by rw [← hkq]; exact hk2)
      obtain ⟨w1, w2⟩ := hwB₀ (k % g) hr1 hk0
      rw [← hkq] at i1 i2
      refine ⟨?_, ?_⟩
      · rw [wordA_compose_empty_off hle hV hk1 hkK hkp, hper]; exact w1.trans i1.symm
      · rw [wordB_compose_empty_off hle hV hk1 hkK hkp, hper]; exact w2.trans i2.symm
  obtain ⟨v, hv⟩ := eq_translate_of_bits hK hU (by rw [hsK, hspan])
    (fun k hk1 hk2 => (hw k hk1 (by rw [← hsK]; exact hk2)).1)
    (fun k hk1 hk2 => (hw k hk1 (by rw [← hsK]; exact hk2)).2)
  exact ⟨B₀, v, hB₀, hsB₀, hv⟩

/-- **Periodic words give the line factor** `U = B_0 ∘_∅ Row_B`. -/
theorem nativeLineFactor_of_shift {U : Diagram} (hU : IsConnectedSkew U) {B g : ℕ} (hB : 2 ≤ B)
    (hg : 1 ≤ g) (hspan : span U = B * g)
    (h1 : SkewGluing.height U (minContent U + ((g - 1 : ℕ) : ℤ)) = 1)
    (hrow : ∀ j : ℕ, 1 ≤ j → j < B →
      wordA U ((j * g : ℕ) : ℤ) = 0 ∧ wordB U ((j * g : ℕ) : ℤ) = 0)
    (hsh : ∀ k : ℕ, 1 ≤ k → g + k < B * g →
      wordA U ((g + k : ℕ) : ℤ) = wordA U k ∧ wordB U ((g + k : ℕ) : ℤ) = wordB U k) :
    NativeLineFactor U := by
  obtain ⟨B₀, v, hB₀, -, hv⟩ := eq_rowFactor_of_shift hU hB hg hspan h1 hrow hsh
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hVB : (rowCells 0 (B : ℤ)).card = B := by have := card_rowCells B; simpa using this
  exact ⟨B₀, _, B, v, hB₀, hV, Or.inl
    ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩,
    hVB, hB, hv⟩

end SkewRibbonPeriod
