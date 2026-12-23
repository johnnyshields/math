/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Step
import SkewCoframeRigidity.OneOneSplice.Observations
import SkewCoframeRigidity.OneOneSplice.Translate

/-!
# Two-cap rigidity for literal `11`-splices

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-two-cap`).  Let `B` be a connected diagram with top row `a`, `B'` a diagram with top row
`a`, and `K₁, K₂` literal right `11`-caps at `a` with different terminals.  If
`s_{K_i ⋆ B} = s_{K_i ⋆ B'}` for `i = 1, 2`, then `B` and `B'` have the same row count and are
equal literally; the connectedness, normalization and proper determinant of `B'` are
consequences, and normalization of `B` is a translation.

The two observations `sc:11-observations` force the right coframes to agree by the descent of
`Step` (strong induction on the number of proper rows already identified); equal right coframes
identify the diagrams (`sc:atlas-support`, `sc:coprime`).  The empty proper case `n = 0` is the
base of the induction (`two_cap_rigidity_empty`).  Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Polynomial Matrix

variable {a k1 k2 n : ℕ}

section Descent

variable (K1 : RightCap a k1) (K2 : RightCap a k2) (hK : K2.terminal < K1.terminal)
  {B B' : BetaDiagram (n + 1)} (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B)
  (hB'n : IsNorm B') (hBc : B.Connected) (hB'c : B'.Connected)

include hK hB hB' hBn hB'n hBc hB'c

/-- **The inner induction.**  Starting from a common cut, the two observations force the right
coframes to agree. -/
theorem descent
    (hO1 : PowerSeries.coeff K1.terminal.toNat (letterSeries *
      ((K1.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0)
    (hO2 : PowerSeries.coeff K2.terminal.toNat (letterSeries *
      ((K2.W * (coframe B - coframe B') : CohField[X]) : PowerSeries CohField)) = 0) :
    ∀ d q : ℕ, n - q = d → q ≤ n → CutAt B q → CutAt B' q → PrefEq B B' q →
      coframe B = coframe B' := by
  have hspan : span B = span B' := by
    rw [span_eq_of_norm B hBn, span_eq_of_norm B' hB'n, hB, hB']
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro q hd hqn hcut hcut' hpre
    by_cases hqn' : q = n
    · subst hqn'
      rw [eq_of_prefEq_full hBn hB'n hspan hpre]
    · rcases step K1 K2 hK hB hB' hBn hB'n hBc hB'c hO1 hO2 (show q < n by omega) hcut hcut'
        hpre with h | ⟨r, hqr, hrn, hr⟩
      · exact h
      · exact ihd (n - r) (by omega) r rfl hrn hr.1 hr.2.1 hr.2.2

end Descent

/-- **Two-cap rigidity, ordered terminals.**  The case `m₁ > m₂` of `two_cap_rigidity`: the
connectedness, normalization and proper determinant of `B'` follow from `s_{K₁ ⋆ B} = s_{K₁ ⋆ B'}`
(`equal_data_of_splice_eq`), and the two observations feed the descent. -/
theorem two_cap_rigidity_ordered (K1 : RightCap a k1) (K2 : RightCap a k2)
    (hK : K2.terminal < K1.terminal) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected)
    (h1 : (splice K1 B hB).schur = (splice K1 B' hB').schur)
    (h2 : (splice K2 B hB).schur = (splice K2 B' hB').schur) : B = B' := by
  obtain ⟨hB'c, hB'n, -⟩ := equal_data_of_splice_eq K1 hB hB' hBn hBc h1
  have hO1 := observation_of_schur_eq K1 hB hB' hBn hBc h1
  have hO2 := observation_of_schur_eq K2 hB hB' hBn hBc h2
  have hspan : span B = span B' := by
    rw [span_eq_of_norm B hBn, span_eq_of_norm B' hB'n, hB, hB']
  have hcof : coframe B = coframe B' :=
    descent K1 K2 hK hB hB' hBn hB'n hBc hB'c hO1 hO2 (n - 0) 0 rfl (Nat.zero_le _)
      (cutAt_zero B) (cutAt_zero B') ⟨fun i h1 h2 => by omega, fun j hj => by omega⟩
  obtain ⟨-, hHEq⟩ := eq_of_coframe_eq hBn hB'n hBc hB'c hspan hcof
  exact eq_of_heq hHEq

/-- **Two-cap rigidity for a normalized board.**  The case of `two_cap_rigidity` in which `B` is
normalized, so its top row `a` is its span. -/
theorem two_cap_rigidity_normalized (K1 : RightCap a k1) (K2 : RightCap a k2)
    (hK : K1.terminal ≠ K2.terminal) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBn : IsNorm B) (hBc : B.Connected)
    (h1 : (splice K1 B hB).schur = (splice K1 B' hB').schur)
    (h2 : (splice K2 B hB).schur = (splice K2 B' hB').schur) : B = B' := by
  rcases lt_or_gt_of_ne hK with hlt | hlt
  · exact two_cap_rigidity_ordered K2 K1 hlt hB hB' hBn hBc h2 h1
  · exact two_cap_rigidity_ordered K1 K2 hlt hB hB' hBn hBc h1 h2

/-- **Two-cap rigidity, equal row counts.**  Let `B` be a connected diagram with top row `a`, let
`B'` have top row `a` and the same row count, and let `K₁, K₂` be literal right `11`-caps at `a`
with different terminals.  If `s_{K_i ⋆ B} = s_{K_i ⋆ B'}` for `i = 1, 2`, then `B = B'`
literally.

The proper determinant, connectedness and normalization of `B'` follow from the equality of
one splice function (`equal_data_of_splice_eq`).  Normalize `B` by translating it, `B'`,
and both caps (`schur_splice_shift`). -/
theorem two_cap_rigidity_same_rows (K1 : RightCap a k1) (K2 : RightCap a k2)
    (hK : K1.terminal ≠ K2.terminal) {B B' : BetaDiagram (n + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBc : B.Connected)
    (h1 : (splice K1 B hB).schur = (splice K1 B' hB').schur)
    (h2 : (splice K2 B hB).schur = (splice K2 B' hB').schur) : B = B' := by
  set c : ℤ := B.col (Fin.last n) with hc
  have hca : c < a := by
    have h1 := B.row_nonempty 0
    have h2 := B.col_strictAnti.antitone (Fin.zero_le (Fin.last n))
    omega
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a' : ℤ) = a - c := ⟨(a - c).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hBt : (translate B c).row 0 = a' := by
    change B.row 0 - c = _
    omega
  have hB't : (translate B' c).row 0 = a' := by
    change B'.row 0 - c = _
    omega
  have h1t : (splice (K1.shift c a' ha') (translate B c) hBt).schur =
      (splice (K1.shift c a' ha') (translate B' c) hB't).schur := by
    rw [schur_splice_shift K1 hB c a' ha' hBt, schur_splice_shift K1 hB' c a' ha' hB't, h1]
  have h2t : (splice (K2.shift c a' ha') (translate B c) hBt).schur =
      (splice (K2.shift c a' ha') (translate B' c) hB't).schur := by
    rw [schur_splice_shift K2 hB c a' ha' hBt, schur_splice_shift K2 hB' c a' ha' hB't, h2]
  have hKt : (K1.shift c a' ha').terminal ≠ (K2.shift c a' ha').terminal := by
    simp only [RightCap.shift_terminal]
    omega
  exact translate_injective c (two_cap_rigidity_normalized (K1.shift c a' ha')
    (K2.shift c a' ha') hKt hBt hB't translate_isNorm (translate_connected hBc c) h1t h2t)

/-- **Two-cap rigidity** (`sc:11-two-cap`).  Let `B` be a connected diagram with top row `a`, let
`B'` be a diagram with top row `a`, and let `K₁, K₂` be literal right `11`-caps at `a` with
different terminals.  If `s_{K_i ⋆ B} = s_{K_i ⋆ B'}` for `i = 1, 2`, then `B` and `B'` have the
same number of rows and are the same diagram literally.

The positive row degree of the first splice is its number of rows, so the equality
of the first splice functions forces `n = n'`. -/
theorem two_cap_rigidity {n' : ℕ} (K1 : RightCap a k1) (K2 : RightCap a k2)
    (hK : K1.terminal ≠ K2.terminal) {B : BetaDiagram (n + 1)} {B' : BetaDiagram (n' + 1)}
    (hB : B.row 0 = a) (hB' : B'.row 0 = a) (hBc : B.Connected)
    (h1 : (splice K1 B hB).schur = (splice K1 B' hB').schur)
    (h2 : (splice K2 B hB).schur = (splice K2 B' hB').schur) : n = n' ∧ HEq B B' := by
  have hn : n = n' := by
    have e1 := BetaDiagram.rowDegree (splice K1 B hB)
    have e2 := BetaDiagram.rowDegree (splice K1 B' hB')
    rw [h1] at e1
    omega
  subst hn
  exact ⟨rfl, heq_of_eq (two_cap_rigidity_same_rows K1 K2 hK hB hB' hBc h1 h2)⟩

/-- **The empty proper case** of `sc:11-two-cap`: a normalized diagram with one row is determined
by its span, so no hypothesis on the caps is needed.  It is a special case of `two_cap_rigidity`
(`n = 0`) stated without hypotheses, and has no consumer. -/
theorem two_cap_rigidity_empty {B B' : BetaDiagram (0 + 1)} (hBn : IsNorm B) (hB'n : IsNorm B')
    (hspan : span B = span B') : B = B' :=
  eq_of_prefEq_full hBn hB'n hspan ⟨fun i h1 h2 => by omega, fun j hj => by omega⟩

end SkewCoframeRigidity.OneOneSplice
