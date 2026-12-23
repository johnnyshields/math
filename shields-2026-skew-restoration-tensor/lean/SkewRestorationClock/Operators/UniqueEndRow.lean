/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndRow.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndFinal

/-!
# The poles of the first row of a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "At every pole of `r(e_d)` ...", with `d` the largest span of a
component at local position zero.

`row0_regular`: if the bare first row of a head has no entry above displacement `d > 0`, then its
entry `(0, d)` is regular at the pole of every irreducible linear form whose span is not `d`.  A block
containing the column `0` opens there; of a color of span `b`, its entries in row `0` reach at most
`b`, and `b > d` would put the extreme entry `(0, b)` above `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries MvPolynomial Matrix HahnSeries

theorem row0_regular {w : ℕ} (H : HeadBoard w) (E : PoleExp) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1) (hrow : ∀ y : Fin (w + 1), d < (y : ℕ) → H.L 0 y = 0)
    (hb : (E.b : ℕ) ≠ d) : Regular (E.ι (H.L 0 ⟨d, hdw⟩)) := by
  rcases upper_entry_cases H 0 ⟨d, hdw⟩ (by simp; omega) with hz | ⟨k, P, t, t', q, hx, hy, hq⟩
  · rw [hz, map_zero]; exact ⟨0, by simp⟩
  · by_cases hass : Associated E.s (bdet H.e k)
    · exfalso
      obtain ⟨R, hlin⟩ := P.linForm H.he
      have hbs : E.b = P.span H.he := assoc_top_eq E.hs hlin hass
      have hspan := P.span_eq H.he
      rw [← hbs] at hspan
      simp only [PosBlock.rows, PosBlock.cols] at hspan
      have m1 := (P.cols_strictMono).monotone (Fin.zero_le t)
      have m2 := (P.rows_strictMono H.he).monotone (Fin.le_last t')
      simp only [PosBlock.rows, PosBlock.cols] at m1 m2
      have hx' : ((((P.φ t).1 : H.C) : Fin (w + 1)) : ℕ) = 0 := hx
      have hopen : ((((P.φ 0).1 : H.C) : Fin (w + 1)) : ℕ) = 0 := by
        simp only [Fin.val_zero] at *
        omega
      have hcl : (((H.e (P.φ (Fin.last P.n)).1 : Fin (w + 1))) : ℕ) = (E.b : ℕ) := by omega
      by_cases hlt : d < (E.b : ℕ)
      · have hbw : (E.b : ℕ) < w + 1 := by
          have := ((H.e (P.φ (Fin.last P.n)).1 : H.I) : Fin (w + 1)).2
          omega
        have h1 := ext_entry_expansion H.he H.hL E.hs E.ι E.hι P hass
        have h2 : H.L (P.openC : Fin (w + 1)) (H.e P.closeC : Fin (w + 1)) = 0 := by
          have e1 : ((P.openC : H.C) : Fin (w + 1)) = 0 := Fin.ext hopen
          have e2 : ((H.e P.closeC : H.I) : Fin (w + 1)) = ⟨E.b, hbw⟩ := Fin.ext hcl
          rw [e1, e2]
          exact hrow _ hlt
        rw [h2, map_zero] at h1
        have := congrArg (fun f : LaurentSeries KK => f.coeff (-1)) h1
        simp at this
      · have : (E.b : ℕ) < d := by omega
        have hyd : ((H.e (P.φ t').1 : Fin (w + 1)) : ℕ) = d := hy
        omega
    · rw [hq]
      exact regular_quot_nonassoc E q (bdet H.e k) (P.irreducible H.he) hass

/-- **The poles of `r = D_{0,d}` have span `d`.**  For the gauged heads `B^± = M_u L^± M_v` of the two
readings, `D = B^+ - B^-` has first-row entry `D_{0,d}` regular at the pole of every irreducible linear
form whose span is not `d`, when the bare first rows have no entry above `d`. -/
theorem r_regular_of_span {w : ℕ} (HP HM : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1) (d : ℕ) (hd : 0 < d)
    (hdw : d < w + 1) (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0) (E : PoleExp) (hb : (E.b : ℕ) ≠ d) :
    Regular (E.ι ((mulMat w uP * HP.L * mulMat w vP) 0 ⟨d, hdw⟩ -
      (mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩)) := by
  have e1 := gauge_row0 uP vP huP hvP d HP.L hrowP
  have e2 := gauge_row0 uM vM huM hvM d HM.L hrowM
  unfold dDiag at e1 e2
  simp only [Nat.zero_add, hdw, dite_true] at e1 e2
  have e1' : (mulMat w uP * HP.L * mulMat w vP) 0 ⟨d, hdw⟩ = HP.L 0 ⟨d, hdw⟩ := e1
  have e2' : (mulMat w uM * HM.L * mulMat w vM) 0 ⟨d, hdw⟩ = HM.L 0 ⟨d, hdw⟩ := e2
  rw [e1', e2', map_sub]
  exact (row0_regular HP E d hd hdw hrowP hb).sub (row0_regular HM E d hd hdw hrowM hb)

/-- **`lem:unique-end`, the `d`-diagonal of `X`, from the equal start indicators.**  The poles of
`c = r(e_d)` have span `d` (`hc`, supplied by `r_regular_of_span`); at a color of span `d` the start
indicators of the head and of the initial head agree (`hst`, the single loss of `unique_end_loss` away
from the last edge).  Then the `d`-diagonal of `X` is zero. -/
theorem unique_end_diag_zero_of_starts {w : ℕ} (H H0 : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (d : ℕ) (hd : 0 < d)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w u * (H.L - H0.L) * mulMat w v) a c = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hXa : ∀ a c : Fin (w + 1), a ≠ 0 → X a c = (mulMat w u * (H.L - H0.L) * mulMat w v) a c)
    (hX0 : ∀ c : Fin (w + 1), X 0 c = 0) (c : LambdaField)
    (hid : ∑ x ∈ Finset.range (w + 1), dDiag X d x ^ 2 = c * ∑ x ∈ Finset.range (w + 1), dDiag X d x)
    (hc : ∀ E : PoleExp, (E.b : ℕ) ≠ d → Regular (E.ι c))
    (hst : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, H.start E.s l = H0.start E.s l) :
    ∀ l, dDiag X d l = 0 := by
  have pP := gauge_peel u v hu hv d (H.L - H0.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X d x = dDiag (H.L - H0.L) d x := by
    intro x hx
    rw [pP.2 x]
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X d 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  refine unique_end_diag_zero H H0 u v hu hv d hd hvan X hXa hX0 c hid ?_
  intro E hE l _
  by_cases hb : (E.b : ℕ) = d
  · by_cases hl : l = 0
    · rw [hl, hD0, map_zero]; exact ⟨0, by simp⟩
    · rw [hD l hl]; exact regular_dDiag_of_starts H H0 E d hb (hst E hb) l
  · exact absurd (hc E hb) hE

end SkewRestorationClock.Operators
