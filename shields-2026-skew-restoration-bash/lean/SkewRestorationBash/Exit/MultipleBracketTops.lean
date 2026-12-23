/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBotChild
import SkewRestorationBash.Exit.MultipleCapChild
import SkewRestorationBash.Exit.MultipleLinkChildWindow

/-!
# The protected tops of the brackets of a selected class

The occurrences of a selected prime of span `S` split the mate's flags into the bottom cap, the
links between consecutive occurrences, and the top cap.  A profile `Q` of one of them has top
`(Q.topVar : ℤ) = Q.xi 0`, and its tops are `S + γ_1` (bottom cap), `S + γ_{i+1} − γ_i`
(links) and `N − γ_e` (top cap), where `γ_i` is the least content (column of the last flag) of the
`i`-th occurrence from the bottom and `N` the span of the mate.  Here the three expressions are
proved from the board definitions, given the span of the selected block.
-/

namespace SkewRestorationBash

open SkewGluing

section Tops

variable {m : ℕ} (P : SkewGluing.Profile m)

/-- **The top of a link.**  `v` is the last flag of the earlier block, whose span is
`ξ_{F+1} − ζ_v = S`; the link's top is `S + ζ_v − ζ_L` for `L` the last flag of the later block. -/
theorem link_top {F v u n' : ℕ} (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) {S : ℤ}
    (hS : P.xi ⟨F + 1, by have := h.hL; omega⟩ - P.zeta ⟨v, by
      have := h.hL; have := h.hvu; have := h.huL; omega⟩ = S) :
    ((Q.topVar : ℕ) : ℤ) = S + (P.zeta ⟨v, by
        have := h.hL; have := h.hvu; have := h.huL; omega⟩ -
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩) := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  rw [Q.topVar_coe, hQx]
  change P.xi ⟨linkRowIndex F u 0, _⟩ - P.zeta ⟨linkColIndex F v (Fin.last n').val, _⟩ = _
  have e1 : (⟨linkRowIndex F u 0, by unfold linkRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
      ⟨F + 1, by omega⟩ := Fin.ext (by simp only; unfold linkRowIndex; split_ifs <;> omega)
  have e2 : (⟨linkColIndex F v (Fin.last n').val, by
      unfold linkColIndex; split_ifs <;> simp only [Fin.val_last] <;> omega⟩ : Fin (m + 1)) =
      ⟨F + n' + 1, by omega⟩ := Fin.ext (by
        change linkColIndex F v n' = F + n' + 1
        unfold linkColIndex; split_ifs <;> omega)
  rw [e1, e2]
  linarith

/-- **The top of the top cap** is the span of the parent minus the least content of the topmost
occurrence: `N − ζ_l`. -/
theorem top_cap_top {f l : ℕ} (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) :
    ((Q.topVar : ℕ) : ℤ) = P.xi 0 - P.zeta ⟨l, by have := h.hl; omega⟩ := by
  rw [Q.topVar_coe, hQx]
  change P.xi ⟨capRowIndex f 0, _⟩ - P.zeta ⟨(Fin.last l).val, _⟩ = _
  have e1 : (⟨capRowIndex f 0, by unfold capRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = 0 :=
    Fin.ext (by unfold capRowIndex; simp)
  rw [e1]
  rfl

/-- **The top of the bottom cap** is `S + ζ_l` for the lowest occurrence of span
`S = ξ_{f+1} − ζ_l`: the retained rows start at `ξ_{f+1}` and the last column is `ζ_m = 0`. -/
theorem bot_cap_top {f l n' : ℕ} (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) {S : ℤ}
    (hS : P.xi ⟨f + 1, by have := h.hm; omega⟩ - P.zeta ⟨l, by have := h.hl; omega⟩ = S) :
    ((Q.topVar : ℕ) : ℤ) = S + P.zeta ⟨l, by have := h.hl; omega⟩ := by
  have hm := h.hm
  rw [Q.topVar_coe, hQx]
  change P.xi ⟨f + 1 + (0 : Fin (n' + 1)).val, _⟩ - P.zeta ⟨botColIndex f l (Fin.last n').val, _⟩ = _
  have e2 : (⟨botColIndex f l (Fin.last n').val, by
      have := h.hl; simp only [Fin.val_last]; unfold botColIndex; split_ifs <;> omega⟩ :
      Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by
    simp only [Fin.val_last]; have := h.hl; unfold botColIndex; split_ifs <;> omega)
  have e1 : (⟨f + 1 + (0 : Fin (n' + 1)).val, by omega⟩ : Fin (m + 1)) = ⟨f + 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [e1, e2]
  have hz : P.zeta ⟨m, by omega⟩ = 0 := by
    have := P.zeta_last
    exact this
  rw [hz]
  linarith

end Tops

end SkewRestorationBash
