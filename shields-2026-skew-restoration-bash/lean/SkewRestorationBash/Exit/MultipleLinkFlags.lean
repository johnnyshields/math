/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBracketTops
import SkewRestorationBash.Exit.MultipleCapChild
import SkewRestorationBash.Exit.MultipleBotChild

/-!
# The flags of a link are the mate's flags at the matching positions

The link `Z` is the sub-board of the mate's profile `P` on the flags `F, ..., L` (`L = F + n' + 1`)
without the row of the flag `u` and the column of the flag `v`, shifted by the last column `ζ_L`.
At a position `x` of `Z` strictly between `0` and its top, `x` is a retained row of `Z` exactly
when `x + ζ_L` is a retained row of `P` other than the deleted row `ξ_{u+1}`, and likewise for
columns.  The two true cuts of `Z` at its ends (`ξ_{F+1} < ζ_{F-1}`, `ξ_{L+2} < ζ_L`) are what
exclude the flags outside `F..L`.  This is the identification of the numerator's words with the
mate's words at the matching positions.
-/

namespace SkewRestorationBash

open SkewGluing

section Flags

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

theorem linkRowIndex_of_flag (h : LinkHyps P F v u n') {j : ℕ} (hj1 : F + 1 ≤ j)
    (hj2 : j ≤ F + n' + 1) (hju : j ≠ u) :
    ∃ k : ℕ, k < n' + 1 ∧ 1 ≤ k ∧ linkRowIndex F u k = j + 1 := by
  have hvu := h.hvu
  have hFv := h.hFv
  have huL := h.huL
  by_cases h1 : j < u
  · exact ⟨j - F, by omega, by omega, by unfold linkRowIndex; split_ifs <;> omega⟩
  · exact ⟨j - F - 1, by omega, by omega, by unfold linkRowIndex; split_ifs <;> omega⟩

theorem linkColIndex_of_flag (h : LinkHyps P F v u n') {j : ℕ} (hj1 : F ≤ j)
    (hj2 : j ≤ F + n') (hjv : j ≠ v) :
    ∃ k : ℕ, k < n' ∧ linkColIndex F v k = j := by
  have hvu := h.hvu
  have hFv := h.hFv
  have huL := h.huL
  by_cases h1 : j < v
  · exact ⟨j - F, by omega, by unfold linkColIndex; split_ifs <;> omega⟩
  · exact ⟨j - F - 1, by omega, by unfold linkColIndex; split_ifs <;> omega⟩

/-- **Rows of a link are the mate's rows.** -/
theorem link_row_mem_iff (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) {x : ℤ} (hx0 : 0 < x) (hxt : x < Q.xi 0)
    (hLcut : ∀ hlt : F + n' + 3 ≤ m, P.xi ⟨F + n' + 3, by omega⟩ <
      P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩) :
    x ∈ Set.range (fun k : Fin n' => Q.xi k.succ) ↔
      x + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ∈ Set.range (fun k : Fin m => P.xi k.succ) ∧
        x + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ≠ P.xi ⟨u + 1, by
          have := h.hL; have := h.huL; omega⟩ := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  have hcol : linkColIndex F v n' = F + n' + 1 := by
    unfold linkColIndex
    have : ¬ (F + n' < v) := by omega
    simp only [this, ↓reduceIte]
  have e0 : Q.xi 0 = P.xi ⟨F + 1, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    rw [hQx]
    change P.xi ⟨linkRowIndex F u 0, _⟩ - P.zeta ⟨linkColIndex F v (Fin.last n').val, _⟩ = _
    have e1 : (⟨linkRowIndex F u 0, by unfold linkRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨F + 1, by omega⟩ := Fin.ext (by simp only; unfold linkRowIndex; split_ifs <;> omega)
    have e2 : (⟨linkColIndex F v (Fin.last n').val, by
        unfold linkColIndex; split_ifs <;> simp only [Fin.val_last] <;> omega⟩ : Fin (m + 1)) =
        ⟨F + n' + 1, by omega⟩ := Fin.ext (by change linkColIndex F v n' = F + n' + 1; exact hcol)
    rw [e1, e2]
  rw [e0] at hxt
  constructor
  · rintro ⟨k, hk⟩
    change Q.xi k.succ = x at hk
    rw [linkQ_xi P h Q hQx k] at hk
    have hkk := k.isLt
    have hjj1 : 1 ≤ linkRowIndex F u (k.val + 1) := by unfold linkRowIndex; omega
    have hjjm : linkRowIndex F u (k.val + 1) ≤ m := by unfold linkRowIndex; split_ifs <;> omega
    have hjju : linkRowIndex F u (k.val + 1) ≠ u + 1 := by
      unfold linkRowIndex; split_ifs <;> omega
    have e : (⟨linkRowIndex F u (k.val + 1), by omega⟩ : Fin (m + 1)) =
        (⟨linkRowIndex F u (k.val + 1) - 1, by omega⟩ : Fin m).succ :=
      Fin.ext (by rw [Fin.val_succ]; show linkRowIndex F u (k.val + 1) = linkRowIndex F u (k.val + 1) - 1 + 1; omega)
    refine ⟨⟨⟨linkRowIndex F u (k.val + 1) - 1, by omega⟩, ?_⟩, ?_⟩
    · show P.xi (⟨linkRowIndex F u (k.val + 1) - 1, by omega⟩ : Fin m).succ = _
      rw [← e]; linarith
    · intro heq
      have hinj := P.xi_strictAnti.injective (a₁ := (⟨linkRowIndex F u (k.val + 1), by omega⟩ :
        Fin (m + 1))) (a₂ := ⟨u + 1, by omega⟩) (by
          change P.xi _ = P.xi _
          linarith)
      exact hjju (congrArg Fin.val hinj)
  · rintro ⟨⟨j, hj⟩, hne⟩
    -- j : Fin m, P.xi j.succ = x + ζ_L
    have hj1 : F + 1 ≤ j.val := by
      by_contra hcon
      have h1 : P.xi ⟨F + 1, by omega⟩ ≤ P.xi j.succ :=
        P.xi_strictAnti.antitone (Fin.le_def.mpr (by rw [Fin.val_succ]; show j.val + 1 ≤ F + 1; omega))
      linarith
    have hj2 : j.val ≤ F + n' + 1 := by
      by_contra hcon
      have hlt : F + n' + 3 ≤ m := by have := j.isLt; omega
      have h1 : P.xi j.succ ≤ P.xi ⟨F + n' + 3, by omega⟩ :=
        P.xi_strictAnti.antitone (Fin.le_def.mpr (by rw [Fin.val_succ]; show F + n' + 3 ≤ j.val + 1; omega))
      have := hLcut hlt
      linarith
    have hju : j.val ≠ u := by
      intro hju
      apply hne
      have hj' : P.xi j.succ = x + P.zeta ⟨F + n' + 1, by omega⟩ := hj
      rw [← hj']
      exact congrArg P.xi (Fin.ext (by rw [Fin.val_succ]; show j.val + 1 = u + 1; omega))
    obtain ⟨k, hk, hk1, hkr⟩ := linkRowIndex_of_flag P h hj1 hj2 hju
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    change Q.xi (⟨k - 1, by omega⟩ : Fin n').succ = x
    rw [linkQ_xi P h Q hQx]
    have e : (⟨linkRowIndex F u ((⟨k - 1, by omega⟩ : Fin n').val + 1), by
        have := k; unfold linkRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = j.succ :=
      Fin.ext (by try simp only [Fin.val_succ]; have : k - 1 + 1 = k := by omega
                  rw [this, hkr])
    have hj' : P.xi j.succ = x + P.zeta ⟨F + n' + 1, by omega⟩ := hj
    rw [e, hj']
    ring

/-- **Columns of a link are the mate's columns.** -/
theorem link_col_mem_iff (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    {x : ℤ} (hx0 : 0 < x) (hxt : x < Q.xi 0)
    (hFcut : ∀ hF : 0 < F, P.xi ⟨F + 1, by have := h.hL; omega⟩ <
      P.zeta ⟨F - 1, by have := h.hL; omega⟩) :
    x ∈ Set.range (fun k : Fin n' => Q.zeta k.castSucc) ↔
      x + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ∈
          Set.range (fun k : Fin m => P.zeta k.castSucc) ∧
        x + P.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ ≠ P.zeta ⟨v, by
          have := h.hL; have := h.hvu; have := h.huL; omega⟩ := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  have hcol : linkColIndex F v n' = F + n' + 1 := by
    unfold linkColIndex
    have : ¬ (F + n' < v) := by omega
    simp only [this, ↓reduceIte]
  have e0 : Q.xi 0 = P.xi ⟨F + 1, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    rw [hQx]
    change P.xi ⟨linkRowIndex F u 0, _⟩ - P.zeta ⟨linkColIndex F v (Fin.last n').val, _⟩ = _
    have e1 : (⟨linkRowIndex F u 0, by unfold linkRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨F + 1, by omega⟩ := Fin.ext (by simp only; unfold linkRowIndex; split_ifs <;> omega)
    have e2 : (⟨linkColIndex F v (Fin.last n').val, by
        unfold linkColIndex; split_ifs <;> simp only [Fin.val_last] <;> omega⟩ : Fin (m + 1)) =
        ⟨F + n' + 1, by omega⟩ := Fin.ext (by change linkColIndex F v n' = F + n' + 1; exact hcol)
    rw [e1, e2]
  rw [e0] at hxt
  constructor
  · rintro ⟨k, hk⟩
    change Q.zeta k.castSucc = x at hk
    rw [linkQ_zeta P h Q hQz k] at hk
    have hkk := k.isLt
    have hjjm : linkColIndex F v k.val < m := by unfold linkColIndex; split_ifs <;> omega
    have hjjv : linkColIndex F v k.val ≠ v := by unfold linkColIndex; split_ifs <;> omega
    refine ⟨⟨⟨linkColIndex F v k.val, hjjm⟩, ?_⟩, ?_⟩
    · show P.zeta (⟨linkColIndex F v k.val, hjjm⟩ : Fin m).castSucc = _
      have : P.zeta (⟨linkColIndex F v k.val, hjjm⟩ : Fin m).castSucc =
          P.zeta ⟨linkColIndex F v k.val, by omega⟩ := rfl
      rw [this]; linarith
    · intro heq
      have hinj := P.zeta_strictAnti.injective (a₁ := (⟨linkColIndex F v k.val, by omega⟩ :
        Fin (m + 1))) (a₂ := ⟨v, by omega⟩) (by
          change P.zeta _ = P.zeta _
          linarith)
      exact hjjv (congrArg Fin.val hinj)
  · rintro ⟨⟨j, hj⟩, hne⟩
    have hj' : P.zeta j.castSucc = x + P.zeta ⟨F + n' + 1, by omega⟩ := hj
    have hj1 : F ≤ j.val := by
      by_contra hcon
      have hF : 0 < F := by omega
      have h1 : P.zeta ⟨F - 1, by omega⟩ ≤ P.zeta j.castSucc :=
        P.zeta_strictAnti.antitone (Fin.le_def.mpr (by
          rw [Fin.val_castSucc]; show j.val ≤ F - 1 ; omega))
      have := hFcut hF
      linarith
    have hj2 : j.val ≤ F + n' := by
      by_contra hcon
      have h1 : P.zeta j.castSucc ≤ P.zeta ⟨F + n' + 1, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.le_def.mpr (by
          rw [Fin.val_castSucc]; show F + n' + 1 ≤ j.val; omega))
      linarith
    have hjv : j.val ≠ v := by
      intro hjv
      apply hne
      rw [← hj']
      exact congrArg P.zeta (Fin.ext (by rw [Fin.val_castSucc]; show j.val = v; omega))
    obtain ⟨k, hk, hkc⟩ := linkColIndex_of_flag P h hj1 hj2 hjv
    refine ⟨⟨k, hk⟩, ?_⟩
    change Q.zeta (⟨k, hk⟩ : Fin n').castSucc = x
    rw [linkQ_zeta P h Q hQz]
    have e : (⟨linkColIndex F v (⟨k, hk⟩ : Fin n').val, by
        unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = j.castSucc :=
      Fin.ext (by rw [Fin.val_castSucc]; show linkColIndex F v k = j.val; exact hkc)
    rw [e, hj']
    ring

section Caps

variable {f l : ℕ}

/-- **Rows of the top cap are the mate's rows.** -/
theorem cap_row_mem_iff (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQx : Q.xi = (capBoard P h).row) {x : ℤ} (hx0 : 0 < x)
    (hLcut : ∀ hlt : l + 2 ≤ m, P.xi ⟨l + 2, by omega⟩ < P.zeta ⟨l, by have := h.hl; omega⟩) :
    x ∈ Set.range (fun k : Fin l => Q.xi k.succ) ↔
      x + P.zeta ⟨l, by have := h.hl; omega⟩ ∈ Set.range (fun k : Fin m => P.xi k.succ) ∧
        x + P.zeta ⟨l, by have := h.hl; omega⟩ ≠ P.xi ⟨f + 1, by
          have := h.hl; have := h.hfl; omega⟩ := by
  have hl := h.hl
  have hfl := h.hfl
  constructor
  · rintro ⟨k, hk⟩
    change Q.xi k.succ = x at hk
    rw [capQ_xi P h Q hQx k] at hk
    have hkk := k.isLt
    have hjj1 : 1 ≤ capRowIndex f (k.val + 1) := by unfold capRowIndex; split_ifs <;> omega
    have hjjm : capRowIndex f (k.val + 1) ≤ m := by unfold capRowIndex; split_ifs <;> omega
    have hjjf : capRowIndex f (k.val + 1) ≠ f + 1 := by unfold capRowIndex; split_ifs <;> omega
    have e : (⟨capRowIndex f (k.val + 1), by omega⟩ : Fin (m + 1)) =
        (⟨capRowIndex f (k.val + 1) - 1, by omega⟩ : Fin m).succ :=
      Fin.ext (by rw [Fin.val_succ]; show capRowIndex f (k.val + 1) = capRowIndex f (k.val + 1) - 1 + 1; omega)
    refine ⟨⟨⟨capRowIndex f (k.val + 1) - 1, by omega⟩, ?_⟩, ?_⟩
    · show P.xi (⟨capRowIndex f (k.val + 1) - 1, by omega⟩ : Fin m).succ = _
      rw [← e]; linarith
    · intro heq
      have hinj := P.xi_strictAnti.injective (a₁ := (⟨capRowIndex f (k.val + 1), by omega⟩ :
        Fin (m + 1))) (a₂ := ⟨f + 1, by omega⟩) (by
          change P.xi _ = P.xi _
          linarith)
      exact hjjf (congrArg Fin.val hinj)
  · rintro ⟨⟨j, hj⟩, hne⟩
    have hj' : P.xi j.succ = x + P.zeta ⟨l, by omega⟩ := hj
    have hj2 : j.val ≤ l := by
      by_contra hcon
      have hlt : l + 2 ≤ m := by have := j.isLt; omega
      have h1 : P.xi j.succ ≤ P.xi ⟨l + 2, by omega⟩ :=
        P.xi_strictAnti.antitone (Fin.le_def.mpr (by
          rw [Fin.val_succ]; show l + 2 ≤ j.val + 1; omega))
      have := hLcut hlt
      linarith
    have hjf : j.val + 1 ≠ f + 1 := by
      intro hjf
      apply hne
      rw [← hj']
      exact congrArg P.xi (Fin.ext (by rw [Fin.val_succ]; show j.val + 1 = f + 1; omega))
    by_cases hjf' : j.val + 1 ≤ f
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      change Q.xi (⟨j.val, by omega⟩ : Fin l).succ = x
      rw [capQ_xi P h Q hQx]
      have e : (⟨capRowIndex f ((⟨j.val, by omega⟩ : Fin l).val + 1), by
          unfold capRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by rw [Fin.val_succ]; show capRowIndex f (j.val + 1) = j.val + 1
                    unfold capRowIndex; split_ifs <;> omega)
      rw [e, hj']; ring
    · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      change Q.xi (⟨j.val - 1, by omega⟩ : Fin l).succ = x
      rw [capQ_xi P h Q hQx]
      have e : (⟨capRowIndex f ((⟨j.val - 1, by omega⟩ : Fin l).val + 1), by
          unfold capRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by rw [Fin.val_succ]; show capRowIndex f (j.val - 1 + 1) = j.val + 1
                    unfold capRowIndex; split_ifs <;> omega)
      rw [e, hj']; ring

/-- **Columns of the top cap are the mate's columns.** -/
theorem cap_col_mem_iff (h : CapHyps P f l) (Q : SkewGluing.Profile l)
    (hQz : Q.zeta = (capBoard P h).col) {x : ℤ} (hx0 : 0 < x) :
    x ∈ Set.range (fun k : Fin l => Q.zeta k.castSucc) ↔
      x + P.zeta ⟨l, by have := h.hl; omega⟩ ∈ Set.range (fun k : Fin m => P.zeta k.castSucc) := by
  have hl := h.hl
  constructor
  · rintro ⟨k, hk⟩
    change Q.zeta k.castSucc = x at hk
    rw [capQ_zeta P h Q hQz k] at hk
    have hkk := k.isLt
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    show P.zeta (⟨k.val, by omega⟩ : Fin m).castSucc = _
    have : P.zeta (⟨k.val, by omega⟩ : Fin m).castSucc = P.zeta ⟨k.val, by omega⟩ := rfl
    rw [this]; linarith
  · rintro ⟨j, hj⟩
    have hj' : P.zeta j.castSucc = x + P.zeta ⟨l, by omega⟩ := hj
    have hj2 : j.val < l := by
      by_contra hcon
      have h1 : P.zeta j.castSucc ≤ P.zeta ⟨l, by omega⟩ :=
        P.zeta_strictAnti.antitone (Fin.le_def.mpr (by
          rw [Fin.val_castSucc]; show l ≤ j.val; omega))
      linarith
    refine ⟨⟨j.val, hj2⟩, ?_⟩
    change Q.zeta (⟨j.val, hj2⟩ : Fin l).castSucc = x
    rw [capQ_zeta P h Q hQz]
    have e : (⟨j.val, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by rw [Fin.val_castSucc])
    have e2 : P.zeta ⟨(⟨j.val, hj2⟩ : Fin l).val, by omega⟩ = P.zeta j.castSucc := by
      rw [← e]
    rw [e2, hj']; ring

end Caps

end Flags

section BotCaps

variable {m : ℕ} (P : SkewGluing.Profile m)

variable {f l n' : ℕ}

/-- **Rows of the bottom cap are the mate's rows below the occurrence.**  The shift is `ζ_m = 0`. -/
theorem bot_row_mem_iff (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) {x : ℤ} (hxt : x < Q.xi 0) :
    x ∈ Set.range (fun k : Fin n' => Q.xi k.succ) ↔ x ∈ Set.range (fun k : Fin m => P.xi k.succ) := by
  have hm := h.hm
  have hfl := h.hfl
  have hl := h.hl
  have hz : P.zeta ⟨m, by omega⟩ = 0 := P.zeta_last
  have e0 : Q.xi 0 = P.xi ⟨f + 1, by omega⟩ := by
    rw [hQx]
    change P.xi ⟨f + 1 + (0 : Fin (n' + 1)).val, _⟩ - P.zeta ⟨botColIndex f l (Fin.last n').val, _⟩ = _
    have e2 : (⟨botColIndex f l (Fin.last n').val, by
        simp only [Fin.val_last]; unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨m, by omega⟩ := Fin.ext (by
      simp only [Fin.val_last]; unfold botColIndex; split_ifs <;> omega)
    have e1 : (⟨f + 1 + (0 : Fin (n' + 1)).val, by omega⟩ : Fin (m + 1)) = ⟨f + 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [e1, e2, hz]; ring
  rw [e0] at hxt
  constructor
  · rintro ⟨k, hk⟩
    change Q.xi k.succ = x at hk
    rw [botQ_xi P h Q hQx k, hz] at hk
    have hkk := k.isLt
    refine ⟨⟨f + 1 + k.val, by omega⟩, ?_⟩
    show P.xi (⟨f + 1 + k.val, by omega⟩ : Fin m).succ = x
    have : P.xi (⟨f + 1 + k.val, by omega⟩ : Fin m).succ = P.xi ⟨f + 1 + (k.val + 1), by omega⟩ :=
      congrArg P.xi (Fin.ext (by rw [Fin.val_succ]; show f + 1 + k.val + 1 = f + 1 + (k.val + 1); omega))
    rw [this]; linarith
  · rintro ⟨j, hj⟩
    have hj' : P.xi j.succ = x := hj
    have hj1 : f + 1 ≤ j.val := by
      by_contra hcon
      have h1 : P.xi ⟨f + 1, by omega⟩ ≤ P.xi j.succ :=
        P.xi_strictAnti.antitone (Fin.le_def.mpr (by rw [Fin.val_succ]; show j.val + 1 ≤ f + 1; omega))
      linarith
    refine ⟨⟨j.val - (f + 1), by have := j.isLt; omega⟩, ?_⟩
    change Q.xi (⟨j.val - (f + 1), by have := j.isLt; omega⟩ : Fin n').succ = x
    rw [botQ_xi P h Q hQx, hz]
    have : P.xi ⟨f + 1 + ((⟨j.val - (f + 1), by have := j.isLt; omega⟩ : Fin n').val + 1), by
        have := j.isLt; simp only; omega⟩ = P.xi j.succ :=
      congrArg P.xi (Fin.ext (by rw [Fin.val_succ]; show f + 1 + (j.val - (f + 1) + 1) = j.val + 1; omega))
    rw [this, hj']; ring

/-- **Columns of the bottom cap are the mate's columns below the first flag, without the deleted
column `ζ_l`.** -/
theorem bot_col_mem_iff (h : BotCapHyps P f l n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col) {x : ℤ}
    (hxt : x < Q.xi 0)
    (hFcut : ∀ hF : 0 < f, P.xi ⟨f + 1, by have := h.hm; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hm; omega⟩) :
    x ∈ Set.range (fun k : Fin n' => Q.zeta k.castSucc) ↔
      x ∈ Set.range (fun k : Fin m => P.zeta k.castSucc) ∧ x ≠ P.zeta ⟨l, by
          have := h.hl; omega⟩ := by
  have hm := h.hm
  have hfl := h.hfl
  have hl := h.hl
  have hz : P.zeta ⟨m, by omega⟩ = 0 := P.zeta_last
  have e0 : Q.xi 0 = P.xi ⟨f + 1, by omega⟩ := by
    rw [hQx]
    change P.xi ⟨f + 1 + (0 : Fin (n' + 1)).val, _⟩ - P.zeta ⟨botColIndex f l (Fin.last n').val, _⟩ = _
    have e2 : (⟨botColIndex f l (Fin.last n').val, by
        simp only [Fin.val_last]; unfold botColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) =
        ⟨m, by omega⟩ := Fin.ext (by
      simp only [Fin.val_last]; unfold botColIndex; split_ifs <;> omega)
    have e1 : (⟨f + 1 + (0 : Fin (n' + 1)).val, by omega⟩ : Fin (m + 1)) = ⟨f + 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [e1, e2, hz]; ring
  rw [e0] at hxt
  constructor
  · rintro ⟨k, hk⟩
    change Q.zeta k.castSucc = x at hk
    rw [botQ_zeta P h Q hQz k, hz] at hk
    have hkk := k.isLt
    have hjm : botColIndex f l k.val < m := by unfold botColIndex; split_ifs <;> omega
    have hjl : botColIndex f l k.val ≠ l := by unfold botColIndex; split_ifs <;> omega
    refine ⟨⟨⟨botColIndex f l k.val, hjm⟩, ?_⟩, ?_⟩
    · show P.zeta (⟨botColIndex f l k.val, hjm⟩ : Fin m).castSucc = x
      have : P.zeta (⟨botColIndex f l k.val, hjm⟩ : Fin m).castSucc =
          P.zeta ⟨botColIndex f l k.val, by omega⟩ := rfl
      rw [this]; linarith
    · intro heq
      have hinj := P.zeta_strictAnti.injective (a₁ := (⟨botColIndex f l k.val, by omega⟩ :
        Fin (m + 1))) (a₂ := ⟨l, by omega⟩) (by
          change P.zeta _ = P.zeta _
          linarith)
      exact hjl (congrArg Fin.val hinj)
  · rintro ⟨⟨j, hj⟩, hne⟩
    have hj' : P.zeta j.castSucc = x := hj
    have hj1 : f ≤ j.val := by
      by_contra hcon
      have hF : 0 < f := by omega
      have h1 : P.zeta ⟨f - 1, by omega⟩ ≤ P.zeta j.castSucc :=
        P.zeta_strictAnti.antitone (Fin.le_def.mpr (by
          rw [Fin.val_castSucc]; show j.val ≤ f - 1; omega))
      have := hFcut hF
      linarith
    have hjl : j.val ≠ l := by
      intro hjl
      apply hne
      rw [← hj']
      exact congrArg P.zeta (Fin.ext (by rw [Fin.val_castSucc]; show j.val = l; omega))
    have hk : (if j.val < l then j.val - f else j.val - f - 1) < n' := by
      have := j.isLt; split_ifs <;> omega
    refine ⟨⟨(if j.val < l then j.val - f else j.val - f - 1), hk⟩, ?_⟩
    change Q.zeta (⟨(if j.val < l then j.val - f else j.val - f - 1), hk⟩ : Fin n').castSucc = x
    rw [botQ_zeta P h Q hQz, hz]
    have hbc : botColIndex f l (if j.val < l then j.val - f else j.val - f - 1) = j.val := by
      unfold botColIndex; split_ifs <;> omega
    have e : P.zeta ⟨botColIndex f l (⟨(if j.val < l then j.val - f else j.val - f - 1), hk⟩ :
        Fin n').val, by have := j.isLt; change botColIndex f l (if j.val < l then j.val - f
          else j.val - f - 1) < m + 1; omega⟩ = P.zeta j.castSucc :=
      congrArg P.zeta (Fin.ext (by
        rw [Fin.val_castSucc]
        exact hbc))
    rw [e, hj']; ring

end BotCaps

end SkewRestorationBash
