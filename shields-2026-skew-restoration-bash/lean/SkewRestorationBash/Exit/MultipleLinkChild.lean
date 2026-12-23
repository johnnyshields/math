/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkCut

/-!
# The interior blocks of a profile from its cuts

An interval of flags `a, ..., b` bounded by genuine cuts (or the ends of the list) and containing no
cut inside is exactly one interior block: its first flag is `a` and its last flag is `b`.  This
identifies the child of a link with an interior component of the link's own diagram.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- A flag interval bounded by cuts and free of inner cuts is the block of each of its flags. -/
theorem interiorBlock_fiber_of_cuts {n : ℕ} (P : CornerGluing.Profile n) {a b : ℕ} (hab : a ≤ b)
    (hb : b < n)
    (hleft : a = 0 ∨ ∀ h : a < n, (⟨a, h⟩ : Fin n) ∈ interiorCuts P)
    (hright : b + 1 = n ∨ ∀ h : b + 1 < n, (⟨b + 1, h⟩ : Fin n) ∈ interiorCuts P)
    (hin : ∀ (k : ℕ) (hk : k < n), a < k → k ≤ b → (⟨k, hk⟩ : Fin n) ∉ interiorCuts P)
    (j : Fin n) :
    interiorBlock P j = interiorBlock P ⟨a, by omega⟩ ↔ a ≤ j.val ∧ j.val ≤ b := by
  classical
  constructor
  · intro hj
    constructor
    · by_contra hlt
      have hja : j.val < a := by omega
      have ha0 : a ≠ 0 := by omega
      have hc : (⟨a, by omega⟩ : Fin n) ∈ interiorCuts P := by
        rcases hleft with h | h
        · exact absurd h ha0
        · exact h (by omega)
      have := interiorBlock_lt_of_cut P hc (show j < ⟨a, by omega⟩ from Fin.mk_lt_mk.mpr hja)
        (le_refl _)
      omega
    · by_contra hgt
      have hjb : b + 1 ≤ j.val := by omega
      have hc : (⟨b + 1, by omega⟩ : Fin n) ∈ interiorCuts P := by
        rcases hright with h | h
        · omega
        · exact h (by omega)
      have := interiorBlock_lt_of_cut P hc (show (⟨a, by omega⟩ : Fin n) < ⟨b + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_le_mk.mpr hjb |> fun h => (by exact h : (⟨b + 1, _⟩ : Fin n) ≤ j))
      omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · apply Finset.card_le_card
      intro k hk
      obtain ⟨hc, hkj⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      by_contra hna
      have hak : a < k.val := by
        have : ¬ k ≤ (⟨a, by omega⟩ : Fin n) := hna
        exact Fin.lt_def.mp (not_le.mp this)
      have hkj' : k.val ≤ j.val := Fin.le_def.mp hkj
      exact hin k.val k.isLt hak (by omega) hc
    · exact interiorBlock_mono P (Fin.mk_le_mk.mpr h1)

/-- The first and last flag of the block of a cut-bounded cut-free interval. -/
theorem interiorBlock_first_last_of_cuts {n : ℕ} (P : CornerGluing.Profile n) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n)
    (hleft : a = 0 ∨ ∀ h : a < n, (⟨a, h⟩ : Fin n) ∈ interiorCuts P)
    (hright : b + 1 = n ∨ ∀ h : b + 1 < n, (⟨b + 1, h⟩ : Fin n) ∈ interiorCuts P)
    (hin : ∀ (k : ℕ) (hk : k < n), a < k → k ≤ b → (⟨k, hk⟩ : Fin n) ∉ interiorCuts P) :
    interiorBlockFirst P ⟨a, by omega⟩ = ⟨a, by omega⟩ ∧
      interiorBlockLast P ⟨a, by omega⟩ = ⟨b, hb⟩ := by
  have hfib := interiorBlock_fiber_of_cuts P hab hb hleft hright hin
  have ha : (⟨a, by omega⟩ : Fin n) ∈ interiorBlockFiber P ⟨a, by omega⟩ := by simp
  have hbmem : (⟨b, hb⟩ : Fin n) ∈ interiorBlockFiber P ⟨a, by omega⟩ := by
    rw [mem_interiorBlockFiber]
    exact (hfib ⟨b, hb⟩).mpr ⟨hab, le_refl _⟩
  have hf := interiorBlockFirst_mem P (⟨a, by omega⟩ : Fin n)
  have hl := interiorBlockLast_mem P (⟨a, by omega⟩ : Fin n)
  rw [mem_interiorBlockFiber] at hf hl
  have hf' := (hfib _).mp hf
  have hl' := (hfib _).mp hl
  have hfa := (mem_interiorBlockFiber_iff P ⟨a, by omega⟩ ⟨a, by omega⟩).mp ha
  have hfb := (mem_interiorBlockFiber_iff P ⟨a, by omega⟩ ⟨b, hb⟩).mp hbmem
  have h1 : (interiorBlockFirst P ⟨a, by omega⟩).val ≤ a := Fin.le_def.mp hfa.1
  have h2 : b ≤ (interiorBlockLast P ⟨a, by omega⟩).val := Fin.le_def.mp hfb.2
  have h3 : a ≤ (interiorBlockFirst P ⟨a, by omega⟩).val := hf'.1
  have h4 : (interiorBlockLast P ⟨a, by omega⟩).val ≤ b := hl'.2
  constructor
  · exact Fin.ext (by change (interiorBlockFirst P ⟨a, _⟩).val = a; omega)
  · exact Fin.ext (by change (interiorBlockLast P ⟨a, _⟩).val = b; omega)

section QCuts

open SkewCofactorIndependence (BetaDiagram)

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- The cuts of the link profile are read off the parent's lists by the link's index functions. -/
theorem linkQ_cut_iff (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    (k : Fin n') (hk : 0 < k.val) :
    k ∈ interiorCuts (SkewRibbonPeriod.toCornerProfile Q) ↔
      P.xi ⟨linkRowIndex F u (k.val + 1), by
        have := h.hL; have := k.isLt; unfold linkRowIndex; split_ifs <;> omega⟩ <
        P.zeta ⟨linkColIndex F v (k.val - 1), by
          have := h.hL; have := k.isLt; unfold linkColIndex; split_ifs <;> omega⟩ := by
  have hL := h.hL
  have hk' := k.isLt
  unfold interiorCuts
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have hx : (SkewRibbonPeriod.toCornerProfile Q).xi k.succ = (linkBoard P h).row k.succ :=
    congrFun hQx k.succ
  have hz : (SkewRibbonPeriod.toCornerProfile Q).zeta (previousIndex k).castSucc =
      (linkBoard P h).col (previousIndex k).castSucc := congrFun hQz (previousIndex k).castSucc
  rw [hx, hz]
  constructor
  · rintro ⟨-, hlt⟩
    change P.xi ⟨linkRowIndex F u (k.val + 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ <
      P.zeta ⟨linkColIndex F v (k.val - 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ at hlt
    omega
  · intro hlt
    refine ⟨hk, ?_⟩
    change P.xi ⟨linkRowIndex F u (k.val + 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩ <
      P.zeta ⟨linkColIndex F v (k.val - 1), _⟩ - P.zeta ⟨linkColIndex F v n', _⟩
    omega

end QCuts

section ChildBlock

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **A regular child of the parent is an interior block of the link.**  The block of the parent
with flags `f, ..., l` strictly between the two occurrences is, shifted by `F + 1`, the interior block
of the link profile with flags `f - F - 1, ..., l - F - 1`. -/
theorem linkQ_child_block (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    {f l : ℕ} (hfl : f ≤ l) (hvf : v < f) (hlu : l < u)
    (hcutf : P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hL; have := h.huL; omega⟩)
    (hcutl : P.xi ⟨l + 2, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), f < j → j ≤ l →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩) :
    interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q)
        ⟨f - F - 1, by have := h.huL; have := h.hFv; omega⟩ =
      ⟨f - F - 1, by have := h.huL; have := h.hFv; omega⟩ ∧
    interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q)
        ⟨f - F - 1, by have := h.huL; have := h.hFv; omega⟩ =
      ⟨l - F - 1, by have := h.huL; have := h.hFv; omega⟩ := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  apply interiorBlock_first_last_of_cuts (SkewRibbonPeriod.toCornerProfile Q)
    (a := f - F - 1) (b := l - F - 1) (by omega) (by omega)
  · -- left cut
    by_cases ha : f - F - 1 = 0
    · exact Or.inl ha
    · right
      intro hlt
      rw [linkQ_cut_iff P h Q hQx hQz ⟨f - F - 1, hlt⟩ (by simp only; omega)]
      have e1 : (⟨linkRowIndex F u (f - F - 1 + 1), by unfold linkRowIndex; split_ifs <;> omega⟩ :
          Fin (m + 1)) = ⟨f + 1, by omega⟩ := by
        apply Fin.ext; unfold linkRowIndex; simp only; split_ifs <;> omega
      rw [e1]
      by_cases hv1 : F + (f - F - 1 - 1) < v
      · have e2 : (⟨linkColIndex F v (f - F - 1 - 1), by unfold linkColIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨f - 2, by omega⟩ := by
          apply Fin.ext; unfold linkColIndex; simp only; split_ifs <;> omega
        rw [e2]
        have h3 : P.zeta ⟨f - 1, by omega⟩ < P.zeta ⟨f - 2, by omega⟩ :=
          P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by omega))
        exact lt_trans hcutf h3
      · have e2 : (⟨linkColIndex F v (f - F - 1 - 1), by unfold linkColIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨f - 1, by omega⟩ := by
          apply Fin.ext; unfold linkColIndex; simp only; split_ifs <;> omega
        rw [e2]
        exact hcutf
  · -- right cut
    by_cases hb : l - F - 1 + 1 = n'
    · exact Or.inl hb
    · right
      intro hlt
      rw [linkQ_cut_iff P h Q hQx hQz ⟨l - F - 1 + 1, hlt⟩ (by simp only; omega)]
      have e2 : (⟨linkColIndex F v (l - F - 1 + 1 - 1), by unfold linkColIndex; split_ifs <;> omega⟩ :
          Fin (m + 1)) = ⟨l, by omega⟩ := by
        apply Fin.ext; unfold linkColIndex; simp only; split_ifs <;> omega
      rw [e2]
      by_cases hu1 : l + 1 < u
      · have e1 : (⟨linkRowIndex F u (l - F - 1 + 1 + 1), by unfold linkRowIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨l + 2, by omega⟩ := by
          apply Fin.ext; unfold linkRowIndex; simp only; split_ifs <;> omega
        rw [e1]; exact hcutl
      · have e1 : (⟨linkRowIndex F u (l - F - 1 + 1 + 1), by unfold linkRowIndex; split_ifs <;> omega⟩ :
            Fin (m + 1)) = ⟨l + 3, by omega⟩ := by
          apply Fin.ext; unfold linkRowIndex; simp only; split_ifs <;> omega
        rw [e1]
        have h3 : P.xi ⟨l + 3, by omega⟩ < P.xi ⟨l + 2, by omega⟩ :=
          P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
        exact lt_trans h3 hcutl
  · -- no inner cut
    intro k hk hak hkb hmem
    rw [linkQ_cut_iff P h Q hQx hQz ⟨k, hk⟩ (by simp only; omega)] at hmem
    have e1 : (⟨linkRowIndex F u (k + 1), by unfold linkRowIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨F + k + 2, by omega⟩ := by
      apply Fin.ext; unfold linkRowIndex; simp only; split_ifs <;> omega
    have e2 : (⟨linkColIndex F v (k - 1), by unfold linkColIndex; split_ifs <;> omega⟩ :
        Fin (m + 1)) = ⟨F + k, by omega⟩ := by
      apply Fin.ext; unfold linkColIndex; simp only; split_ifs <;> omega
    rw [e1, e2] at hmem
    have := hin (F + k + 1) (by omega) (by omega) (by omega)
    have e3 : (⟨F + k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨F + k, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e3] at this
    exact absurd hmem (not_lt.mpr this)

end ChildBlock

end SkewRestorationBash
