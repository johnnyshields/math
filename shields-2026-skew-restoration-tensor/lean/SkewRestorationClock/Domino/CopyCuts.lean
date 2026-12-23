/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyCuts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyMinor
import SkewRestorationClock.Domino.CopyFinal

/-!
# The greatest corner is the extreme of a weak component

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`): "It is an extreme of an actual weak component: the outside cuts bound the reach."

For the padded inverse `L` of the Toeplitz block `M_𝓗[I, C]`, a nonzero entry `(a, c)` of maximal
reach has the outside cuts at `a` and at `c + 1`.  Both weak heights `cnt C t - cnt I t` are
nonnegative (`cnt_le_of_paddedInverse`) and vanish exactly at cuts (`L_cut_zero`); if the height at
`c` (resp. just before `a`) were positive, the component would continue to the first return `T` of
the height to zero (resp. back to the last return), and the entry `(a, T)` (resp. `(a', c)`) would
be nonzero by `L_ne_zero_of_height` and of greater reach.  `cornerCuts` is the statement
`CornerCuts` used by `ceilCopy_of_cuts`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset PowerSeries

variable {m : ℕ}

theorem cnt_mono {S : Finset (Fin (m + 1))} {s t : ℕ} (h : s ≤ t) : cnt S s ≤ cnt S t := by
  unfold cnt
  refine Finset.card_le_card (fun c hc => ?_)
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.trans h⟩

theorem cnt_top (S : Finset (Fin (m + 1))) : cnt S m = S.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem]
  intro c _
  have := c.2
  omega

theorem cnt_pred_of_notMem {S : Finset (Fin (m + 1))} {t : ℕ} (ht : 0 < t) (hlt : t < m + 1)
    (hn : (⟨t, hlt⟩ : Fin (m + 1)) ∉ S) : cnt S t = cnt S (t - 1) := by
  unfold cnt
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hc, hct⟩
    refine ⟨hc, ?_⟩
    by_contra hne
    have : c = ⟨t, hlt⟩ := Fin.ext (by simp only; omega)
    exact hn (this ▸ hc)
  · rintro ⟨hc, hct⟩
    exact ⟨hc, by omega⟩

theorem toep_eq_mulMat (m : ℕ) : toep (m + 1) jtSeries = mulMat m jtSeries := by
  ext i c
  rw [toep_apply, mulMat_apply]

/-- **Core of `CornerCuts`** over `Fin (m + 1)`. -/
theorem corner_cuts_core {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {R : ℕ}
    {a c : Fin (m + 1)} (hreach : ∀ x k : Fin (m + 1), (x : ℕ) + R < (k : ℕ) → L x k = 0)
    (hac : (a : ℕ) + R = c) (hne : L a c ≠ 0) :
    (∀ x k : Fin (m + 1), x < a → a ≤ k → L x k = 0) ∧
      (∀ x k : Fin (m + 1), x ≤ c → c < k → L x k = 0) := by
  classical
  have hlow : ∀ i c : Fin (m + 1), i < c → mulMat m jtSeries i c = 0 :=
    fun i c hic => mulMat_lower jtSeries i c hic
  have hH1 := cnt_le_of_paddedInverse hL hlow
  have hcard := hL.card_eq
  have ha : a ∈ C := by
    by_contra h; exact hne (hL.row_eq_zero a h c)
  have hb : c ∈ I := by
    by_contra h; exact hne (hL.col_eq_zero a c h)
  have hacle : a ≤ c := Fin.le_def.mpr (by omega)
  -- the height is positive on `[a, c)`
  have hpos0 : ∀ t : ℕ, (a : ℕ) ≤ t → t < (c : ℕ) → cnt I t < cnt C t := by
    intro t hat htc
    by_contra hge
    have heq : cnt I t = cnt C t := le_antisymm (hH1 t) (not_lt.mp hge)
    exact hne (L_cut_zero hL hlow heq hat htc)
  have hcm : (c : ℕ) ≤ m := by have := c.2; omega
  -- the cut after `c`
  have hR : cnt I c = cnt C c := by
    by_contra hRne
    have hRlt : cnt I c < cnt C c := lt_of_le_of_ne (hH1 c) hRne
    have hex : ∃ t : ℕ, (c : ℕ) < t ∧ cnt I t = cnt C t := by
      refine ⟨m, ?_, by rw [cnt_top, cnt_top, hcard]⟩
      by_contra hcon
      have hcm' : (c : ℕ) = m := by omega
      rw [hcm', cnt_top, cnt_top, hcard] at hRne
      exact hRne rfl
    have hT := Nat.find_spec hex
    have hTmin : ∀ s, s < Nat.find hex → ¬ ((c : ℕ) < s ∧ cnt I s = cnt C s) :=
      fun s hs => Nat.find_min hex hs
    have hTle : Nat.find hex ≤ m := Nat.find_min' hex ⟨by
      by_contra hcon
      have hcm' : (c : ℕ) = m := by omega
      rw [hcm', cnt_top, cnt_top, hcard] at hRne
      exact hRne rfl, by rw [cnt_top, cnt_top, hcard]⟩
    set T := Nat.find hex with hTdef
    have hTpos : ∀ s : ℕ, (a : ℕ) ≤ s → s < T → cnt I s < cnt C s := by
      intro s has hsT
      by_cases hsc : s < (c : ℕ)
      · exact hpos0 s has hsc
      · by_cases hsc' : s = (c : ℕ)
        · rw [hsc']; exact hRlt
        · have hcs : (c : ℕ) < s := by omega
          have := hTmin s hsT
          have hne' : cnt I s ≠ cnt C s := fun h => this ⟨hcs, h⟩
          exact lt_of_le_of_ne (hH1 s) hne'
    have hTI : (⟨T, by omega⟩ : Fin (m + 1)) ∈ I := by
      by_contra hn
      have hT1 : 0 < T := by have := hT.1; omega
      have e := cnt_pred_of_notMem (S := I) hT1 (by omega) hn
      have h1 := hTpos (T - 1) (by have := hT.1; omega) (by omega)
      have h2 := cnt_mono (S := C) (s := T - 1) (t := T) (by omega)
      have := hT.2
      omega
    have hLne := L_ne_zero_of_height hL ha hTI (Fin.le_def.mpr (by have := hT.1; simp only; omega))
      (fun t hat htT => hTpos t hat htT)
    exact hLne (hreach a ⟨T, by omega⟩ (by have := hT.1; simp only; omega))
  -- the cut before `a`
  have hLcut : ∀ x : ℕ, cnt I x = cnt C x → ∀ x' k : Fin (m + 1), (x' : ℕ) ≤ x → x < (k : ℕ) →
      L x' k = 0 := fun x hx x' k h1 h2 => L_cut_zero hL hlow hx h1 h2
  refine ⟨?_, fun x k hxc hck => hLcut c hR x k (Fin.le_def.mp hxc) (Fin.lt_def.mp hck)⟩
  intro x k hxa hak
  have hxa' := Fin.lt_def.mp hxa
  have hapos : 0 < (a : ℕ) := by omega
  have hL' : cnt I ((a : ℕ) - 1) = cnt C ((a : ℕ) - 1) := by
    by_contra hRne
    have hRlt : cnt I ((a : ℕ) - 1) < cnt C ((a : ℕ) - 1) := lt_of_le_of_ne (hH1 _) hRne
    have hex : ∃ t : ℕ, ∀ s : ℕ, t ≤ s → s < (a : ℕ) → cnt I s < cnt C s := by
      refine ⟨(a : ℕ) - 1, fun s hs hsa => ?_⟩
      have : s = (a : ℕ) - 1 := by omega
      rw [this]; exact hRlt
    have hA := Nat.find_spec hex
    set a' := Nat.find hex with ha'def
    have ha'le : a' ≤ (a : ℕ) - 1 := Nat.find_min' hex (fun s hs hsa => by
      have : s = (a : ℕ) - 1 := by omega
      rw [this]; exact hRlt)
    have ha'C : (⟨a', by omega⟩ : Fin (m + 1)) ∈ C := by
      by_contra hn
      have hlt := hA a' le_rfl (by omega)
      by_cases ha'0 : a' = 0
      · -- `cnt C 0 ≤ cnt I 0` when `0 ∉ C`
        have h0 : cnt C 0 = 0 := by
          unfold cnt
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c hc hc0
          have : c = ⟨a', by omega⟩ := Fin.ext (by simp only; omega)
          exact hn (this ▸ hc)
        rw [ha'0] at hlt
        omega
      · have hpos' : 0 < a' := Nat.pos_of_ne_zero ha'0
        have e := cnt_pred_of_notMem (S := C) hpos' (by omega) hn
        have hmin : ¬ ∀ s : ℕ, a' - 1 ≤ s → s < (a : ℕ) → cnt I s < cnt C s :=
          Nat.find_min hex (by omega)
        have hge : cnt C (a' - 1) ≤ cnt I (a' - 1) := by
          by_contra hlt'
          apply hmin
          intro s hs hsa
          by_cases hsa' : s = a' - 1
          · rw [hsa']; exact not_le.mp hlt'
          · exact hA s (by omega) hsa
        have := cnt_mono (S := I) (s := a' - 1) (t := a') (by omega)
        omega
    have hpos' : ∀ t : ℕ, a' ≤ t → t < (c : ℕ) → cnt I t < cnt C t := by
      intro t hat htc
      by_cases hta : t < (a : ℕ)
      · exact hA t hat hta
      · exact hpos0 t (by omega) htc
    have hLne := L_ne_zero_of_height hL ha'C hb (Fin.le_def.mpr (by simp only; omega)) hpos'
    exact hLne (hreach ⟨a', by omega⟩ c (by simp only; omega))
  exact hLcut _ hL' x k (by omega) (by have := Fin.le_def.mp hak; omega)

/-- **`CornerCuts`**: the greatest corner is the extreme of a weak component. -/
theorem cornerCuts : CornerCuts := by
  intro p L C I hL R a c hreach hac hne
  cases p with
  | zero => exact Fin.elim0 a
  | succ m =>
    rw [toep_eq_mulMat] at hL
    exact corner_cuts_core hL hreach hac hne

/-- **`eq:copy` of `lem:ceiling` from `thm:pitch`.** -/
theorem ceilCopy_of_pitch (hThm : ThmPitch) : CeilCopy :=
  ceilCopy_of_cuts hThm cornerCuts

end SkewRestorationClock.Domino
