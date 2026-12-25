/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Facts

/-!
# The low line ratios from the ending masks

A head-one homogeneous input on a mask of excess one below the date uses only letters below the
date.  So the line ratios `c_h / c_i` of every level are low once the input of the level is the
homogeneous input of such a mask.

* `homog_low`: the letters of a head-one homogeneous input.
* `lineFacts_of_masks`: `LineFacts` with `m = D` from the ending masks.

That the lines of `eq:ending-line` are carried by such masks (the successive endings `E_i`, of
excess one) is not proved here.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **A head-one homogeneous input at excess one** on `[0, n]` uses only the letters through
`h_n`. -/
theorem homog_low {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    {v : Fin (n + 1) → HField} (hv : v ∈ homog S P) (head : v 0 = 1) (x : Fin (n + 1)) :
    v x ∈ lettersBefore (n + 1) := by
  have pos := head_forces_excess hv (by rw [head]; exact one_ne_zero)
  have h0S : (0 : Fin (n + 1)) ∈ S := by_contra fun c => by
    have := (mem_homog.1 hv).1 0 c
    rw [head] at this
    exact one_ne_zero this
  have z := pos 0
  have filt : ∀ s : Finset (Fin (n + 1)), s.filter (· ≤ 0) = s.filter (· = 0) := fun s =>
    filter_congr fun x _ => Fin.le_zero_iff
  have h0P : (0 : Fin (n + 1)) ∉ P := fun c => by
    rw [filt, filt, filter_eq', filter_eq', ite_eq_left c, ite_eq_left h0S] at z
    exact lt_irrefl _ z
  have erase : ∀ k : Fin (n + 1), ((S.erase 0).filter (· ≤ k)).card
      = (S.filter (· ≤ k)).card - 1 := by
    intro k
    have m : (0 : Fin (n + 1)) ∈ S.filter (· ≤ k) := mem_filter.2 ⟨h0S, Fin.zero_le k⟩
    rw [filter_erase, card_erase_of_mem m]
  let W : WeakMask n :=
    { S := S.erase 0
      P := P
      card_eq := by rw [card_erase_of_mem h0S, total, Nat.add_sub_cancel]
      weak := fun k => by
        rw [erase]
        have := pos k
        omega }
  have hW := W.isPaddedInverse
  set e : Fin (n + 1) → HField := Pi.single 0 1 with he
  set f : Fin (n + 1) → HField := heatSquare n *ᵥ e with hf
  have fval : ∀ p, f p = hK p.val := by
    intro p
    rw [hf, he, mulVec_single_one]
    change heatSquare n p 0 = _
    rw [heatSquare_eq_toep, toep, of_apply, ite_eq_left (Fin.zero_le p), Fin.val_zero,
      Nat.sub_zero, hS, PowerSeries.coeff_mk]
  have solve : (v - e) + W.inverse *ᵥ f = 0 := by
    refine eq_zero_of_paddedInverse hW _ (fun y hy => ?_) (fun p hp => ?_)
    · have l : (W.inverse *ᵥ f) y = 0 := by
        change ∑ p, W.inverse y p * f p = 0
        exact sum_eq_zero fun p _ => by
          rw [show W.inverse y p = 0 from by_contra fun c => hy (hW.support _ _ c).1, zero_mul]
      rw [Pi.add_apply, l, add_zero, Pi.sub_apply]
      rcases eq_or_ne y 0 with rfl | y0
      · rw [head, he, Pi.single_eq_same, sub_self]
      · rw [he, Pi.single_eq_of_ne y0, sub_zero]
        exact (mem_homog.1 hv).1 y fun c => hy (mem_erase.2 ⟨y0, c⟩)
    · have l : (heatSquare n *ᵥ (W.inverse *ᵥ f)) p = f p := by
        rw [mulVec_mulVec]
        change ∑ q, (heatSquare n * W.inverse) p q * f q = f p
        rw [sum_eq_single p]
        · rw [hW.right p hp p hp, ite_eq_left rfl, one_mul]
        · intro q _ hq
          by_cases hqP : q ∈ W.P
          · rw [hW.right p hp q hqP, ite_eq_right hq.symm, zero_mul]
          · rw [show (heatSquare n * W.inverse) p q = 0 from by
              rw [mul_apply]
              exact sum_eq_zero fun y _ => by
                rw [show W.inverse y q = 0 from by_contra fun c => hqP (hW.support _ _ c).2,
                  mul_zero],
              zero_mul]
        · exact fun c => absurd (mem_univ _) c
      rw [mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply, (mem_homog.1 hv).2 p hp, l,
        ← hf, zero_sub, neg_add_cancel]
  have el : e x ∈ lettersBefore (n + 1) := by
    rw [he]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [Pi.single_eq_same]
      exact one_mem _
    · rw [Pi.single_eq_of_ne hx]
      exact zero_mem _
  have vx : v x = e x - (W.inverse *ᵥ f) x := by
    have := congrFun solve x
    rw [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this
    linear_combination this
  rw [vx]
  refine sub_mem el ?_
  change ∑ p, W.inverse x p * f p ∈ _
  refine sum_mem fun p _ => mul_mem ?_ ?_
  · have := inverse_low W (Fin.last n) W.isStop_last x p (Fin.le_last _) (Fin.le_last _)
    rwa [Fin.val_last] at this
  · rw [fval]
    exact hK_mem_lettersBefore p.isLt

variable {M : ℕ} (F : ForceData M)

/-- **`LineFacts` from the ending masks.**  `V i` is the input of the ending of level `i`: head
one, homogeneous on a mask of excess one before the date, on the line `eq:ending-line`.  `A`
carries the unit, with a cut before each date. -/
theorem lineFacts_of_masks (c : ℕ → HField) (DM : F.D ≤ M + 1)
    (chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k →
      F.data.rem (F.data.t h) < F.data.rem (F.data.t i))
    (c0 : ∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0)
    {A : Diagram} (hA : IsConnectedSkew A) (unit : F.unit = uS hA)
    (cutA : ∀ h, F.level ≤ h → h ≤ F.data.k → IsCut A (F.date h - 1))
    (V : ℕ → PowerSeries HField)
    (ending : ∀ i, F.level < i → i ≤ F.data.k →
      ∃ S P : Finset (Fin (F.date i - 1 + 1)), S.card = P.card + 1 ∧
        vec (F.date i - 1) (V i) ∈ homog S P ∧ coeff 0 (V i) = 1)
    (line : ∀ i, F.level < i → i ≤ F.data.k → PowerSeries.X ^ F.date i ∣
      V i - F.unit * ∑ h ∈ Icc F.level i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (F.date i - F.date h)) :
    LineFacts F c F.D := by
  have datepos : ∀ h, 0 < F.date h := fun h => by
    have := F.dist_pos
    unfold ForceData.date
    omega
  have unit_low : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
      coeff t F.unit ∈ lettersBefore (F.date h) := fun h h1 h2 => by
    rw [unit]
    exact unit_low_before hA (datepos h) (cutA h h1 h2)
  have apart := dates_apart F chain
  have D0 : 0 < F.D := F.data.t_pos (le_trans F.level_le (Nat.le_succ _))
  refine
    { le_size := DM
      two_z := two_z_le_D F
      ne_zero := c0
      ratio_low := fun h i li ik lh hi => ?_
      dates := apart
      unit_low := unit_low }
  obtain ⟨S, P, total, mem, head⟩ := ending i li ik
  have dp := datepos i
  have low : ∀ t < F.date i, coeff t (V i) ∈ lettersBefore (F.date i) := by
    intro t ht
    have l := homog_low total mem head ⟨t, by omega⟩
    exact lettersBefore_mono (by omega) l
  have mono : ∀ x ∈ Icc F.level i, ∀ y ∈ Icc F.level i, x < y → F.date x < F.date y := by
    intro x hx y hy xy
    rw [mem_Icc] at hx hy
    have := apart x y hx.1 xy (le_trans hy.2 ik)
    omega
  refine ratio_low_of_line (Icc F.level i) (fun h => c h / c i) F.date (F.date i)
    (fun x hx => ?_) (fun x _ => datepos x) (fun x hx y hy e => ?_) F.unit (V i)
    F.unit_head (unit_low i li.le ik) low (line i li ik) h (mem_Icc.2 ⟨lh, hi⟩)
  · rcases eq_or_lt_of_le (mem_Icc.1 hx).2 with e | e
    · rw [e]
    · exact (mono x hx i (mem_Icc.2 ⟨li.le, le_rfl⟩) e).le
  · rcases lt_trichotomy x y with c' | c' | c'
    · exact absurd e (mono x (mem_coe.1 hx) y (mem_coe.1 hy) c').ne
    · exact c'
    · exact absurd e.symm (mono y (mem_coe.1 hy) x (mem_coe.1 hx) c').ne

end SkewExistenceAyb.Forces
