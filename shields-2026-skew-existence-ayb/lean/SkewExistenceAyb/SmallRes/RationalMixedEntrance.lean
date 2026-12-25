/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.CommonColors
import SkewExistenceAyb.CoreA.RationalMotion
import SkewExistenceAyb.SmallRes.MixedInsertionTest

/-!
# The entrance of the mixed insertion

`subsec:mixed-insertion`: for two coequal color installations `E + C_f`, `E + C_g` on a symmetric
pure erasure, `X = f - g` and `Y = f - ḡ` are odd, have disjoint supports, have motions, and the
motions satisfy `eq:mixed-insertion`.  Nothing is assumed about `X` and `Y`.

* `odd_of_mem_firstInsertionSpace`: on a symmetric erasure every list of `eq:first-insertion` is
  odd, since the board space contains the indicator of a position and its reflection.
* `mixed_lists`: `X` and `Y` satisfy `eq:first-insertion`; `Y` comes from the turn of `E + C_g`.
* `mixed_entrance`: the whole entrance, with `eq:mixed-insertion`.
-/

namespace SkewExistenceAyb.SmallRes

open Finset Matrix SkewGluing
open PowerSeries (coeff)

variable {E : Diagram} {N : ℕ} {S : Finset (Fin (N + 1))}

/-- **Oddness.**  On a symmetric pure erasure a list of `eq:first-insertion` is odd under the
reflection `i ↦ N - i`. -/
theorem odd_of_mem_firstInsertionSpace (h : SymmetricErasure E N S) {Z : S → ℚ}
    (hZ : Z ∈ firstInsertionSpace h.conn N S) (s t : S) (hst : s.1.val + t.1.val = N) :
    Z t = -Z s := by
  have ht : t.1 = s.1.rev := Fin.ext (by rw [Fin.val_rev]; omega)
  set A : Finset (Fin (N + 1)) := univ.filter fun j => j.val ∈ boundaryY E with hAdef
  have hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E := fun j => by simp [hAdef]
  set w : Fin (N + 1) → HField := fun j => if j = s.1 ∨ j = t.1 then 1 else 0 with hw
  have wrev : ∀ u : S, w u.1.rev = w u.1 := by
    intro u
    have e : (u.1.rev = s.1 ∨ u.1.rev = t.1) ↔ (u.1 = s.1 ∨ u.1 = t.1) := by
      rw [ht, Fin.rev_inj, Fin.rev_eq_iff, or_comm]
    simp only [hw, e]
  have board : w ∈ boardSpace (antiBoard N (reflectedRatio h.conn)) A S := by
    refine ⟨fun j _ hj => ite_eq_right ?_, fun i hi => ?_⟩
    · rintro (rfl | rfl)
      exacts [hj s.2, hj t.2]
    · rw [reflectedRatio_eq_one h.conn h.span_eq h.symm, antiBoard_one_mulVec]
      refine ite_eq_right fun c => ?_
      have hiS : i ∈ S := by
        rcases c with c | c
        · rw [Fin.rev_eq_iff, ← ht] at c
          exact c ▸ t.2
        · rw [ht, Fin.rev_inj] at c
          exact c ▸ s.2
      exact ((h.neutral i).1 hiS).1 ((hA i).1 hi)
  have q := quadratic_of_firstInsertion h.conn h.span_eq h.pos h.pure hA h.neutral Z hZ board
  have term : ∀ u : S, algebraMap ℚ HField (Z u) * w u.1
      * (antiBoard N (reflectedRatio h.conn) *ᵥ w) u.1
      = algebraMap ℚ HField (if u ∈ ({s, t} : Finset S) then Z u else 0) := by
    intro u
    have e : u ∈ ({s, t} : Finset S) ↔ u.1 = s.1 ∨ u.1 = t.1 := by
      rw [mem_insert, mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    rw [reflectedRatio_eq_one h.conn h.span_eq h.symm, antiBoard_one_mulVec, wrev]
    simp only [hw, e]
    split_ifs <;> simp
  rw [sum_congr rfl fun u _ => term u, ← map_sum, map_eq_zero, sum_ite_mem, univ_inter] at q
  by_cases e : s = t
  · subst e
    rw [pair_eq_singleton, sum_singleton] at q
    rw [q, neg_zero]
  · rw [sum_pair e] at q
    linear_combination q

/-- The color list `X = f - g`. -/
def colorX (Cf Cg : Finset ℕ) (k : Fin (N + 1)) : ℤ :=
  (if k.val ∈ Cf then 1 else 0) - (if k.val ∈ Cg then 1 else 0)

/-- The color list `Y = f - ḡ`. -/
def colorY (Cf Cg : Finset ℕ) (k : Fin (N + 1)) : ℤ :=
  (if k.val ∈ Cf then 1 else 0) - (if N - k.val ∈ Cg then 1 else 0)

/-- `X` vanishes only for equal color lists. -/
theorem colorX_eq_zero_iff (h : SymmetricErasure E N S) {Cf Cg : Finset ℕ} (hCf : Neutral E Cf)
    (hCg : Neutral E Cg) : (∀ k : Fin (N + 1), colorX Cf Cg k = 0) ↔ Cf = Cg := by
  refine ⟨fun c => ?_, fun c k => by rw [colorX, c, sub_self]⟩
  have at_ : ∀ k ≤ N, (k ∈ Cf ↔ k ∈ Cg) := by
    intro k hk
    have := c ⟨k, Nat.lt_succ_of_le hk⟩
    simp only [colorX] at this
    split_ifs at this <;> simp_all
  ext k
  exact ⟨fun c => (at_ k (h.span_eq ▸ (hCf k c).1)).1 c,
    fun c => (at_ k (h.span_eq ▸ (hCg k c).1)).2 c⟩

/-- `Y` vanishes only when the second color list is the turn of the first. -/
theorem colorY_eq_zero_iff {Cf Cg : Finset ℕ} :
    (∀ k : Fin (N + 1), colorY Cf Cg k = 0) ↔ ∀ k ≤ N, (k ∈ Cf ↔ N - k ∈ Cg) := by
  refine ⟨fun c k hk => ?_, fun c k => ?_⟩
  · have := c ⟨k, Nat.lt_succ_of_le hk⟩
    simp only [colorY] at this
    split_ifs at this <;> simp_all
  · simp only [colorY, c k.val (Nat.lt_succ_iff.1 k.isLt), sub_self]

/-- **The two lists of the mixed insertion satisfy `eq:first-insertion`.** -/
theorem mixed_lists (h : SymmetricErasure E N S) {Cf Cg : Finset ℕ} (hCf : Neutral E Cf)
    (hCg : Neutral E Cg) (hs : cellSchur (installed E Cf) = cellSchur (installed E Cg)) :
    (fun s : S => (colorX Cf Cg s.1 : ℚ)) ∈ firstInsertionSpace h.conn N S ∧
      (fun s : S => (colorY Cf Cg s.1 : ℚ)) ∈ firstInsertionSpace h.conn N S := by
  constructor
  · obtain ⟨-, -, hX, -⟩ := Closeout.sign_direct_installed_common h.conn h.span_eq h.pos h.pure
      h.neutral hCf hCg hs
    exact hX
  have hD := isConnectedSkew_installed h.conn hCf
  have hG := isConnectedSkew_installed h.conn hCg
  have hF := isConnectedSkew_rotate hG
  have spanD := (span_installed h.conn hCf).trans h.span_eq
  have spanG := (span_installed h.conn hCg).trans h.span_eq
  have spanF : span (rotate (installed E Cg)) = N := span_rotate.trans spanG
  -- a position of `f`, seen in `S`
  have memD : ∀ k, k ∈ Cf ↔ ∃ s : S, s.1.val ∈ Cf ∧ s.1.val = k := by
    refine fun k => ⟨fun hk => ?_, fun ⟨s, hs, e⟩ => e ▸ hs⟩
    obtain ⟨hle, hn⟩ := hCf k hk
    exact ⟨⟨⟨k, Nat.lt_succ_of_le (h.span_eq ▸ hle)⟩, (h.neutral _).2 hn⟩, hk, rfl⟩
  have le : ∀ {k}, k ∈ boundaryX E ∨ k ∈ boundaryY E → k ≤ N := fun hk =>
    h.span_eq ▸ hk.elim (fun c => (mem_boundaryX_iff.1 c).1) fun c => (mem_boundaryY_iff.1 c).1
  have symY : ∀ k ≤ N, k ∈ boundaryY E ↔ N - k ∈ boundaryX E := by
    intro k hk
    rw [h.symm _ (Nat.sub_le _ _), Nat.sub_sub_self hk]
  -- a reflected position of `g`, seen in `S`
  have memF : ∀ k ≤ N, N - k ∈ Cg → ∃ s : S, N - s.1.val ∈ Cg ∧ s.1.val = k := by
    intro k hk hc
    obtain ⟨-, hY, hX⟩ := hCg _ hc
    exact ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, (h.neutral _).2
      ⟨fun c => hX ((symY k hk).1 c), fun c => hY ((h.symm k hk).1 c)⟩⟩, hc, rfl⟩
  have FX : ∀ k, k ∈ boundaryX (rotate (installed E Cg))
      ↔ k ∈ boundaryX E ∨ ∃ s : S, N - s.1.val ∈ Cg ∧ s.1.val = k := by
    intro k
    rw [mem_boundaryX_rotate hG, spanG, mem_boundaryY_installed h.conn hCg]
    constructor
    · rintro ⟨hk, c | c⟩
      exacts [Or.inl ((h.symm k hk).2 c), Or.inr (memF k hk c)]
    · rintro (c | ⟨s, c, rfl⟩)
      · have hk := le (.inl c)
        exact ⟨hk, Or.inl ((h.symm k hk).1 c)⟩
      · exact ⟨Nat.lt_succ_iff.1 s.1.isLt, Or.inr c⟩
  have FY : ∀ k, k ∈ boundaryY (rotate (installed E Cg))
      ↔ k ∈ boundaryY E ∨ ∃ s : S, N - s.1.val ∈ Cg ∧ s.1.val = k := by
    intro k
    rw [mem_boundaryY_rotate hG, spanG, mem_boundaryX_installed h.conn hCg]
    constructor
    · rintro ⟨hk, c | c⟩
      exacts [Or.inl ((symY k hk).2 c), Or.inr (memF k hk c)]
    · rintro (c | ⟨s, c, rfl⟩)
      · have hk := le (.inr c)
        exact ⟨hk, Or.inl ((symY k hk).1 c)⟩
      · exact ⟨Nat.lt_succ_iff.1 s.1.isLt, Or.inr c⟩
  have key := (sign_direct_common_colors h.conn hD hF h.span_eq spanD spanF h.pure h.neutral
    h.pos (fun s => s.1.val ∈ Cf) (fun s => N - s.1.val ∈ Cg)
    (fun k => (mem_boundaryX_installed h.conn hCf k).trans (or_congr_right (memD k)))
    (fun k => (mem_boundaryY_installed h.conn hCf k).trans (or_congr_right (memD k)))
    FX FY (hs.trans (cellSchur_rotate _).symm)).1
  have e : (fun s : S => (colorDifference (S := S) (fun s => s.1.val ∈ Cf)
      (fun s => N - s.1.val ∈ Cg) s.1 : ℚ)) = fun s : S => (colorY Cf Cg s.1 : ℚ) := by
    funext s
    rw [colorDifference, dite_eq_left s.2, colorY]
  rw [e] at key
  exact key

/-- **The entrance of the mixed insertion.**  `X` and `Y` are odd, have disjoint supports, have
motions `x`, `y`, and `[z^N] P Q x y = 0` (`eq:mixed-insertion`).  The motion `x` is nonzero when
the color lists differ, and `y` is nonzero when the second is not the turn of the first. -/
theorem mixed_entrance (h : SymmetricErasure E N S) {Cf Cg : Finset ℕ} (hCf : Neutral E Cf)
    (hCg : Neutral E Cg) (hs : cellSchur (installed E Cf) = cellSchur (installed E Cg)) :
    (∀ k : Fin (N + 1), colorX Cf Cg k.rev = -colorX Cf Cg k) ∧
    (∀ k : Fin (N + 1), colorY Cf Cg k.rev = -colorY Cf Cg k) ∧
    (∀ k : Fin (N + 1), colorX Cf Cg k = 0 ∨ colorY Cf Cg k = 0) ∧
    ∃ x y : PowerSeries HField,
      IsMotion h.conn N (signAt S (colorX Cf Cg)) x ∧
      IsMotion h.conn N (signAt S (colorY Cf Cg)) y ∧
      coeff N (uS h.conn * signal h.conn N * x * y) = 0 ∧
      (Cf ≠ Cg → x ≠ 0) ∧ (¬(∀ k ≤ N, (k ∈ Cf ↔ N - k ∈ Cg)) → y ≠ 0) := by
  obtain ⟨hX, hY⟩ := mixed_lists h hCf hCg hs
  have rv : ∀ k : Fin (N + 1), k.rev.val = N - k.val := fun k => by rw [Fin.val_rev]; omega
  have le : ∀ k : Fin (N + 1), k.val ≤ N := fun k => Nat.lt_succ_iff.1 k.isLt
  have neutral : ∀ (C : Finset ℕ), Neutral E C → ∀ k : Fin (N + 1), k.val ∈ C → k ∈ S :=
    fun C hC k hk => (h.neutral k).2 (hC _ hk).2
  have closed : ∀ k ∈ S, k.rev ∈ S := by
    intro k hk
    obtain ⟨kY, kX⟩ := (h.neutral k).1 hk
    refine (h.neutral _).2 ?_
    rw [rv]
    refine ⟨fun c => kX ((h.symm _ (le k)).2 c), fun c => kY ?_⟩
    have := (h.symm _ (Nat.sub_le N k.val)).1 c
    rwa [Nat.sub_sub_self (le k)] at this
  have off : ∀ k ∉ S, colorX Cf Cg k = 0 ∧ colorY Cf Cg k = 0 := by
    intro k hk
    have f : k.val ∉ Cf := fun c => hk (neutral Cf hCf k c)
    have g : k.val ∉ Cg := fun c => hk (neutral Cg hCg k c)
    have g' : N - k.val ∉ Cg := fun c => by
      have := closed _ (neutral Cg hCg k.rev ((rv k).symm ▸ c))
      rw [Fin.rev_rev] at this
      exact hk this
    simp [colorX, colorY, f, g, g']
  have odd : ∀ (Z : Fin (N + 1) → ℤ), (∀ k ∉ S, Z k = 0) →
      (fun s : S => (Z s.1 : ℚ)) ∈ firstInsertionSpace h.conn N S →
      ∀ k, Z k.rev = -Z k := by
    intro Z zoff hZ k
    by_cases hk : k ∈ S
    · have := odd_of_mem_firstInsertionSpace h hZ ⟨k, hk⟩ ⟨k.rev, closed k hk⟩
        (by change k.val + k.rev.val = N; rw [rv]; have := le k; omega)
      exact_mod_cast this
    · have hk' : k.rev ∉ S := fun c => hk (by simpa using closed _ c)
      rw [zoff _ hk, zoff _ hk', neg_zero]
  have Xodd := odd _ (fun k hk => (off k hk).1) hX
  have Yodd := odd _ (fun k hk => (off k hk).2) hY
  have motion : ∀ Z : Fin (N + 1) → ℤ,
      (fun s : S => (Z s.1 : ℚ)) ∈ firstInsertionSpace h.conn N S →
      (∀ k ∉ S, Z k = 0) →
      ∃ x, IsMotion h.conn N (signAt S Z) x ∧ (x = 0 → ∀ k, Z k = 0) := by
    intro Z hZ zoff
    obtain ⟨x, hx⟩ := exists_rationalMotion (hE := h.conn) h.span_eq h.pos h.pure
      (A := univ.filter fun j => j.val ∈ boundaryY E) (by simp) h.neutral hZ
    refine ⟨x, ⟨hx.head, fun k hk hkY => ?_, hx.second⟩, fun x0 k => ?_⟩
    swap
    · by_cases hk : k ∈ S
      · have z := hx.list_eq_zero (hE := h.conn) h.span_eq h.pos h.neutral
          fun m _ => by rw [x0, map_zero]
        have := congrFun z ⟨k, hk⟩
        simp only [Pi.zero_apply] at this
        exact_mod_cast this
      · exact zoff k hk
    have e : extendList (fun s : S => (Z s.1 : ℚ)) k = (signAt S Z k : ℚ) := by
      let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      change extendList (fun s : S => (Z s.1 : ℚ)) j.val = (signAt S Z j.val : ℚ)
      by_cases hj : j ∈ S
      · rw [signAt_mem hj]
        exact extendList_apply (fun s : S => (Z s.1 : ℚ)) ⟨j, hj⟩
      · rw [signAt, dite_eq_left j.isLt, Fin.eta, ite_eq_right hj, Int.cast_zero]
        refine sum_eq_zero fun s _ => ite_eq_right fun c => hj ?_
        exact Fin.ext c ▸ s.2
    rw [hx.first k hk hkY, e, map_intCast, coeff_signDiag]
  obtain ⟨x, hx, x0⟩ := motion _ hX fun k hk => (off k hk).1
  obtain ⟨y, hy, y0⟩ := motion _ hY fun k hk => (off k hk).2
  refine ⟨Xodd, Yodd, fun k => ?_, x, y, hx, hy, ?_,
    fun ne c => ne ((colorX_eq_zero_iff h hCf hCg).1 (x0 c)),
    fun ne c => ne (colorY_eq_zero_iff.1 (y0 c))⟩
  · have o := Xodd k
    simp only [colorX, colorY, rv] at o ⊢
    split_ifs at o ⊢ <;> omega
  · refine mixed_insertion h hCf hCg hs (colorX Cf Cg) (colorY Cf Cg) (fun _ => rfl)
      (fun _ => rfl) (fun k _ => ?_) x y hx hy
    have o := Xodd k
    simpa only [colorX, rv] using o

end SkewExistenceAyb.SmallRes
