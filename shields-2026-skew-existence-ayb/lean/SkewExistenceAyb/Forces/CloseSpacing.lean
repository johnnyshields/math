/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.TwoForce
import SkewExistenceAyb.Forces.WholeWord

/-!
# `lem:whole-force` at the closest spacing

* `CloseWindow`, `CloseSetting`: the bottom two levels are a distance `D` apart, the bottom gap ends
  before `D`, the slab and the next gap before `D + z`.
* `whole_force_close`: `WholeForceStatement CloseSetting`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.History
open PowerSeries (coeff)

variable {M : ℕ}

/-- The facts of a window at one admissible offset, at the closest spacing `D`. -/
structure CloseWindow (F : ForceData M) (A : Diagram) (s₁ s₂ s₃ D : ℕ) (c : ℕ → HField) (m : ℕ)
    (w : Fin (M + 1)) (δ : ℕ) : Prop where
  /-- The functional of the top level vanishes (`eq:force-functional`). -/
  top : ∑ h ∈ Icc F.level F.data.k, c h / c F.data.k * ∑ l : Fin (M + 1),
    ((F.gap h).stopPostRow F.unit w (F.α w.val) l - F.slab.stopPostRow F.unit w (F.α w.val) l)
      * postForce F.unit (F.date h) l.val = 0
  /-- The upper rows agree from column `m` on. -/
  upper_end : ∀ h, F.level < h → h ≤ F.data.k → ∀ l : Fin (M + 1), m ≤ l.val →
    (F.gap h).stopPostRow F.unit w (F.α w.val) l = F.slab.stopPostRow F.unit w (F.α w.val) l
  /-- The rows below an upper level use the letters below its date. -/
  upper_low : ∀ h i, F.level < i → i ≤ F.data.k → F.level ≤ h → h ≤ i → ∀ l : Fin (M + 1),
    (F.gap h).stopPostRow F.unit w (F.α w.val) l - F.slab.stopPostRow F.unit w (F.α w.val) l
      ∈ lettersBefore (F.date i)
  /-- The whole of the bottom gap ends before `D`. -/
  gap_short : ((F.gap F.level).stopFrom w).val < D
  /-- The whole of the slab ends before `D + z`. -/
  slab_short : (F.slab.stopFrom w).val < D + F.z
  /-- The whole of the next gap ends before `D + z`. -/
  next_short : ((F.gap (F.level + 1)).stopFrom w).val < D + F.z
  /-- The openings of the bottom gap (`Opened`). -/
  gap_open : Opened A s₁ M F.z δ w.val
  /-- The openings of the slab (`Opened`). -/
  slab_open : Opened A s₂ M F.z δ w.val
  /-- The openings of the next gap (`Opened`). -/
  next_open : Opened A s₃ M F.z δ w.val

/-- **The setting of `lem:whole-force` at the closest spacing**: the bottom gap, the slab and the
next gap are gap masks of the unit's word, the next date is `z + D` with `2z ≤ D`, and the higher
dates are `m ≥ D + z` further on. -/
def CloseSetting (F : ForceData M) : Prop :=
  ∃ (A : Diagram) (hA : IsConnectedSkew A) (s₁ s₂ s₃ D : ℕ) (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (s₃0 : 0 < s₃)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + M))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + M))
    (cut₃₀ : IsCut A (s₃ - 1)) (cut₃₁ : IsCut A (s₃ + M)),
    s₁ + M < span A ∧ s₂ + M < span A ∧ s₃ + M < span A ∧ F.unit = uS hA ∧ IsCut A (F.z - 1) ∧
    F.gap F.level = gapMask hA s₁0 cut₁₀ cut₁₁ ∧ F.slab = gapMask hA s₂0 cut₂₀ cut₂₁ ∧
    F.gap (F.level + 1) = gapMask hA s₃0 cut₃₀ cut₃₁ ∧
    F.level < F.data.k ∧ F.date (F.level + 1) = D + F.z ∧ 2 * F.z ≤ D ∧
    ∃ (c : ℕ → HField) (m : ℕ), m ≤ M + 1 ∧ D + F.z ≤ m ∧
      (∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0) ∧
      (∀ h i, F.level < i → i ≤ F.data.k → F.level ≤ h → h ≤ i →
        c h / c i ∈ lettersBefore (F.date i)) ∧
      (∀ h i, F.level ≤ h → h ≤ i → i ≤ F.data.k → F.date h ≤ F.date i) ∧
      (∀ h i, F.level ≤ h → h < i → F.level + 1 < i → i ≤ F.data.k →
        F.date h + m ≤ F.date i) ∧
      (∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
        coeff t F.unit ∈ lettersBefore (F.date h)) ∧
      ∀ (δ : ℕ) (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
        (∀ i, 0 < i → i < δ → F.α i = 0) →
        (∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0) →
        (w.val = δ ∨ ∃ p, F.data.IsLastSource δ p ∧ p < F.z ∧ w.val < δ + p) →
        CloseWindow F A s₁ s₂ s₃ D c m w δ

private theorem row_short (W : WeakMask M) (u : PowerSeries HField) (w : Fin (M + 1))
    (η : HField) {b : ℕ} (h : (W.stopFrom w).val < b) (l : Fin (M + 1)) (hl : b ≤ l.val) :
    W.stopPostRow u w η l = 0 :=
  stopPostRow_eq_zero W u w η l (Fin.lt_def.2 (by omega))

/-- **`lem:whole-force` at the closest spacing** (`eq:two-forces`). -/
theorem whole_force_close : WholeForceStatement (M := M) CloseSetting := by
  intro F ⟨A, hA, s₁, s₂, s₃, D, s₁0, s₂0, s₃0, cut₁₀, cut₁₁, cut₂₀, cut₂₁, cut₃₀, cut₃₁,
    g₁, g₂, g₃, unit, cutA, gapW, slabW, nextW, lk, next, zD,
    c, m, mM, Dm, c0, hc, mono, gap, hu, window⟩ ha δ w δ0 δw wz zeros cut adm i hi hik
  induction hn : w.val using Nat.strong_induction_on generalizing w δ i with
  | _ N ih =>
    subst hn
    have z0 : 0 < F.z := by omega
    have W := window δ w δ0 δw wz zeros cut adm
    have earlier : ∀ (t : Fin (M + 1)), 0 < t.val → t.val < δ → ∀ h, F.level ≤ h →
        h ≤ F.data.k → (F.gap h).stopPostRow F.unit t 0 = F.slab.stopPostRow F.unit t 0 := by
      intro t t0 tδ h h1 h2
      have αt : F.α t.val = 0 := zeros _ t0 tδ
      rw [← αt]
      exact ih t.val (by omega) t.val t t0 le_rfl (by omega)
        (fun s s0 st => zeros s s0 (by omega)) (fun y _ => by rw [αt, dh_zero])
        (Or.inl rfl) h h1 h2 rfl
    set η := F.α w.val with hη
    set H : ℕ → Fin (M + 1) → HField := fun h => (F.gap h).stopPostRow F.unit w η with hH
    set S : Fin (M + 1) → HField := F.slab.stopPostRow F.unit w η with hS
    have gapRow : H F.level
        = postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η := by
      simp only [hH, unit, gapW]
      exact stopPostRow_eq _ _ _ _
    have slabRow : S = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
      rw [hS, unit, slabW]
      exact stopPostRow_eq _ _ _ _
    have nextRow : H (F.level + 1)
        = postRow (uS hA) (gapMask hA s₃0 cut₃₀ cut₃₁).inverse w η := by
      simp only [hH, unit, nextW]
      exact stopPostRow_eq _ _ _ _
    have short₁ : ∀ l : Fin (M + 1), D ≤ l.val → H F.level l = 0 := fun l hl =>
      row_short _ _ _ _ W.gap_short l hl
    have short₂ : ∀ l : Fin (M + 1), D + F.z ≤ l.val → S l = 0 := fun l hl =>
      row_short _ _ _ _ W.slab_short l hl
    have short₃ : ∀ l : Fin (M + 1), D + F.z ≤ l.val → H (F.level + 1) l = 0 := fun l hl =>
      row_short _ _ _ _ W.next_short l hl
    have vanish : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ l : Fin (M + 1), m ≤ l.val →
        H h l - S l = 0 := by
      intro h h1 h2 l hl
      rcases eq_or_lt_of_le h1 with q | q
      · subst q
        rw [short₁ l (by omega), short₂ l (by omega), sub_zero]
      · exact sub_eq_zero.2 (W.upper_end h q h2 l hl)
    have shorten : ∀ h, F.level ≤ h → h ≤ F.data.k →
        ∑ l : Fin m, (H h (Fin.castLE mM l) - S (Fin.castLE mM l)) * postForce F.unit (F.date h) l
          = ∑ l : Fin (M + 1), (H h l - S l) * postForce F.unit (F.date h) l := by
      intro h h1 h2
      refine sum_of_injOn (Fin.castLE mM) (Fin.castLE_injective mM).injOn
        (fun _ _ => mem_coe.2 (mem_univ _)) (fun l _ hl => ?_) (fun _ _ => rfl)
      have : m ≤ l.val := by
        by_contra c'
        exact hl ⟨⟨l.val, by omega⟩, mem_coe.2 (mem_univ _), Fin.ext rfl⟩
      rw [vanish h h1 h2 l this, zero_mul]
    obtain ⟨above, two⟩ := upper_rows_two (m := m) (j := F.level) (k := F.data.k) lk c F.date
      F.unit (fun h l => H h (Fin.castLE mM l) - S (Fin.castLE mM l)) F.unit_head hu c0
      (fun h _ _ => by have := F.dist_pos; unfold ForceData.date; omega) hc
      (fun h i' a b d e l => W.upper_low h i' a b d e _) mono gap (by
        refine (sum_congr rfl fun h hh => ?_).trans W.top
        rw [mem_Icc] at hh
        rw [shorten h hh.1 hh.2])
    rw [shorten F.level le_rfl lk.le, shorten (F.level + 1) (by omega) lk, next] at two
    rw [show F.date F.level = F.z from ha] at two
    have γlow : c F.level / c (F.level + 1) ∈ lettersBefore (D + F.z) := by
      rw [← next]
      exact hc F.level (F.level + 1) (by omega) lk le_rfl (by omega)
    have nextlow : ∀ l, H (F.level + 1) l - S l ∈ lettersBefore (D + F.z) := fun l => by
      rw [← next]
      exact W.upper_low (F.level + 1) (F.level + 1) (by omega) lk (by omega) le_rfl l
    have ulow : ∀ k < D + F.z, coeff k (uS hA) ∈ lettersBefore (D + F.z) := fun k hk => by
      rw [← unit, ← next]
      exact hu (F.level + 1) (by omega) lk k (by omega)
    have res := two_force (n := M) (z := F.z) (δ := δ) (D := D) hA rfl s₁0 s₂0 s₃0 cut₁₀ cut₁₁
      cut₂₀ cut₂₁ cut₃₀ cut₃₁ g₂ g₃ z0 cutA (by omega) zD w wz η (fun y hy => cut y hy)
      (c F.level / c (F.level + 1)) (div_ne_zero (c0 _ le_rfl lk.le) (c0 _ (by omega) lk))
      γlow ulow
      (by rw [← gapRow]; exact short₁) (by rw [← slabRow]; exact short₂)
      (by rw [← nextRow]; exact short₃) (by rw [← slabRow, ← nextRow]; exact nextlow)
      W.slab_open W.next_open
      (by rw [← gapRow, ← slabRow, ← nextRow, ← unit]; exact two)
    rw [← gapRow, ← slabRow, ← nextRow] at res
    obtain ⟨nextEq, scalar⟩ := res
    rcases eq_or_lt_of_le hi with e | e
    swap
    · change H i = S
      rcases eq_or_lt_of_le (show F.level + 1 ≤ i by omega) with q | q
      · rw [← q]
        exact nextEq
      funext l
      rcases lt_or_ge l.val m with h | h
      · exact sub_eq_zero.1 (congrFun (above i q hik) ⟨l.val, h⟩)
      · exact sub_eq_zero.1 (vanish i hi hik l h)
    subst e
    change H F.level = S
    rw [gapRow, slabRow]
    refine bottom_row_eq_opened hA rfl s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ (z := F.z) (δ := δ)
      z0 cutA
      (by omega) w wz η (fun y hy => cut y hy) W.gap_open W.slab_open
        ?_ (fun t t0 tδ => ?_)
      (fun ψ => ?_)
    · rw [← gapRow, ← slabRow]
      exact scalar
    · have tv : 0 < t.val := Fin.pos_iff_ne_zero.2 t0
      have r := earlier t tv tδ F.level le_rfl lk.le
      rw [stopPostRow_eq, stopPostRow_eq, unit, gapW, slabW] at r
      funext l
      have := congrFun r l
      simp only [postRow, zero_mul, sub_zero] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, Pi.zero_apply]
    · have q := zeroth_of_word F hA unit z0 cutA (by
        unfold psiZero
        rw [slabW, gapW, unit]
        exact ψ)
      rwa [gapW, slabW] at q

/-! ### A check on the setting -/

private def closeData : ColumnData where
  N := 9
  b := 32
  c := 9
  e := 1
  d := 4
  k := 2
  t i := if i = 0 then 4 else if i = 1 then 8 else if i = 2 then 16 else 32
  span_mod := rfl
  e_lt := by decide
  d_le := by decide
  c_lt := by decide
  t_zero := rfl
  t_last := rfl
  dvd_succ i hi := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals decide
  lt_succ i hi := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals decide

/-- The row of thirteen cells. -/
private def longRow : Diagram := (range 13).image fun j : ℕ => ((0 : ℤ), (j : ℤ))

private theorem longRow_connected : IsConnectedSkew longRow := by decide +kernel

private theorem longCut (k : ℕ) (hk : k < 13) : IsCut longRow k := by
  have h : ∀ k < 13, k < span longRow ∧ heightB longRow k = 1 := by decide +kernel
  exact h k hk

private noncomputable def longMask : WeakMask 11 :=
  gapMask longRow_connected (s := 1) Nat.one_pos (longCut 0 (by omega)) (longCut 12 (by omega))

private noncomputable def longData : ForceData 11 where
  data := closeData
  level := 1
  level_pos := Nat.one_pos
  level_le := by decide
  dist := 3
  dist_pos := by decide
  gap _ := longMask
  slab := longMask
  unit := uS longRow_connected
  unit_head := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  α w := if w = 0 then 1 else 0
  α_zero := rfl

/-- `CloseSetting` is satisfiable with `F.a = F.z = 4` and `D = 8`: the row of thirteen cells,
the three gaps the window `[1, 12]`.  The rows coincide, so no difference is exercised. -/
example : CloseSetting longData ∧ longData.a = longData.z := by
  have z4 : longData.z = 4 := rfl
  refine ⟨?_, rfl⟩
  have low : ∀ b, 0 < b → ∀ t, coeff t (uS longRow_connected) ∈ lettersBefore b := by
    intro b _ t
    rw [uS, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [uA_zero]
      exact one_mem _
    have none : ∀ k ∈ boundaryY longRow, k = 0 := by decide +kernel
    have z : uA longRow_connected t = 0 := by
      by_contra c
      have := none t ((uA_ne_zero_iff longRow_connected).1 c)
      omega
    rw [z]
    exact zero_mem _
  have sp : (1 : ℕ) + 11 < span longRow := by decide +kernel
  refine ⟨longRow, longRow_connected, 1, 1, 1, 8, Nat.one_pos, Nat.one_pos, Nat.one_pos,
    longCut 0 (by omega), longCut 12 (by omega), longCut 0 (by omega), longCut 12 (by omega),
    longCut 0 (by omega), longCut 12 (by omega), sp, sp, sp, rfl, longCut 3 (by omega), rfl, rfl,
    rfl, by change 1 < 2; omega, rfl, by rw [z4], fun _ => 1, 12, le_rfl, by rw [z4],
    fun _ _ _ => one_ne_zero, fun h i a b c d => ?_, fun h i a b c => ?_, fun h i a b d e => ?_,
    fun h a b t _ => ?_, fun δ w δ0 δw wz _ _ _ => ?_⟩
  · rw [div_self one_ne_zero]
    exact one_mem _
  · change 1 ≤ h at a
    change i ≤ 2 at c
    have h2 : h = 1 ∨ h = 2 := by omega
    have i2 : i = 1 ∨ i = 2 := by omega
    rcases h2 with rfl | rfl <;> rcases i2 with rfl | rfl
    · exact le_rfl
    · change (4 : ℕ) ≤ 12
      omega
    · omega
    · exact le_rfl
  · change 1 + 1 < i at d
    change i ≤ 2 at e
    omega
  · refine low _ ?_ t
    have : 0 < longData.dist := by decide
    unfold ForceData.date
    omega
  have wz4 : w.val < 4 := by rwa [z4] at wz
  have stop : (longMask.stopFrom w).val ≤ w.val := by
    refine Fin.le_def.1 (min'_le _ _ (mem_filter.2 ⟨mem_univ _, le_rfl, ?_⟩))
    exact (gapMask_isStop_iff _ _ _ _ w).2 (longCut _ (by omega))
  have aligned : AlignedBefore longRow 1 11 (longData.z + δ) w.val :=
    Or.inl ⟨w.val, le_rfl, by omega, by omega, longCut _ (by omega)⟩
  exact
    { top := by
        refine sum_eq_zero fun h _ => ?_
        rw [sum_eq_zero fun l _ => ?_, mul_zero]
        change (longMask.stopPostRow _ _ _ l - longMask.stopPostRow _ _ _ l) * _ = 0
        rw [sub_self, zero_mul]
      upper_end := fun _ _ _ _ _ => rfl
      upper_low := fun h i _ _ _ _ l => by
        change longMask.stopPostRow _ _ _ l - longMask.stopPostRow _ _ _ l ∈ _
        rw [sub_self]
        exact zero_mem _
      gap_short := by
        change (longMask.stopFrom w).val < 8
        omega
      slab_short := by
        change (longMask.stopFrom w).val < 8 + 4
        omega
      next_short := by
        change (longMask.stopFrom w).val < 8 + 4
        omega
      gap_open := opened_of_alignedBefore aligned
      slab_open := opened_of_alignedBefore aligned
      next_open := opened_of_alignedBefore aligned }

end SkewExistenceAyb.Forces
