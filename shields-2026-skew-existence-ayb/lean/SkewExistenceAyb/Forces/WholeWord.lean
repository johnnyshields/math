/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Wiring
import SkewExistenceAyb.Forces.WindowWords
import SkewExistenceAyb.Forces.Opened

/-!
# `lem:whole-force` for the gaps of a word

* `WordWindow`: the facts of a window of a word at one admissible offset: the top functional, the
  upper stops, and the openings of the two bottom windows (`Opened`).
* `WordSetting`: the two bottom gaps are gap masks of the unit's word.
* `whole_force_word`: `WholeForceStatement WordSetting`.
* `alignedBefore_of_stop`: a whole ending before the column gives the alignment
  (`opened_of_alignedBefore` then gives `Opened`).

No bound on the length of the bottom wholes is asked when there is one level.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.History
open PowerSeries (coeff)

variable {M : ℕ}

/-- A whole touching `w` that ends before `s + b` gives the alignment at `w`. -/
theorem alignedBefore_of_stop {A : Diagram} (hA : IsConnectedSkew A) {s n b : ℕ} (s0 : 0 < s)
    (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (w : Fin (n + 1))
    (stop : ((gapMask hA s0 cut₀ cut₁).stopFrom w).val < b) : AlignedBefore A s n b w.val := by
  set W := gapMask hA s0 cut₀ cut₁ with hW
  refine Or.inl ⟨(W.stopFrom w).val, Fin.le_def.1 (W.stopFrom_spec w).1, stop,
    Nat.lt_succ_iff.1 (W.stopFrom w).isLt, ?_⟩
  exact (gapMask_isStop_iff hA s0 cut₀ cut₁ _).1 (W.stopFrom_spec w).2

/-- The facts of a window at one admissible offset. -/
structure WordWindow (F : ForceData M) (A : Diagram) (s₁ s₂ : ℕ) (c : ℕ → HField) (m : ℕ)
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
  /-- With more than one level, the bottom rows agree from column `m` on. -/
  level_end : F.level < F.data.k → ∀ l : Fin (M + 1), m ≤ l.val →
    (F.gap F.level).stopPostRow F.unit w (F.α w.val) l
      = F.slab.stopPostRow F.unit w (F.α w.val) l
  /-- The openings of the bottom gap (`Opened`). -/
  gap_open : Opened A s₁ M F.z δ w.val
  /-- The openings of the slab (`Opened`). -/
  slab_open : Opened A s₂ M F.z δ w.val

/-- **The setting of `lem:whole-force` on a word**: the unit is the initial unit of `A`, the
bottom gap and the slab are gap masks of `A`, the line coefficients are nonzero with low ratios,
the dates are `m` apart, and `WordWindow` holds at every admissible offset. -/
def WordSetting (F : ForceData M) : Prop :=
  ∃ (A : Diagram) (hA : IsConnectedSkew A) (s₁ s₂ : ℕ) (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + M))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + M)),
    s₁ + M < span A ∧ s₂ + M < span A ∧ F.unit = uS hA ∧ IsCut A (F.z - 1) ∧
    F.gap F.level = gapMask hA s₁0 cut₁₀ cut₁₁ ∧ F.slab = gapMask hA s₂0 cut₂₀ cut₂₁ ∧
    ∃ (c : ℕ → HField) (m : ℕ), m ≤ M + 1 ∧ 2 * F.z ≤ m ∧
      (∀ h, F.level ≤ h → h ≤ F.data.k → c h ≠ 0) ∧
      (∀ h i, F.level < i → i ≤ F.data.k → F.level ≤ h → h ≤ i →
        c h / c i ∈ lettersBefore (F.date i)) ∧
      (∀ h i, F.level ≤ h → h < i → i ≤ F.data.k → F.date h + m ≤ F.date i) ∧
      (∀ h, F.level ≤ h → h ≤ F.data.k → ∀ t < F.date h,
        coeff t F.unit ∈ lettersBefore (F.date h)) ∧
      ∀ (δ : ℕ) (w : Fin (M + 1)), 0 < δ → δ ≤ w.val → w.val < F.z →
        (∀ i, 0 < i → i < δ → F.α i = 0) →
        (∀ y : ℕ+, F.z + δ ≤ (y : ℕ) → dh y (F.α w.val) = 0) →
        (w.val = δ ∨ ∃ p, F.data.IsLastSource δ p ∧ p < F.z ∧ w.val < δ + p) →
        WordWindow F A s₁ s₂ c m w δ

/-- **`lem:whole-force`** for the bottom gaps of a word. -/
theorem whole_force_word : WholeForceStatement (M := M) WordSetting := by
  intro F ⟨A, hA, s₁, s₂, s₁0, s₂0, cut₁₀, cut₁₁, cut₂₀, cut₂₁, g₁, g₂, unit, cutA, gapW, slabW,
    c, m, mM, zm, c0, hc, gap, hu, window⟩ ha δ w δ0 δw wz zeros cut adm i hi hik
  induction hn : w.val using Nat.strong_induction_on generalizing w δ i with
  | _ N ih =>
    subst hn
    have z0 : 0 < F.z := by omega
    have W := window δ w δ0 δw wz zeros cut adm
    -- the earlier compensated rows agree, by the statement at smaller offsets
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
    have lk : F.level ≤ F.data.k := F.level_le
    have gapRow : H F.level
        = postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η := by
      simp only [hH, unit, gapW]
      exact stopPostRow_eq _ _ _ _
    have slabRow : S = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
      rw [hS, unit, slabW]
      exact stopPostRow_eq _ _ _ _
    -- the upper rows, and the scalar equation of the bottom
    have both : (∀ i, F.level < i → i ≤ F.data.k → H i = S) ∧
        ∑ l, (H F.level l - S l) * postForce F.unit (F.date F.level) l.val = 0 := by
      rcases eq_or_lt_of_le lk with e | e
      · refine ⟨fun i h1 h2 => by omega, ?_⟩
        have t := W.top
        rw [← e, Icc_self, sum_singleton, div_self (c0 _ le_rfl lk), one_mul] at t
        exact t
      have vanish : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ l : Fin (M + 1), m ≤ l.val →
          H h l - S l = 0 := by
        intro h h1 h2 l hl
        rcases eq_or_lt_of_le h1 with q | q
        · subst q
          exact sub_eq_zero.2 (W.level_end e l hl)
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
      obtain ⟨above, bottom⟩ := upper_rows (m := m) lk c F.date F.unit
        (fun h l => H h (Fin.castLE mM l) - S (Fin.castLE mM l)) F.unit_head hu c0
        (fun h _ _ => by have := F.dist_pos; unfold ForceData.date; omega) hc
        (fun h i' a b d e l => W.upper_low h i' a b d e _) gap (by
          refine (sum_congr rfl fun h hh => ?_).trans W.top
          rw [mem_Icc] at hh
          rw [shorten h hh.1 hh.2])
      refine ⟨fun i h1 h2 => ?_, (shorten F.level le_rfl lk).symm.trans bottom⟩
      funext l
      rcases lt_or_ge l.val m with h | h
      · exact sub_eq_zero.1 (congrFun (above i h1 h2) ⟨l.val, h⟩)
      · exact sub_eq_zero.1 (vanish i h1.le h2 l h)
    obtain ⟨above, scalar⟩ := both
    rcases eq_or_lt_of_le hi with e | e
    swap
    · exact above i e hik
    subst e
    change H F.level = S
    rw [gapRow, slabRow]
    have dz : F.date F.level = F.z := ha
    refine bottom_row_eq_opened hA rfl s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ (z := F.z) (δ := δ)
      z0 cutA
      (by omega) w wz η (fun y hy => cut y hy) W.gap_open W.slab_open ?_ (fun t t0 tδ => ?_)
      (fun ψ => ?_)
    · rw [← gapRow, ← slabRow, ← unit]
      have q : ∀ l : Fin (M + 1), (S l - H F.level l) * postForce F.unit F.z l
          = -((H F.level l - S l) * postForce F.unit (F.date F.level) l) := fun l => by
        rw [dz]
        ring
      rw [sum_congr rfl fun l _ => q l, sum_neg_distrib, scalar, neg_zero]
    · have tv : 0 < t.val := Fin.pos_iff_ne_zero.2 t0
      have r := earlier t tv tδ F.level le_rfl lk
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

private def sourceData : ColumnData where
  N := 9
  b := 16
  c := 9
  e := 1
  d := 4
  k := 1
  t i := if i = 0 then 4 else if i = 1 then 8 else 16
  span_mod := rfl
  e_lt := by decide
  d_le := by decide
  c_lt := by decide
  t_zero := rfl
  t_last := rfl
  dvd_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  lt_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide

/-- The row of nine cells. -/
private def rowNine : Diagram := (range 9).image fun j : ℕ => ((0 : ℤ), (j : ℤ))

private theorem rowNine_connected : IsConnectedSkew rowNine := by decide +kernel

private theorem rowCut (k : ℕ) (hk : k < 9) : IsCut rowNine k := by
  have h : ∀ k < 9, k < span rowNine ∧ heightB rowNine k = 1 := by decide +kernel
  exact h k hk

private noncomputable def rowMask : WeakMask 7 :=
  gapMask rowNine_connected (s := 1) Nat.one_pos (rowCut 0 (by omega)) (rowCut 8 (by omega))

private noncomputable def rowData : ForceData 7 where
  data := sourceData
  level := 1
  level_pos := Nat.one_pos
  level_le := le_rfl
  dist := 3
  dist_pos := by decide
  gap _ := rowMask
  slab := rowMask
  unit := uS rowNine_connected
  unit_head := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  α w := if w = 0 then 1 else 0
  α_zero := rfl

/-- `WordSetting` is satisfiable with `F.a = F.z = 4`, so the offsets `0 < δ ≤ w < 4` are
admissible: the row of nine cells, the gap and the slab both the window `[1, 8]`.  The two rows
coincide, so the instance does not exercise a difference. -/
example : WordSetting rowData ∧ rowData.a = rowData.z := by
  have z4 : rowData.z = 4 := rfl
  refine ⟨?_, rfl⟩
  have low : ∀ t, coeff t (uS rowNine_connected) ∈ lettersBefore 4 := by
    intro t
    rw [uS, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [uA_zero]
      exact one_mem _
    have none : ∀ k ∈ boundaryY rowNine, k = 0 := by decide +kernel
    have z : uA rowNine_connected t = 0 := by
      by_contra c
      have := none t ((uA_ne_zero_iff rowNine_connected).1 c)
      omega
    rw [z]
    exact zero_mem _
  have sp : (1 : ℕ) + 7 < span rowNine := by decide +kernel
  refine ⟨rowNine, rowNine_connected, 1, 1, Nat.one_pos, Nat.one_pos, rowCut 0 (by omega),
    rowCut 8 (by omega), rowCut 0 (by omega), rowCut 8 (by omega), sp, sp, rfl,
    rowCut 3 (by omega), rfl, rfl, fun _ => 1, 8, le_rfl, by rw [z4], fun _ _ _ => one_ne_zero,
    fun h i a b => ?_, fun h i a b d => ?_, fun h a b t _ => ?_, fun δ w δ0 δw wz _ _ _ => ?_⟩
  · change 1 < i at a
    change i ≤ 1 at b
    omega
  · change 1 ≤ h at a
    change i ≤ 1 at d
    omega
  · have : h = 1 := by
      change 1 ≤ h at a
      change h ≤ 1 at b
      omega
    subst this
    exact low t
  have wz4 : w.val < 4 := by rwa [z4] at wz
  have aligned : AlignedBefore rowNine 1 7 (rowData.z + δ) w.val :=
    Or.inl ⟨w.val, le_rfl, by omega, by omega, rowCut _ (by omega)⟩
  exact
    { top := by
        refine sum_eq_zero fun h _ => ?_
        rw [sum_eq_zero fun l _ => ?_, mul_zero]
        change (rowMask.stopPostRow _ _ _ l - rowMask.stopPostRow _ _ _ l) * _ = 0
        rw [sub_self, zero_mul]
      upper_end := fun h a b _ _ => by
        change 1 < h at a
        change h ≤ 1 at b
        omega
      upper_low := fun h i a b _ _ _ => by
        change 1 < i at a
        change i ≤ 1 at b
        omega
      level_end := fun e => by
        change 1 < 1 at e
        omega
      gap_open := opened_of_alignedBefore aligned
      slab_open := opened_of_alignedBefore aligned }

end SkewExistenceAyb.Forces
