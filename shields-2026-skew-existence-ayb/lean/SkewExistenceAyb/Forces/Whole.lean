/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Bottom
import SkewExistenceAyb.Forces.Descent
import SkewExistenceAyb.LastColumn.Rows

/-!
# `lem:whole-force`, reduced to the facts of its window

The induction on the offsets, the upper descent and the bottom pair are assembled.  What is left
of `lem:whole-force` is `ForceSetting`: at every admissible offset the functional of the top level
vanishes, the upper rows are short and use low letters, the bottom rows end before column `2z`,
the common suffix of `eq:suffix` vanishes, and first items separate.

* `stopPostRow_eq`: stopping at the last touched whole does not change the post row.
* `unit_inv_low`: below a letter bound the inverse unit uses no higher letters than the unit.
* `whole_force`: `WholeForceStatement ForceSetting`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

/-- **Padding after the stop is immaterial**: the post row of the stopped inverse is the post row
of the weak inverse. -/
theorem stopPostRow_eq {n : ℕ} (W : WeakMask n) (u : PowerSeries HField) (w : Fin (n + 1))
    (η : HField) : W.stopPostRow u w η = postRow u W.inverse w η := by
  obtain ⟨hw, hk⟩ := W.stopFrom_spec w
  have row : ∀ x : Fin (n + 1), x ≤ W.stopFrom w → W.stopInverse w x = W.inverse x := by
    intro x hx
    funext y
    rcases le_or_gt y (W.stopFrom w) with h | h
    · exact W.stopInverse_apply hx h
    · rw [W.stopInverse_eq_zero fun c => not_le.2 h c.2,
        inverse_eq_zero_of_stop W _ hk x y hx h]
  funext l
  have e : (toep n u⁻¹ * W.stopInverse w) w l = (toep n u⁻¹ * W.inverse) w l := by
    rw [mul_apply, mul_apply]
    refine sum_congr rfl fun x _ => ?_
    rcases le_or_gt x w with h | h
    · rw [row x (le_trans h hw)]
    · rw [toep, of_apply, ite_eq_right (not_le.2 h), zero_mul, zero_mul]
  change (toep n u⁻¹ * W.stopInverse w) w l - η * W.stopInverse w 0 l = _
  rw [e, row 0 (Fin.zero_le _)]
  rfl

/-- If the coefficients of a unit below `b` use letters below `b`, so do those of its
inverse. -/
theorem unit_inv_low (u : PowerSeries HField) (u0 : coeff 0 u = 1) {b : ℕ}
    (hu : ∀ t < b, coeff t u ∈ lettersBefore b) (t : ℕ) (tb : t < b) :
    coeff t u⁻¹ ∈ lettersBefore b := by
  have uc : PowerSeries.constantCoeff u = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [PowerSeries.coeff_inv, uc, _root_.inv_one]
    split_ifs
    · exact (lettersBefore _).one_mem
    refine mul_mem (neg_mem (lettersBefore _).one_mem) (sum_mem fun p hp => ?_)
    split_ifs with h
    · rw [HasAntidiagonal.mem_antidiagonal] at hp
      exact mul_mem (hu p.1 (by omega)) (ih p.2 h (by omega))
    · exact zero_mem _

variable {M : ℕ} (F : ForceData M)

/-- The first coefficient `ψ_0` of the difference of the two bottom solutions. -/
noncomputable def psiZero : HField :=
  ((F.slab.inverse - (F.gap F.level).inverse) *ᵥ fun l => postForce F.unit F.z l.val) 0

/-- The facts of the window at the offset `w` with threshold `δ`.  Here `c` are the line
coefficients of the levels and `m` a column bound for the upper rows. -/
structure WindowFacts (c : ℕ → HField) (m : ℕ) (w : Fin (M + 1)) (δ : ℕ) : Prop where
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
  /-- The bottom row of the gap ends before column `2z`. -/
  end_gap : ∀ l : Fin (M + 1), 2 * F.z ≤ l.val →
    (F.gap F.level).stopPostRow F.unit w (F.α w.val) l = 0
  /-- The row of the slab ends before column `2z`. -/
  end_slab : ∀ l : Fin (M + 1), 2 * F.z ≤ l.val →
    F.slab.stopPostRow F.unit w (F.α w.val) l = 0
  /-- The common suffix of `eq:suffix` vanishes. -/
  suffix : ∀ (l : Fin (M + 1)) (q : ℕ), l.val = F.z + q →
    2 * δ ≤ q ∨ δ ≤ q ∧ psiZero F ≠ 0 →
    (F.gap F.level).stopPostRow F.unit w (F.α w.val) l = 0
  /-- First-item separation. -/
  zeroth : psiZero F = 0 → (F.gap F.level).inverse 0 = F.slab.inverse 0

/-- **The setting of `lem:whole-force`**: what is not derived from the masks.  The line
coefficients are nonzero with low ratios, the dates of the levels are `m` apart, the unit
coefficients below each date use letters below that date, and the window facts hold at every
  admissible offset. -/
def ForceSetting : Prop :=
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
      WindowFacts F c m w δ

/-- **`lem:whole-force`** in the setting `ForceSetting`. -/
theorem whole_force : WholeForceStatement (M := M) ForceSetting := by
  intro F ⟨c, m, mM, zm, c0, hc, gap, hu, window⟩ ha δ w δ0 δw wz zeros cut adm i hi hik
  induction hn : w.val using Nat.strong_induction_on generalizing w δ i with
  | _ N ih =>
    subst hn
    have z0 : 0 < F.z := by omega
    have W := window δ w δ0 δw wz zeros cut adm
    have zu : ∀ t < F.z, coeff t F.unit ∈ lettersBefore F.z := by
      have := hu F.level le_rfl F.level_le
      rwa [show F.date F.level = F.z from ha] at this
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
    have vanish : ∀ h, F.level ≤ h → h ≤ F.data.k → ∀ l : Fin (M + 1), m ≤ l.val →
        H h l - S l = 0 := by
      intro h h1 h2 l hl
      rcases eq_or_lt_of_le h1 with e | e
      · subst e
        rw [show H F.level l = 0 from W.end_gap l (by omega), show S l = 0 from
          W.end_slab l (by omega), sub_zero]
      · exact sub_eq_zero.2 (W.upper_end h e h2 l hl)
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
    rcases eq_or_lt_of_le hi with e | e
    swap
    · funext l
      change H i l = S l
      rcases lt_or_ge l.val m with h | h
      · exact sub_eq_zero.1 (congrFun (above i e hik) ⟨l.val, h⟩)
      · exact sub_eq_zero.1 (vanish i hi hik l h)
    subst e
    have scalar := (shorten F.level le_rfl lk).symm.trans bottom
    have inv_low := unit_inv_low F.unit F.unit_head zu
    have gapRow : H F.level = postRow F.unit (F.gap F.level).inverse w η := stopPostRow_eq _ _ _ _
    have slabRow : S = postRow F.unit F.slab.inverse w η := stopPostRow_eq _ _ _ _
    change H F.level = S
    rw [gapRow, slabRow]
    refine postRow_eq_of_balanced (F.gap F.level) F.slab (z := F.z) (δ := δ) z0 (by omega) F.unit
      F.unit_head zu w η
      (fun k hk => inv_low k (by omega)) (fun y hy => cut y hy)
      (fun l hl => by rw [← gapRow]; exact W.end_gap l hl)
      (fun l hl => by rw [← slabRow]; exact W.end_slab l hl) ?_ (fun t t0 tδ => ?_)
      (fun l q hl hq => by rw [← gapRow]; exact W.suffix l q hl hq) W.zeroth
    · rw [← gapRow, ← slabRow]
      have e : ∀ l : Fin (M + 1), (S l - H F.level l) * postForce F.unit F.z l
          = -((H F.level l - S l) * postForce F.unit (F.date F.level) l) := fun l => by
        rw [show F.date F.level = F.z from ha]
        ring
      rw [sum_congr rfl fun l _ => e l, sum_neg_distrib, scalar, neg_zero]
    · have tv : 0 < t.val := Fin.pos_iff_ne_zero.2 t0
      have r := earlier t tv tδ F.level le_rfl lk
      rw [stopPostRow_eq, stopPostRow_eq] at r
      funext l
      have := congrFun r l
      simp only [postRow, zero_mul, sub_zero] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, Pi.zero_apply]

/-! ### A check on the setting -/

private def twoStep : ColumnData where
  N := 2
  b := 8
  c := 2
  e := 1
  d := 2
  k := 1
  t i := if i = 0 then 2 else if i = 1 then 4 else 8
  span_mod := rfl
  e_lt := by decide
  d_le := le_rfl
  c_lt := by decide
  t_zero := rfl
  t_last := rfl
  dvd_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  lt_succ i hi := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide

private def emptyMask : WeakMask 3 where
  S := ∅
  P := ∅
  card_eq := rfl
  weak := by simp

private noncomputable def emptyData : ForceData 3 where
  data := twoStep
  level := 1
  level_pos := Nat.one_pos
  level_le := le_rfl
  dist := 1
  dist_pos := Nat.one_pos
  gap _ := emptyMask
  slab := emptyMask
  unit := 1
  unit_head := by simp
  α w := if w = 0 then 1 else 0
  α_zero := rfl

/-- `ForceSetting` is consistent: empty masks have vanishing rows.  This is a degenerate
instance. -/
example : ForceSetting emptyData := by
  have inv : emptyMask.inverse = 0 := by
    ext x y
    exact by_contra fun c =>
      notMem_empty x (emptyMask.isPaddedInverse.support x y c).1
  have row : ∀ (w : Fin 4) (η : HField), emptyMask.stopPostRow 1 w η = 0 := by
    intro w η
    rw [stopPostRow_eq, inv]
    funext l
    simp [postRow]
  refine ⟨fun _ => 1, 4, le_rfl, by decide, fun _ _ _ => one_ne_zero, fun h i a b => ?_,
    fun h i a b d => ?_, fun h _ _ t _ => ?_, fun δ w _ _ _ _ _ _ => ?_⟩
  · change 1 < i at a
    change i ≤ 1 at b
    omega
  · change 1 ≤ h at a
    change i ≤ 1 at d
    omega
  · change coeff t (1 : PowerSeries HField) ∈ _
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [(lettersBefore _).one_mem, (lettersBefore _).zero_mem]
  have r : ∀ h, (emptyData.gap h).stopPostRow emptyData.unit w (emptyData.α w.val) = 0 :=
    fun _ => row _ _
  have s : emptyData.slab.stopPostRow emptyData.unit w (emptyData.α w.val) = 0 := row _ _
  exact
    { top := by simp [r, s]
      upper_end := fun h _ _ l _ => by rw [r, s]
      upper_low := fun h i _ _ _ _ l => by
        rw [r, s, sub_self]
        exact zero_mem _
      end_gap := fun l _ => by rw [r]; rfl
      end_slab := fun l _ => by rw [s]; rfl
      suffix := fun l _ _ _ => by rw [r]; rfl
      zeroth := fun _ => rfl }

end SkewExistenceAyb.Forces
