/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.SlabCorner
import SkewExistenceAyb.Components.HallPairing
import SkewExistenceAyb.Boundary.FirstCoefficient

/-!
# The item at a varying corner

The clause of `lem:slab-corner` that a width-`c` item occurs on some copy at each varying corner.
The common units are asked only below `n`, and only the wider items covering the corner have to be
narrower than `n`.  The second half of the file exhibits a coequal pair of span `7`, not
translates, which
satisfies
all the hypotheses and has a corner which does vary.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix Components
open PowerSeries (coeff)

variable {N c d n : ℕ} {A B : Diagram}

/-- Inverse inputs agree below `n` when the inputs do. -/
lemma coeff_uS_inv_congr (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : ∀ k < n, uA hA k = uA hB k) : ∀ k < n, coeff k (uS hA)⁻¹ = coeff k (uS hB)⁻¹ := by
  have c0 : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have h1 : (PowerSeries.X : PowerSeries HField) ^ n ∣ uS hB - uS hA := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h k hk, sub_self]
  have h2 : (uS hA)⁻¹ - (uS hB)⁻¹ = (uS hA)⁻¹ * (uS hB)⁻¹ * (uS hB - uS hA) := by
    have e1 := PowerSeries.inv_mul_cancel _ (c0 hA)
    have e2 := PowerSeries.inv_mul_cancel _ (c0 hB)
    linear_combination (-(uS hA)⁻¹) * e2 + (uS hB)⁻¹ * e1
  intro k hk
  have := PowerSeries.X_pow_dvd_iff.1 (h2 ▸ h1.mul_left ((uS hA)⁻¹ * (uS hB)⁻¹)) k hk
  rwa [map_sub, sub_eq_zero] at this

private lemma coeff_mul_inv_congr (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : ∀ k < n, uA hA k = uA hB k) (f : PowerSeries HField) {k : ℕ} (hk : k < n) :
    coeff k (f * (uS hA)⁻¹) = coeff k (f * (uS hB)⁻¹) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [coeff_uS_inv_congr hA hB h p.2 (by omega)]

/-- **The item at a varying corner.**  Two words whose upper triangles differ only at the corners,
with common units below `n`, and whose items wider than `c` covering `[z, z + c]` are narrower
than `n`: if the corner `(z, z + c)` differs, one of the two words has an item of width `c`
at `z`. -/
theorem corner_item (h : CornerPair A B N c d) (hU : CommonUnits h.left h.right n) {z : ℕ}
    (hzc : z + c ≤ N)
    (hwA : ∀ a b, IsPositiveItem (wordX A) (wordY A) a b → a ≤ z → z + c ≤ b → c < b - a →
      b - a < n)
    (hwB : ∀ a b, IsPositiveItem (wordX B) (wordY B) a b → a ≤ z → z + c ≤ b → c < b - a →
      b - a < n)
    (hne : ent (cM h.left h.span_left) z (N - (z + c))
      ≠ ent (cM h.right h.span_right) z (N - (z + c))) :
    (∃ D, ItemOf A z c D) ∨ ∃ D, ItemOf B z c D := by
  have key : ∀ {A B : Diagram} (h : CornerPair A B N c d), CommonUnits h.left h.right n →
      (∀ a b, IsPositiveItem (wordX A) (wordY A) a b → a ≤ z → z + c ≤ b → c < b - a →
        b - a < n) →
      ent (cM h.left h.span_left) z (N - (z + c))
        ≠ ent (cM h.right h.span_right) z (N - (z + c)) →
      ent (cM h.left h.span_left) z (N - (z + c)) ≠ 0 → ∃ D, ItemOf A z c D := by
    intro A B h hU hw hne hA
    have hc := h.c_pos
    have hz1 : 1 ≤ z := Nat.pos_of_ne_zero fun e => hA (by
      rw [e]
      exact ent_cM_row_zero h.left h.span_left _)
    have hzN : z + c < N := lt_of_le_of_ne hzc fun e => hA (by
      rw [e, Nat.sub_self]
      exact ent_cM_col_zero h.left h.span_left _)
    obtain ⟨a, b, ha, hb, hpos, hbN⟩ := exists_item_of_cM_ne_zero h.left h.span_left
      (u := z) (v := z + c) hz1 (by omega) hzN hA
    obtain ⟨D, hD⟩ := exists_itemOf h.left hpos hbN
    have hab : a + (b - a) = b := by have := hpos.lt; omega
    rcases eq_or_lt_of_le (show c ≤ b - a by omega) with e | hwide
    · obtain rfl : a = z := by omega
      rw [← e] at hD
      exact ⟨D, hD⟩
    exfalso
    have hln := hw a b hpos ha hb hwide
    obtain ⟨D', hD', -, hchi⟩ := h.item_of_wide hD (hab.symm ▸ hpos) hwide
    obtain ⟨v, hv⟩ := h.literal_of_wide hD hD' hwide hchi
      (fun k hk => hU.left k (by omega)) (fun k hk => hU.right k (by omega))
    -- the item of `B` is a translate, so `D` serves on both words
    have htr : IsTranslate D D' := ⟨v, hv⟩
    have hspan : span D = span D' := by rw [hD.span_eq, hD'.span_eq]
    have hDB : ItemOf B a (b - a) D :=
      ⟨hD.connected, hD.span_eq, hD'.one_le, hD'.cut_left, hD'.cut_right,
        fun k hk => by
          rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).1]
          exact hD'.wordX_eq k hk,
        fun k hk => by
          rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).2]
          exact hD'.wordY_eq k hk⟩
    have h1 := hD.local_block h.left h.span_left (x := z - a) (y := b - (z + c))
      (by omega) (by omega)
    have h2 := hDB.local_block h.right h.span_right (x := z - a) (y := b - (z + c))
      (by omega) (by omega)
    rw [show a + (z - a) = z by omega, show a + (b - a) - (b - (z + c)) = z + c by omega] at h1 h2
    refine hne ?_
    rw [h1, h2]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    rw [mem_range] at hp hq
    have e1 : coeff (z - a - p) (hD.nu h.left) = coeff (z - a - p) (hDB.nu h.right) :=
      coeff_mul_inv_congr h.left h.right hU.left _ (by omega)
    have e2 : coeff (b - (z + c) - q) (hD.mu h.left)
        = coeff (b - (z + c) - q) (hDB.mu h.right) :=
      coeff_mul_inv_congr (isConnectedSkew_rotate h.left) (isConnectedSkew_rotate h.right)
        hU.right _ (by omega)
    rw [e1, e2]
  by_cases hA : ent (cM h.left h.span_left) z (N - (z + c)) = 0
  · exact Or.inr (key h.symm ⟨fun k hk => (hU.left k hk).symm, fun k hk => (hU.right k hk).symm⟩
      hwB hne.symm fun e => hne (hA.trans e.symm))
  · exact Or.inl (key h hU hwA hne hA)

/-! ### A coequal pair with a varying corner -/

/-- A row of seven cells with a second cell on the fourth diagonal. -/
def lateWord : Diagram := {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 4), (0, 5), (0, 6)}

/-- Its half turn: the second cell is on the second diagonal. -/
def earlyWord : Diagram := {(1, 1), (1, 2), (1, 3), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)}

private lemma connected_of_walk {m : ℕ} (f : Fin (m + 1) → ℤ × ℤ) (D : Diagram)
    (hD : D = univ.image f) (hs : IsSkew D)
    (adj : ∀ i : Fin m, CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc)) :
    IsConnectedSkew D := by
  refine ⟨hs, ⟨⟨f 0, hD ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ D ∧ b ∈ D ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ D := fun i => hD ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin (m + 1),
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hD] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

lemma lateWord_connected : IsConnectedSkew lateWord :=
  connected_of_walk (m := 8)
    ![(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 5), (0, 4), (0, 5), (0, 6)] _
    (by unfold lateWord; decide) (by unfold lateWord; decide) (by unfold CellAdj; decide)

lemma earlyWord_connected : IsConnectedSkew earlyWord :=
  connected_of_walk (m := 8)
    ![(1, 1), (1, 2), (1, 3), (0, 3), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)] _
    (by unfold earlyWord; decide) (by unfold earlyWord; decide) (by unfold CellAdj; decide)

lemma cellSchur_late_early : cellSchur lateWord = cellSchur earlyWord := by
  have h : earlyWord = SkewGluing.translate (1, 7) (rotate lateWord) := by
    unfold earlyWord lateWord
    decide
  rw [h, cellSchur_translate, cellSchur_rotate]

/-! A word whose two supports are `{0, p}` and `{p + 1, 7}`. -/

section OneBump

variable {E : Diagram} {p : ℕ} (hE : IsConnectedSkew E) (hs : span E = 7)
  (hY : boundaryY E = {0, p}) (hX : boundaryX E = {p + 1, 7})

include hY hX in
/-- The proper inverse has the single entry `(p, p + 1)`. -/
private lemma lM_support {y x : Fin (7 + 1)} (hne : lM hE hs y x ≠ 0) :
    y.val = p ∧ x.val = p + 1 := by
  obtain ⟨⟨hy, hy0⟩, hx, hx7⟩ := (isProperInv_lM hE hs).support y x hne
  rw [hY, mem_insert, mem_singleton] at hy
  rw [hX, mem_insert, mem_singleton] at hx
  omega

include hY hX in
private lemma lM_ne (hp : 0 < p) (hp6 : p + 1 < 7) :
    lM hE hs ⟨p, by omega⟩ ⟨p + 1, by omega⟩ ≠ 0 := by
  intro h0
  have mem : p ∈ boundaryY E := by rw [hY]; simp
  have h1 := (isProperInv_lM hE hs).left ⟨p, by omega⟩ ⟨p, by omega⟩ mem hp.ne' mem hp.ne'
  rw [one_apply_eq, mul_apply, sum_eq_zero] at h1
  · exact zero_ne_one h1
  intro x _
  by_cases hx : lM hE hs ⟨p, by omega⟩ x = 0
  · rw [hx, zero_mul]
  · have e : x = ⟨p + 1, by omega⟩ := Fin.ext (lM_support hE hs hY hX hx).2
    rw [e, h0] at hx
    exact absurd rfl hx

include hY hX in
/-- The entry `(i, j)` of the individual kernel. -/
private lemma ent_oneBump (hp6 : p + 1 < 7) {i j : ℕ} (hi : i ≤ 7) (hj : j ≤ 7) :
    ent (cM hE hs) i (7 - j)
      = -(toep 7 (uS hE)⁻¹ ⟨i, by omega⟩ ⟨p, by omega⟩
          * lM hE hs ⟨p, by omega⟩ ⟨p + 1, by omega⟩
          * toep 7 (uS (isConnectedSkew_rotate hE))⁻¹ ⟨p + 1, by omega⟩ ⟨j, by omega⟩) := by
  have hrev : (⟨7 - j, by omega⟩ : Fin (7 + 1)).rev = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [ent_of_lt _ (by omega) (by omega), cM_eq, Matrix.neg_apply, submatrix_apply, id_eq, hrev,
    mul_apply, sum_eq_single (⟨p + 1, by omega⟩ : Fin (7 + 1)), mul_apply,
    sum_eq_single (⟨p, by omega⟩ : Fin (7 + 1))]
  · intro y _ hy
    by_cases hL : lM hE hs y ⟨p + 1, by omega⟩ = 0
    · rw [hL, mul_zero]
    · exact absurd (Fin.ext (lM_support hE hs hY hX hL).1) hy
  · exact fun c => absurd (mem_univ _) c
  · intro x _ hx
    rw [mul_apply, sum_eq_zero, zero_mul]
    intro y _
    by_cases hL : lM hE hs y x = 0
    · rw [hL, mul_zero]
    · exact absurd (Fin.ext (lM_support hE hs hY hX hL).2) hx
  · exact fun c => absurd (mem_univ _) c

private lemma uA_one (h : 1 ∉ boundaryY E) : uA hE 1 = 0 := by
  by_contra c
  exact h ((uA_ne_zero_iff hE).1 c)

private lemma uS_inv_one (h : 1 ∉ boundaryY E) : coeff 1 (uS hE)⁻¹ = 0 := by
  have h0 : PowerSeries.constantCoeff (uS hE) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  have h1 : coeff 1 (uS hE) = 0 := by rw [uS, PowerSeries.coeff_mk, uA_one hE h]
  have h2 := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hE) (by rw [h0]; exact one_ne_zero))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ, sum_range_zero, zero_add, PowerSeries.coeff_one] at h2
  simpa [h0, h1] using h2

include hY hX in
/-- On the upper triangle only the entry `(p, p + 1)` survives. -/
private lemma ent_oneBump_upper (hp6 : p + 1 < 7) (h1 : 1 ∉ boundaryY E)
    (h1' : 1 ∉ boundaryY (rotate E)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 7)
    (hne : ¬(i = p ∧ j = p + 1)) : ent (cM hE hs) i (7 - j) = 0 := by
  rw [ent_oneBump hE hs hY hX hp6 (by omega) hj, neg_eq_zero]
  simp only [toep, of_apply, Fin.le_def]
  by_cases hi : p ≤ i
  swap
  · rw [ite_eq_right hi, zero_mul, zero_mul]
  by_cases hj' : j ≤ p + 1
  swap
  · rw [ite_eq_right hj', mul_zero]
  have : (i = p ∧ j = p) ∨ (i = p + 1 ∧ j = p + 1) := by omega
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [ite_eq_left (show j ≤ p + 1 by omega), show p + 1 - j = 1 by omega, uS_inv_one _ h1',
      mul_zero]
  · rw [ite_eq_left (show p ≤ i by omega), show i - p = 1 by omega, uS_inv_one _ h1, zero_mul,
      zero_mul]

end OneBump

private lemma span_late : span lateWord = 7 := by unfold lateWord; decide
private lemma span_early : span earlyWord = 7 := by unfold earlyWord; decide

private lemma boundary_late : boundaryY lateWord = {0, 4} ∧ boundaryX lateWord = {4 + 1, 7} := by
  unfold lateWord; decide

private lemma boundary_early : boundaryY earlyWord = {0, 2} ∧ boundaryX earlyWord = {2 + 1, 7} := by
  unfold earlyWord; decide

private lemma one_notMem : 1 ∉ boundaryY lateWord ∧ 1 ∉ boundaryY earlyWord ∧
    1 ∉ boundaryY (rotate lateWord) ∧ 1 ∉ boundaryY (rotate earlyWord) := by
  unfold lateWord earlyWord
  decide

/-- **The hypotheses of `corner_item` are satisfiable by a coequal pair with a corner which
varies.**  Two half turns of each other, not translates, common units below `n = 2`, no covering
item wider than `c = 1`, and the corner `(2, 3)` differs. -/
theorem corner_item_nonvacuous :
    ∃ (A B : Diagram) (h : CornerPair A B 7 1 2), cellSchur A = cellSchur B ∧
      CommonUnits h.left h.right 2 ∧ ¬IsTranslate A B ∧
      (∀ a b, IsPositiveItem (wordX A) (wordY A) a b → a ≤ 2 → 3 ≤ b → 1 < b - a → b - a < 2) ∧
      (∀ a b, IsPositiveItem (wordX B) (wordY B) a b → a ≤ 2 → 3 ≤ b → 1 < b - a → b - a < 2) ∧
      ent (cM h.left h.span_left) 2 (7 - (2 + 1))
        ≠ ent (cM h.right h.span_right) 2 (7 - (2 + 1)) := by
  obtain ⟨u1, u2, u3, u4⟩ := one_notMem
  have pair : CornerPair lateWord earlyWord 7 1 2 := by
    refine ⟨lateWord_connected, earlyWord_connected, span_late, span_early, one_pos, one_lt_two,
      fun i j hij hj hne => ?_⟩
    rw [ent_oneBump_upper lateWord_connected span_late boundary_late.1 boundary_late.2
        (by omega) u1 u3 hij hj (by rintro ⟨rfl, rfl⟩; exact hne ⟨rfl, by omega⟩),
      ent_oneBump_upper earlyWord_connected span_early boundary_early.1 boundary_early.2
        (by omega) u2 u4 hij hj (by rintro ⟨rfl, rfl⟩; exact hne ⟨rfl, dvd_rfl⟩)]
  have differ : ent (cM pair.left pair.span_left) 2 (7 - (2 + 1))
      ≠ ent (cM pair.right pair.span_right) 2 (7 - (2 + 1)) := by
    have z : ent (cM lateWord_connected span_late) 2 (7 - (2 + 1)) = 0 :=
      ent_oneBump_upper lateWord_connected span_late boundary_late.1 boundary_late.2 (by omega)
        u1 u3 (by omega) (by omega) (by omega)
    have nz : ent (cM earlyWord_connected span_early) 2 (7 - (2 + 1)) ≠ 0 := by
      rw [ent_oneBump earlyWord_connected span_early boundary_early.1 boundary_early.2
        (by omega) (by omega) (by omega), neg_ne_zero]
      have d0 : ∀ (f : PowerSeries HField) (k : Fin (7 + 1)),
          toep 7 f k k = PowerSeries.constantCoeff f := fun f k => by
        simp [toep]
      have one : ∀ {E : Diagram} (hE : IsConnectedSkew E),
          PowerSeries.constantCoeff (uS hE)⁻¹ = 1 := fun hE => by
        rw [PowerSeries.constantCoeff_inv,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero,
          inv_one]
      rw [d0, d0, one, one, one_mul, mul_one]
      exact lM_ne earlyWord_connected span_early boundary_early.1 boundary_early.2 (by omega)
        (by omega)
    change ent (cM lateWord_connected span_late) 2 (7 - (2 + 1))
      ≠ ent (cM earlyWord_connected span_early) 2 (7 - (2 + 1))
    rw [z]
    exact nz.symm
  have units : CommonUnits pair.left pair.right 2 := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · interval_cases k
      · rw [uA_zero, uA_zero]
      · rw [uA_one _ u1, uA_one _ u2]
    · interval_cases k
      · rw [uA_zero, uA_zero]
      · rw [uA_one _ u3, uA_one _ u4]
  have items : ∀ E : Diagram, heightB E 1 = 1 → heightB E 3 = 1 →
      ∀ a b, IsPositiveItem (wordX E) (wordY E) a b → a ≤ 2 → 3 ≤ b → 1 < b - a →
        b - a < 2 := by
    intro E h1 h3 a b hp ha hb hw
    exfalso
    have ha1 := hp.one_le
    rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
    · have := hp.above 1 le_rfl (by omega)
      exact absurd h1 (ne_of_gt this)
    · have := hp.above 3 (by omega) (by omega)
      exact absurd h3 (ne_of_gt this)
  refine ⟨lateWord, earlyWord, pair, cellSchur_late_early, units, ?_, ?_, ?_, differ⟩
  · intro htr
    have := (words_of_isTranslate pair.left htr (k := 2) (by rw [span_late]; omega)).2
    revert this
    unfold lateWord earlyWord
    decide
  · refine items lateWord ?_ ?_ <;>
    · unfold lateWord heightB wordHeight
      decide
  · refine items earlyWord ?_ ?_ <;>
    · unfold earlyWord heightB wordHeight
      decide

end SkewExistenceAyb.Slab
