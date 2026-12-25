/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.Final
import SkewExistenceAyb.Slab.Signed.Final
import SkewExistenceAyb.Components.HallPairing
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.Boundary.PairedInput

/-!
# A non-degenerate witness for `lem:short-slab`

The hypotheses of `short_slab_of_domains` hold, with nonzero lists and a nonempty set of corners,
on a ribbon of forty-one cells whose turns have period `8`, compared with its half turn
(`b = 8`, `d = 4`, `c = 1`, `e = 0`).

* The ribbon has a cut at every position, so its individual entries above the diagonal vanish,
  and its proper inverse commutes with the translation by the period.
* The lists are `Q_u(s) = K_u(s) - K_u(1 - u - s)`, `K_u` the entry of reach `-u`.
* The leading list `Q_0` has least period `4`; `Q_1` does not have period `4`, so the growth
  step goes from `4` to `8`.

The compared windows are one window of the pair, so the conclusion is trivial here: the witness
shows that the hypotheses are jointly satisfiable.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Components SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-! ## Ribbons -/

section Ribbon

variable {n : ℕ} {S : Finset ℕ}

private lemma ribbon_connected (hS : S ⊆ Ico 1 n) (n0 : 0 < n) :
    IsConnectedSkew (ribbonDiagram n S) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have adj : ∀ i : Fin m,
      CellAdj (ribbonPos (n := m + 1) S i.castSucc) (ribbonPos S i.succ) ∧
      CellAdj (ribbonPos (n := m + 1) S i.succ) (ribbonPos S i.castSucc) := by
    intro i
    have h := rk_succ S i.val
    unfold CellAdj ribbonPos
    simp only [Fin.val_castSucc, Fin.val_succ, h]
    split_ifs
    all_goals
      constructor <;> push_cast <;> ring_nf <;> simp
  refine ⟨isSkew_ribbonDiagram hS, ⟨⟨ribbonPos (n := m + 1) S 0,
    mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ ribbonDiagram (m + 1) S ∧ b ∈ ribbonDiagram (m + 1) S ∧ CellAdj a b
    with hR
  have mem : ∀ i, ribbonPos (n := m + 1) S i ∈ ribbonDiagram (m + 1) S := fun i =>
    mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin (m + 1),
      Relation.ReflTransGen R (ribbonPos (n := m + 1) S 0) (ribbonPos (n := m + 1) S i) ∧
      Relation.ReflTransGen R (ribbonPos (n := m + 1) S i) (ribbonPos (n := m + 1) S 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

private lemma ribbon_content (l : Fin n) : SkewGluing.content (ribbonPos S l) = (l.val : ℤ) := by
  unfold SkewGluing.content ribbonPos
  simp only
  ring

private lemma ribbon_contents :
    contents (ribbonDiagram n S) = univ.image fun l : Fin n => (l.val : ℤ) := by
  unfold contents ribbonDiagram
  rw [image_image]
  exact image_congr fun l _ => ribbon_content l

private lemma ribbon_span : span (ribbonDiagram n S) = n := by
  unfold span
  rw [ribbon_contents, card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h)),
    card_univ, Fintype.card_fin]

private lemma ribbon_minContent (n0 : 0 < n) : minContent (ribbonDiagram n S) = 0 := by
  have mem : (0 : ℤ) ∈ contents (ribbonDiagram n S) := by
    rw [ribbon_contents]
    exact mem_image.2 ⟨⟨0, n0⟩, mem_univ _, rfl⟩
  have ne : (contents (ribbonDiagram n S)).Nonempty := ⟨0, mem⟩
  unfold minContent
  rw [dite_eq_left ne]
  refine le_antisymm (min'_le _ _ mem) (le_min' _ _ _ fun x hx => ?_)
  rw [ribbon_contents] at hx
  obtain ⟨l, -, rfl⟩ := mem_image.1 hx
  exact Int.natCast_nonneg _

private lemma ribbon_rows {k : ℕ} (hk : k < n) :
    diagRows (ribbonDiagram n S) k = {-(rk S k : ℤ)} := by
  unfold diagRows
  ext r
  simp only [mem_image, mem_filter, mem_singleton, ribbonDiagram]
  constructor
  · rintro ⟨x, ⟨⟨l, -, rfl⟩, hc⟩, rfl⟩
    rw [ribbon_content] at hc
    have : l.val = k := by exact_mod_cast hc
    rw [← this]
    rfl
  · rintro rfl
    exact ⟨ribbonPos S ⟨k, hk⟩, ⟨⟨_, mem_univ _, rfl⟩, ribbon_content _⟩, rfl⟩

private lemma ribbon_bits {k : ℕ} (k0 : 0 < k) (hk : k < n) :
    bitA (ribbonDiagram n S) k = (if k ∈ S then 1 else 0) ∧
      bitB (ribbonDiagram n S) k = (if k ∈ S then 1 else 0) := by
  have e : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have r := rk_succ S (k - 1)
  rw [show k - 1 + 1 = k by omega] at r
  have lo : ∀ m : ℕ, m < n → diagLo (ribbonDiagram n S) m = -(rk S m : ℤ) ∧
      diagHi (ribbonDiagram n S) m = -(rk S m : ℤ) := by
    intro m hm
    unfold diagLo diagHi
    rw [ribbon_rows hm]
    simp
  unfold bitA bitB
  rw [e, (lo _ hk).1, (lo _ hk).2, (lo _ (by omega : k - 1 < n)).1,
    (lo _ (by omega : k - 1 < n)).2, r]
  constructor <;> split_ifs <;> push_cast <;> ring

private lemma ribbon_words (n0 : 0 < n) {k : ℕ} (k0 : 0 < k) (hk : k < n) :
    wordY (ribbonDiagram n S) k = (if k ∈ S then 1 else 0) ∧
      wordX (ribbonDiagram n S) k = (if k ∈ S then 1 else 0) := by
  unfold wordY wordX
  simp only [ribbon_span, k0.ne', hk, ite_true, ite_false, ribbon_minContent n0, zero_add]
  exact ribbon_bits k0 hk

private lemma ribbon_boundaryY (hS : S ⊆ Ico 1 n) (n0 : 0 < n) (k : ℕ) :
    k ∈ boundaryY (ribbonDiagram n S) ↔ k = 0 ∨ k ∈ S := by
  unfold boundaryY
  rw [mem_filter, mem_range, ribbon_span]
  have inS : k ∈ S → 0 < k ∧ k < n := fun h => by
    have := mem_Ico.1 (hS h)
    omega
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp [wordY]
  by_cases hk : k < n
  · rw [(ribbon_words n0 k0 hk).1]
    simp [k0.ne', show k < n + 1 by omega]
  have z : wordY (ribbonDiagram n S) k = 0 := by
    unfold wordY
    rw [ite_eq_right k0.ne', ribbon_span, ite_eq_right hk]
  rw [z]
  exact ⟨fun h => absurd h.2 zero_ne_one, fun h => by
    rcases h with h | h
    · omega
    · have := inS h
      omega⟩

private lemma ribbon_boundaryX (hS : S ⊆ Ico 1 n) (n0 : 0 < n) {k : ℕ} (hk : k < n) :
    k ∈ boundaryX (ribbonDiagram n S) ↔ k ∈ S := by
  unfold boundaryX
  rw [mem_filter, mem_range, ribbon_span]
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · have : (0 : ℕ) ∉ S := fun h => by
      have := mem_Ico.1 (hS h)
      omega
    simp [wordX, this]
  rw [(ribbon_words n0 k0 hk).2]
  simp [show k < n + 1 by omega]

private lemma ribbon_cut {k : ℕ} (hk : k < n) :
    IsCut (ribbonDiagram n S) k := by
  have n0 : 0 < n := by omega
  refine ⟨by rw [ribbon_span]; exact hk, ?_⟩
  unfold heightB wordHeight
  rw [sum_eq_single 0]
  · simp [wordY, wordX]
  · intro j hj j0
    rw [mem_range] at hj
    have := ribbon_words (S := S) n0 (Nat.pos_of_ne_zero j0) (by omega : j < n)
    rw [this.1, this.2, sub_self]
  · simp

end Ribbon

/-! ## Letters of a word with all cuts -/

section Letters

variable {N : ℕ} {A : Diagram} {hA : IsConnectedSkew A} {hN : span A = N}

private lemma hS_coeff_zero : coeff 0 hS = 1 := by
  simp [hS, hK, hPos_zero]

/-- With a lower triangular proper inverse, its entries in the rows below `m` involve no letter
`h_m`. -/
private lemma dh_lM (lower : ∀ y x : Fin (N + 1), y < x → lM hA hN y x = 0) (m : ℕ+)
    {y : Fin (N + 1)} (hy : y.val < m) (x : Fin (N + 1)) : dh m (lM hA hN y x) = 0 := by
  have h := isProperInv_lM hA hN
  set L := lM hA hN with hL
  set v : Fin (N + 1) → HField := fun z => dh m (L y z) with hv
  -- `v` is supported on the tests and annihilates the input columns
  have supp : ∀ z, ¬(z.val ∈ boundaryX A ∧ z.val ≠ N) → v z = 0 := fun z hz => by
    simp only [hv, h.col_eq_zero hz, dh_zero]
  have vT : ∀ x' : Fin (N + 1), x'.val ∈ boundaryY A → x'.val ≠ 0 →
      ∑ z, v z * toep N hS z x' = 0 := by
    intro x' h1 h2
    by_cases hy' : y.val ∈ boundaryY A ∧ y.val ≠ 0
    swap
    · refine sum_eq_zero fun z _ => ?_
      simp only [hv, h.row_eq_zero hy', dh_zero, zero_mul]
    have e := h.left y x' hy'.1 hy'.2 h1 h2
    rw [mul_apply] at e
    have d := congrArg (dhHom m) e
    rw [map_sum] at d
    have one : dhHom m ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) HField) y x') = 0 := by
      rw [one_apply]
      split_ifs
      · exact dh_one m
      · exact map_zero _
    rw [one] at d
    refine Eq.trans (sum_congr rfl fun z _ => ?_) d
    change v z * toep N hS z x' = dh m (L y z * toep N hS z x')
    rw [dh_mul]
    by_cases hz : y < z
    · simp only [hv, lower y z hz, dh_zero, zero_mul, add_zero]
    have zm : z.val < m := lt_of_le_of_lt (not_lt.1 hz) hy
    have T : dh m (toep N hS z x') = 0 := by
      simp only [toep, of_apply]
      split_ifs
      · rw [hS, PowerSeries.coeff_mk, dh_hK, ite_eq_right (by omega)]
      · exact dh_zero m
    rw [T, mul_zero, add_zero]
  by_cases hx : x.val ∈ boundaryX A ∧ x.val ≠ N
  swap
  · exact supp x hx
  have e : ∑ z, v z * (toep N hS * L) z x = v x := by
    rw [sum_eq_single x]
    · rw [h.right x x hx.1 hx.2 hx.1 hx.2, one_apply_eq, mul_one]
    · intro z _ hz
      by_cases hzX : z.val ∈ boundaryX A ∧ z.val ≠ N
      · rw [h.right z x hzX.1 hzX.2 hx.1 hx.2, one_apply_ne hz, mul_zero]
      · rw [supp z hzX, zero_mul]
    · exact fun c => absurd (mem_univ x) c
  change v x = 0
  rw [← e]
  simp only [mul_apply, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun q _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul]
  by_cases hq : q.val ∈ boundaryY A ∧ q.val ≠ 0
  · rw [vT q hq.1 hq.2, zero_mul]
  · rw [h.row_eq_zero hq, mul_zero]

/-- The units involve no letter above their degree. -/
private lemma dh_uA_cut (lower : ∀ y x : Fin (N + 1), y < x → lM hA hN y x = 0) (m : ℕ+) {k : ℕ}
    (hk : k < m) (kN : k < N + 1) : dh m (uA hA k) = 0 := by
  have h := congrFun (vec_uS hA hN) ⟨k, kN⟩
  have e : vec N (uS hA) ⟨k, kN⟩ = uA hA k := by
    change coeff k (uS hA) = _
    rw [uS, PowerSeries.coeff_mk]
  rw [e, Pi.sub_apply] at h
  rw [h]
  change dhHom m _ = 0
  rw [map_sub]
  have one : dhHom m (eVec N 0 ⟨k, kN⟩) = 0 := by
    change dh m (coeff k ((PowerSeries.X : PowerSeries HField) ^ 0)) = 0
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact dh_one m
    · exact dh_zero m
  have two : dhHom m ((lM hA hN *ᵥ vec N hS) ⟨k, kN⟩) = 0 := by
    change dhHom m (∑ x, lM hA hN ⟨k, kN⟩ x * vec N hS x) = 0
    rw [map_sum]
    refine sum_eq_zero fun x _ => ?_
    change dh m (lM hA hN ⟨k, kN⟩ x * vec N hS x) = 0
    rw [dh_mul, dh_lM lower m hk, zero_mul, zero_add]
    by_cases hx : (⟨k, kN⟩ : Fin (N + 1)) < x
    · rw [lower _ _ hx, zero_mul]
    have : x.val < m := lt_of_le_of_lt (not_lt.1 hx) hk
    change _ * dh m (coeff x.val hS) = 0
    rw [hS, PowerSeries.coeff_mk, dh_hK, ite_eq_right (by omega), mul_zero]
  rw [one, two, sub_zero]

private lemma dh_uinv (lower : ∀ y x : Fin (N + 1), y < x → lM hA hN y x = 0) (m : ℕ+) {n k : ℕ}
    (nm : n ≤ m) (nN : n ≤ N + 1) (hk : k < n) : dh m (coeff k (uS hA)⁻¹) = 0 := by
  have u0 : PowerSeries.constantCoeff (uS hA) ≠ 0 := constantCoeff_uS hA
  have d1 : (PowerSeries.X : PowerSeries HField) ^ n ∣ dS m (uS hA) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
    simp only [dS, uS, PowerSeries.coeff_mk]
    exact dh_uA_cut lower m (by omega) (by omega)
  have d0 : dS m (1 : PowerSeries HField) = 0 := by
    ext j
    simp only [dS, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
    split_ifs
    · exact dh_one m
    · exact dh_zero m
  have e := congrArg (dS m) (PowerSeries.inv_mul_cancel _ u0)
  rw [dS_mul, d0] at e
  have d2 : (PowerSeries.X : PowerSeries HField) ^ n ∣ dS m (uS hA)⁻¹ := by
    have e' : dS m (uS hA)⁻¹ = -((uS hA)⁻¹ * (uS hA)⁻¹ * dS m (uS hA)) := by
      have h1 := PowerSeries.inv_mul_cancel _ u0
      linear_combination (uS hA)⁻¹ * e - dS m (uS hA)⁻¹ * h1
    rw [e']
    exact (dvd_mul_of_dvd_right d1 _).neg_right
  have := PowerSeries.X_pow_dvd_iff.1 d2 k hk
  simpa only [dS, PowerSeries.coeff_mk] using this

end Letters

/-! ## The ribbon of period eight -/

/-- The turns: the residues `3, 4, 5, 7` modulo `8`. -/
private def turns : Finset ℕ :=
  (Ico 1 41).filter fun k => k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 7

private def R41 : Diagram := ribbonDiagram 41 turns

private lemma turns_sub : turns ⊆ Ico 1 41 := filter_subset _ _

private lemma mem_turns (k : ℕ) :
    k ∈ turns ↔ (1 ≤ k ∧ k < 41) ∧ (k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 7) := by
  unfold turns
  rw [mem_filter, mem_Ico]

private lemma R41_connected : IsConnectedSkew R41 := ribbon_connected turns_sub (by omega)

private lemma R41_span : span R41 = 41 := ribbon_span

private lemma R41_Y (k : ℕ) : k ∈ boundaryY R41 ↔ k = 0 ∨ k ∈ turns :=
  ribbon_boundaryY turns_sub (by omega) k

private lemma R41_X {k : ℕ} (hk : k < 41) : k ∈ boundaryX R41 ↔ k ∈ turns :=
  ribbon_boundaryX turns_sub (by omega) hk

private lemma R41_cut {k : ℕ} (hk : k < 41) : IsCut R41 k := ribbon_cut hk

private noncomputable def Λ (a b : ℕ) : HField :=
  SkewExistenceAyb.ent (lM R41_connected R41_span) a b

private lemma lower41 (y x : Fin (41 + 1)) (h : y < x) : lM R41_connected R41_span y x = 0 := by
  have hx := x.isLt
  have hy : y.val < 41 := by
    have := Fin.lt_def.1 h
    omega
  exact lM_eq_zero_of_cut _ _ (R41_cut hy) le_rfl h

private lemma Λ_eq {a b : ℕ} (ha : a < 42) (hb : b < 42) :
    Λ a b = lM R41_connected R41_span ⟨a, ha⟩ ⟨b, hb⟩ := ent_of_lt _ ha hb

private lemma Λ_upper {a b : ℕ} (h : a < b) : Λ a b = 0 := by
  by_cases hb : b < 42
  · rw [Λ_eq (by omega) hb]
    exact lower41 _ _ h
  · exact dite_eq_right fun c => hb c.2

private lemma Λ_row {a b : ℕ} (h : a ∉ turns) : Λ a b = 0 := by
  by_cases hab : a < 42 ∧ b < 42
  swap
  · exact dite_eq_right hab
  rw [Λ_eq hab.1 hab.2]
  refine (isProperInv_lM R41_connected R41_span).row_eq_zero (fun c => ?_) _
  rcases (R41_Y a).1 c.1 with h0 | h0
  · exact c.2 h0
  · exact h h0

private lemma Λ_col {a b : ℕ} (h : b ∉ turns) : Λ a b = 0 := by
  by_cases hab : a < 42 ∧ b < 42
  swap
  · exact dite_eq_right hab
  rw [Λ_eq hab.1 hab.2]
  refine (isProperInv_lM R41_connected R41_span).col_eq_zero (fun c => ?_) _
  have b41 : b < 41 := by
    have h1 : b ≠ 41 := c.2
    omega
  exact h ((R41_X b41).1 c.1)

/-- The proper inverse commutes with the translation by the period. -/
private lemma Λ_period {a b : ℕ} (ha : a ≤ 33) (hb : b ≤ 33) : Λ (a + 8) (b + 8) = Λ a b := by
  have turnP : ∀ k, k ≤ 33 → (k + 8 ∈ turns ↔ k ∈ turns) := by
    intro k hk
    rw [mem_turns, mem_turns]
    omega
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · rw [Λ_row (a := 0) (by rw [mem_turns]; omega),
      Λ_row (a := 0 + 8) (by rw [mem_turns]; omega)]
  rcases Nat.eq_zero_or_pos b with rfl | b0
  · rw [Λ_col (b := 0) (by rw [mem_turns]; omega),
      Λ_col (b := 0 + 8) (by rw [mem_turns]; omega)]
  have w : Window R41_connected R41_span 0 33 :=
    ⟨by omega, sep_zero _ _, sep_of_isCut _ _ (R41_cut (by omega))⟩
  have w' : Window R41_connected R41_span 8 33 :=
    ⟨by omega, sep_of_isCut _ _ (R41_cut (by omega)), by
      rw [show 8 + 33 = 41 from rfl]
      exact sep_end _ _⟩
  have posY : ∀ (k : Fin 33), ((pos w' k).val ∈ boundaryY R41 ↔ (pos w k).val ∈ boundaryY R41) := by
    intro k
    have := k.isLt
    rw [R41_Y, R41_Y, pos_val, pos_val, show 8 + 1 + k.val = (0 + 1 + k.val) + 8 by omega,
      turnP _ (by omega)]
    constructor
    all_goals
      rintro (c | c)
      · omega
      · exact Or.inr c
  have posX : ∀ (k : Fin 33), ((pos w' k).val ∈ boundaryX R41 ∧ (pos w' k).val ≠ 41) ↔
      ((pos w k).val ∈ boundaryX R41 ∧ (pos w k).val ≠ 41) := by
    intro k
    have := k.isLt
    have e : (pos w' k).val = (pos w k).val + 8 := by rw [pos_val, pos_val]; omega
    have lt : (pos w k).val < 34 := by rw [pos_val]; omega
    have per := turnP (pos w k).val (by omega)
    rw [e, R41_X (by omega : (pos w k).val < 41)]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (pos w k).val + 8 < 41 := by
        have h4 : (pos w k).val + 8 ≠ 41 := h2
        omega
      exact ⟨per.1 ((R41_X h3).1 h1), by omega⟩
    · rintro ⟨h1, -⟩
      have h2 := (mem_turns _).1 (per.2 h1)
      exact ⟨(R41_X h2.1.2).2 (per.2 h1), by omega⟩
  have hS' : wS w' = wS w := by
    unfold wS
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact posY k
  have hP' : wP w' = wP w := by
    unfold wP
    ext k
    simp only [mem_filter, mem_univ, true_and]
    exact posX k
  have h1 := isPaddedInverse_window w
  have h2 := isPaddedInverse_window w'
  rw [hS', hP'] at h2
  have e := congrFun (congrFun (paddedInverse_unique h2 h1) ⟨a - 1, by omega⟩) ⟨b - 1, by omega⟩
  change lM R41_connected R41_span (pos w' _) (pos w' _)
    = lM R41_connected R41_span (pos w _) (pos w _) at e
  rw [Λ_eq (by omega) (by omega), Λ_eq (by omega) (by omega)]
  convert e using 2 <;> exact Fin.ext (by simp only [pos_val]; omega)

/-! ## The individual entries -/

private noncomputable def dd (k : ℕ) : HField := coeff k (uS R41_connected)⁻¹

private noncomputable def ee (k : ℕ) : HField :=
  coeff k (uS (isConnectedSkew_rotate R41_connected))⁻¹

private noncomputable def entry (x y : ℕ) : HField :=
  SkewExistenceAyb.ent (cM R41_connected R41_span) x (41 - y)

private lemma entry_eq (y u : ℕ) (h : y + u ≤ 41) :
    entry (y + u) y = -∑ i ∈ range (u + 1), ∑ j ∈ range (u + 1),
      dd (u - i) * Λ (y + i) (y + j) * ee j := by
  set F : ℕ → ℕ → HField := fun a b =>
    (if a ≤ y + u then dd (y + u - a) else 0) * Λ a b * (if y ≤ b then ee (b - y) else 0) with hF
  have full : entry (y + u) y = -∑ a ∈ range 42, ∑ b ∈ range 42, F a b := by
    unfold entry
    rw [ent_of_lt _ (by omega) (by omega), cM_eq R41_connected R41_span, Matrix.neg_apply,
      submatrix_apply, id_eq,
      show (⟨41 - y, by omega⟩ : Fin (41 + 1)).rev = ⟨y, by omega⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega)]
    congr 1
    rw [mul_apply, ← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range 42, F a b) 42]
    simp only [mul_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b => F a.val b) 42]
    refine sum_congr rfl fun b _ => ?_
    have a42 := a.isLt
    have b42 := b.isLt
    simp only [hF, toep, of_apply, dd, ee]
    rw [Λ_eq a42 b42]
    exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·)
      (if_congr (by rw [Fin.le_def]) rfl rfl) rfl) (if_congr (by rw [Fin.le_def]) rfl rfl)
  have zero : ∀ a b, ¬(y ≤ b ∧ b ≤ a ∧ a ≤ y + u) → F a b = 0 := by
    intro a b c
    simp only [hF]
    by_cases hb : y ≤ b
    swap
    · rw [ite_eq_right hb, mul_zero]
    by_cases ha : a ≤ y + u
    swap
    · rw [ite_eq_right ha, zero_mul, zero_mul]
    rw [Λ_upper (by omega), mul_zero, zero_mul]
  have restrict : ∀ f : ℕ → HField, (∀ a, ¬(y ≤ a ∧ a ≤ y + u) → f a = 0) →
      ∑ a ∈ range 42, f a = ∑ i ∈ range (u + 1), f (y + i) := by
    intro f hf
    have h1 : ∑ a ∈ Ico y (y + u + 1), f a = ∑ a ∈ range 42, f a := by
      refine sum_subset (fun a ha => ?_) fun a _ ha => hf a ?_
      · rw [mem_Ico] at ha
        exact mem_range.2 (by omega)
      · rw [mem_Ico] at ha
        omega
    rw [← h1, sum_Ico_eq_sum_range, show y + u + 1 - y = u + 1 by omega]
  rw [full]
  congr 1
  rw [restrict _ fun a ha => sum_eq_zero fun b _ => zero a b (by omega)]
  refine sum_congr rfl fun i hi => ?_
  rw [restrict _ fun b hb => zero _ b (by omega)]
  refine sum_congr rfl fun j _ => ?_
  have iu : i ≤ u := by have := mem_range.1 hi; omega
  simp only [hF]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show y + u - (y + i) = u - i by omega,
    Nat.add_sub_cancel_left]

private lemma entry_period {y u : ℕ} (h : y + 8 + u ≤ 41) :
    entry (y + 8 + u) (y + 8) = entry (y + u) y := by
  rw [entry_eq _ _ h, entry_eq _ _ (by omega)]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have := mem_range.1 hi
  have := mem_range.1 hj
  rw [show y + 8 + i = y + i + 8 by omega, show y + 8 + j = y + j + 8 by omega,
    Λ_period (by omega) (by omega)]

/-- The entry of reach `-u` at the start `s`. -/
private noncomputable def K (u : ℕ) (s : ZMod 8) : HField := entry (s.val + u) s.val

private lemma entry_K (y u : ℕ) (_hu : u < 8) (h : y + u ≤ 41) : entry (y + u) y = K u y := by
  have reduce : ∀ q r, r + 8 * q + u ≤ 41 → entry (r + 8 * q + u) (r + 8 * q)
      = entry (r + u) r := by
    intro q
    induction q with
    | zero => intro r _; simp
    | succ q ih =>
      intro r hr
      rw [show r + 8 * (q + 1) = r + 8 * q + 8 by ring, entry_period (by omega)]
      exact ih r (by omega)
  have e : y % 8 + 8 * (y / 8) = y := Nat.mod_add_div y 8
  have := reduce (y / 8) (y % 8) (by omega)
  rw [e] at this
  unfold K
  rw [ZMod.val_natCast]
  exact this

private noncomputable def Q (u : ℕ) (s : ZMod 8) : HField := K u (1 - u - s) - K u s

private lemma Q_skew (u : ℕ) (s : ZMod 8) : Q u (1 - u - s) = -Q u s := by
  unfold Q
  rw [show (1 : ZMod 8) - u - (1 - u - s) = s by ring]
  ring

/-! ## The leading list and the growth step -/

private lemma Λ_diag (y : ℕ) (hy : y < 41) : Λ y y = if y ∈ turns then 1 else 0 := by
  split_ifs with h
  swap
  · exact Λ_row h
  have h0 : y ≠ 0 := fun c => by rw [c, mem_turns] at h; omega
  have P := isProperInv_lM R41_connected R41_span
  have yY : y ∈ boundaryY R41 := (R41_Y y).2 (Or.inr h)
  have e := P.left ⟨y, by omega⟩ ⟨y, by omega⟩ yY h0 yY h0
  rw [one_apply_eq, mul_apply, sum_eq_single ⟨y, by omega⟩] at e
  · have t : toep 41 hS (⟨y, by omega⟩ : Fin (41 + 1)) ⟨y, by omega⟩ = 1 := by
      simp only [toep, of_apply, le_refl, ite_true, Nat.sub_self, hS_coeff_zero]
    rw [t, mul_one] at e
    rw [Λ_eq (by omega) (by omega)]
    exact e
  · intro z _ hz
    rcases lt_or_gt_of_ne hz with c | c
    · have : toep 41 hS z (⟨y, by omega⟩ : Fin (41 + 1)) = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right (not_le.2 c)
      rw [this, mul_zero]
    · rw [lower41 _ _ c, zero_mul]
  · exact fun c => absurd (mem_univ _) c

private lemma dd_zero : dd 0 = 1 ∧ ee 0 = 1 := by
  have h : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (uS hA)⁻¹ = 1 := by
    intro A hA
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  exact ⟨h _, h _⟩

private lemma K0 (y : ℕ) (hy : y < 8) : K 0 (y : ZMod 8) = -(if y ∈ turns then 1 else 0) := by
  rw [← entry_K y 0 (by omega) (by omega), entry_eq y 0 (by omega)]
  simp only [zero_add, sum_range_one, Nat.sub_zero, add_zero, dd_zero.1, dd_zero.2, one_mul,
    mul_one]
  rw [Λ_diag y (by omega)]

/-- The turn indicator on residues. -/
private def chi (s : ZMod 8) : ℤ := if s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 7 then 1 else 0

private lemma K0_chi (s : ZMod 8) : K 0 s = -(chi s : HField) := by
  have hs := s.val_lt
  have e := K0 s.val hs
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  have key : ∀ s : ZMod 8, (s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 7) ↔
      (s.val = 3 ∨ s.val = 4 ∨ s.val = 5 ∨ s.val = 7) := by decide
  have m : s.val ∈ turns ↔ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 7 := by
    rw [mem_turns, key]
    omega
  unfold chi
  by_cases c : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 7
  · rw [ite_eq_left c, ite_eq_left (m.2 c), Int.cast_one]
  · rw [ite_eq_right c, ite_eq_right (mt m.1 c), Int.cast_zero]

private def q0 (s : ZMod 8) : ℤ := chi s - chi (1 - s)

private lemma Q0 (s : ZMod 8) : Q 0 s = (q0 s : HField) := by
  unfold Q q0
  rw [Nat.cast_zero, sub_zero, K0_chi, K0_chi]
  push_cast
  ring

private lemma lists : SlabLists 8 4 1 0 Q where
  b_pos := by omega
  d_dvd := by norm_num
  e_lt := by omega
  lead_skew s := by
    have h := Q_skew 0 s
    rw [Nat.cast_zero, sub_zero] at h
    simpa using h
  skew u s _ _ _ := by
    have h := Q_skew u s
    rw [show (((1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) = 1 by norm_num, Int.cast_one]
    exact h
  lead_period s := by
    have per : ∀ s : ZMod 8, q0 (s + 4) = q0 s := by decide
    rw [Q0, Q0, Nat.cast_ofNat, per]
  lead_least l h := by
    have key : ∀ x : ZMod 8, (∀ s, q0 (s + x) = q0 s) → x = 0 ∨ x = 4 := by decide
    have h' : ∀ s : ZMod 8, q0 (s + l) = q0 s := fun s => by
      have := h s
      rw [Q0, Q0] at this
      exact_mod_cast this
    have hl := Nat.mod_add_div l 8
    have cast : ((l % 8 : ℕ) : ZMod 8) = (l : ZMod 8) := ZMod.natCast_mod l 8
    have v : (l : ZMod 8).val = l % 8 := ZMod.val_natCast 8 l
    rcases key _ h' with c | c <;> rw [c] at v
    · rw [ZMod.val_zero] at v
      omega
    · rw [show (4 : ZMod 8).val = 4 from rfl] at v
      omega
  blank_low i h1 h2 := by omega
  blank_high i h1 h2 := by omega

private lemma K1 (y : ℕ) (hy : y < 8) : K 1 (y : ZMod 8) = -Λ (y + 1) y := by
  have d1 : ∀ {A : Diagram} (hA : IsConnectedSkew A), uA hA 1 = 0 →
      coeff 1 (uS hA)⁻¹ = 0 := by
    intro A hA h
    have u0 := constantCoeff_uS hA
    have e := congrArg (coeff 1) (PowerSeries.inv_mul_cancel _ u0)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_range_one] at e
    simp only [Nat.sub_zero, Nat.sub_self, uS, PowerSeries.coeff_mk, h, mul_zero, zero_add,
      uA_zero, mul_one, PowerSeries.coeff_one, one_ne_zero, ite_false] at e
    exact e
  have one : (1 : ℕ) ∉ turns := by rw [mem_turns]; omega
  have dd1 : dd 1 = 0 := by
    refine d1 _ ((isInput_uA R41_connected).support 1 fun c => ?_)
    rcases (R41_Y 1).1 c with h | h
    · exact one_ne_zero h
    · exact one h
  have ee1 : ee 1 = 0 := by
    refine d1 _ ((isInput_uA _).support 1 fun c => ?_)
    have h := (mem_boundaryY_rotate R41_connected).1 c
    rw [R41_span] at h
    have h2 := (R41_X (by omega : 41 - 1 < 41)).1 h.2
    rw [mem_turns] at h2
    omega
  rw [← entry_K y 1 (by omega) (by omega), entry_eq y 1 (by omega)]
  have two : ∀ f : ℕ → HField, ∑ i ∈ range (1 + 1), f i = f 0 + f 1 := fun f => by
    rw [sum_range_succ, sum_range_one]
  rw [two, two, two]
  simp only [Nat.sub_zero, Nat.sub_self, add_zero, dd1, dd_zero.1, dd_zero.2, ee1, zero_mul,
    mul_zero, zero_add, one_mul, mul_one]

private lemma Q1_moves : Q 1 (3 + 4) ≠ Q 1 3 := by
  have zero : ∀ y : ℕ, y ∉ turns ∨ y + 1 ∉ turns → Λ (y + 1) y = 0 := by
    rintro y (h | h)
    · exact Λ_col h
    · exact Λ_row h
  have nt : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 6 ∨ k = 8 → k ∉ turns := by
    intro k hk
    rw [mem_turns]
    omega
  have k1 : K 1 1 = 0 := by
    have := K1 1 (by omega)
    rw [Nat.cast_one] at this
    rw [this, zero 1 (Or.inl (nt 1 (by omega))), neg_zero]
  have k5 : K 1 5 = 0 := by
    have := K1 5 (by omega)
    rw [Nat.cast_ofNat] at this
    rw [this, zero 5 (Or.inr (nt 6 (by omega))), neg_zero]
  have k7 : K 1 7 = 0 := by
    have := K1 7 (by omega)
    rw [Nat.cast_ofNat] at this
    rw [this, zero 7 (Or.inr (nt 8 (by omega))), neg_zero]
  have k3 : K 1 3 = hK 1 := by
    have := K1 3 (by omega)
    rw [Nat.cast_ofNat] at this
    rw [this]
    have t3 : (3 : ℕ) ∈ turns := by rw [mem_turns]; omega
    have t4 : (4 : ℕ) ∈ turns := by rw [mem_turns]; omega
    have P := isProperInv_lM R41_connected R41_span
    have y4 : (4 : ℕ) ∈ boundaryY R41 := (R41_Y 4).2 (Or.inr t4)
    have y3 : (3 : ℕ) ∈ boundaryY R41 := (R41_Y 3).2 (Or.inr t3)
    have e := P.left ⟨4, by omega⟩ ⟨3, by omega⟩ y4 (by change (4 : ℕ) ≠ 0; omega) y3
      (by change (3 : ℕ) ≠ 0; omega)
    rw [one_apply_ne (by decide), mul_apply] at e
    have two : ∑ z : Fin (41 + 1), lM R41_connected R41_span ⟨4, by omega⟩ z
          * toep 41 hS z ⟨3, by omega⟩
        = lM R41_connected R41_span ⟨4, by omega⟩ ⟨3, by omega⟩ * 1
          + lM R41_connected R41_span ⟨4, by omega⟩ ⟨4, by omega⟩ * hK 1 := by
      have t33 : toep 41 hS (⟨3, by omega⟩ : Fin (41 + 1)) ⟨3, by omega⟩ = 1 := by
        simp only [toep, of_apply, le_refl, ite_true, Nat.sub_self, hS_coeff_zero]
      have t43 : toep 41 hS (⟨4, by omega⟩ : Fin (41 + 1)) ⟨3, by omega⟩ = hK 1 := by
        simp only [toep, of_apply]
        rw [ite_eq_left (by decide), hS, PowerSeries.coeff_mk]
      rw [← t33, ← t43]
      refine sum_eq_add _ _ (by decide) (fun z _ hz => ?_) (fun h => absurd (mem_univ _) h)
        (fun h => absurd (mem_univ _) h)
      have h1 : z.val ≠ 3 := fun c => hz.1 (Fin.ext c)
      have h2 : z.val ≠ 4 := fun c => hz.2 (Fin.ext c)
      rcases lt_or_gt_of_ne h1 with c | c
      · have : toep 41 hS z (⟨3, by omega⟩ : Fin (41 + 1)) = 0 := by
          simp only [toep, of_apply]
          exact ite_eq_right (by rw [Fin.le_def]; change ¬3 ≤ z.val; omega)
        rw [this, mul_zero]
      · rw [lower41 _ _ (by rw [Fin.lt_def]; change 4 < z.val; omega), zero_mul]
    rw [two, mul_one, ← Λ_eq (by omega) (by omega), ← Λ_eq (by omega) (by omega),
      Λ_diag 4 (by omega), ite_eq_left t4, one_mul] at e
    linear_combination -e
  have h1 : hK 1 ≠ 0 := fun c => by
    have := dh_hK 1 1
    rw [c, dh_zero, ite_eq_left (by rfl)] at this
    exact zero_ne_one this
  unfold Q
  rw [show (3 + 4 : ZMod 8) = 7 from rfl, show (1 : ZMod 8) - ((1 : ℕ) : ZMod 8) - 7 = 1 by
    rw [Nat.cast_one]; decide, show (1 : ZMod 8) - ((1 : ℕ) : ZMod 8) - 3 = 5 by
    rw [Nat.cast_one]; decide, k1, k3, k5, k7, sub_zero, zero_sub]
  exact fun c => h1 (neg_eq_zero.1 c.symm)

private lemma growth : SlabStep 8 4 1 0 Q 8 := by
  refine SlabStep.succ SlabStep.base ⟨by norm_num, dvd_rfl, ?_, ?_⟩
  · intro u _ s _
    rw [ZMod.natCast_self, add_zero]
  · intro t ht pres
    have mem : ∀ x : ZMod 8, x ∈ H 8 4 → x = 0 ∨ x = 4 := by
      intro x hx
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      have key : ∀ k : ZMod 8, k * 4 = 0 ∨ k * 4 = 4 := by decide
      rw [zsmul_eq_mul, Nat.cast_ofNat] at hk
      rw [← hk]
      exact key _
    rcases mem t ht with rfl | rfl
    · exact zero_mem _
    refine absurd (pres 1 (by omega) 3 fun c => ?_) Q1_moves
    have := c.1
    norm_num at this

/-! ## The domains -/

attribute [local irreducible] R41 turns

private theorem pair : Coequal R41 (rotate R41) 41 :=
  ⟨R41_connected, isConnectedSkew_rotate R41_connected, (cellSchur_rotate R41).symm, R41_span⟩

private lemma rot_span : span (rotate R41) = 41 := by rw [span_rotate, R41_span]

private lemma ent_X (i j : ℕ) : SkewExistenceAyb.ent pair.xM i j
    = SkewExistenceAyb.ent (cM R41_connected R41_span) j i
      - SkewExistenceAyb.ent (cM R41_connected R41_span) i j := by
  have e : pair.xM = (cM R41_connected R41_span)ᵀ - cM R41_connected R41_span := by
    simp only [Coequal.xM]
    rw [cM_rotate R41_connected R41_span rot_span]
  rw [e]
  unfold SkewExistenceAyb.ent
  by_cases h : i < 41 + 1 ∧ j < 41 + 1
  · rw [dite_eq_left h, dite_eq_left h.symm, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right fun c => h c.symm, dite_eq_right h, sub_zero]

private lemma entry_upper {x y : ℕ} (h : x < y) (hy : y ≤ 41) : entry x y = 0 :=
  cM_eq_zero_of_cut R41_connected R41_span (R41_cut (by omega : x < 41)) le_rfl h hy

private lemma reach41 (i j : ℕ) (h : i + j + 0 < 41) : SkewExistenceAyb.ent pair.xM i j = 0 := by
  have a := entry_upper (x := i) (y := 41 - j) (by omega) (by omega)
  have b := entry_upper (x := j) (y := 41 - i) (by omega) (by omega)
  unfold entry at a b
  rw [show 41 - (41 - j) = j by omega] at a
  rw [show 41 - (41 - i) = i by omega] at b
  rw [ent_X, a, b, sub_zero]

private noncomputable def board : Board HField := pair.board 0 reach41

private lemma board_nat (x y : ℕ) (hy : y ≤ 41) : board.ent x y = entry x y := by
  change cint (SkewExistenceAyb.ent (cM R41_connected R41_span)) (x : ℤ) ((41 : ℤ) - y) = _
  unfold cint entry
  rw [ite_eq_left (by omega), Int.toNat_natCast,
    show ((41 : ℤ) - (y : ℤ)).toNat = 41 - y by omega]

private lemma board_upper {x y : ℤ} (h : x < y) : board.ent x y = 0 := by
  by_cases c : x < 0 ∨ (41 : ℤ) < y
  · exact board_ent_outside c
  obtain ⟨x', rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, by omega⟩
  rw [board_nat x' y' (by omega)]
  exact entry_upper (by omega) (by omega)

private lemma arm_board : ReadsOff board 8 ((((1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8) Q := by
  intro u hu i il f1 f2 _
  change i ≤ 41 at il
  change u ≤ i + 0 at f1
  change i + 0 ≤ 41 + u at f2
  have e1 : board.arm u i = board.ent (41 - i + u : ℕ) (41 - i : ℕ) - board.ent i (i - u : ℕ) := by
    change armF (SkewExistenceAyb.ent pair.xM) 41 0 u i = _
    rw [armF, ite_eq_left (by omega), ent_X, board_nat _ _ (by omega), board_nat _ _ (by omega)]
    unfold entry
    rw [show 41 + u - 0 - i = 41 - (i - u) by omega, show 41 - (41 - i) = i by omega,
      show 41 - (i - u) = 41 - i + u by omega]
  rw [e1, board_nat _ _ (by omega), board_nat _ _ (by omega)]
  unfold Q
  have a : entry i (i - u) = K u ((i : ZMod 8) - u) := by
    have := entry_K (i - u) u hu (by omega)
    rw [show i - u + u = i by omega, Nat.cast_sub (by omega : u ≤ i)] at this
    exact this
  have b : entry (41 - i + u) (41 - i) = K u (1 - u - ((i : ZMod 8) - u)) := by
    have := entry_K (41 - i) u hu (by omega)
    rw [Nat.cast_sub (by omega : i ≤ 41),
      show ((41 : ℕ) : ZMod 8) = 1 from rfl] at this
    rw [this]
    congr 1
    ring
  rw [a, b]

/-! ## The letters of the lists -/

private lemma rot_lower (y x : Fin (41 + 1)) (h : y < x) :
    lM (isConnectedSkew_rotate R41_connected) rot_span y x = 0 := by
  rw [lM_rotate R41_connected R41_span rot_span, submatrix_apply, transpose_apply]
  exact lower41 _ _ (Fin.rev_lt_rev.2 h)

private lemma dh_entry (m : ℕ+) {y u : ℕ} (h : y + u ≤ 41) (hm : y + u < m) :
    dh m (entry (y + u) y) = 0 := by
  have units : ∀ k ≤ u, dh m (dd k) = 0 ∧ dh m (ee k) = 0 := fun k hk =>
    ⟨dh_uinv lower41 m (n := u + 1) (by omega) (by omega) (by omega),
      dh_uinv rot_lower m (n := u + 1) (by omega) (by omega) (by omega)⟩
  rw [entry_eq y u h, dh_neg, neg_eq_zero]
  change dhHom m _ = 0
  rw [map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [map_sum]
  refine sum_eq_zero fun j hj => ?_
  have iu := mem_range.1 hi
  have ju := mem_range.1 hj
  have L : dh m (Λ (y + i) (y + j)) = 0 := by
    rw [Λ_eq (by omega) (by omega)]
    exact dh_lM lower41 m (show y + i < m by omega) _
  change dh m (dd (u - i) * Λ (y + i) (y + j) * ee j) = 0
  rw [dh_mul, dh_mul, (units (u - i) (by omega)).1, L, (units j (by omega)).2]
  ring

private lemma Q_letters (v : ℕ) (hv : v < 8) (z : ZMod 8) (m : ℕ) (hm : 8 + v < m) :
    dh m.toPNat' (Q v z) = 0 := by
  have pm : (m.toPNat' : ℕ) = m := by
    rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
  have k : ∀ s : ZMod 8, dh m.toPNat' (K v s) = 0 := fun s => by
    have := s.val_lt
    exact dh_entry _ (by omega) (by omega)
  unfold Q
  rw [dh_sub, k, k, sub_zero]

/-! ## The witness -/

private lemma board_arm_rot (u i : ℕ) :
    (pair.rot.board 0 (reach_rot reach41)).arm u i = -board.arm u i := by
  change armF (SkewExistenceAyb.ent pair.rot.xM) 41 0 u i
    = -armF (SkewExistenceAyb.ent pair.xM) 41 0 u i
  unfold armF
  split_ifs
  · exact pair.ent_rot _ _
  · rw [neg_zero]

private lemma board_upper_rot {x y : ℤ} (h : x < y) :
    (pair.rot.board 0 (reach_rot reach41)).ent x y = 0 := by
  rw [ent_board_rot]
  refine board_upper ?_
  change (41 : ℤ) - y < 41 - x
  omega

private lemma units41 {A : Diagram} (hA : IsConnectedSkew A) : CommonUnits hA hA (2 * 8) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private lemma domains_straight (D : ℕ) (hD : D < 8) :
    SlabDomains pair pair reach41 reach41 8 1 D 2 19 19 Q := by
  have cuts : HeadCuts R41 41 8 1 :=
    ⟨⟨5, rfl⟩, fun i h1 h2 => R41_cut (by omega), fun i h => R41_cut h⟩
  have slabs : SlabsAgree board board 8 1 := fun j j' x y _ _ _ _ h => by
    rw [board_upper (by omega), board_upper (by omega)]
  exact
    { cuts := cuts
      cuts' := cuts
      units := units41 _
      reads := arm_board
      reads' := arm_board
      slabs := slabs
      long := fun x r hr => ⟨board_upper (by omega), board_upper (by omega)⟩
      strips := fun _ _ _ _ _ => ⟨rfl, rfl⟩
      low := by omega
      low' := by omega
      room := by omega
      room' := by omega }

private lemma rot_cuts : HeadCuts (rotate R41) 41 8 1 := by
  have cut : ∀ k < 41, IsCut (rotate R41) k := by
    intro k hk
    refine ⟨by rw [rot_span]; exact hk, ?_⟩
    rw [Induction.heightB_rotate R41_connected (by rw [R41_span]; exact hk), R41_span]
    exact (R41_cut (show 41 - 1 - k < 41 by omega)).2
  exact ⟨⟨5, rfl⟩, fun i h1 h2 => cut _ (by omega), fun i h => cut _ h⟩

private lemma rot_reads : ReadsOff (pair.rot.board 0 (reach_rot reach41)) 8
    ((((1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8) (fun u s => -Q u s) := by
  intro u hu i il f1 f2 ex
  replace il : i ≤ 41 := il
  replace f1 : u ≤ i + 0 := f1
  replace f2 : i + 0 ≤ 41 + u := f2
  have el : board.l = 41 := rfl
  have ee : board.e = 0 := rfl
  rw [board_arm_rot, arm_board u hu i (el ▸ il) (ee ▸ f1) (by rw [el, ee]; exact f2) ex]

private lemma domains_turned (D : ℕ) (hD : D < 8) :
    SlabDomains pair.rot pair.rot (reach_rot reach41) (reach_rot reach41) 8 1 D 2
      (41 - (19 + 2 + 1)) (41 - (19 + 2 + 1)) (fun u s => -Q u s) := by
  have rslabs : SlabsAgree (pair.rot.board 0 (reach_rot reach41))
      (pair.rot.board 0 (reach_rot reach41)) 8 1 := fun j j' x y _ _ _ _ h => by
    rw [board_upper_rot (by omega), board_upper_rot (by omega)]
  exact
    { cuts := rot_cuts
      cuts' := rot_cuts
      units := units41 _
      reads := rot_reads
      reads' := rot_reads
      slabs := rslabs
      long := fun x r hr => ⟨board_upper_rot (by omega), board_upper_rot (by omega)⟩
      strips := fun _ _ _ _ _ => ⟨rfl, rfl⟩
      low := by omega
      low' := by omega
      room := by omega
      room' := by omega }

/-- **The hypotheses of `short_slab_of_domains` hold non-degenerately**: a coequal pair of span
`41`, its domain compared with itself, with `b = 8`, `d = 4`, `c = 1`, `e = 0`; the lists are not
zero, the growth takes a step from `4` to `8`, and there is a corner. -/
theorem short_slab_of_domains_nonvacuous :
    ∃ (F G : Diagram) (h : Coequal F G 41)
      (hreach : ∀ i j, i + j + 0 < 41 → SkewExistenceAyb.ent h.xM i j = 0)
      (w : Window h.left h.span_left 19 2) (Q : ℕ → ZMod 8 → HField),
      SlabLists 8 4 1 0 Q ∧ Q 0 2 ≠ 0 ∧ CommonUnits h.left h.left 2 ∧
      CornersOnly w w 1 4 4 ∧ Nonempty (Corner 2 1 4 4) ∧
      (∀ x : Corner 2 1 4 4, 0 < 4 + x.1.val ∧ 4 + x.1.val < 8) ∧
      SlabStep 8 4 1 0 Q 8 ∧
      (∀ D < 8, SlabStep 8 4 1 0 Q D →
        SlabDomains h h hreach hreach 8 1 D 2 19 19 Q ∧
        SlabDomains h.rot h.rot (reach_rot hreach) (reach_rot hreach) 8 1 D 2
          (41 - (19 + 2 + 1)) (41 - (19 + 2 + 1)) (fun u s => -Q u s)) ∧
      (∀ v < 8, ∀ z : ZMod 8, ∀ m : ℕ, 8 + v < m → dh m.toPNat' (Q v z) = 0) ∧
      ((19 + 1 : ℕ) : ZMod 8) = (4 : ℕ) := by
  have w : Window pair.left pair.span_left 19 2 :=
    ⟨by omega, sep_of_isCut _ _ (R41_cut (by omega)), sep_of_isCut _ _ (R41_cut (by omega))⟩
  have ne : Q 0 2 ≠ 0 := by
    have e : q0 2 = -1 := by decide
    rw [Q0, e, Int.cast_neg, Int.cast_one]
    exact neg_ne_zero.2 one_ne_zero
  refine ⟨_, _, pair, reach41, w, Q, lists, ne, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun i j _ c => absurd (by rw [sub_self, Matrix.zero_apply]) c,
    ⟨⟨0, by simp⟩⟩, fun x => ?_, growth,
    fun D hD _ => ⟨domains_straight D hD, domains_turned D hD⟩, Q_letters, by decide⟩
  have := x.2.2
  omega

/-! ## The witness for the word form -/

private lemma head_cuts41 : HeadCuts R41 41 8 1 :=
  ⟨⟨5, rfl⟩, fun i h1 h2 => R41_cut (by omega), fun i h => R41_cut h⟩

private lemma slab_eq {j j' : ℕ} (hj : (j + 1) * 8 + 1 ≤ 41) (hj' : (j' + 1) * 8 + 1 ≤ 41)
    (w : Window pair.left pair.span_left (j * 8 + 1) (8 - 1 - 1))
    (w' : Window pair.left pair.span_left (j' * 8 + 1) (8 - 1 - 1))
    (i k : Fin (8 - 1 - 1)) (ik : i ≤ k) : wK w i k = wK w' i k := by
  rw [← board_ent_window (e := 0) (hreach := reach41) w,
    ← board_ent_window (e := 0) (hreach := reach41) w']
  change board.ent _ _ = board.ent _ _
  rcases lt_or_eq_of_le ik with c | rfl
  · have := Fin.lt_def.1 c
    rw [board_upper (by omega), board_upper (by omega)]
  have diag : ∀ q, (q + 1) * 8 + 1 ≤ 41 →
      board.ent (((q * 8 + 1 : ℕ) : ℤ) + 1 + i.val) (((q * 8 + 1 : ℕ) : ℤ) + 1 + i.val)
        = K 0 ((2 + i.val : ℕ) : ZMod 8) := by
    intro q hq
    have := i.isLt
    rw [show (((q * 8 + 1 : ℕ) : ℤ) + 1 + i.val) = ((q * 8 + 1 + 1 + i.val : ℕ) : ℤ) by
      push_cast; ring, board_nat _ _ (by omega)]
    have e := entry_K (q * 8 + 1 + 1 + i.val) 0 (by omega) (by omega)
    rw [add_zero] at e
    rw [e]
    congr 1
    push_cast
    rw [show (8 : ZMod 8) = 0 from rfl]
    ring
  rw [diag j hj, diag j' hj']

/-- **The hypotheses of `short_slab_of_words` are jointly satisfiable** with nonzero lists: the
theorem applied to the ribbon pair compared with itself.  Both words are the same, so the
conclusion is reflexive. -/
theorem short_slab_of_words_witness :
    ∀ (w : Window pair.left pair.span_left (2 * 8 + 1) (8 - 1 - 1))
      (w' : Window pair.left pair.span_left (2 * 8 + 1) (8 - 1 - 1)),
      wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' :=
  short_slab_of_words (e := 0) (b := 8) (c := 1) (d := 4) (m := 5) (m' := 5) (h := pair)
    (h' := pair) (hreach := reach41) (hreach' := reach41) lists (by omega) (by omega) (by omega)
    (by omega) rfl rfl head_cuts41 head_cuts41 (units41 _) arm_board arm_board
    (fun j j' hj hj' i k ik ne => by
      rw [Matrix.sub_apply, slab_eq hj hj'
        (slabWindow head_cuts41 pair.left pair.span_left (by omega) j hj)
        (slabWindow head_cuts41 pair.left pair.span_left (by omega) j' hj') i k ik, sub_self] at ne
      exact absurd rfl ne)
    growth Q_letters (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    (fun D lt hD _ => by
      obtain ⟨dv, dv'⟩ := hD.dvd (by norm_num : 4 ∣ 8)
      have D4 : D = 4 := by
        obtain ⟨t, rfl⟩ := dv
        have : t ≠ 0 := by
          rintro rfl
          simp at dv'
        omega
      have cut : ∀ j, (j + 1) * 8 + 1 ≤ 41 → ∃ v, D ≤ v ∧ v + D ≤ 8 ∧
          IsCut R41 (j * 8 + v + 1) := fun j hj =>
        ⟨4, by omega, by omega, R41_cut (by omega)⟩
      exact ⟨cut, cut⟩)
    (fun D _ a₀ i k _ _ _ _ _ => by
      have h1 := a₀.2
      rw [show a₀.1.1 = a₀.1.2 by omega])
    ⟨(2, 2), by omega⟩

/-! ## The witness for the lemma -/

private lemma head_bounds41 : HeadBounds R41 R41 41 8 1 := by
  intro g g1 _ t tc
  constructor
  · intro c
    rcases (R41_Y _).1 c with c | c
    · omega
    · rw [mem_turns] at c
      omega
  · intro c _
    rw [R41_X (by omega), mem_turns] at c
    omega

private lemma rot_bounds41 : HeadBounds (rotate R41) (rotate R41) 41 8 1 := by
  intro g g1 gl t tc
  constructor
  · intro c
    have c' := (mem_boundaryY_rotate R41_connected).1 c
    rw [R41_span] at c'
    have h2 := (R41_X (by omega : 41 - (g * 8 + t) < 41)).1 c'.2
    rw [mem_turns] at h2
    omega
  · intro c _
    have c' := (mem_boundaryX_rotate R41_connected).1 c
    rw [R41_span] at c'
    rcases (R41_Y _).1 c'.2 with h | h
    · omega
    · rw [mem_turns] at h
      omega

private lemma slab_masks {j j' : ℕ} (hj : j < 5) (hj' : j' < 5)
    (w : Window pair.left pair.span_left (j * 8 + 1) (8 - 1 - 1))
    (w' : Window pair.left pair.span_left (j' * 8 + 1) (8 - 1 - 1)) : wK w = wK w' := by
  have turn : ∀ (q q' i : ℕ), q < 5 → q' < 5 → i < 6 →
      (q * 8 + 1 + 1 + i ∈ turns ↔ q' * 8 + 1 + 1 + i ∈ turns) := by
    intro q q' i hq hq' hi
    rw [mem_turns, mem_turns]
    omega
  refine wK_eq_of_masks w w' ?_ ?_
  · unfold wS
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, R41_Y, R41_Y]
    exact or_congr (by omega) (turn j j' i hj hj' (by omega))
  · unfold wP
    refine filter_congr fun i _ => ?_
    have := i.isLt
    rw [pos_val, pos_val, R41_X (by omega), R41_X (by omega)]
    exact and_congr (turn j j' i hj hj' (by omega)) (by omega)

/-- **The hypotheses of `short_slab_of_assumptions` are jointly satisfiable** with nonzero lists:
the theorem applied to the ribbon pair compared with itself.  Its conclusion compares the slabs
`0` and `4`.  No instance can have a varying corner, the conclusion excluding it. -/
theorem short_slab_of_assumptions_witness
    (w : Window pair.left pair.span_left (0 * 8 + 1) (8 - 1 - 1))
    (w' : Window pair.left pair.span_left (4 * 8 + 1) (8 - 1 - 1)) :
    wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' :=
  short_slab_of_assumptions (e := 0) (b := 8) (c := 1) (d := 4) (m := 5) (m' := 5) (h := pair)
    (h' := pair) (hreach := reach41) (hreach' := reach41) lists (by omega) (by omega) (by omega)
    (by omega) rfl rfl le_rfl le_rfl head_cuts41 head_cuts41 (units41 _) arm_board arm_board
    (fun j j' hj hj' v v' i k ik ne => by
      rw [Matrix.sub_apply, slab_eq (by omega) (by omega) v v' i k ik, sub_self] at ne
      exact absurd rfl ne)
    growth Q_letters (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) head_bounds41 head_bounds41
    rot_bounds41 rot_bounds41
    (fun j hj v => ⟨2, le_rfl, le_rfl, fun v₁ => slab_masks hj (by omega) v v₁⟩)
    (fun j hj v => ⟨2, le_rfl, le_rfl, fun v₁ => slab_masks hj (by omega) v v₁⟩)
    (by omega) (by omega) w w'

/-- **The hypotheses of `Signed.short_slab_of_assumptions` are jointly satisfiable**, at `e = 0`,
on the ribbon pair against itself.  No instance with `c < e` is given. -/
theorem signed_short_slab_witness
    (w : Window pair.left pair.span_left (0 * 8 + 1) (8 - 1 - 1))
    (w' : Window pair.left pair.span_left (4 * 8 + 1) (8 - 1 - 1)) :
    wK w = wK w' ∧ wS w = wS w' ∧ wP w = wP w' :=
  Signed.short_slab_of_assumptions (e := 0) (b := 8) (c := 1) (d := 4) (m := 5) (m' := 5)
    (h := pair) (h' := pair) (hreach := reach41) (hreach' := reach41) lists (by omega) (by omega)
    (by omega) rfl rfl le_rfl le_rfl head_cuts41 head_cuts41
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ arm_board arm_board
    (fun j j' hj hj' v v' i k ik ne => by
      rw [Matrix.sub_apply, slab_eq (by omega) (by omega) v v' i k ik, sub_self] at ne
      exact absurd rfl ne)
    growth (fun _ _ _ _ h => by omega) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    head_bounds41 head_bounds41 rot_bounds41 rot_bounds41
    (fun j hj v => ⟨2, le_rfl, le_rfl, fun v₁ => slab_masks hj (by omega) v v₁⟩)
    (fun j hj v => ⟨2, le_rfl, le_rfl, fun v₁ => slab_masks hj (by omega) v v₁⟩)
    (by omega) (by omega) w w'

end SkewExistenceAyb.Slab
