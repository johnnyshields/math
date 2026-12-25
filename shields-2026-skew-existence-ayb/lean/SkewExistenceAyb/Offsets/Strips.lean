/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.TwoDomains
import SkewExistenceAyb.Slab.WindowCopy
import SkewExistenceAyb.Slab.Align

/-!
# The fixed terms of two domains, and the head inclusions

The two fixed terms of `eq:shifted-upper` read in the root and in an item: the entries of the
first strip agree when the item repeats the first piece of the word (`subsec:shifted-short`,
"the fixed end entries agree by the actual first and last pieces").  The closing term is the
opening term of the turned pair.

The head inclusions of `lem:two-offsets`: vanishing of the retained entries in the comparison of
`lem:head-rank` forces both inclusions of the masks.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Matrix
  Finset
open PowerSeries (coeff)

variable {F G F' G' : Diagram} {N l a e g n : ℕ}

/-- **Equal entries on windows of two words** (`eq:individual`): two windows with the same masks,
in words whose units agree below the length, carry equal entries. -/
theorem ent_eq_of_windows {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {M M' s s' : ℕ} {hM : span A = M} {hM' : span B = M'} (w : Slab.Window hA hM s n)
    (w' : Slab.Window hB hM' s' n) (hS : Slab.wS w = Slab.wS w') (hP : Slab.wP w = Slab.wP w')
    (units : Slab.CommonUnits hA hB n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    SkewExistenceAyb.ent (cM hA hM) (s + 1 + i) (M - (s + 1 + j))
      = SkewExistenceAyb.ent (cM hB hM') (s' + 1 + i) (M' - (s' + 1 + j)) := by
  have low : ∀ {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D),
      (∀ k < n, uA hC k = uA hD k) → Slab.lower n (uS hC)⁻¹ = Slab.lower n (uS hD)⁻¹ := by
    intro C D hC hD same
    have unit : ∀ {E : Diagram} (hE : IsConnectedSkew E),
        PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
      exact one_ne_zero
    have d : (PowerSeries.X : PowerSeries HField) ^ n ∣ uS hD - uS hC :=
      PowerSeries.X_pow_dvd_iff.2 fun k hk => by
        rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, same k hk, sub_self]
    have d' : (PowerSeries.X : PowerSeries HField) ^ n ∣ (uS hC)⁻¹ - (uS hD)⁻¹ := by
      have e : (uS hC)⁻¹ - (uS hD)⁻¹ = (uS hC)⁻¹ * (uS hD)⁻¹ * (uS hD - uS hC) := by
        have h1 := PowerSeries.inv_mul_cancel _ (unit hC)
        have h2 := PowerSeries.inv_mul_cancel _ (unit hD)
        linear_combination (-(uS hC)⁻¹) * h2 + (uS hD)⁻¹ * h1
      rw [e]
      exact dvd_mul_of_dvd_right d _
    ext p q
    unfold Slab.lower
    simp only [of_apply]
    split_ifs
    swap
    · rfl
    have := PowerSeries.X_pow_dvd_iff.1 d' (p.val - q.val) (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have square := Slab.isPaddedInverse_window w'
  rw [← hS, ← hP] at square
  have L := Slab.paddedInverse_unique (Slab.isPaddedInverse_window w) square
  have K : Slab.wK w = Slab.wK w' := by
    rw [Slab.wK_eq w, Slab.wK_eq w', L, low hA hB units.left,
      low (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) units.right]
  exact congrFun (congrFun K ⟨i, hi⟩) ⟨j, hj⟩

/-- The units of an item with gauges one below `g` are those of the word below `g`. -/
theorem commonUnits_item (hit : ItemOf F a l F') (hF : IsConnectedSkew F)
    (hν : ∀ m, 0 < m → m < g → coeff m (hit.nu hF) = 0)
    (hμ : ∀ m, 0 < m → m < g → coeff m (hit.mu hF) = 0) (ng : n ≤ g) :
    Slab.CommonUnits hF hit.connected n := by
  have key : ∀ {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D),
      (∀ m, 0 < m → m < g → coeff m (uS hD * (uS hC)⁻¹) = 0) →
      PowerSeries.constantCoeff (uS hD * (uS hC)⁻¹) = 1 → ∀ k < n, uA hC k = uA hD k := by
    intro C D hC hD van one k hk
    have unit : PowerSeries.constantCoeff (uS hC) ≠ 0 := by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
      exact one_ne_zero
    have split : uS hD = uS hD * (uS hC)⁻¹ * uS hC := by
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ unit, mul_one]
    have d : (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hD * (uS hC)⁻¹ - 1 := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      rw [map_sub, PowerSeries.coeff_one]
      split_ifs with m0
      · rw [m0, PowerSeries.coeff_zero_eq_constantCoeff_apply, one, sub_self]
      · rw [van m (Nat.pos_of_ne_zero m0) hm, sub_zero]
    have d' : (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hD - uS hC := by
      have e : uS hD - uS hC = (uS hD * (uS hC)⁻¹ - 1) * uS hC := by
        rw [sub_mul, one_mul, ← split]
      rw [e]
      exact dvd_mul_of_dvd_left d _
    have := PowerSeries.X_pow_dvd_iff.1 d' k (by omega)
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at this
    exact this.symm
  exact ⟨key hF hit.connected hν (constantCoeff_nu hit hF).1,
    key (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hit.connected) hμ
      (constantCoeff_nu hit hF).2⟩

/-- **The opening fixed term across two domains.**  An item of `F` whose first `n ≤ g` letters
repeat those of `F`, with a cut after `n` in both words and both gauges one below `g`, has the
root's entries on the columns `t ≤ n`. -/
theorem fixed_open_item (h : Coequal F G N) (h' : Coequal F' G' l)
    (hreach : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.xM i j = 0)
    (hreach' : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h'.xM i j = 0)
    (hit : ItemOf F a l F')
    (hν : ∀ m, 0 < m → m < g → coeff m (hit.nu h.left) = 0)
    (hμ : ∀ m, 0 < m → m < g → coeff m (hit.mu h.left) = 0) (ng : n ≤ g)
    (cut : IsCut F n) (cut' : IsCut F' n)
    (words : ∀ k, 0 < k → k ≤ n → wordX F k = wordX F' k ∧ wordY F k = wordY F' k)
    {t : ℕ} (tn : t ≤ n) {x : ℤ} (xt : x < t) :
    (h.board e hreach).ent x t = (h'.board e hreach').ent x t := by
  have nN : n < N := h.span_left ▸ cut.1
  have nl : n < l := h'.span_left ▸ cut'.1
  have zero : ∀ {A B : Diagram} {m : ℕ} (k : Coequal A B m)
      (kr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent k.xM i j = 0) (y : ℤ), y ≤ 0 → t ≤ m →
      (k.board e kr).ent y t = 0 := by
    intro A B m k kr y hy tm
    change cint (SkewExistenceAyb.ent (cM k.left k.span_left)) y ((m : ℤ) - t) = 0
    unfold cint
    split_ifs with c
    · rw [show y.toNat = 0 by omega]
      exact ent_cM_row_zero k.left k.span_left _
    · rfl
  by_cases hx : x ≤ 0
  · rw [zero h hreach x hx (by omega), zero h' hreach' x hx (by omega)]
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, x = y := ⟨x.toNat, by omega⟩
  have root : ∀ {A B : Diagram} {m : ℕ} (k : Coequal A B m)
      (kr : ∀ i j, i + j + e < m → SkewExistenceAyb.ent k.xM i j = 0), t ≤ m →
      (k.board e kr).ent y t = SkewExistenceAyb.ent (cM k.left k.span_left) y (m - t) := by
    intro A B m k kr tm
    change cint (SkewExistenceAyb.ent (cM k.left k.span_left)) (y : ℤ) ((m : ℤ) - t) = _
    rw [cint, ite_eq_left (by omega), Int.toNat_natCast,
      show ((m : ℤ) - t).toNat = m - t by omega]
  rw [root h hreach (by omega), root h' hreach' (by omega)]
  have sep : ∀ {C : Diagram} (hC : IsConnectedSkew C) {m : ℕ} (hm : span C = m), IsCut C n →
      Slab.Window hC hm 0 n := fun hC _ hm c =>
    ⟨by have := c.1; omega, Slab.sep_zero hC hm, by
      rw [zero_add]; exact Slab.sep_of_isCut hC hm c⟩
  set w := sep h.left h.span_left cut with hw
  set w' := sep h'.left h'.span_left cut' with hw'
  have mem : ∀ b : Fin n,
      ((Slab.pos w b).val ∈ boundaryY F ↔ (Slab.pos w' b).val ∈ boundaryY F') ∧
      (((Slab.pos w b).val ∈ boundaryX F ∧ (Slab.pos w b).val ≠ N) ↔
        ((Slab.pos w' b).val ∈ boundaryX F' ∧ (Slab.pos w' b).val ≠ l)) := by
    intro b
    have hb := b.isLt
    have c := words (b.val + 1) (Nat.succ_pos _) hb
    simp only [Slab.pos_val, zero_add, Nat.add_comm 1, boundaryY, boundaryX, mem_filter,
      mem_range, h.span_left, h'.span_left]
    rw [c.1, c.2]
    refine ⟨and_congr_left fun _ => by omega, ?_⟩
    exact ⟨fun c => ⟨⟨by omega, c.1.2⟩, by omega⟩, fun c => ⟨⟨by omega, c.1.2⟩, by omega⟩⟩
  have hS : Slab.wS w = Slab.wS w' := by
    ext b
    unfold Slab.wS
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (mem b).1
  have hP : Slab.wP w = Slab.wP w' := by
    ext b
    unfold Slab.wP
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (mem b).2
  have copy := ent_eq_of_windows w w' hS hP (commonUnits_item hit h.left hν hμ ng)
    (i := y - 1) (j := t - 1) (by omega) (by omega)
  rwa [show 0 + 1 + (y - 1) = y by omega, show 0 + 1 + (t - 1) = t by omega] at copy

/-- **The closing fixed term** is the opening term of the turned pair. -/
theorem closing_eq_turned (h : Coequal F G N)
    (hreach : ∀ i j, i + j + e < N → SkewExistenceAyb.ent h.xM i j = 0) (t T u : ℕ) :
    (h.board e hreach).ent ((N : ℤ) - t) ((N : ℤ) - t + T + u)
      = (h.rot.board e (reach_rot (h := h) hreach)).ent ((t : ℤ) - T - u) t := by
  rw [ent_board_rot (h := h) (hreach := hreach)]
  congr 1
  ring

/-- **The head inclusions** (`lem:two-offsets`, from `lem:head-rank`): if every retained entry of
the difference of the two squares vanishes, then `S_B ⊆ S_A` and `P_A ⊆ P_B`. -/
theorem head_inclusions {K : Type*} [Field K] {m : ℕ} {T D E LA LB : Matrix (Fin m) (Fin m) K}
    {SA PA SB PB H Z : Finset (Fin m)} {c : Fin m}
    (h : HeadRankData T D E LA LB SA PA SB PB H Z c)
    (vanish : ∀ i j, i ≤ j → i ∉ H → j ∉ Z → (D * LB * E) i j = (D * LA * E) i j) :
    SB ⊆ SA ∧ PA ⊆ PB := by
  have le := h.le_completion_rank 0 fun i j hij hi hj => by
    rw [Matrix.zero_apply, Matrix.sub_apply, vanish i j hij hi hj, sub_self]
  have z : rectRank (0 : Matrix (Fin m) (Fin m) K) Hᶜ Zᶜ = 0 := by
    unfold rectRank
    rw [show (0 : Matrix (Fin m) (Fin m) K).submatrix (Subtype.val : (Hᶜ : Finset _) → Fin m)
      (Subtype.val : (Zᶜ : Finset _) → Fin m) = 0 from rfl]
    exact rank_zero
  rw [z] at le
  exact ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)),
    sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))⟩

/-- **Non-vacuity of `head_inclusions`**: data with an initial mask and nonzero squares whose
retained entries agree. -/
theorem head_inclusions_witness :
    ∃ (T D E LA LB : Matrix (Fin 2) (Fin 2) ℚ) (SA PA SB PB H Z : Finset (Fin 2)) (c : Fin 2),
      HeadRankData T D E LA LB SA PA SB PB H Z c ∧
        (∀ i j, i ≤ j → i ∉ H → j ∉ Z → (D * LB * E) i j = (D * LA * E) i j) ∧ SA.Nonempty ∧
        H.Nonempty ∧ LA ≠ 0 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, Slab.weak_copy_nonvacuous,
    fun _ _ _ hi hj => Slab.weak_copy Slab.weak_copy_nonvacuous (by decide) (by decide) hi hj,
    ⟨0, by decide⟩, ⟨0, by decide⟩, fun e => by
      have := congrFun (congrFun e 1) 1
      simp at this⟩

end SkewExistenceAyb.Offsets
