/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellCross

/-!
# `SplitAt` and `CrossAt` from two words

The clipped grades vanish and `eq:hole-force` holds across a grid site, so that
`diag_of_words` needs only the copies of the two end cells.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

/-- **The column equations of the individual kernel**: the input holes and the proper tests. -/
theorem column_equations {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : SkewGluing.span A = N) {J : ℕ} (hJ : J ≤ N) :
    (∀ i ≤ N, ¬(i ∈ boundaryY A ∧ i ≠ 0) →
      ∑ t ∈ range (i + 1), coeff (i - t) (uS hA)
        * SkewExistenceAyb.ent (cM hA hN) t (N - J) = 0) ∧
    ∀ p ≤ N, p ∈ boundaryX A → p ≠ N →
      ∑ t ∈ range (p + 1), coeff (p - t) (hS * uS hA)
          * SkewExistenceAyb.ent (cM hA hN) t (N - J)
        = -(if J ≤ p then coeff (p - J) (uS (isConnectedSkew_rotate hA))⁻¹ else 0) := by
  set Lm := lM hA hN with hLm
  set e : Fin (N + 1) → HField := fun l =>
    toep N (uS (isConnectedSkew_rotate hA))⁻¹ l ⟨J, by omega⟩ with he
  set col : Fin (N + 1) → HField := fun x => SkewExistenceAyb.ent (cM hA hN) x.val (N - J)
    with hcol
  have colv : col = -(toep N (uS hA)⁻¹ *ᵥ (Lm *ᵥ e)) := by
    funext x
    have hx := x.isLt
    have hrev : (⟨N - J, by omega⟩ : Fin (N + 1)).rev = ⟨J, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hcol, Pi.neg_apply]
    change SkewExistenceAyb.ent (cM hA hN) x.val (N - J) = _
    rw [ent_of_lt _ x.isLt (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
      hrev, Matrix.mul_assoc]
    rfl
  have inv : toep N (uS hA) * toep N (uS hA)⁻¹ = 1 := by
    rw [toep_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS _), toep_one]
  have U : toep N (uS hA) *ᵥ col = -(Lm *ᵥ e) := by
    rw [colv, mulVec_neg, mulVec_mulVec, inv, one_mulVec]
  have sum : ∀ (f : PowerSeries HField) (i : ℕ) (hi : i ≤ N),
      (toep N f *ᵥ col) ⟨i, by omega⟩
        = ∑ t ∈ range (i + 1), coeff (i - t) f * SkewExistenceAyb.ent (cM hA hN) t (N - J) := by
    intro f i hi
    have : (toep N f *ᵥ col) ⟨i, by omega⟩
        = ∑ t ∈ range (N + 1), if t ≤ i then
            coeff (i - t) f * SkewExistenceAyb.ent (cM hA hN) t (N - J) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => if t ≤ i then
        coeff (i - t) f * SkewExistenceAyb.ent (cM hA hN) t (N - J) else 0)]
      change ∑ t, toep N f ⟨i, by omega⟩ t * col t = _
      refine sum_congr rfl fun t _ => ?_
      simp only [toep, of_apply, hcol, Fin.le_def]
      rw [ite_mul, zero_mul]
    rw [this, ← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    omega
  constructor
  · intro i hi hole
    rw [← sum (uS hA) i hi, U, Pi.neg_apply, neg_eq_zero]
    change ∑ l, Lm ⟨i, by omega⟩ l * e l = 0
    refine sum_eq_zero fun l _ => ?_
    change lM hA hN ⟨i, by omega⟩ l * e l = 0
    rw [(isProperInv_lM hA hN).row_eq_zero (y := ⟨i, by omega⟩) hole l, zero_mul]
  · intro p hp pX pN
    rw [← sum (hS * uS hA) p hp, ← toep_mul, ← mulVec_mulVec, U, mulVec_neg, mulVec_mulVec,
      Pi.neg_apply]
    refine congrArg Neg.neg ?_
    have : ((toep N hS * Lm) *ᵥ e) ⟨p, by omega⟩ = e ⟨p, by omega⟩ := by
      change ∑ l, (toep N hS * Lm) ⟨p, by omega⟩ l * e l = _
      rw [sum_eq_single (⟨p, by omega⟩ : Fin (N + 1))]
      · rw [(isProperInv_lM hA hN).right _ _ pX pN pX pN, one_apply_eq, one_mul]
      · intro l _ ne
        by_cases c : l.val ∈ boundaryX A ∧ l.val ≠ N
        · rw [(isProperInv_lM hA hN).right _ _ pX pN c.1 c.2, one_apply_ne ne.symm, zero_mul]
        · have : (toep N hS * Lm) ⟨p, by omega⟩ l = 0 := by
            rw [mul_apply]
            exact sum_eq_zero fun y _ => by
              change toep N hS ⟨p, by omega⟩ y * lM hA hN y l = 0
              rw [(isProperInv_lM hA hN).col_eq_zero c y, mul_zero]
          rw [this, zero_mul]
      · simp
    rw [this, he]
    simp only [toep, of_apply, Fin.le_def]

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
  {φ : PowerSeries HField}

/-- **A changing phase is cut on both sides in every cell.** -/
theorem sep_of_change {H : ℕ}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    (S : AtStable g H q M h hr) {a m m' k : ℕ} (a0 : 0 < a) (ag : a < g)
    (hm : m < M) (hm' : m' < M) (hk : k < M) (change : cellEnt g h m a a ≠ cellEnt g h m' a a)
    (C : CellWord g k h) :
    Sep C.hE C.hL (C.s + a) ∧ Sep C.hE C.hL (C.s + (a - 1)) := by
  have at_ : ∀ c, c < g → (a = c ∨ a = c + 1) → Sep C.hE C.hL (C.s + c) := by
    intro c cg ac
    rcases Nat.eq_zero_or_pos c with rfl | c0
    · rw [Nat.add_zero]
      exact C.w.left
    rcases eq_or_lt_of_le (show c ≤ g - 1 by omega) with e | lt
    · rw [e]
      exact C.w.right
    by_cases cut : IsCut C.E (C.s + c)
    · exact sep_of_isCut _ _ cut
    have next := (C.words (c + 1) (by omega) (by omega)).1
    obtain ⟨x, y, xu, vy, I, ys⟩ := exists_covering_item C.hE (u := C.s + c) (v := C.s + c + 1)
      (by omega) (by omega) (by rw [C.hL]; omega) fun c' h1 h2 => by
        rw [show c' = C.s + c by omega]
        exact cut
    have inn := C.inside x y c I ys c0 cg xu (by omega)
    refine absurd (item_diag S hk hm hm' C (α := x - C.s) (β := y - C.s) (by omega) (by omega)
      ?_ ?_ (y := a) (by omega) (by omega)) change
    · rwa [show C.s + (x - C.s) = x by omega, show C.s + (y - C.s) = y by omega]
    · rwa [show C.s + (y - C.s) = y by omega]
  exact ⟨at_ a ag (Or.inl rfl), at_ (a - 1) (by omega) (Or.inr (by omega))⟩

theorem cellDiff_eq (k : Fin M) (a b : ℕ) (_ : 0 < M) :
    cellDiff g h k a b = cellEnt g h k.val a b - cellEnt g h 0 a b := by
  unfold cellDiff cellEnt
  rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add]

theorem board_cellEnt {H : ℕ}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    (S : AtStable g H q M h hr) {m a b : ℕ} (hm : m < M) (_ : a < g)
    (bg : b < g) :
    (h.turn.board H hr).ent ((m * g + a : ℕ) : ℤ) (m * g + b : ℕ) = cellEnt g h m a b := by
  have : (m + 1) * g ≤ N := by
    rw [S.span]
    exact Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, Nat.one_mul] at this
  change cint _ (((m * g + a : ℕ)) : ℤ) ((N : ℤ) - ((m * g + b : ℕ) : ℤ)) = _
  unfold cint cellEnt
  rw [ite_eq_left (by omega), Int.toNat_natCast,
    show ((N : ℤ) - ((m * g + b : ℕ) : ℤ)).toNat = N - (m * g + b) by omega]
  rfl

/-- **`SplitAt` holds** for two words. -/
theorem splitAt_of_words [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ)
    (n : ℕ) : SplitAt h hr g M n := by
  intro k a a0 ag change m x y xa ay _ off
  have C := cellBoard S T
  have g0 : 0 < g := by omega
  have M0 : 0 < M := by have := k.isLt; omega
  obtain ⟨R, hR⟩ : ∃ R : ℕ, y = x + R := ⟨(y - x).toNat, by omega⟩
  subst hR
  have R1 : 1 ≤ R := by omega
  by_cases big : g < R
  · exact C.large _ _ big
  by_cases meet : ∃ j : ℤ, x ≤ j * g ∧ j * g ≤ x + R
  · exact C.meet _ _ R1 meet off
  have low : (m : ℤ) * g < x := by
    by_contra c
    exact meet ⟨m, by omega, by omega⟩
  have high : x + R < ((m : ℤ) + 1) * g := by
    by_contra c
    refine meet ⟨m + 1, ?_, by omega⟩
    have : (a : ℤ) < g := by exact_mod_cast ag
    rw [add_mul, one_mul] at c ⊢
    omega
  by_cases mM : m < M
  swap
  · change cint _ x ((N : ℤ) - (x + R)) = 0
    unfold cint
    have : (N : ℤ) ≤ m * g := by
      exact_mod_cast (S.span ▸ Nat.mul_le_mul_right g (not_lt.1 mM) : N ≤ m * g)
    exact ite_eq_right (by omega)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, x = (m * g + p : ℕ) := ⟨(x - m * g).toNat, by push_cast; omega⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, x + R = (m * g + z : ℕ) :=
    ⟨(x + R - m * g).toNat, by push_cast; omega⟩
  have pz : 0 < p ∧ p < a ∧ a < z ∧ z < g := by
    push_cast at hp hz
    rw [add_mul, one_mul] at high
    omega
  obtain ⟨p0, pa, az, zg⟩ := pz
  rw [hz, hp, board_cellEnt S mM (by omega) zg]
  obtain ⟨W⟩ := cellWord_nonempty S mM
  have ne : cellEnt g h k.val a a ≠ cellEnt g h 0 a a := fun e => change (by
    rw [cellDiff_eq k a a M0, e, sub_self])
  have sep := (sep_of_change S a0 ag k.isLt M0 mM ne W).1
  have zl := (W.words z (by omega) zg).1
  unfold cellEnt
  rw [← W.ker p z p0 (by omega) (by omega) zg]
  exact cM_eq_zero_of_sep W.hE W.hL sep (by omega) (by omega) (by omega) (by omega)

/-- **`eq:hole-force` across a grid site** at a minimal delay, at any displacement: lower entries
of adjusted length at most `n` agree at two cells.  Only the growth of the lists `Fp` and the
minimality of the delay enter beyond the words. -/
theorem crossAt_of_board [NeZero g] {H : ℕ}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    {Fp : ℕ → ZMod g → HField} (S : AtStable g H q M h hr)
    (C : CellBoard g M Fp (h.turn.board H hr)) {n : ℕ} (n0 : 0 < n) (ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (Fp v) x) → n < x.val)
    (minimal : ∀ (k : Fin M) r j, 0 < j → j ≤ r → r < g → cellDiff g h k r j ≠ 0 →
      n ≤ r - j + min (delayAt Fp r) (delayAt Fp j)) :
    ∀ m m₀, m + 2 ≤ M → m₀ + 2 ≤ M → ∀ I J, 0 < J → J < g → g < I → I < 2 * g → I - J ≤ n →
      (h.turn.board H hr).ent ((m * g + I : ℕ) : ℤ) (m * g + J : ℕ)
        = (h.turn.board H hr).ent ((m₀ * g + I : ℕ) : ℤ) (m₀ * g + J : ℕ) := by
  intro m m₀ hm hm₀ I J J0 Jg gI I2 len
  have g0 : 0 < g := by omega
  have M0 : 0 < M := by omega
  set r := I - g with hrr
  have r0 : 0 < r := by omega
  have rn : r ≤ n := by omega
  -- changing phases are away from the grid
  have changes : ∀ k < M, ∀ z, 0 < z → z < g → cellEnt g h k z z ≠ cellEnt g h 0 z z →
      n < z ∧ z + n < g := by
    intro k hk z z0 zg ne
    have ne' : cellDiff g h ⟨k, hk⟩ z z ≠ 0 := by
      rw [cellDiff_eq _ _ _ M0]
      exact sub_ne_zero.2 ne
    have d := minimal ⟨k, hk⟩ z z z0 le_rfl zg ne'
    rw [Nat.sub_self, zero_add, min_self] at d
    have per := (le_delayAt ng.le).1 d
    have zval : (z : ZMod g).val = z := ZMod.val_natCast_of_lt zg
    have z_ne : (z : ZMod g) ≠ 0 := fun e => by
      rw [e, ZMod.val_zero] at zval
      omega
    have h1 := gr _ z_ne per
    have h2 := gr _ (neg_ne_zero.2 z_ne) fun v hv => (per v hv).neg
    have : NeZero (z : ZMod g) := ⟨z_ne⟩
    rw [ZMod.val_neg_of_ne_zero, zval] at h2
    omega
  -- the first changing phase above `r`
  set P : ℕ → Prop := fun x => r < x ∧ x < g ∧ ∃ k < M, cellEnt g h k x x ≠ cellEnt g h 0 x x
    with hP
  obtain ⟨c, rc, cg, still, cut⟩ : ∃ c, r ≤ c ∧ c < g ∧
      (∀ k < M, ∀ z, 0 < z → z ≤ c → cellEnt g h k z z = cellEnt g h 0 z z) ∧
      ∀ k < M, ∀ W : CellWord g k h, Sep W.hE W.hL (W.s + c) := by
    classical
    by_cases ex : ∃ x, P x
    · obtain ⟨h1, h2, k', hk', ne⟩ := Nat.find_spec ex
      set a := Nat.find ex with ha
      refine ⟨a - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k hk W => ?_⟩
      · by_contra d
        have := changes k hk z z0 (by omega) d
        exact Nat.find_min ex (show z < a by omega) ⟨by omega, by omega, k, hk, d⟩
      · exact (sep_of_change S (by omega) h2 hk' M0 hk ne W).2
    · refine ⟨g - 1, by omega, by omega, fun k hk z z0 zc => ?_, fun k _ W => W.w.right⟩
      by_contra d
      have := changes k hk z z0 (by omega) d
      exact ex ⟨z, by omega, by omega, k, hk, d⟩
  obtain ⟨W₁⟩ := cellWord_nonempty S (show m + 1 < M by omega)
  obtain ⟨W₂⟩ := cellWord_nonempty S (show m₀ + 1 < M by omega)
  obtain ⟨W₀⟩ := cellWord_nonempty S M0
  have win : ∀ {k : ℕ} (hk : k < M) (W : CellWord g k h), Window W.hE W.hL W.s c :=
    fun hk W => ⟨by have := W.w.le; omega, W.w.left, cut _ hk W⟩
  set w₁ := win (show m + 1 < M by omega) W₁ with hw₁
  set w₀ := win M0 W₀ with hw₀
  -- the masks of the cell `m + 1` are those of the initial cell
  have masks : ∀ {k : ℕ} (hk : k < M) (W : CellWord g k h),
      Slab.wS (win hk W) = Slab.wS w₀ ∧ Slab.wP (win hk W) = Slab.wP w₀ := by
    intro k hk W
    refine masks_of_visible _ _ fun i j ij => ?_
    have hi := i.isLt
    have hj := j.isLt
    have v : ∀ {k : ℕ} (hk : k < M) (W : CellWord g k h),
        wK (win hk W) i j = cellEnt g h k (i.val + 1) (j.val + 1) := by
      intro k hk W
      change SkewExistenceAyb.ent (cM W.hE W.hL) (W.s + 1 + i.val) (W.L - (W.s + 1 + j.val)) = _
      rw [show W.s + 1 + i.val = W.s + (i.val + 1) by omega,
        show W.s + 1 + j.val = W.s + (j.val + 1) by omega]
      exact W.ker _ _ (by omega) (by omega) (by omega) (by omega)
    rw [v hk W, v M0 W₀]
    rcases (Fin.le_def.1 ij).lt_or_eq with lt | eq
    · exact cellEnt_upper S hk M0 (by omega) (by omega) (by omega)
    · rw [eq]
      exact still k hk _ (by omega) (by omega)
  -- the labels of `F` at the two cells
  have bits : ∀ σ, 0 < σ → σ ≤ c →
      (wordY F ((m + 1) * g + σ) ≠ 1 → uA h.left σ = 0) ∧
      (wordX F ((m + 1) * g + σ) = 1 → vA h.left σ = 0) := by
    intro σ σ0 σc
    have gN : g ≤ N := by
      rw [S.span]
      exact Nat.le_mul_of_pos_left g M0
    have mk := masks (show m + 1 < M by omega) W₁
    set i : Fin c := ⟨σ - 1, by omega⟩ with hi
    have mem : ∀ {k : ℕ} (hk : k < M) (W : CellWord g k h),
        (i ∈ Slab.wS (win hk W) ↔ wordY F (k * g + σ) = 1) ∧
        (i ∈ Slab.wP (win hk W) ↔ wordX F (k * g + σ) = 1) := by
      intro k hk W
      obtain ⟨lt, wx, wy⟩ := W.words σ σ0 (by omega)
      have p : (pos (win hk W) i).val = W.s + σ := by
        rw [pos_val]
        change W.s + 1 + (σ - 1) = _
        omega
      constructor
      · unfold Slab.wS boundaryY
        rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
        exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
      · unfold Slab.wP boundaryX
        rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
        exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    have m1 := mem (show m + 1 < M by omega) W₁
    have m0' := mem M0 W₀
    rw [Nat.zero_mul, Nat.zero_add] at m0'
    have σN : σ < N := by omega
    have σF : σ < SkewGluing.span F := h.span_left ▸ σN
    constructor
    · intro hole
      by_contra ne
      have h1 := (uA_ne_zero_iff h.left).1 ne
      rw [boundaryY, mem_filter] at h1
      exact hole (m1.1.1 (mk.1 ▸ m0'.1.2 h1.2))
    · intro test
      refine vA_test h.left ?_ (by omega)
      rw [boundaryX, mem_filter, mem_range]
      exact ⟨by omega, m0'.2.1 (mk.2 ▸ m1.2.2 test)⟩
  -- the columns
  set z : ℕ → ℤ → HField := fun k x =>
    (h.turn.board H hr).ent (k * g + x) (k * g + J : ℕ) with hz
  have cell : ∀ k, k + 2 ≤ M → k * g + 2 * g ≤ N := fun k hk => by
    rw [S.span, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hk
  have before : ∀ x : ℤ, x < g → z m x = z m₀ x := by
    intro x xg
    rcases lt_or_ge x J with xJ | Jx
    · obtain ⟨R, hR⟩ : ∃ R : ℕ, (J : ℤ) = x + R := ⟨(J - x).toNat, by omega⟩
      have e : ∀ k : ℕ, z k x = (h.turn.board H hr).ent (k * g + x) (k * g + x + R) := by
        intro k
        simp only [hz]
        congr 1
        push_cast
        omega
      rw [e, e]
      refine C.upper_eq (by omega) (Or.inr fun d => ?_) fun nomeet => ?_
      · rw [← hR] at d
        have := Nat.le_of_dvd J0 (Int.natCast_dvd_natCast.1 d)
        omega
      have x0 : 0 ≤ x := by
        by_contra c'
        exact nomeet ⟨0, by omega, by omega⟩
      have l1 := cell m hm
      have l2 := cell m₀ hm₀
      have e1 : (m : ℤ) * g + 2 * g ≤ N := by exact_mod_cast l1
      have e2 : (m₀ : ℤ) * g + 2 * g ≤ N := by exact_mod_cast l2
      have Bl : (h.turn.board H hr).l = N := rfl
      rw [Bl]
      exact ⟨x0, by omega, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, x = p := ⟨x.toNat, by omega⟩
    have pg : p < g := by omega
    have Jp : J ≤ p := by omega
    have zero : ∀ k, k + 2 ≤ M → z k x = cellEnt g h 0 p J := by
      intro k hk
      have e : z k x = cellEnt g h k p J := by
        simp only [hz]
        rw [hp, show (k : ℤ) * g + (p : ℤ) = ((k * g + p : ℕ) : ℤ) by push_cast; ring]
        exact board_cellEnt S (by omega) pg Jg
      rw [e]
      refine sub_eq_zero.1 ?_
      rw [← cellDiff_eq ⟨k, by omega⟩ p J M0]
      by_contra ne
      obtain ⟨y, Jy, yp, yne⟩ := (S.cellDiff_block ⟨k, by omega⟩).1 p J J0 Jp pg ne
      rw [cellDiff_eq _ _ _ M0] at yne
      have := changes k (by omega) y (by omega) (by omega) (sub_ne_zero.1 yne)
      omega
    rw [zero m hm, zero m₀ hm₀]
  set δ : ℕ → HField := fun s => z m ((g : ℤ) + s) - z m₀ ((g : ℤ) + s) with hδ
  -- an equation with coefficients `f` at both cells
  have shift : ∀ (f : ℕ → HField) (k : ℕ), k + 2 ≤ M → ∀ σ, 0 < σ → σ ≤ c →
      ∑ t ∈ range ((k + 1) * g + σ + 1), f ((k + 1) * g + σ - t)
          * SkewExistenceAyb.ent (cM h.left h.span_left) t (N - (k * g + J))
        = ∑ e ∈ range (N + 1), f e * z k ((g : ℤ) + σ - e) := by
    intro f k hk σ σ0 σc
    have lk := cell k hk
    have ks : (k + 1) * g = k * g + g := by ring
    set i := (k + 1) * g + σ with hi
    have iN : i ≤ N := by omega
    rw [← sum_range_reflect, ← sum_subset (range_mono (show i + 1 ≤ N + 1 by omega))]
    · refine sum_congr rfl fun e he => ?_
      have ei := mem_range.1 he
      rw [show i + 1 - 1 - e = i - e by omega, show i - (i - e) = e by omega]
      congr 1
      simp only [hz]
      have v : (k : ℤ) * g + ((g : ℤ) + σ - e) = ((i - e : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega), hi]
        push_cast
        ring
      rw [v]
      change _ = cint _ (((i - e : ℕ)) : ℤ) ((N : ℤ) - ((k * g + J : ℕ) : ℤ))
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show ((N : ℤ) - ((k * g + J : ℕ) : ℤ)).toNat = N - (k * g + J) by omega]
      rfl
    · intro e _ he
      have ei : i < e := by
        rw [mem_range] at he
        omega
      have neg : z k ((g : ℤ) + σ - e) = 0 := by
        simp only [hz]
        change cint _ _ _ = 0
        unfold cint
        refine ite_eq_right fun c' => ?_
        have : (i : ℤ) = k * g + g + σ := by rw [hi]; push_cast; ring
        omega
      rw [neg, mul_zero]
  have equation : ∀ (f : ℕ → HField) (σ : ℕ), 0 < σ → σ ≤ c → f σ = 0 →
      ∑ t ∈ range ((m + 1) * g + σ + 1), f ((m + 1) * g + σ - t)
          * SkewExistenceAyb.ent (cM h.left h.span_left) t (N - (m * g + J))
        = ∑ t ∈ range ((m₀ + 1) * g + σ + 1), f ((m₀ + 1) * g + σ - t)
          * SkewExistenceAyb.ent (cM h.left h.span_left) t (N - (m₀ * g + J)) →
      ∑ e ∈ range σ, f e * δ (σ - e) = 0 := by
    intro f σ σ0 σc fσ eq
    rw [shift f m hm σ σ0 σc, shift f m₀ hm₀ σ σ0 σc, ← sub_eq_zero, ← sum_sub_distrib] at eq
    have σN : σ + 1 ≤ N + 1 := by
      have := cell m hm
      omega
    rw [← sum_subset (range_mono σN)] at eq
    · rw [sum_range_succ, fσ, zero_mul, zero_mul, sub_self, add_zero] at eq
      refine Eq.trans (sum_congr rfl fun e he => ?_) eq
      have eσ := mem_range.1 he
      simp only [hδ]
      rw [show (g : ℤ) + σ - e = g + ((σ - e : ℕ) : ℤ) by rw [Nat.cast_sub eσ.le]; ring,
        mul_sub]
    · intro e _ he
      have : σ < e := by
        rw [mem_range] at he
        omega
      rw [before _ (by omega), sub_self]
  -- the two equations of the cell square
  have cpos : 0 < c := by omega
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set v : Fin c → HField := fun i => δ (i.val + 1) with hv
  set y := lower c (uS h.left) *ᵥ v with hy
  have row : ∀ (f : PowerSeries HField) (i : Fin c),
      (lower c f *ᵥ v) i = ∑ e ∈ range (i.val + 1), coeff e f * δ (i.val + 1 - e) := by
    intro f i
    have hi := i.isLt
    have : (lower c f *ᵥ v) i
        = ∑ j ∈ range c, if j ≤ i.val then coeff (i.val - j) f * δ (j + 1) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then
        coeff (i.val - j) f * δ (j + 1) else 0)]
      change ∑ j, lower c f i j * v j = _
      refine sum_congr rfl fun j _ => ?_
      change (if j.val ≤ i.val then _ else 0) * _ = _
      rw [ite_mul, zero_mul]
    rw [this, ← sum_filter]
    have e : (range c).filter (· ≤ i.val) = range (i.val + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [e, ← sum_range_reflect]
    refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    rw [show i.val + 1 - 1 - e = i.val - e by omega, show i.val - (i.val - e) = e by omega,
      show i.val - e + 1 = i.val + 1 - e by omega]
  have col := fun k (hk : k + 2 ≤ M) =>
    column_equations h.left h.span_left (J := k * g + J) (by have := cell k hk; omega)
  have boundary : ∀ σ, 0 < σ → σ ≤ c → ∀ k, k + 2 ≤ M →
      (wordY F ((k + 1) * g + σ) = 1 ↔ wordY F ((m + 1) * g + σ) = 1) ∧
      (wordX F ((k + 1) * g + σ) = 1 ↔ wordX F ((m + 1) * g + σ) = 1) := by
    intro σ σ0 σc k hk
    obtain ⟨W⟩ := cellWord_nonempty S (show k + 1 < M by omega)
    have a := masks (show k + 1 < M by omega) W
    have b := masks (show m + 1 < M by omega) W₁
    set i : Fin c := ⟨σ - 1, by omega⟩ with hi
    have mem : ∀ {k : ℕ} (hk : k < M) (W : CellWord g k h),
        (i ∈ Slab.wS (win hk W) ↔ wordY F (k * g + σ) = 1) ∧
        (i ∈ Slab.wP (win hk W) ↔ wordX F (k * g + σ) = 1) := by
      intro k hk W
      obtain ⟨lt, wx, wy⟩ := W.words σ σ0 (by omega)
      have p : (pos (win hk W) i).val = W.s + σ := by
        rw [pos_val]
        change W.s + 1 + (σ - 1) = _
        omega
      constructor
      · unfold Slab.wS boundaryY
        rw [mem_filter, mem_filter, mem_range, p, wy, W.hL]
        exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
      · unfold Slab.wP boundaryX
        rw [mem_filter, mem_filter, mem_range, p, wx, W.hL]
        exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
    have m1 := mem (show k + 1 < M by omega) W
    have m2 := mem (show m + 1 < M by omega) W₁
    rw [← m1.1, ← m2.1, ← m1.2, ← m2.2, a.1, a.2, b.1, b.2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have supp : ∀ i : Fin c, i ∉ Slab.wS w₁ → y i = 0 := by
    intro i hole
    have hi := i.isLt
    set σ := i.val + 1 with hσ
    have nY : wordY F ((m + 1) * g + σ) ≠ 1 := fun c1 => by
      obtain ⟨lt, -, wy⟩ := W₁.words σ (by omega) (by omega)
      refine hole ?_
      have p : (pos w₁ i).val = W₁.s + σ := by rw [pos_val]; omega
      unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, W₁.hL]
      exact ⟨mem_univ _, by omega, c1⟩
    rw [hy, row]
    refine equation (fun e => coeff e (uS h.left)) σ (by omega) (by omega) ?_ ?_
    · rw [uS, PowerSeries.coeff_mk]
      exact (bits σ (by omega) (by omega)).1 nY
    have holeAt : ∀ k, k + 2 ≤ M → ¬((k + 1) * g + σ ∈ boundaryY F ∧ (k + 1) * g + σ ≠ 0) := by
      intro k hk c1
      rw [boundaryY, mem_filter] at c1
      exact nY ((boundary σ (by omega) (by omega) k hk).1.1 c1.1.2)
    have range_k : ∀ k, k + 2 ≤ M → (k + 1) * g + σ ≤ N := fun k hk => by
      have := cell k hk
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [(col m hm).1 _ (range_k m hm) (holeAt m hm),
      (col m₀ hm₀).1 _ (range_k m₀ hm₀) (holeAt m₀ hm₀)]
  have tests : ∀ i : Fin c, i ∈ Slab.wP w₁ → (lower c hS *ᵥ y) i = 0 := by
    intro i test
    have hi := i.isLt
    set σ := i.val + 1 with hσ
    have inX : wordX F ((m + 1) * g + σ) = 1 := by
      obtain ⟨lt, wx, -⟩ := W₁.words σ (by omega) (by omega)
      have p : (pos w₁ i).val = W₁.s + σ := by rw [pos_val]; omega
      unfold Slab.wP boundaryX at test
      rw [mem_filter, mem_filter, mem_range, p, wx] at test
      exact test.2.1.2
    have prod : lower c hS *ᵥ y = lower c (hS * uS h.left) *ᵥ v := by
      rw [hy, mulVec_mulVec]
      congr 1
      subst hc'
      exact toep_mul hS (uS h.left)
    rw [prod, row]
    refine equation (fun e => coeff e (hS * uS h.left)) σ (by omega) (by omega) ?_ ?_
    · rw [coeff_hS_mul_uS]
      exact (bits σ (by omega) (by omega)).2 inX
    have range_k : ∀ k, k + 2 ≤ M → (k + 1) * g + σ < N := fun k hk => by
      have := cell k hk
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have testAt : ∀ k, k + 2 ≤ M → (k + 1) * g + σ ∈ boundaryX F := by
      intro k hk
      have := range_k k hk
      rw [boundaryX, mem_filter, mem_range, h.span_left]
      exact ⟨by omega, (boundary σ (by omega) (by omega) k hk).2.2 inX⟩
    have e : ∀ k : ℕ, (k + 1) * g + σ - (k * g + J) = g + σ - J ∧ k * g + J ≤ (k + 1) * g + σ :=
      fun k => by
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rw [(col m hm).2 _ (range_k m hm).le (testAt m hm) (range_k m hm).ne,
      (col m₀ hm₀).2 _ (range_k m₀ hm₀).le (testAt m₀ hm₀) (range_k m₀ hm₀).ne,
      ite_eq_left (e m).2, ite_eq_left (e m₀).2, (e m).1, (e m₀).1]
  -- the cell square is invertible
  have y0 : y = 0 := by
    have inv := isPaddedInverse_window w₁
    have id : (wL w₁ * lower c hS) *ᵥ y = y := by
      funext x
      change ∑ x', (wL w₁ * lower c hS) x x' * y x' = y x
      by_cases hx : x ∈ Slab.wS w₁
      · rw [sum_eq_single x]
        · rw [inv.left x hx x hx, ite_eq_left rfl, one_mul]
        · intro x' _ ne
          by_cases hx' : x' ∈ Slab.wS w₁
          · rw [inv.left x hx x' hx', ite_eq_right ne.symm, zero_mul]
          · rw [supp x' hx', mul_zero]
        · simp
      · rw [supp x hx]
        refine sum_eq_zero fun x' _ => ?_
        have : (wL w₁ * lower c hS) x x' = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun p _ => by
            rw [show wL w₁ x p = 0 from by_contra fun d => hx (inv.support x p d).1, zero_mul]
        rw [this, zero_mul]
    rw [← id, ← mulVec_mulVec]
    funext x
    change ∑ p, wL w₁ x p * (lower c hS *ᵥ y) p = 0
    refine sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ Slab.wP w₁
    · rw [tests p hp, mul_zero]
    · rw [show wL w₁ x p = 0 from by_contra fun d => hp (inv.support x p d).2, zero_mul]
  have v0 : v = 0 := by
    have inv : lower c (uS h.left)⁻¹ * lower c (uS h.left) = 1 := by
      subst hc'
      change toep c' (uS h.left)⁻¹ * toep c' (uS h.left) = 1
      rw [toep_mul, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), toep_one]
    have := congrArg (lower c (uS h.left)⁻¹ *ᵥ ·) y0
    simpa only [hy, mulVec_mulVec, inv, one_mulVec, mulVec_zero] using this
  have dr := congrFun v0 ⟨r - 1, by omega⟩
  simp only [hv, hδ, Pi.zero_apply] at dr
  rw [show r - 1 + 1 = r by omega, sub_eq_zero] at dr
  have e : ∀ k : ℕ, (h.turn.board H hr).ent ((k * g + I : ℕ) : ℤ) (k * g + J : ℕ)
      = z k ((g : ℤ) + r) := by
    intro k
    simp only [hz]
    congr 1
    rw [hrr, Nat.cast_sub gI.le]
    push_cast
    ring
  rw [e, e]
  exact dr

/-- **`CrossAt` holds** for two words at a minimal delay. -/
theorem crossAt_of_words [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ)
    {n : ℕ} (n0 : 0 < n) (ng : n < g)
    (gr : ∀ x : ZMod g, x ≠ 0 → (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (minimal : Minimal h hr g M n) : CrossAt h hr g M n :=
  crossAt_of_board S (cellBoard S T) n0 ng gr minimal

/-- **The diagonal entries at `n = N` from two words**, given only the copies of the end cells
and the growth of the lists. -/
theorem diag_of_words [NeZero g] (S : AtStable g 0 q M h hr) (T : Stable N g 0 h hr φ)
    (M3 : 3 ≤ M)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0)
    (copy0 : ∃ k₁ : Fin M, 0 < k₁.val ∧ ∀ r j, 0 < r → r < g → 0 < j → j < g →
      cellDiff g h k₁ r j = 0)
    (copyL : ∀ k : Fin M, k.val + 1 = M → ∃ k' : Fin M, k'.val + 2 ≤ M ∧
      ∀ r j, 0 < r → r < g → 0 < j → j < g → cellDiff g h k r j = cellDiff g h k' r j) :
    ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a) :=
  diag_of_crossing S T M3 grow full (fun n _ _ _ => splitAt_of_words S T n)
    (fun n n0 ng min => crossAt_of_words S T n0 ng (grow n n0 ng) min) copy0 copyL

/-- **Cells with the same labels have the same squares**, so a copy of a cell is a statement about
the boundary words only. -/
theorem cellDiff_eq_zero_of_labels {H : ℕ}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    (S : AtStable g H q M h hr) {k k' : ℕ} (hk : k < M)
    (hk' : k' < M) (lab : ∀ a, 0 < a → a < g → wordX F (k * g + a) = wordX F (k' * g + a) ∧
      wordY F (k * g + a) = wordY F (k' * g + a)) :
    ∀ r j, 0 < r → r < g → 0 < j → j < g → cellEnt g h k r j = cellEnt g h k' r j := by
  intro r j r0 rg j0 jg
  have g2 := S.two
  obtain ⟨C⟩ := cellWord_nonempty S hk
  obtain ⟨C'⟩ := cellWord_nonempty S hk'
  have mem : ∀ {k : ℕ} (C : CellWord g k h) (i : Fin (g - 1)),
      (i ∈ Slab.wS C.w ↔ wordY F (k * g + (i.val + 1)) = 1) ∧
      (i ∈ Slab.wP C.w ↔ wordX F (k * g + (i.val + 1)) = 1) := by
    intro k C i
    have hi := i.isLt
    obtain ⟨lt, wx, wy⟩ := C.words (i.val + 1) (by omega) (by omega)
    have p : (pos C.w i).val = C.s + (i.val + 1) := by rw [pos_val]; omega
    constructor
    · unfold Slab.wS boundaryY
      rw [mem_filter, mem_filter, mem_range, p, wy, C.hL]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, by omega, h⟩⟩
    · unfold Slab.wP boundaryX
      rw [mem_filter, mem_filter, mem_range, p, wx, C.hL]
      exact ⟨fun h => h.2.1.2, fun h => ⟨mem_univ _, ⟨by omega, h⟩, by omega⟩⟩
  have ker : wK C.w = wK C'.w := by
    refine wK_congr C.w C'.w (Finset.ext fun i => ?_) (Finset.ext fun i => ?_)
      ⟨fun m hm => (C.units.left m hm).trans (C'.units.left m hm).symm,
        fun m hm => (C.units.right m hm).trans (C'.units.right m hm).symm⟩
    · have hi := i.isLt
      rw [(mem C i).1, (mem C' i).1, (lab _ (by omega) (by omega)).2]
    · have hi := i.isLt
      rw [(mem C i).2, (mem C' i).2, (lab _ (by omega) (by omega)).1]
  have e := congrFun (congrFun ker ⟨r - 1, by omega⟩) ⟨j - 1, by omega⟩
  change SkewExistenceAyb.ent (cM C.hE C.hL) (C.s + 1 + (r - 1)) (C.L - (C.s + 1 + (j - 1)))
    = SkewExistenceAyb.ent (cM C'.hE C'.hL) (C'.s + 1 + (r - 1))
      (C'.L - (C'.s + 1 + (j - 1))) at e
  rw [show C.s + 1 + (r - 1) = C.s + r by omega, show C.s + 1 + (j - 1) = C.s + j by omega,
    show C'.s + 1 + (r - 1) = C'.s + r by omega, show C'.s + 1 + (j - 1) = C'.s + j by omega,
    C.ker r j r0 rg j0 jg, C'.ker r j r0 rg j0 jg] at e
  exact e

/-- **Stationary labels at `n = N`** from the labels of the two end cells: some later cell carries
the labels of the initial one, and the last cell those of an earlier one. -/
theorem stationary_of_end_labels [NeZero g] (S : AtStable g 0 q M h hr)
    (T : Stable N g 0 h hr φ) (M3 : 3 ≤ M)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0)
    {k₁ k₂ : ℕ} (k10 : 0 < k₁) (k1M : k₁ < M) (k2 : k₂ + 2 ≤ M)
    (first : ∀ a, 0 < a → a < g → wordX F (k₁ * g + a) = wordX F a ∧
      wordY F (k₁ * g + a) = wordY F a)
    (last : ∀ a, 0 < a → a < g → wordX F ((M - 1) * g + a) = wordX F (k₂ * g + a) ∧
      wordY F ((M - 1) * g + a) = wordY F (k₂ * g + a)) :
    StationaryPrivate F g := by
  have M0 : 0 < M := by omega
  refine S.stationary_of_diag (diag_of_words S T M3 grow full ?_ ?_)
  · refine ⟨⟨k₁, k1M⟩, k10, fun r j r0 rg j0 jg => ?_⟩
    rw [cellDiff_eq _ _ _ M0, sub_eq_zero]
    refine cellDiff_eq_zero_of_labels S k1M M0 (fun a a0 ag => ?_) r j r0 rg j0 jg
    rw [Nat.zero_mul, Nat.zero_add]
    exact first a a0 ag
  · intro k hk
    refine ⟨⟨k₂, by omega⟩, k2, fun r j r0 rg j0 jg => ?_⟩
    have e : k.val = M - 1 := by omega
    rw [cellDiff_eq _ _ _ M0, cellDiff_eq _ _ _ M0, e,
      cellDiff_eq_zero_of_labels S (by omega) (by omega) last r j r0 rg j0 jg]

end SkewExistenceAyb.Placements
