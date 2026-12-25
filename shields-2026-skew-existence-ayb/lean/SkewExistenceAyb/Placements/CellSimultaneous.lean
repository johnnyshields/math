/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellZero

/-!
# The simultaneous change

`eq:simultaneous-change`: at a changed phase both words are cut on both sides, so the diagonal
list and the leading list vanish there.  The stable step of the companion word `rotate B` follows
from that of `F`, since the strict entries of the two words agree after turning.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Top SkewExistenceAyb.Slab SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Matrix Finset
open PowerSeries (coeff)

/-- **The diagonal entry at a position cut on both sides is `0` or `-1`.** -/
theorem diag_of_sep {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ}
    (hL : SkewGluing.span A = L) {c : ℕ} (c0 : 0 < c) (cL : c < L)
    (before : Sep hA hL (c - 1)) (after : Sep hA hL c) :
    SkewExistenceAyb.ent (cM hA hL) c (L - c) = 0
      ∨ SkewExistenceAyb.ent (cM hA hL) c (L - c) = -1 := by
  set z : Fin (L + 1) := ⟨c, by omega⟩ with hz
  have toepd : ∀ f : PowerSeries HField, toep L f z z = coeff 0 f := fun f => by
    simp only [toep, of_apply]
    rw [ite_eq_left le_rfl, Nat.sub_self]
  have inv0 : ∀ f : PowerSeries HField, PowerSeries.constantCoeff f = 1 → coeff 0 f⁻¹ = 1 :=
    fun f hf => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hf,
        inv_one]
  have u0 : ∀ {E : Diagram} (hE : IsConnectedSkew E), PowerSeries.constantCoeff (uS hE) = 1 := by
    intro E hE
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have value : SkewExistenceAyb.ent (cM hA hL) c (L - c) = -(lM hA hL z z) := by
    rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hL, Matrix.neg_apply, submatrix_apply, id_eq,
      mul_apply]
    have hrev : (⟨L - c, by omega⟩ : Fin (L + 1)).rev = z :=
      Fin.ext (by simp only [Fin.val_rev, hz]; omega)
    rw [hrev, Finset.sum_eq_single z]
    · rw [mul_apply, Finset.sum_eq_single z]
      · rw [toepd, toepd, inv0 _ (u0 _), inv0 _ (u0 _), one_mul, mul_one]
      · intro p _ pz
        by_cases hp : p.val ≤ c
        · have pc : p.val ≠ c := fun e => pz (Fin.ext e)
          rw [before p z (by omega) (show c - 1 < c by omega), mul_zero]
        · have : toep L (uS hA)⁻¹ z p = 0 := by
            simp only [toep, of_apply]
            exact ite_eq_right fun h => hp h
          rw [this, zero_mul]
      · simp
    · intro q _ qz
      by_cases hq : c ≤ q.val
      swap
      · have : toep L (uS (isConnectedSkew_rotate hA))⁻¹ q z = 0 := by
          simp only [toep, of_apply]
          exact ite_eq_right fun h => hq h
        rw [this, mul_zero]
      have qc : q.val ≠ c := fun e => qz (Fin.ext e)
      rw [mul_apply, Finset.sum_eq_zero, zero_mul]
      intro p _
      by_cases hp : p.val ≤ c
      · rw [after p q hp (by omega), mul_zero]
      · have : toep L (uS hA)⁻¹ z p = 0 := by
          simp only [toep, of_apply]
          exact ite_eq_right fun h => hp h
        rw [this, zero_mul]
    · simp
  by_cases nz : lM hA hL z z = 0
  · exact Or.inl (by rw [value, nz, neg_zero])
  refine Or.inr ?_
  have P := isProperInv_lM hA hL
  have sup := P.support z z nz
  have right := P.right z z sup.2.1 sup.2.2 sup.2.1 sup.2.2
  rw [mul_apply, Finset.sum_eq_single z, one_apply_eq] at right
  · have h1 : PowerSeries.constantCoeff (hS : PowerSeries HField) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, PowerSeries.coeff_mk]
      simp [hK]
    rw [toepd, PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, one_mul] at right
    rw [value, right]
  · intro p _ pz
    by_cases hp : p.val ≤ c
    · have pc : p.val ≠ c := fun e => pz (Fin.ext e)
      rw [before p z (by omega) (show c - 1 < c by omega), mul_zero]
    · have : toep L hS z p = 0 := by
        simp only [toep, of_apply]
        exact ite_eq_right fun h => hp h
      rw [this, zero_mul]
  · simp

variable {N n g H q q' M d L₀ L₁ : ℕ} {F B F' B' : Diagram} {h : Coequal F B N}
  {h' : Coequal F' B' N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
  {hr' : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h'.turn.xM i j = 0}
  {φ : PowerSeries HField}

/-- **`eq:simultaneous-change`**: at a changed phase `a` the diagonal list `F_H` vanishes, and the
leading list vanishes at `a` and at `a + H`.  `S'` is the stable step of the companion word, and
`Y` the difference of the two kernels. -/
theorem simultaneous [NeZero g] (S : AtStable g H q M h hr) (S' : AtStable g H q' M h' hr')
    (companion : ∀ x j, SkewExistenceAyb.ent h.turn.xM x j
      = SkewExistenceAyb.ent (cM h'.left h'.span_left) x j
        - SkewExistenceAyb.ent (cM h.left h.span_left) x j)
    (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d ∣ g} {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a < g) (change : cellDiff g h k a a ≠ 0) :
    shiftedList g H h hr H a = 0 ∧ shiftedList g H h hr 0 a = 0 ∧
      shiftedList g H h hr 0 ((a : ZMod g) + H) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg := T.H_lt
  have h5 := T.five
  obtain ⟨m₀, m00, m0M, zero, inner⟩ := cells_interior S R R'
  have k0 : 0 < k.val := Nat.pos_of_ne_zero fun c => change (by
    unfold cellDiff
    rw [c, Nat.zero_mul, Nat.zero_add, sub_self])
  obtain ⟨k', k'0, k'M, copy⟩ := inner k k0
  have M0 : 0 < M := by omega
  have change' : cellEnt g h k'.val a a ≠ cellEnt g h m₀.val a a := fun c => by
    refine change ?_
    have z := zero a a a0 ag a0 ag
    rw [cellDiff_eq _ _ _ M0] at z
    rw [copy a a a0 ag a0 ag, cellDiff_eq _ _ _ M0, c, z]
  -- the difference of the two words at the cells
  have diffY : ∀ m x y : ℕ, m < M → x < g → y < g →
      (h.turn.board H hr).ent ((m * g + x : ℕ) : ℤ) (m * g + y : ℕ)
          = cellEnt g h m x y ∧
        (h.turn.board H hr).arm (H + x - y) (m * g + x)
          = if x ≤ H + y ∧ y ≤ H + x then cellEnt g h' m x y - cellEnt g h m x y
            else (h.turn.board H hr).arm (H + x - y) (m * g + x) := by
    intro m x y mM xg yg
    have room : m * g + g ≤ N := by
      rw [S.span, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ mM
    constructor
    · change cint _ ((m * g + x : ℕ) : ℤ) ((N : ℤ) - (m * g + y : ℕ)) = _
      unfold cint cellEnt
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show ((N : ℤ) - ((m * g + y : ℕ) : ℤ)).toNat = N - (m * g + y) by omega]
      rfl
    split_ifs with c
    swap
    · rfl
    have eN : (h.turn.board H hr).l = N := rfl
    have ee : (h.turn.board H hr).e = H := rfl
    change armF (SkewExistenceAyb.ent h.turn.xM) N H (H + x - y) (m * g + x) = _
    unfold armF cellEnt
    have := c.1
    have := c.2
    rw [ite_eq_left (by omega), show N + (H + x - y) - H - (m * g + x) = N - (m * g + y) by omega]
    exact companion _ _
  -- `Y` at the cells, where the arm is the list
  have Y : ∀ m x y : ℕ, 0 < m → m < M → x < g → y < g → x ≤ H + y → y ≤ H + x →
      (H + x - y = 0 ∨ H + x - y = H → ¬g ∣ m * g + x) → H + x - y < g →
      cellEnt g h' m x y - cellEnt g h m x y
        = shiftedList g H h hr (H + x - y) (y : ℕ) := by
    intro m x y m0 mM xg yg c c' off ug
    have e := (diffY m x y mM xg yg).2
    rw [ite_eq_left ⟨c, c'⟩] at e
    have gm : g ≤ m * g := Nat.le_mul_of_pos_left g m0
    have room : m * g + g ≤ N := by
      rw [S.span, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ mM
    rw [← e, arm_eq_stableList T ug (by omega) (by omega) fun o => off o.symm]
    unfold shiftedList
    congr 1
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left g m), zero_add,
      Nat.cast_sub (by omega), Nat.cast_add]
    ring
  -- the diagonal list
  have offa : ∀ m : ℕ, ¬g ∣ m * g + a := fun m c => by
    rw [Nat.dvd_add_right (dvd_mul_left g m)] at c
    have := Nat.le_of_dvd a0 c
    omega
  have eH : H + a - a = H := by omega
  have diagY : ∀ m : ℕ, 0 < m → m < M →
      cellEnt g h' m a a - cellEnt g h m a a = shiftedList g H h hr H a := by
    intro m m0 mM
    have := Y m a a m0 mM ag ag (by omega) (by omega) (fun _ => offa m) (by omega)
    rwa [eH] at this
  have k'lt : k'.val < M := k'.isLt
  have m0lt : m₀.val < M := m₀.isLt
  have d1 := diagY k'.val k'0 k'lt
  have d2 := diagY m₀.val m00 m0lt
  have change'' : cellEnt g h' k'.val a a ≠ cellEnt g h' m₀.val a a := fun c => by
    refine change' ?_
    linear_combination c - d1 + d2
  -- both words are cut on both sides of the phase
  obtain ⟨C⟩ := cellWord_nonempty S k'lt
  obtain ⟨C₀⟩ := cellWord_nonempty S m0lt
  obtain ⟨C'⟩ := cellWord_nonempty S' k'lt
  obtain ⟨C₀'⟩ := cellWord_nonempty S' m0lt
  have two : ∀ {F₁ B₁ : Diagram} {h₁ : Coequal F₁ B₁ N} {q₁ : ℕ}
      {hr₁ : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h₁.turn.xM i j = 0}
      (S₁ : AtStable g H q₁ M h₁ hr₁) {m m' : ℕ}, m < M → m' < M →
      cellEnt g h₁ m a a ≠ cellEnt g h₁ m' a a → ∀ (C : CellWord g m h₁),
      (cellEnt g h₁ m a a = 0 ∨ cellEnt g h₁ m a a = -1) ∧
        Sep C.hE C.hL (C.s + a) ∧ Sep C.hE C.hL (C.s + (a - 1)) := by
    intro F₁ B₁ h₁ q₁ hr₁ S₁ m m' mM m'M ne C
    have sep := sep_of_change S₁ a0 ag mM m'M mM ne C
    have lt := (C.words a a0 ag).1
    have v := diag_of_sep C.hE C.hL (c := C.s + a) (by omega) lt
      (by rw [show C.s + a - 1 = C.s + (a - 1) by omega]; exact sep.2) sep.1
    rw [C.ker a a a0 ag a0 ag] at v
    exact ⟨v, sep⟩
  have v1 := two S k'lt m0lt change' C
  have v2 := two S m0lt k'lt change'.symm C₀
  have w1 := two S' k'lt m0lt change'' C'
  have w2 := two S' m0lt k'lt change''.symm C₀'
  have FH : shiftedList g H h hr H a = 0 := by
    rcases v1.1 with p | p <;> rcases v2.1 with q | q <;> rcases w1.1 with r | r <;>
      rcases w2.1 with s | s
    all_goals first
      | exact absurd (p.trans q.symm) change'
      | exact absurd (r.trans s.symm) change''
      | (rw [p, r] at d1; rw [← d1, sub_self])
      | (rw [q, s] at d2; rw [← d2, sub_self])
      | (rw [p, r] at d1; rw [q, s] at d2
         exfalso
         have : (2 : HField) = 0 := by
           first
             | linear_combination d2 - d1
             | linear_combination d1 - d2
         exact two_ne_zero this)
  have blank' : ∀ j : ℕ, j ≤ H → shiftedList g H h hr 0 j = 0 := fun j jH =>
    shiftedList_blank L blank jH
  refine ⟨FH, ?_, ?_⟩
  · by_cases aH : a ≤ H
    · exact blank' a aH
    have e : H + (a - H) - a = 0 := by omega
    have := Y k'.val (a - H) a k'0 k'lt (by omega) ag (by omega) (by omega) (fun _ c => by
      rw [Nat.dvd_add_right (dvd_mul_left g k'.val)] at c
      have := Nat.eq_zero_of_dvd_of_lt c (by omega)
      omega) (by omega)
    rw [e] at this
    rw [← this]
    have z : ∀ {F₁ B₁ : Diagram} {h₁ : Coequal F₁ B₁ N} (C : CellWord g k'.val h₁),
        Sep C.hE C.hL (C.s + (a - 1)) → 0 < H → cellEnt g h₁ k'.val (a - H) a = 0 := by
      intro F₁ B₁ h₁ C sep H0
      have lt := (C.words a a0 ag).1
      unfold cellEnt
      rw [← C.ker (a - H) a (by omega) (by omega) a0 ag]
      exact cM_eq_zero_of_sep C.hE C.hL sep (by omega) (by omega) (by omega) lt.le
    rcases Nat.eq_zero_or_pos H with H0 | H0
    · subst H0
      simp only [Nat.sub_zero]
      rw [sub_eq_zero]
      have := FH
      rw [← d1, sub_eq_zero] at this
      exact this
    rw [z C' w1.2.2 H0, z C v1.2.2 H0, sub_self]
  · rw [← Nat.cast_add]
    by_cases big : g ≤ a + H
    · have e : ((a + H : ℕ) : ZMod g) = ((a + H - g : ℕ) : ZMod g) := by
        rw [Nat.cast_sub big, ZMod.natCast_self, sub_zero]
      rw [e]
      exact blank' _ (by omega)
    rcases Nat.eq_zero_or_pos H with H0 | H0
    · subst H0
      rw [Nat.add_zero]
      exact FH
    have e : H + a - (a + H) = 0 := by omega
    have := Y k'.val a (a + H) k'0 k'lt ag (by omega) (by omega) (by omega)
      (fun _ c => offa k'.val c) (by omega)
    rw [e] at this
    rw [← this]
    have z : ∀ {F₁ B₁ : Diagram} {h₁ : Coequal F₁ B₁ N} (C : CellWord g k'.val h₁),
        Sep C.hE C.hL (C.s + a) → cellEnt g h₁ k'.val a (a + H) = 0 := by
      intro F₁ B₁ h₁ C sep
      have lt := (C.words (a + H) (by omega) (by omega)).1
      unfold cellEnt
      rw [← C.ker a (a + H) a0 ag (by omega) (by omega)]
      exact cM_eq_zero_of_sep C.hE C.hL sep (by omega) (by omega) (by omega) lt.le
    rw [z C' w1.2.1, z C v1.2.1, sub_self]

/-! ## The companion word -/

section Companion

variable {N g H q M : ℕ} {F B : Diagram}

/-- The pair of the turned words, `rotate B` first. -/
theorem companionPair (h : Coequal F B N) : Coequal (rotate B) (rotate F) N :=
  ⟨isConnectedSkew_rotate h.right, isConnectedSkew_rotate h.left,
    by rw [cellSchur_rotate, cellSchur_rotate, h.schur], h.span_rightT⟩

theorem cM_rotate_ent {A : Diagram} (hA : IsConnectedSkew A) (hN : SkewGluing.span A = N)
    (hA' : IsConnectedSkew (rotate A)) (hN' : SkewGluing.span (rotate A) = N) (i j : ℕ) :
    SkewExistenceAyb.ent (cM hA' hN') i j = SkewExistenceAyb.ent (cM hA hN) j i := by
  have e : cM hA' hN' = (cM hA hN)ᵀ := cM_rotate hA hN hN'
  unfold SkewExistenceAyb.ent
  rw [e]
  split_ifs with c d d
  · rfl
  · exact absurd c.symm d
  · exact absurd d.symm c
  · rfl

/-- The companion pair has the same difference. -/
theorem companion_xM (h : Coequal F B N) : (companionPair h).xM = h.xM := by
  have a : cM (companionPair h).right (companionPair h).span_right
      = (cM h.left h.span_left)ᵀ := cM_rotate h.left h.span_left h.span_leftT
  have b : cM (companionPair h).left (companionPair h).span_left
      = (cM h.right h.span_right)ᵀ := cM_rotate h.right h.span_right h.span_rightT
  have c : (cM h.left h.span_left)ᵀ - (cM h.right h.span_right)ᵀ = -h.xMᵀ := by
    unfold Coequal.xM
    rw [transpose_sub, neg_sub]
  conv_lhs => unfold Coequal.xM
  rw [a, b, c, h.xM_transpose, neg_neg]

/-- The other reading of the companion pair is minus that of the pair. -/
theorem companion_turn_xM (h : Coequal F B N) (i j : ℕ) :
    SkewExistenceAyb.ent (companionPair h).turn.xM i j
      = -SkewExistenceAyb.ent h.turn.xM i j := by
  have e : (companionPair h).turn.xM = -h.turn.xM := by
    have a : cM (companionPair h).turn.right (companionPair h).turn.span_right
        = cM h.left h.span_left := by
      have r1 : cM (companionPair h).turn.right (companionPair h).turn.span_right
          = (cM (companionPair h).right (companionPair h).span_right)ᵀ :=
        cM_rotate (companionPair h).right (companionPair h).span_right
          (companionPair h).turn.span_right
      have r2 : cM (companionPair h).right (companionPair h).span_right
          = (cM h.left h.span_left)ᵀ := cM_rotate h.left h.span_left h.span_leftT
      rw [r1, r2, Matrix.transpose_transpose]
    change cM (companionPair h).turn.right (companionPair h).turn.span_right
      - cM h.turn.right h.turn.span_right
      = -(cM h.turn.right h.turn.span_right - cM h.left h.span_left)
    rw [a, neg_sub]
  unfold SkewExistenceAyb.ent
  split_ifs
  · rw [e, Matrix.neg_apply]
  · rw [neg_zero]

variable {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}

theorem companion_reach (h : Coequal F B N)
    (hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0) :
    ∀ i j, i + j + H < N → SkewExistenceAyb.ent (companionPair h).turn.xM i j = 0 :=
  fun i j c => by rw [companion_turn_xM h, hr i j c, neg_zero]

/-- The strict entries of the turned second word are those of the first word, turned. -/
theorem strict_turned (lower : h.Lower) {x y : ℕ} (xy : x < y) (yN : y ≤ N) :
    SkewExistenceAyb.ent (cM (companionPair h).left (companionPair h).span_left) x (N - y)
      = SkewExistenceAyb.ent (cM h.left h.span_left) (N - y) x := by
  have r := cM_rotate_ent h.right h.span_right (companionPair h).left
    (companionPair h).span_left x (N - y)
  have l := lower.cM_eq (i := N - y) (j := N - x) (by omega) (by omega)
  rw [show N - (N - x) = x by omega] at l
  exact r.trans l

/-- **The stable step of the companion word.** -/
theorem AtStable.companion (S : AtStable g H q M h hr) :
    AtStable g H q M (companionPair h) (companion_reach h hr) := by
  have g0 : 0 < g := by
    have := S.two
    omega
  have lower := S.site.lower
  have short : ShortItems (rotate B) g := by
    intro a b I hb
    have ab := I.lt
    have bN : b < N := h.span_rightT ▸ hb
    by_contra long
    obtain ⟨D, hD⟩ := exists_itemOf (companionPair h).left I hb
    have row := hD.opening_row (companionPair h).left (companionPair h).span_left (y := 0)
      (Nat.zero_le _)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu hD _).2, one_mul,
      Nat.sub_zero, show a + (b - a) = b by omega,
      strict_turned lower (by omega : a < b) (by omega)] at row
    have z := large_of_short (hreach := hr) S.short (b - a) (N - b : ℕ) (by omega)
      (by unfold Valid; omega)
    rw [AtStable.entry_cM (h := h) (hr := hr) (by omega),
      show N - (N - b + (b - a)) = a by omega, row, neg_eq_zero] at z
    exact inv_ne_zero (chi_ne_zero hD.connected) z
  refine ⟨S.two, ?_, S.dvd, S.span, short, fun T T1 Tg y y' y0 yl y0' yl' c off => ?_⟩
  · refine ⟨fun i j ij jN => ?_, S.site.pos, fun i iq => ?_, ?_⟩
    · rw [companion_xM h]
      exact lower i j ij jN
    · unfold Coequal.diagK
      rw [companion_xM h]
      exact S.site.first i iq
    · unfold Coequal.diagK
      rw [companion_xM h]
      exact S.site.active
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le y0
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le y0'
  have al : a + T ≤ N := by exact_mod_cast yl
  have al' : a' + T ≤ N := by exact_mod_cast yl'
  have turned : ∀ x : ℕ, x + T ≤ N →
      entry (companionPair h).turn (companion_reach h hr) T (x : ℤ)
        = entry h.turn hr T ((N - x - T : ℕ) : ℤ) := by
    intro x xl
    rw [AtStable.entry_cM (h := companionPair h) (hr := companion_reach h hr) xl,
      strict_turned lower (by omega : x < x + T) xl,
      AtStable.entry_cM (h := h) (hr := hr) (by omega),
      show N - x - T = N - (x + T) by omega, show N - (N - (x + T) + T) = x by omega]
  rw [turned a al, turned a' al']
  have NZ : (N : ZMod g) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, S.span]
    exact dvd_mul_left g M
  have mir : ∀ x : ℕ, x + T ≤ N →
      (((N - x - T : ℕ) : ℤ) : ZMod g) = -(((x : ℕ) : ℤ) : ZMod g) - T := fun x xl => by
    rw [Int.cast_natCast, Int.cast_natCast, Nat.sub_sub, Nat.cast_sub xl, NZ, Nat.cast_add]
    ring
  refine S.same T T1 Tg _ _ (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [mir a al, mir a' al', c]
  · rw [mir a al]
    rcases off with o | o
    · refine Or.inr fun d => o ?_
      linear_combination -d
    · refine Or.inl fun d => o ?_
      linear_combination -d

end Companion

/-- **`eq:simultaneous-change`** from the stable step of the first word alone. -/
theorem simultaneous_of_atStable {N n g H q M d L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    {φ : PowerSeries HField} [NeZero g] (S : AtStable g H q M h hr)
    (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d ∣ g} {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a < g) (change : cellDiff g h k a a ≠ 0) :
    shiftedList g H h hr H a = 0 ∧ shiftedList g H h hr 0 a = 0 ∧
      shiftedList g H h hr 0 ((a : ZMod g) + H) = 0 := by
  refine simultaneous S S.companion (fun x j => ?_) T hblank L blank R R' k a a0 ag change
  have lower := S.site.lower
  have e : h.turn.xM = cM (companionPair h).left (companionPair h).span_left
      - cM h.left h.span_left := rfl
  unfold SkewExistenceAyb.ent
  split_ifs
  · rw [e, Matrix.sub_apply]
  · rw [sub_zero]

/-- **The step at delay zero** at positive displacement, `eq:simultaneous-change` supplied. -/
theorem cell_zero_of_atStable {N n g H q M d L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
    {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
    {φ : PowerSeries HField} [NeZero g] (S : AtStable g H q M h hr)
    (T : Stable n g H h hr φ)
    (hblank : 0 < H → stableList g H h hr 0 (-(H : ZMod g)) = 0)
    {hdg : d ∣ g} {Bl : ZMod d → HField} (L : Leading hdg Bl (stableList g H h hr) H)
    (blank : ∀ j ≤ H, Bl (-(j : ZMod d)) = 0)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁)
    (k : Fin M) (a : ℕ) (a0 : 0 < a) (ag : a < g) (change : cellDiff g h k a a ≠ 0) :
    Function.Periodic (shiftedList g H h hr 0) (a : ZMod g) :=
  cell_zero_shifted S T hblank L blank R R'
    (fun k x x0 xg c => (simultaneous_of_atStable S T hblank L blank R R' k x x0 xg c).2)
    k a a0 ag change

/-- **The clipped grades vanish at positive displacement**: if the strict entries across a
changed phase vanish in every cell, then so does every interval of adjusted length `g - n` or more
through it. -/
theorem split_shifted {K : Type*} [CommRing K] {g M H : ℕ} (B : Board K) {n a t : ℕ}
    (ag : a + n < g) (tg : t + n < g) (Ha : H < a) (off : ¬g ∣ a + n + t - H)
    (meets : ∀ (x : ℤ) (T : ℕ), 1 ≤ T → (∃ j : ℤ, x ≤ j * g ∧ j * g ≤ x + T) →
      (¬(g : ℤ) ∣ x ∨ ¬(g : ℤ) ∣ x + T) → B.ent x (x + T) = 0)
    (large : ∀ (x : ℤ) (T : ℕ), g < T → B.ent x (x + T) = 0)
    (cut : ∀ m, m < M → ∀ e f, 0 < e → e < a → a ≤ f → f < g →
      B.ent ((m * g + e : ℕ) : ℤ) (m * g + f : ℕ) = 0) :
    ∀ m, m + 2 ≤ M → ∀ u, g ≤ u →
      B.ent ((m * g + a + n + t - H : ℕ) : ℤ) ((m * g + a + t + u - H : ℕ) : ℤ) = 0 := by
  intro m hm u ug
  set x := m * g + a + n + t - H with hx
  set T := u - n with hT
  have e1 : ((m * g + a + t + u - H : ℕ) : ℤ) = (x : ℤ) + T := by omega
  rw [e1]
  rcases lt_or_ge g T with big | small
  · exact large _ _ big
  have offx : ¬(g : ℤ) ∣ (x : ℤ) := fun c => by
    have c' := Int.natCast_dvd_natCast.1 c
    rw [show x = m * g + (a + n + t - H) by omega,
      Nat.dvd_add_right (dvd_mul_left g m)] at c'
    exact off c'
  have e2 : (m + 1) * g = m * g + g := by ring
  have e3 : (m + 2) * g = m * g + g + g := by ring
  have meet : ∀ j : ℕ, x ≤ j * g → j * g ≤ x + T → B.ent (x : ℤ) ((x : ℤ) + T) = 0 :=
    fun j h1 h2 => meets _ _ (by omega) ⟨j, by exact_mod_cast h1, by exact_mod_cast h2⟩
      (Or.inl offx)
  by_cases low : a + n + t - H ≤ g
  · exact meet (m + 1) (by omega) (by omega)
  set e := a + n + t - H - g with he
  set f := e + T with hf
  by_cases far : g ≤ f
  · exact meet (m + 2) (by omega) (by omega)
  have ex : (x : ℤ) = (((m + 1) * g + e : ℕ) : ℤ) := by
    congr 1
    omega
  have ey : (x : ℤ) + T = (((m + 1) * g + f : ℕ) : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [ey, ex]
  exact cut (m + 1) (by omega) e f (by omega) (by omega) (by omega) (by omega)

end SkewExistenceAyb.Placements
