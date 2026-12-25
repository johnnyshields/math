/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.CapRead
import SkewExistenceAyb.Cases.ActiveSolve
import SkewExistenceAyb.Layers.CapInput
import SkewExistenceAyb.Caps.Heads

/-!
# The data on the earlier cap comparison (`subsec:cap-input`)

The measurements of the other reading on the comparison of the two words hold on the whole cap
comparison `P, Z^*` of span `t + c`: on the rows below `t` through cost `b - 1`, the log rows
agreeing with the ambient ones and the paired units through `b - 1` by `eq:cap-compensator`; on
the rows from `t` on by the intrinsic skew mate.
-/

namespace SkewExistenceAyb.Induction.CapRead

open SkewExistenceAyb SkewGluing SkewRestorationClock SkewRestorationClock.Words
  SkewExistenceAyb.Layers SkewExistenceAyb.Placements Matrix Finset
open PowerSeries (coeff)

variable {F G P Zs : Diagram} {N n t c b d a i : ℕ} {f : ℕ → ZMod b → HField}

/-- A row of `[X] H_W` as a sum over the positions `v ≥ ℓ`. -/
theorem row_sum {A B : Diagram} (h : Coequal A B n) {ℓ : ℕ} (hi : i ≤ n) (hℓ : ℓ ≤ n) :
    qM h.right h.span_right ⟨i, by omega⟩ ⟨ℓ, by omega⟩
        - qM h.left h.span_left ⟨i, by omega⟩ ⟨ℓ, by omega⟩
      = ∑ v ∈ Ico ℓ (n + 1), ent h.xM i (n - v) * coeff (v - ℓ) (wS h.left) := by
  have e := congrFun (congrFun h.xM_mul_hankelW ⟨i, by omega⟩) ⟨ℓ, by omega⟩
  rw [Coequal.dQ, Matrix.sub_apply] at e
  rw [← e, mul_apply]
  have term : ∀ k : Fin (n + 1), h.xM ⟨i, by omega⟩ k
        * hankelW n (wS h.left) k ⟨ℓ, by omega⟩
      = (fun k => if ℓ ≤ n - k then ent h.xM i k * coeff (n - k - ℓ) (wS h.left) else 0)
          k.val := by
    intro k
    have : (hankelW n (wS h.left) k ⟨ℓ, by omega⟩)
        = if ℓ ≤ n - k.val then coeff (n - k.val - ℓ) (wS h.left) else 0 := by
      simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def, Fin.val_rev,
        show n + 1 - (k.val + 1) = n - k.val by omega]
    rw [this]
    dsimp only
    split_ifs
    · rw [ent_of_lt _ (by omega) k.isLt]
    · rw [mul_zero]
  simp only [term]
  rw [Fin.sum_univ_eq_sum_range
      (fun k => if ℓ ≤ n - k then ent h.xM i k * coeff (n - k - ℓ) (wS h.left) else 0),
    ← sum_range_reflect, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le ℓ) (by omega),
    sum_eq_zero (s := Ico 0 ℓ) fun v hv => ?_, zero_add]
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_Ico] at hv
    rw [ite_eq_left (by omega), show n + 1 - 1 - v = n - v by omega,
      show n - (n - v) - ℓ = v - ℓ by omega]
  · rw [mem_Ico] at hv
    exact ite_eq_right (by omega)

/-- Words with the same inputs below `t` have the same rows `i < t` of `Q`: at the letters
`ℓ ≥ 1` as logarithmic derivatives, at input zero by heat annihilation. -/
theorem qM_agree {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (sA : span A = n) (sB : span B = N) (nN : n ≤ N) (agree : ∀ k < t, uA hA k = uA hB k)
    (it : i < t) (hi : i ≤ n) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    qM hB sB ⟨i, by omega⟩ ⟨ℓ, by omega⟩ = qM hA sA ⟨i, by omega⟩ ⟨ℓ, by omega⟩ := by
  have c0 : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have U : Agree i (uS hA) (uS hB) := fun k hk => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, agree k (by omega)]
  have logs : ∀ s : ℕ+, coeff i (qS hB s) = coeff i (qS hA s) := fun s => by
    have D : Agree i (dS s (uS hA)) (dS s (uS hB)) := fun k hk => by
      rw [dS, dS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, U k hk]
    exact ((D.mul (U.inv (c0 hA) (c0 hB))) i le_rfl).symm
  have col : ∀ {E : Diagram} (hE : IsConnectedSkew E) {m : ℕ} (sE : span E = m) (im : i < m + 1)
      {s : ℕ} (s0 : 0 < s) (sm : s < m + 1),
      qM hE sE ⟨i, im⟩ ⟨s, sm⟩ = coeff i (qS hE (s.toPNat s0)) := by
    intro E hE m sE im s s0 sm
    have e := congrFun (qM_mulVec_eVec hE sE (s.toPNat s0)) ⟨i, im⟩
    have v := eVec_eq_single (N := m) ⟨s, sm⟩
    change (qM hE sE *ᵥ eVec m (⟨s, sm⟩ : Fin (m + 1)).val) ⟨i, im⟩ = _ at e
    rwa [v, mulVec_single_one, col_apply] at e
  rcases Nat.eq_zero_or_pos ℓ with rfl | ℓ0
  swap
  · rw [col hB sB _ ℓ0, col hA sA _ ℓ0, logs]
  -- input zero
  have zero : ∀ {E : Diagram} (hE : IsConnectedSkew E) {m : ℕ} (sE : span E = m) (im : i < m + 1),
      qM hE sE ⟨i, im⟩ ⟨0, Nat.succ_pos m⟩
        = -∑ s ∈ range m, coeff i (qS hE (s + 1).toPNat') * hK (s + 1) := by
    intro E hE m sE im
    have ann : qM hE sE *ᵥ vec m hS = 0 := by
      have e : toep m (uS hE) *ᵥ vec m hS = vec m (hS * uS hE) := by
        rw [toep_mulVec_vec, mul_comm]
      rw [qM, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, lM_mulVec_output, mulVec_zero,
        neg_zero]
    have h := congrFun ann ⟨i, im⟩
    change ∑ k, qM hE sE ⟨i, im⟩ k * coeff k.val hS = 0 at h
    rw [Fin.sum_univ_succ] at h
    have h0 : coeff (0 : Fin (m + 1)).val hS = 1 := by
      rw [Fin.val_zero, hS, PowerSeries.coeff_mk, hK,
        show hPos 0 = 1 from dite_eq_right (lt_irrefl 0),
        map_one]
    have tail : ∑ k : Fin m, qM hE sE ⟨i, im⟩ k.succ * coeff k.succ.val hS
        = ∑ s ∈ range m, coeff i (qS hE (s + 1).toPNat') * hK (s + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun s => coeff i (qS hE (s + 1).toPNat') * hK (s + 1))]
      refine sum_congr rfl fun k _ => ?_
      have := col hE sE im (s := k.val + 1) (Nat.succ_pos _) (by omega)
      rw [show k.succ = (⟨k.val + 1, by omega⟩ : Fin (m + 1)) from rfl, this, hS,
        PowerSeries.coeff_mk]
      rfl
    rw [h0, mul_one, tail] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [zero hB sB, zero hA sA, neg_inj, ← sum_range_add_sum_Ico _ nN,
    sum_eq_zero (s := Ico n N) fun s hs => ?_, add_zero]
  · exact sum_congr rfl fun s _ => by rw [logs]
  · rw [mem_Ico] at hs
    have z : dS (s + 1).toPNat' (uS hA) = 0 :=
      dS_uS_eq_zero hA (show span A ≤ ((s + 1).toPNat' : ℕ) by
        change span A ≤ s + 1
        omega)
    rw [logs, qS, z, zero_mul, map_zero, zero_mul]

/-- The cap comparison `P, Z^*` of span `t + c`. -/
theorem capPair (D : Layers.CapData F G P Zs N t c) : Coequal P Zs (t + c) := by
  have h := (cap_input D).1.turn
  have e : rotate (rotate Zs) = Zs := rotate_rotate
  rwa [e] at h

/-- The hypotheses of `subsec:cap-read` on the two words and the cap pieces. -/
structure CapSetting (F G P Zs : Diagram) (N t c b d a : ℕ) (f : ℕ → ZMod b → HField) : Prop
    where
  cap : Layers.CapData F G P Zs N t c
  cb : c < b
  bt : b ≤ t
  dvd_t : b ∣ t
  grades : ∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - c + b →
    SkewExistenceAyb.ent cap.pair.xM i j = 0
  below : ∀ i j, i + j < N - c → SkewExistenceAyb.ent cap.pair.xM i j = 0
  lists : CapLists cap.pair t b c d a f

/-- **The paired units of the cap and of the word agree through `b - 1`**
(`eq:cap-compensator`, `eq:cap-amplitude`). -/
theorem CapSetting.units (S : CapSetting F G P Zs N t c b d a f) :
    Agree (b - 1) (wS S.cap.left) (wS S.cap.pair.left) := by
  have D := S.cap
  have room := S.cap.room
  have cb := S.cb
  have bt := S.bt
  obtain ⟨-, α, α0, -, -, -, main⟩ := cap_input S.cap
  obtain ⟨units, row⟩ := main fun u hu => S.below t u (by omega)
  set R := uS (isConnectedSkew_rotate S.cap.right) * (uS S.cap.left)⁻¹ with hR
  have c0 : PowerSeries.constantCoeff (wS S.cap.pair.left) ≠ 0 := constantCoeff_wS _
  have ratio : ∀ k < b,
      coeff k (wS S.cap.left * (wS S.cap.pair.left)⁻¹) = coeff k (1 : PowerSeries HField) := by
    intro k hk
    rw [units k (by omega), PowerSeries.coeff_one]
    split_ifs with k0
    · subst k0
      rw [hR, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
    · have z := row k (by omega)
      rw [S.grades t (N - (t + c) + k) (by omega) (by omega) (by omega) (by omega)] at z
      exact (mul_eq_zero.1 z.symm).resolve_left α0
  intro k hk
  have A : Agree (b - 1) (wS S.cap.left * (wS S.cap.pair.left)⁻¹) 1 :=
    fun j hj => ratio j (by omega)
  have := (A.mul (g := wS S.cap.pair.left) (g' := wS S.cap.pair.left) (fun _ _ => rfl)) k hk
  rwa [mul_assoc, PowerSeries.inv_mul_cancel _ c0, mul_one, one_mul] at this

/-- **The cap restriction on the rows below `t`**: through cost `b - 1` the entries of the cap
comparison are those of the words, the position `v` being reached from the row `i`. -/
theorem CapSetting.restrict (S : CapSetting F G P Zs N t c b d a f) (i0 : 0 < i) (it : i < t) :
    ∀ v ≤ t + c, i + (c - a) < v + b →
      SkewExistenceAyb.ent (capPair S.cap).xM i (t + c - v)
        = SkewExistenceAyb.ent S.cap.pair.turn.xM i (N - v) := by
  have room := S.cap.room
  have cb := S.cb
  have bt := S.bt
  have a0 := S.lists.pos
  have ac := S.lists.le
  set Q := capPair S.cap with hQ
  set h' := S.cap.pair.turn with hh
  have far : ∀ v, i + (c - a) < v → v ≤ N → SkewExistenceAyb.ent h'.xM i (N - v) = 0 := by
    intro v hv vN
    have := S.lists.reach i (v - i) i0 (by omega) (by omega) (by omega)
    rwa [show i + (v - i) = v by omega] at this
  have eqs : ∀ ℓ ≤ t + c,
      ∑ v ∈ Ico ℓ (t + c + 1), SkewExistenceAyb.ent Q.xM i (t + c - v)
          * coeff (v - ℓ) (wS S.cap.left)
        = ∑ v ∈ Ico ℓ (t + c + 1), SkewExistenceAyb.ent h'.xM i (N - v)
          * coeff (v - ℓ) (wS S.cap.pair.left) := by
    intro ℓ hℓ
    have left := row_sum Q (i := i) (ℓ := ℓ) (by omega) hℓ
    have right := row_sum h' (i := i) (ℓ := ℓ) (by omega) (by omega)
    have P1 : ∀ k < t, uA Q.left k = uA h'.left k := fun k hk =>
      (Caps.uA_agree h'.left Q.left S.cap.capF hk).symm
    have Z1 : ∀ k < t, uA Q.right k = uA h'.right k := fun k hk =>
      (Caps.uA_agree h'.right Q.right S.cap.capGs hk).symm
    rw [qM_agree Q.left h'.left Q.span_left h'.span_left (by omega) P1 it (by omega) hℓ,
      qM_agree Q.right h'.right Q.span_right h'.span_right (by omega) Z1 it (by omega) hℓ,
      left] at right
    refine right.trans ?_
    rw [← sum_Ico_consecutive _ (show ℓ ≤ t + c + 1 by omega) (show t + c + 1 ≤ N + 1 by omega),
      sum_eq_zero (s := Ico (t + c + 1) (N + 1)) fun v hv => ?_, add_zero]
    rw [mem_Ico] at hv
    rw [far v (by omega) (by omega), zero_mul]
  have units := S.units
  suffices ∀ k v, t + c - v = k → v ≤ t + c → i + (c - a) < v + b →
      SkewExistenceAyb.ent Q.xM i (t + c - v) = SkewExistenceAyb.ent h'.xM i (N - v) from
    fun v vn hv => this _ v rfl vn hv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk vn hv
    have e := eqs v vn
    have split : ∀ g : ℕ → HField,
        ∑ u ∈ Ico v (t + c + 1), g u = g v + ∑ u ∈ Ico (v + 1) (t + c + 1), g u :=
      fun g => sum_eq_sum_Ico_succ_bot (by omega) g
    rw [split (fun u => SkewExistenceAyb.ent Q.xM i (t + c - u)
        * coeff (u - v) (wS S.cap.left)),
      split (fun u => SkewExistenceAyb.ent h'.xM i (N - u) * coeff (u - v) (wS S.cap.pair.left)),
      Nat.sub_self] at e
    have w0 : ∀ {E : Diagram} (hE : IsConnectedSkew E), coeff 0 (wS hE) = 1 := fun hE => by
      rw [coeff_wS]
      simp [pairedW, uA_zero]
    rw [w0, w0, mul_one, mul_one] at e
    have tail : ∑ u ∈ Ico (v + 1) (t + c + 1), SkewExistenceAyb.ent Q.xM i (t + c - u)
          * coeff (u - v) (wS S.cap.left)
        = ∑ u ∈ Ico (v + 1) (t + c + 1), SkewExistenceAyb.ent h'.xM i (N - u)
          * coeff (u - v) (wS S.cap.pair.left) := by
      refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      rw [ih (t + c - u) (by omega) u rfl (by omega) (by omega)]
      by_cases hu' : i + (c - a) < u
      · rw [far u hu' (by omega), zero_mul, zero_mul]
      · rw [units (u - v) (by omega)]
    rw [tail] at e
    exact add_right_cancel e

/-- **The lists on every row of the cap comparison**: `[X]_{i,i+η-v} = f_v(i)` in the cap, at
positive exponent pairs, off the simultaneous `b`-pairs at `v = b - a`. -/
theorem CapSetting.cap_lists (S : CapSetting F G P Zs N t c b d a f) {v : ℕ} (vb : v < b)
    (i0 : 0 < i) (it : i ≤ t + c) (low : v ≤ c - a + i) (high : i + (c - a) < t + c + v)
    (om : ¬(v = b - a ∧ b ∣ i)) :
    SkewExistenceAyb.ent (capPair S.cap).xM i (t + c - (i + (c - a) - v)) = f v i := by
  have room := S.cap.room
  have cb := S.cb
  have bt := S.bt
  have a0 := S.lists.pos
  have ac := S.lists.le
  have t2 := S.lists.room
  have first : ∀ i, 0 < i → i < t → v ≤ c - a + i → i + (c - a) ≤ t + c + v →
      ¬(v = b - a ∧ b ∣ i) →
      SkewExistenceAyb.ent (capPair S.cap).xM i (t + c - (i + (c - a) - v)) = f v i := by
    intro i i0 it low high om
    rw [S.restrict i0 it _ (by omega) (by omega)]
    exact S.lists.lists v vb i i0 (by omega) low (by omega) om (by omega)
  rcases lt_or_ge i t with c1 | c1
  · exact first i i0 c1 low high.le om
  -- the skew mate
  set m := t + a + v - i with hm
  have key := first m (by omega) (by omega) (by omega) (by omega) (fun h => om ⟨h.1, by
    have e : m + i = t + b := by have := h.1; omega
    have h1 : b ∣ m + i := e ▸ Nat.dvd_add S.dvd_t dvd_rfl
    exact (Nat.dvd_add_right h.2).1 h1⟩)
  rw [show t + c - (m + (c - a) - v) = i by omega] at key
  rw [Coequal.ent_skew, show t + c - (i + (c - a) - v) = m by omega, key]
  have tb : (t : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.dvd_t
  have e : (m : ZMod b) = a + v - i := by
    rw [hm, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, tb, zero_add]
  rw [e, S.lists.reflect v vb, neg_neg]

/-- **No entry of the cap comparison has reach above `η`.** -/
theorem CapSetting.cap_reach (S : CapSetting F G P Zs N t c b d a f) :
    (capPair S.cap).ReachLE (c - a) := by
  have room := S.cap.room
  have cb := S.cb
  have bt := S.bt
  have a0 := S.lists.pos
  have ac := S.lists.le
  set Q := capPair S.cap with hQ
  have first : ∀ i T, 0 < i → i < t → c - a < T → i + T < t + c →
      SkewExistenceAyb.ent Q.xM i (t + c - (i + T)) = 0 := by
    intro i T i0 it hT top
    rw [S.restrict i0 it _ (by omega) (by omega)]
    exact S.lists.reach i T i0 (by omega) hT (by omega)
  intro i j hi hj hij
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [Q.ent_xM, ent_cM_row_zero, ent_cM_row_zero, sub_zero]
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · rw [Q.ent_xM, ent_cM_col_zero, ent_cM_col_zero, sub_zero]
  obtain ⟨T, hT⟩ : ∃ T, i + T = t + c - j := ⟨t + c - j - i, by omega⟩
  have Tη : c - a < T := by omega
  rw [show j = t + c - (i + T) by omega]
  rcases lt_or_ge i t with c1 | c1
  · exact first i T i0 c1 Tη (by omega)
  have := first (t + c - (i + T)) T (by omega) (by omega) Tη (by omega)
  rw [show t + c - (t + c - (i + T) + T) = i by omega] at this
  rw [Q.ent_skew, this, neg_zero]

end SkewExistenceAyb.Induction.CapRead
