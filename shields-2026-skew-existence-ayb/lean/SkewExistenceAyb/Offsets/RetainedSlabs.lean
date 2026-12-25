/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LeafTerm.LeafClose

/-!
# Retained upper entries at natural heads

The low descent of `lem:two-offsets` discards leaf closings and, on turning, leaf openings.
For the induction we complete these *unused* sites by a free reference, without asserting that
this completion is the original word entry. The high arms either avoid the completed sites or
meet them with coefficient zero.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Induction
  SkewExistenceAyb.LeafArms SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words Finset

variable {N b c Q H d : ℕ}
variable {A : Diagram}

/-- A closing on the grid with a nonzero leaf extreme at that column. -/
private def leafEnd (C : ℕ → ℕ → HField) (b c T y : ℕ) : Prop :=
  (y : ZMod b) + T = c ∧ b + c ≤ y + T ∧ C (b + c) (y + T - (b + c)) ≠ 0

/-- An opening on the grid with a nonzero leaf extreme at that row. -/
private def leafStart (C : ℕ → ℕ → HField) (b c y : ℕ) : Prop :=
  (y : ZMod b) = 0 ∧ C (b + c) y ≠ 0

private theorem leafEnd_iff_not_free {C : ℕ → ℕ → HField} {T y : ℕ}
    (axis : C (b + c) 0 = 0) (Tc : T ≤ c) :
    leafEnd C b c T y ↔ ¬ ClosesNoLeaf b c C T y := by
  rw [ClosesNoLeaf, Classical.not_imp, show y - (b + c - T) = y + T - (b + c) by omega]
  unfold leafEnd
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨r, hn⟩ => ⟨r, by
    by_contra! ht
    exact hn ((congrArg (C (b + c)) (Nat.sub_eq_zero_of_le ht.le)).trans axis), hn⟩⟩

/-- Complete the discarded sites for the induction with the values of a free head.
The matrix of the word is unchanged at all retained sites. -/
private noncomputable def retainedCompletion (b c Q : ℕ) (C D : ℕ → ℕ → HField) (T y : ℕ) :
    HField := by
  classical
  exact if T ≤ c then
    if leafEnd C b c T y then
      if leafStart C b c y then 0 else C T (Q + c - T)
    else if leafStart C b c y then D T (Q + c - T) else C T y
  else C T y

private theorem completion_high {C D : ℕ → ℕ → HField} {T y : ℕ} (ht : c < T) :
    retainedCompletion b c Q C D T y = C T y := by
  simp [retainedCompletion, not_le.mpr ht]

private theorem completion_free {C D : ℕ → ℕ → HField} {T y : ℕ}
    (op : ¬ leafStart C b c y) (cl : ¬ leafEnd C b c T y) :
    retainedCompletion b c Q C D T y = C T y := by
  simp [retainedCompletion, op, cl]

variable [NeZero b]

omit [NeZero b] in
private theorem completion_axis {C D : ℕ → ℕ → HField} {T y : ℕ} (cp : 0 < c) (T0 : 0 < T)
    (axis : C (b + c) 0 = 0) (le : y + T ≤ b) :
    retainedCompletion b c Q C D T y = C T y := by
  apply completion_free
  · rintro ⟨eq, ne⟩
    have nz : y ≠ 0 := fun e => ne (e ▸ axis)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
    omega
  · exact fun h => by have := h.2.1; omega

private theorem entry_axis (hA : IsConnectedSkew A) (hN : span A = N) (T : ℕ) :
    entryAt hA hN T 0 = 0 := by
  unfold entryAt
  split_ifs
  · exact ent_cM_row_zero hA hN _
  · rfl

private theorem leafEnd_head (hA : IsConnectedSkew A) (hN : span A = N)
    (head : NaturalHead A N Q c b) (Q0 : 0 < Q) (fit : Q + c ≤ N)
    {T y : ℕ} (hy : y + T = Q + c) : ¬ leafEnd (entryAt hA hN) b c T y := by
  rintro ⟨-, le, ne⟩
  rw [hy, show Q + c - (b + c) = Q - b by omega, entryAt_eq hA hN (by omega)] at ne
  exact ne (cM_eq_zero_of_cut hA hN ⟨by omega, head.cut_before⟩ (by
    have := NeZero.ne b
    omega) (by omega) (by omega))

private theorem completion_low_reloc (hA : IsConnectedSkew A) (hN : span A = N)
    (head : NaturalHead A N Q c b) (head' : NaturalHead (rotate A) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (cb : c < b) (room : 2 * Q + 3 * b + c ≤ N)
    (nphase : (N : ZMod b) = c) (D : ℕ → ℕ → HField) {T : ℕ} (T0 : 0 < T) (Tc : T ≤ c) :
    PrivReloc N b c (retainedCompletion b c Q (entryAt hA hN) D) T := by
  intro z hz zp
  have Q0 : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have zb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have z0 : 0 < z := Nat.pos_of_ne_zero fun e => zp (by rw [e, Nat.cast_zero])
  by_cases low : z < b
  · have cl : ¬ leafEnd (entryAt hA hN) b c T z := fun he => by have := he.2.1; omega
    have qz : ((Q + z : ℕ) : ZMod b) = z := by rw [Nat.cast_add, Q0, zero_add]
    have cl' : ¬ leafEnd (entryAt hA hN) b c T (Q + z) := by
      intro he
      have hc := he.1
      rw [qz, ← Nat.cast_add] at hc
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
      rw [Nat.mod_eq_of_lt cb] at hm
      have e : z + T = c := by
        by_cases lt : z + T < b
        · rwa [Nat.mod_eq_of_lt lt] at hm
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
          omega
      exact leafEnd_head hA hN head (by omega) (by omega) (by omega) he
    refine ⟨Q + z, ⟨by omega, by omega⟩, qz, ?_⟩
    rw [completion_free (fun e => zp (qz ▸ e.1)) cl', completion_free (fun e => zp e.1) cl,
      entryAt_eq hA hN (by omega), entryAt_eq hA hN (by omega)]
    exact (relocate_open_all hA hN head bQ cb (by omega) z0 low (by omega)).symm
  by_cases inside : z + T + b ≤ N
  · exact ⟨z, ⟨by omega, inside⟩, rfl, rfl⟩
  have zQ : Q ≤ z := by omega
  have eq : ((z - Q : ℕ) : ZMod b) = z := by rw [Nat.cast_sub zQ, Q0, sub_zero]
  have cl : ∀ w : ℕ, (w : ZMod b) = z → ¬ leafEnd (entryAt hA hN) b c T w := by
    intro w we he
    have j := he.1
    rw [we] at j
    have zero : ((N - (z + T) : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, nphase, j, sub_self]
    have := Nat.le_of_dvd (by omega : 0 < N - (z + T))
      ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    omega
  refine ⟨z - Q, ⟨by omega, by omega⟩, eq, ?_⟩
  rw [completion_free (fun e => zp (eq ▸ e.1)) (cl _ eq),
    completion_free (fun e => zp e.1) (cl _ rfl), entryAt_eq hA hN (by omega),
    entryAt_eq hA hN (by omega)]
  exact (relocate_close_all hA hN head' bQ cb (by omega) (by omega) zQ (by omega)).symm

private theorem completion_ident {F : ℕ → ZMod b → HField}
    {C D : ℕ → ℕ → HField} {h T : ℕ} (h0 : 0 < h) (hb : h < b) (hc : c ≤ h)
    (cp : 0 < c) (axis : C (b + c) 0 = 0) (Tc : T ≤ c) (T0 : 0 < T)
    (refl : ∀ u < b, ∀ z : ZMod b, F u ((u : ZMod b) - (h - c : ℕ) - z) = -F u z)
    (ident : PairIdentFree b F N h c C T) :
    PairIdentFree b F N h c (retainedCompletion b c Q C D) T := by
  intro y y' wy wy' yy free free' r priv grid
  let E := retainedCompletion b c Q C D
  have far : ∀ z, E (b + c) z = C (b + c) z :=
    fun z => completion_high (by have := NeZero.ne b; omega)
  have f : ClosesNoLeaf b c C T y := fun p => (far _).symm.trans (free p)
  have f' : ClosesNoLeaf b c C T y' := fun p => (far _).symm.trans (free' p)
  have ed : ∀ z, z = y ∨ z = y' → InWindow N b T z ∧ (z : ZMod b) = y ∧
      ¬ leafEnd C b c T z := by
    rintro z (rfl | rfl)
    · exact ⟨wy, rfl, fun e => (leafEnd_iff_not_free axis Tc).1 e f⟩
    · exact ⟨wy', yy.symm, fun e => (leafEnd_iff_not_free axis Tc).1 e f'⟩
  let s := shift h r
  let t := ((h : ℤ) + s).toNat
  have slo : -(h : ℤ) < s := by dsimp [s, shift]; omega
  have thi : (h : ℤ) + s ≤ b := by
    have := ZMod.val_lt (r + ((h - 1 : ℕ) : ZMod b))
    dsimp [s, shift]
    omega
  have ht : (t : ℤ) = (h : ℤ) + s := by dsimp [t]; omega
  have htZ : (t : ZMod b) = h + r := by
    have eq := congrArg (Int.cast : ℤ → ZMod b) ht
    push_cast at eq
    rwa [cast_shift h0] at eq
  have second_cast : ∀ z, InWindow N b T z →
      (((z : ℤ) + s).toNat : ZMod b) = (z : ZMod b) + r := by
    intro z wz
    have hz := wz.1
    have eq := congrArg (Int.cast : ℤ → ZMod b)
      (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ z + s))
    push_cast at eq
    rwa [cast_shift h0] at eq
  have second_eq : ∀ z, z = y ∨ z = y' → (y : ZMod b) + T = c →
      E (T + (h - c)) ((z : ℤ) + s).toNat = C (T + (h - c)) ((z : ℤ) + s).toNat := by
    intro z hz yc
    let u := h - c
    change E (T + u) _ = C (T + u) _
    obtain ⟨wz, zy, nz⟩ := ed z hz
    by_cases big : c < T + u
    · exact completion_high big
    apply completion_free
    · rintro ⟨e, -⟩
      exact priv (by rwa [second_cast z wz, zy] at e)
    · intro e
      have ec := e.1
      rw [second_cast z wz, zy, Nat.cast_add] at ec
      have ec' : (y : ZMod b) + T + r + u = c := by linear_combination ec
      have ru : r + (u : ZMod b) = 0 := by linear_combination ec' - yc
      have tr : (t : ZMod b) = c := by
        dsimp [u] at ru
        rw [Nat.cast_sub hc] at ru
        rw [htZ]
        linear_combination ru
      have t_eq : t = c := by
        have tv := congrArg ZMod.val tr
        have tb : t ≤ b := by omega
        rcases tb.eq_or_lt with e' | lt
        · rw [e', ZMod.natCast_self, ZMod.val_zero,
            ZMod.val_natCast_of_lt (by omega : c < b)] at tv
          omega
        · rwa [ZMod.val_natCast_of_lt lt, ZMod.val_natCast_of_lt (by omega : c < b)] at tv
      have wz1 := wz.1
      have iz : ((z : ℤ) + s).toNat + (T + u) = z + T := by dsimp [u]; omega
      refine nz ⟨by rwa [zy], ?_, ?_⟩
      · simpa only [iz] using e.2.1
      · simpa only [iz] using e.2.2
  have g : (y : ZMod b) + T = c → ∀ v : ℕ, v = y ∨ v = y' →
      C (T + (h - c)) ((v : ℤ) + s).toNat = gridFix C T (h - c) t := by
    intro yc v hv
    have old := grid yc v hv
    change E (T + (h - c)) ((v : ℤ) + s).toNat = gridFix E T (h - c) t at old
    rw [second_eq v hv yc] at old
    unfold gridFix at old ⊢
    split_ifs at old ⊢ with fit
    · have eq : E (T + (h - c)) (t - T - (h - c)) = C (T + (h - c)) (t - T - (h - c)) :=
        completion_axis cp (by omega) axis (by omega)
      exact old.trans eq
    · exact old
  have raw := ident y y' wy wy' yy f f' r priv g
  refine (Finset.sum_congr rfl fun u hu => ?_).trans raw
  have ub := Finset.mem_range.mp hu
  have first : ∀ z, z = y ∨ z = y' →
      (F u ((y : ZMod b) + r) - F u (r + u)) * E (T + u) (z - u) =
        (F u ((y : ZMod b) + r) - F u (r + u)) * C (T + u) (z - u) := by
    intro z hz
    obtain ⟨wz, zy, cl⟩ := ed z hz
    have wz1 := wz.1
    by_cases op : (z : ZMod b) = u
    · rw [← zy, op, add_comm (u : ZMod b), sub_self, zero_mul, zero_mul]
    congr 1
    apply completion_free
    · rintro ⟨e, -⟩
      rw [Nat.cast_sub (by omega), sub_eq_zero] at e
      exact op e
    · rintro ⟨phase, le, ne⟩
      have iz : z - u + (T + u) = z + T := by omega
      rw [iz] at le ne
      rw [Nat.cast_sub (by omega), Nat.cast_add] at phase
      exact cl ⟨by linear_combination phase, le, ne⟩
  have second : ∀ z, z = y ∨ z = y' →
      (F u ((y : ZMod b) + T - h + u) + F u (r + u)) * E (T + u) ((z : ℤ) + s).toNat =
        (F u ((y : ZMod b) + T - h + u) + F u (r + u)) * C (T + u) ((z : ℤ) + s).toNat := by
    intro z hz
    obtain ⟨wz, zy, -⟩ := ed z hz
    by_cases cl : leafEnd C b c (T + u) ((z : ℤ) + s).toNat
    · have ec := cl.1
      rw [second_cast z wz, zy, Nat.cast_add] at ec
      have reflarg : (y : ZMod b) + T - h + u = (u : ZMod b) - (h - c : ℕ) - (r + u) := by
        rw [Nat.cast_sub hc]
        linear_combination ec
      rw [reflarg, refl u ub, neg_add_cancel, zero_mul, zero_mul]
    · congr 1
      apply completion_free _ cl
      rintro ⟨e, -⟩
      exact priv (by rwa [second_cast z wz, zy] at e)
  simp only [mul_sub]
  change _ * E _ _ - _ * E _ _ + (_ * E _ _ - _ * E _ _) = _
  rw [first y (Or.inl rfl), first y' (Or.inr rfl), second y (Or.inl rfl), second y' (Or.inr rfl)]

omit [NeZero b] in
private theorem completion_turn {C D : ℕ → ℕ → HField}
    (pad : ∀ T y, N < y + T → C T y = 0)
    (pad' : ∀ T y, N < y + T → D T y = 0)
    (turn : ∀ T y, y + T ≤ N → D T y = C T (N - y - T))
    (phase : (N : ZMod b) = c) {T y : ℕ} (fit : y + T ≤ N) :
    retainedCompletion b c Q D C T y = retainedCompletion b c Q C D T (N - y - T) := by
  let z := N - y - T
  have zN : z + T ≤ N := by dsimp [z]; omega
  have zc : (z : ZMod b) = (c : ZMod b) - y - T := by
    dsimp [z]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), phase]
  have turn' : ∀ k x, x + k ≤ N → C k x = D k (N - x - k) := by
    intro k x xN
    rw [turn k _ (by omega), show N - (N - x - k) - k = x by omega]
  have flip : ∀ {C₁ C₂ : ℕ → ℕ → HField} {x v : ℕ}, x + T + v = N →
      ((v : ZMod b) = (c : ZMod b) - x - T) →
      (∀ k j, j + k ≤ N → C₁ k j = C₂ k (N - j - k)) →
      (∀ k j, N < j + k → C₁ k j = 0) →
      (leafStart C₁ b c x ↔ leafEnd C₂ b c T v) := by
    intro C₁ C₂ x v xv cv tr pd
    constructor
    · rintro ⟨px, ne⟩
      have fit' : x + (b + c) ≤ N := by
        by_contra! e
        exact ne (pd _ _ e)
      refine ⟨by linear_combination cv - px, by omega, ?_⟩
      simpa only [tr _ _ fit', show N - x - (b + c) = v + T - (b + c) by omega] using ne
    · rintro ⟨pv, le, ne⟩
      refine ⟨by linear_combination cv - pv, ?_⟩
      rwa [tr _ _ (by omega), show N - x - (b + c) = v + T - (b + c) by omega]
  have op := flip (C₁ := D) (C₂ := C) (x := y) (v := z) (by dsimp [z]; omega) zc turn pad'
  have cl := flip (C₁ := C) (C₂ := D) (x := z) (v := y) (by dsimp [z]; omega)
    (by linear_combination zc) turn' pad
  change retainedCompletion b c Q D C T y = retainedCompletion b c Q C D T z
  by_cases hT : T ≤ c
  · by_cases p : leafStart D b c y <;> by_cases q : leafEnd D b c T y <;>
      simp [retainedCompletion, hT, p, q, ← op, cl, z, turn T y fit]
  · simpa [retainedCompletion, hT, z] using turn T y fit

private theorem completion_zero {D : ℕ → ℕ → HField}
    (hA : IsConnectedSkew A) (hN : span A = N) (head : NaturalHead A N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (cb : c < b) (room : 2 * Q + 3 * b + c ≤ N)
    (zero : PairZero N b c (entryAt hA hN)) :
    PairZero N b c (retainedCompletion b c Q (entryAt hA hN) D) := by
  intro T t t0 tb tT
  by_cases big : c < T
  · obtain ⟨z, zN, zc, zv⟩ := zero T t t0 tb tT
    exact ⟨z, zN, zc, (completion_high big).trans zv⟩
  let q := ((t : ZMod b) - T).val
  let z := Q - b + q
  have qb : q < b := ZMod.val_lt _
  have qc : (q : ZMod b) = (t : ZMod b) - T := ZMod.natCast_zmod_val _
  have Qb : ((Q - b : ℕ) : ZMod b) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
  have zc : (z : ZMod b) = (t : ZMod b) - T := by rw [show z = Q - b + q from rfl, Nat.cast_add,
    Qb, zero_add, qc]
  have tT' : (t : ZMod b) ≠ T := fun e => by
    have e' := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e'
    omega
  have endc : (t : ZMod b) ≠ c := fun e => by
    have e' := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cb] at e'
    omega
  have period : b ≤ q + T := by
    have e : ((q + T - t : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, qc]
      ring
    have := Nat.le_of_dvd (by omega : 0 < q + T - t) ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  refine ⟨z, by dsimp [z]; omega, zc, ?_⟩
  rw [completion_free (fun e => tT' (sub_eq_zero.1 (zc.symm.trans e.1))) (fun e => endc (by
    have h := e.1
    rw [zc, sub_add_cancel] at h
    exact h)), entryAt_eq hA hN (by dsimp [z]; omega)]
  exact cM_eq_zero_of_cut hA hN ⟨by omega, head.cut_before⟩ (by dsimp [z]; omega)
    (by dsimp [z]; omega) (by dsimp [z]; omega)

private theorem completion_mixed (hA : IsConnectedSkew A) (hN : span A = N)
    (head : NaturalHead A N Q c b) (bQ : b ≤ Q) (dvd : b ∣ Q)
    (room : 2 * Q + 3 * b + c ≤ N) {D : ℕ → ℕ → HField} (hdb : d ∣ b)
    {T : ℕ} (Tc : T ≤ c) :
    let E := retainedCompletion b c Q (entryAt hA hN) D
    (∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → ClosesNoLeaf b c E T y →
      ClosesNoLeaf b c E T y' → E T y = E T y') →
    ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E T y = E T y' := by
  dsimp only
  intro free y y' wy wy' yy yp ycl
  let C := entryAt hA hN
  let E := retainedCompletion b c Q C D
  let w := Q + c - T
  have ww : InWindow N b T w := ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
  have qw : (w : ZMod b) = (c : ZMod b) - T := by
    dsimp [w]
    rw [Nat.cast_sub (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 dvd, zero_add]
  have yb : (y : ZMod b) ≠ 0 := fun e => yp (by
    have h := congrArg (ZMod.castHom hdb (ZMod d)) e
    rwa [map_natCast, map_zero] at h)
  have wf : ¬ leafEnd C b c T w :=
    leafEnd_head hA hN head (by have := NeZero.ne b; omega) (by omega) (by dsimp [w]; omega)
  have rep : ∀ z : ℕ, InWindow N b T z → (z : ZMod b) = y →
      ∃ v : ℕ, InWindow N b T v ∧ (v : ZMod b) = y ∧ ClosesNoLeaf b c E T v ∧ E T z = E T v := by
    intro z wz zy
    have fr : ∀ v, ¬leafEnd C b c T v → ClosesNoLeaf b c E T v := by
      intro v no
      have raw := not_not.mp ((leafEnd_iff_not_free (entry_axis hA hN _) Tc).not.1 no)
      intro p
      exact (completion_high (by have := NeZero.ne b; omega)).trans (raw p)
    by_cases cl : leafEnd C b c T z
    · have wr : (w : ZMod b) = y := by
        have eq := cl.1
        rw [qw, ← zy]
        linear_combination -eq
      have op : ¬ leafStart C b c z := fun e => yb (zy ▸ e.1)
      have op' : ¬ leafStart C b c w := fun e => yb (wr ▸ e.1)
      refine ⟨w, ww, wr, fr w wf, ?_⟩
      change retainedCompletion b c Q C D T z = retainedCompletion b c Q C D T w
      simp [retainedCompletion, Tc, cl, op, op', wf, w]
    · exact ⟨z, wz, zy, fr z cl, rfl⟩
  obtain ⟨v, wv, vy, fv, ev⟩ := rep y wy rfl
  obtain ⟨v', wv', vy', fv', ev'⟩ := rep y' wy' yy.symm
  have vd := congrArg (ZMod.castHom hdb (ZMod d)) vy
  simp only [map_natCast] at vd
  exact ev.trans
    ((free v v' wv wv' (vy.trans vy'.symm) (by rwa [vd]) (by rwa [vd]) fv fv').trans ev'.symm)

omit [NeZero b] in
private theorem finish_comparison (hdb : d ∣ b) (phase : (N : ZMod d) = c)
    {E E' : ℕ → ℕ → HField} {T : ℕ}
    (turn : ∀ y, y + T ≤ N → E' T y = E T (N - y - T))
    (two : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T ≠ c → E T y = E T y')
    (mixed : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E T y = E T y')
    (mixed' : ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      (y : ZMod d) ≠ 0 → (y : ZMod d) + T = c → E' T y = E' T y') :
    PairCompared hdb N c E T := by
  intro y y' wy wy' e off
  by_cases py : (y : ZMod d) = 0
  swap
  · by_cases pe : (y : ZMod d) + T = c
    · exact mixed y y' wy wy' e py pe
    · exact two y y' wy wy' e py pe
  have pe := off.resolve_left (not_not_intro py)
  let z := N - y - T
  let z' := N - y' - T
  obtain ⟨hy, hy'⟩ := wy
  obtain ⟨hyy, hyy'⟩ := wy'
  have ze : (z : ZMod d) = c - y - T := by
    dsimp [z]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), phase]
  have same : (z : ZMod b) = z' := by
    dsimp [z, z']
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), e]
  have h := mixed' z z' ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
    ⟨by dsimp [z']; omega, by dsimp [z']; omega⟩ same
    (fun hz => pe (by linear_combination ze - hz)) (by rw [ze, py]; ring)
  rw [turn z (by dsimp [z]; omega), turn z' (by dsimp [z']; omega),
    show N - z - T = y by dsimp [z]; omega, show N - z' - T = y' by dsimp [z']; omega] at h
  exact h

/-- The positive-reach descent of `lem:two-offsets` on short-item boards with natural heads.
The low leaf-border sites are completed by reference values, not compared as word entries. -/
private theorem natural_completion_compared {F G : Diagram} [NeZero d] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (growth : OffsetGrowth Fu H d b) :
    let C := entryAt h.left h.span_left
    let D := entryAt (isConnectedSkew_rotate h.left) h.span_leftT
    ∀ T, 0 < T → PairCompared S.dvd N c (retainedCompletion b c Q C D) T ∧
      PairCompared S.dvd N c (retainedCompletion b c Q D C) T := by
  let C := entryAt h.left h.span_left
  let D := entryAt (isConnectedSkew_rotate h.left) h.span_leftT
  let C₁ := retainedCompletion b c Q C D
  let D₁ := retainedCompletion b c Q D C
  change ∀ T, 0 < T → PairCompared S.dvd N c C₁ T ∧ PairCompared S.dvd N c D₁ T
  have hb0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd := Nat.le_of_dvd hb0 S.dvd
  have step := S.step
  have hc := S.width
  have cb : c < b := by omega
  have hb : H + c < b := by omega
  have h0 : 0 < H + c := by omega
  have hc' : c ≤ H + c := by omega
  have cN : c < N := by omega
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have phase' := congrArg (ZMod.castHom S.dvd (ZMod d)) phase
  simp only [map_natCast] at phase'
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  obtain ⟨B, L, B0⟩ := shorter_lists S
  have large := large_of_shortItems h.left h.span_left short
  obtain ⟨rel, rel', zrep, zrep', large', -, -⟩ := natural_data h S head head' bQ dvd room large
  obtain ⟨domain, domain'⟩ := natural_domains h S
  have van := fun T z (bT : b ≤ T) (zN : z + c < N) p =>
    natural_vanishing h S head head' bQ dvd room short growth (T := T) (z := z) bT zN p
  have above := natural_compared_growth h S head head' bQ dvd room large growth dvd_rfl
  have pad : ∀ T z, N < z + T → C T z = 0 := fun _ _ lt => ite_eq_right (not_le.mpr lt)
  have pad' : ∀ T z, N < z + T → D T z = 0 := fun _ _ lt => ite_eq_right (not_le.mpr lt)
  have turn : ∀ T y, y + T ≤ N → D₁ T y = C₁ T (N - y - T) :=
    fun T y fit =>
      completion_turn pad pad' (fun _ _ f => entryAt_turn h.left h.span_left _ _ f) phase fit
  have turn' : ∀ T y, y + T ≤ N → C₁ T y = D₁ T (N - y - T) := by
    intro T y fit
    rw [turn T _ (by omega), show N - (N - y - T) - T = y by omega]
  have low := fun T (T0 : 0 < T) (Tc : T ≤ c) =>
    completion_low_reloc h.left h.span_left head head' bQ dvd cb room phase D T0 Tc
  have low' := fun T (T0 : 0 < T) (Tc : T ≤ c) =>
    completion_low_reloc (isConnectedSkew_rotate h.left) h.span_leftT head' head'' bQ dvd cb room
      phase C T0 Tc
  have any : ∀ {E E' : ℕ → ℕ → HField} {T : ℕ}, 0 < T →
      PairReloc N b c E → (∀ T z, b + c < T → E T z = 0) →
      (c < T → PairCompared (dvd_refl b) N c E T) →
      (T ≤ c → PrivReloc N b c (retainedCompletion b c Q E E') T) →
      (T ≤ c → PairCompared S.dvd N c (retainedCompletion b c Q E E') T) →
      PrivCompared S.dvd N c (retainedCompletion b c Q E E') T := by
    intro E E' T T0 relE largeE a l cmp z z' zn zn' eq p off
    by_cases big : c < T
    · rw [completion_high big, completion_high big]
      exact compared_any (dvd_refl b) relE largeE big (OffGrid c T) (a big) zn zn' eq (Or.inl p)
    obtain ⟨w, ww, wz, e⟩ := l (by omega) z zn p
    obtain ⟨w', ww', wz', e'⟩ := l (by omega) z' zn' (by rwa [← eq])
    have wd := congrArg (ZMod.castHom S.dvd (ZMod d)) wz
    simp only [map_natCast] at wd
    exact e.symm.trans ((cmp (by omega) w w' ww ww' (by rw [wz, wz', eq]) (by rwa [wd])).trans e')
  have lift : ∀ {E E' : ℕ → ℕ → HField} {T : ℕ}, c < T → PairCompared (dvd_refl b) N c E T →
      PairCompared S.dvd N c (retainedCompletion b c Q E E') T := by
    intro E E' T big cmp y y' wy wy' eq off
    rw [completion_high big, completion_high big]
    refine cmp y y' wy wy' eq (off.imp (fun p e => p ?_) (fun p e => p ?_))
    · simpa using congrArg (ZMod.castHom S.dvd (ZMod d)) e
    · simpa only [map_add, map_natCast] using congrArg (ZMod.castHom S.dvd (ZMod d)) e
  have descend : ∀ n T, 0 < T → c + 1 - T = n →
      PairCompared S.dvd N c C₁ T ∧ PairCompared S.dvd N c D₁ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T T0 hn
      by_cases big : c < T
      · exact ⟨lift big (above T big).1, lift big (above T big).2⟩
      have Tc : T ≤ c := by omega
      have high : ∀ T', T < T' → PrivCompared S.dvd N c C₁ T' := fun T' lt =>
        any (by omega) rel large (fun big' => (above T' big').1) (low T' (by omega))
          (fun _ => (ih (c + 1 - T') (by omega) T' (by omega) rfl).1)
      have high' : ∀ T', T < T' → PrivCompared S.dvd N c D₁ T' := fun T' lt =>
        any (by omega) rel' large' (fun big' => (above T' big').2) (low' T' (by omega))
          (fun _ => (ih (c + 1 - T') (by omega) T' (by omega) rfl).2)
      have ident := identFree_low domain h0 hb hc cb hc' large
        (fun T z hT hz p => (van T z hT hz p).1) T0 Tc
      have idr := identFree_low domain' h0 hb hc cb hc' large'
        (fun T z hT hz p => (van T z hT hz p).2) T0 Tc
      have ident' : PairIdentFree b Fu N (H + c) c D T := by
        intro y y' wy wy' e f f' r p g
        have o := idr y y' wy wy' e f f' r p g
        rw [← neg_eq_zero, ← sum_neg_distrib] at o
        exact (sum_congr rfl fun _ _ => by ring).trans o
      have reflect : ∀ u < b, ∀ z : ZMod b,
          Fu u ((u : ZMod b) - (H + c - c : ℕ) - z) = -Fu u z := by
        simpa only [show H + c - c = H by omega] using S.reflect
      have id₁ : PairIdentFree b Fu N (H + c) c C₁ T :=
        completion_ident h0 hb hc' hc (entry_axis h.left h.span_left _) Tc T0 reflect ident
      have id₂ : PairIdentFree b Fu N (H + c) c D₁ T :=
        completion_ident h0 hb hc' hc (entry_axis (isConnectedSkew_rotate h.left) h.span_leftT _)
          Tc T0 reflect ident'
      have two := two_private_free L B0 cb hb hc' (fun T z big =>
        (completion_high (by omega)).trans (large T z big)) T0 (fun _ => low T T0 Tc) id₁ high
      have two' := two_private_free L B0 cb hb hc' (fun T z big =>
        (completion_high (by omega)).trans (large' T z big)) T0 (fun _ => low' T T0 Tc) id₂ high'
      have zero : PairZero N b c C₁ := completion_zero h.left h.span_left head bQ dvd cb room zrep
      have zero' : PairZero N b c D₁ :=
        completion_zero (isConnectedSkew_rotate h.left) h.span_leftT head' bQ dvd cb room zrep'
      have mix := completion_mixed h.left h.span_left head bQ dvd room S.dvd Tc
        (mixed_free L B0 cb hb hc' cN zero T0 id₁ (privTwo_of S.dvd (low T T0 Tc) two) high)
      have mix' := completion_mixed (isConnectedSkew_rotate h.left) h.span_leftT head' bQ dvd
        room S.dvd Tc
        (mixed_free L B0 cb hb hc' cN zero' T0 id₂ (privTwo_of S.dvd (low' T T0 Tc) two') high')
      exact ⟨finish_comparison S.dvd phase' (turn T) two mix mix',
        finish_comparison S.dvd phase' (turn' T) two' mix' mix⟩
  exact fun T T0 => descend _ T T0 rfl

/-- The positive-reach retained comparisons in `lem:two-offsets`, for natural heads and no
proper item wider than `b+c`. Below or at `c`, the closing must be free in each placement
and the opening must be free on turning. No hypothesis about the discarded entries is used. -/
theorem natural_retained_compared {F G : Diagram} [NeZero d] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (growth : OffsetGrowth Fu H d b) :
    let C := entryAt h.left h.span_left
    let D := entryAt (isConnectedSkew_rotate h.left) h.span_leftT
    ∀ T, 0 < T → ∀ y y' : ℕ, InWindow N b T y → InWindow N b T y' → (y : ZMod b) = y' →
      OffGrid c T (y : ZMod d) →
      (T ≤ c → ClosesNoLeaf b c C T y ∧ ClosesNoLeaf b c C T y' ∧
        ClosesNoLeaf b c D T (N - y - T) ∧ ClosesNoLeaf b c D T (N - y' - T)) →
      C T y = C T y' := by
  dsimp only
  intro T T0 y y' wy wy' eq off free
  let C := entryAt h.left h.span_left
  let D := entryAt (isConnectedSkew_rotate h.left) h.span_leftT
  let E := retainedCompletion b c Q C D
  have a : E T y = E T y' :=
    (natural_completion_compared h S head head' bQ dvd room short growth T T0).1 y y' wy wy' eq off
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have actual : ∀ z : ℕ, InWindow N b T z →
      (T ≤ c → ClosesNoLeaf b c C T z ∧ ClosesNoLeaf b c D T (N - z - T)) → E T z = C T z := by
    intro z wz f
    by_cases ht : c < T
    · exact completion_high ht
    have Tc : T ≤ c := by omega
    have zN := wz.2
    obtain ⟨c₁, c₂⟩ := f Tc
    apply completion_free
    · rintro ⟨op, nz⟩
      have fit : z + (b + c) ≤ N := by
        by_contra! e
        exact nz (ite_eq_right (not_le.mpr e))
      have turn := entryAt_turn h.left h.span_left (isConnectedSkew_rotate h.left) h.span_leftT
        (T := b + c) (y := N - z - (b + c)) (by omega)
      have nz' : D (b + c) (N - z - (b + c)) ≠ 0 := by
        rw [show D (b + c) (N - z - (b + c)) = C (b + c) (N - (N - z - (b + c)) - (b + c))
          from turn, show N - (N - z - (b + c)) - (b + c) = z by omega]
        exact nz
      have resid : ((N - z - T : ℕ) : ZMod b) + T = c := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), phase, op]
        ring
      exact nz' (by simpa only [show N - z - T - (b + c - T) = N - z - (b + c) by omega]
        using (c₂ resid))
    · exact fun e => (leafEnd_iff_not_free (entry_axis h.left h.span_left _) Tc).1 e c₁
  exact (actual y wy (fun hc => ⟨(free hc).1, (free hc).2.2.1⟩)).symm.trans
    (a.trans (actual y' wy' fun hc => ⟨(free hc).2.1, (free hc).2.2.2⟩))

/-- The natural reference column is free: a putative leaf extreme crosses the cut before `Q`. -/
theorem natural_reference_free (hA : IsConnectedSkew A) (hN : span A = N)
    (head : NaturalHead A N Q c b) (Q0 : 0 < Q) (fit : Q + c ≤ N)
    {T y : ℕ} (Tc : T ≤ c) (end_eq : y + T = Q + c) :
    ClosesNoLeaf b c (entryAt hA hN) T y :=
  not_not.mp ((leafEnd_iff_not_free (entry_axis hA hN _) Tc).not.1
    (leafEnd_head hA hN head Q0 fit end_eq))

/-- The retained positive-reach comparison extends to all private starts before `N-c`.
Closing privacy is needed only at low reach; neither opening can be a leaf opening. -/
theorem natural_retained_private_any {F G : Diagram} [NeZero d] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (growth : OffsetGrowth Fu H d b)
    {T y y' : ℕ} (T0 : 0 < T) (yn : y + c < N) (yn' : y' + c < N)
    (same : (y : ZMod b) = y') (op : (y : ZMod b) ≠ 0)
    (low : T ≤ c → OffGrid c T (y : ZMod d) ∧
      ClosesNoLeaf b c (entryAt h.left h.span_left) T y ∧
      ClosesNoLeaf b c (entryAt h.left h.span_left) T y') :
    entryAt h.left h.span_left T y = entryAt h.left h.span_left T y' := by
  have step := S.step
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have cb : c < b := by omega
  have large := large_of_shortItems h.left h.span_left short
  by_cases big : c < T
  · have hi := (natural_compared_growth h S head head' bQ dvd room large growth dvd_rfl T big).1
    have rel := pairReloc_of_heads h.left h.span_left head head' bQ dvd cb room
    exact compared_any (dvd_refl b) rel large big (OffGrid c T) hi yn yn' same (Or.inl op)
  have Tc : T ≤ c := by omega
  obtain ⟨off, fy, fy'⟩ := low Tc
  let C := entryAt h.left h.span_left
  let D := entryAt (isConnectedSkew_rotate h.left) h.span_leftT
  let E := retainedCompletion b c Q C D
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have op' : (y' : ZMod b) ≠ 0 := by rwa [← same]
  have rel : PrivReloc N b c E T :=
    completion_low_reloc h.left h.span_left head head' bQ dvd cb room phase D T0 Tc
  obtain ⟨z, wz, zy, zv⟩ := rel y yn op
  obtain ⟨z', wz', zy', zv'⟩ := rel y' yn' op'
  have dz := congrArg (ZMod.castHom S.dvd (ZMod d)) zy
  simp only [map_natCast] at dz
  have comp := (natural_completion_compared h S head head' bQ dvd room short growth T T0).1
    z z' wz wz' (by rw [zy, zy', same]) (by rwa [dz])
  have actual : ∀ w : ℕ, (w : ZMod b) ≠ 0 → ClosesNoLeaf b c C T w → E T w = C T w :=
    fun w opw cl => completion_free (fun e => opw e.1)
      (fun e => (leafEnd_iff_not_free (entry_axis h.left h.span_left _) Tc).1 e cl)
  exact (actual y op fy).symm.trans
    (zv.symm.trans (comp.trans (zv'.trans (actual y' op' fy'))))

/-- In the strictly upper triangle of a private slab the only possible difference is a corner
of reach `c` on the smaller grid. Neither leg of these tests is a leaf border. -/
theorem natural_private_slab_corner {F G : Diagram} [NeZero d] (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b) (bQ : b ≤ Q)
    (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) (short : ShortItems F (b + c))
    (growth : OffsetGrowth Fu H d b) {T y y' : ℕ} (T0 : 0 < T)
    (wy : InWindow N b T y) (wy' : InWindow N b T y') (eq : (y : ZMod b) = y')
    (op : (y : ZMod b) ≠ 0) (cl : (y : ZMod b) + T ≠ c)
    (ne : entryAt h.left h.span_left T y ≠ entryAt h.left h.span_left T y') :
    T = c ∧ d ∣ y := by
  have fit := wy.2
  have fit' := wy'.2
  have phase : (N : ZMod b) = c := by
    have e : ((N - c : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have opened : ∀ z : ℕ, z + T ≤ N → (z : ZMod b) ≠ 0 →
      ((N - z - T : ℕ) : ZMod b) + T ≠ c := by
    intro z hz hp he
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), phase] at he
    exact hp (by linear_combination -he)
  have no : ¬ OffGrid c T (y : ZMod d) := by
    intro off
    exact ne (natural_retained_compared h S head head' bQ dvd room short growth
      T T0 y y' wy wy' eq off fun _ =>
        ⟨fun e => (cl e).elim, fun e => (cl (by rwa [eq])).elim,
          fun e => (opened y (by omega) op e).elim,
          fun e => (opened y' (by omega) (by rwa [← eq]) e).elim⟩)
  obtain ⟨yz, tc⟩ := not_or.mp no
  have above := natural_compared_growth h S head head' bQ dvd room
    (large_of_shortItems h.left h.span_left short) growth dvd_rfl
  have Tc : T ≤ c := by
    by_contra! hT
    exact ne ((above T hT).1 y y' wy wy' eq (Or.inl op))
  have y0 := not_not.mp yz
  have htc := not_not.mp tc
  rw [y0, zero_add] at htc
  have cd : c < d := by have := S.step; omega
  have e := congrArg ZMod.val htc
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cd] at e
  exact ⟨e, (ZMod.natCast_eq_zero_iff _ _).1 y0⟩

end SkewExistenceAyb.Offsets
