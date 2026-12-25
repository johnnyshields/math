/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.PairedInput
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Boundary.Items
import SkewExistenceAyb.Induction.Heights

/-!
# Ribbons with periodic vertical steps

For the connected diagram of span `N` and height one everywhere whose proper tests and inputs are
the positions `p < N` with residue modulo `b` in `S`:

* `lN_periodic`: the proper inverse is periodic.
* `kappa`, `ent_eq_kappa`: the individual entry `[C]_{i, i-g}` as a finite sum.
* `kappa_periodic`: it depends on `i` modulo `b` only, up to both ends of the word.
* `low_kappa`: it uses the letters `h_m`, `m ≤ g`.
* `exists_ribbon`, `rotate_ribbon`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- A ribbon of span `N` whose vertical steps are the positions below `N` with residue in `S`. -/
structure Rib {b : ℕ} (D : Diagram) (N : ℕ) (S : Finset (ZMod b)) : Prop where
  connected : IsConnectedSkew D
  span_eq : span D = N
  tests : ∀ p, p ∈ boundaryX D ∧ p ≠ N ↔ p < N ∧ (p : ZMod b) ∈ S
  inputs : ∀ p, p ∈ boundaryY D ∧ p ≠ 0 ↔ p < N ∧ (p : ZMod b) ∈ S
  zero : (0 : ZMod b) ∉ S
  last : (N : ZMod b) ∉ S
  cut : ∀ y < N, IsCut D y

variable {b N : ℕ} {S : Finset (ZMod b)} {D : Diagram}

/-- The letters of `x` are at most `n`. -/
def Low (n : ℕ) (x : HField) : Prop := ∀ m : ℕ, n < m → dh m.toPNat' x = 0

theorem low_zero (n : ℕ) : Low n 0 := fun _ _ => dh_zero _

theorem low_one (n : ℕ) : Low n 1 := fun _ _ => dh_one _

theorem low_mono {n m : ℕ} {x : HField} (h : Low n x) (le : n ≤ m) : Low m x :=
  fun k hk => h k (by omega)

theorem low_neg {n : ℕ} {x : HField} (h : Low n x) : Low n (-x) :=
  fun m hm => by rw [dh_neg, h m hm, neg_zero]

theorem low_add {n : ℕ} {x y : HField} (h : Low n x) (k : Low n y) : Low n (x + y) :=
  fun m hm => by rw [dh_add, h m hm, k m hm, add_zero]

theorem low_sub {n : ℕ} {x y : HField} (h : Low n x) (k : Low n y) : Low n (x - y) := by
  rw [sub_eq_add_neg]
  exact low_add h (low_neg k)

theorem low_mul {n : ℕ} {x y : HField} (h : Low n x) (k : Low n y) : Low n (x * y) :=
  fun m hm => by rw [dh_mul, h m hm, k m hm, zero_mul, mul_zero, add_zero]

theorem low_sum {n : ℕ} {ι : Type*} {s : Finset ι} {f : ι → HField} (h : ∀ i ∈ s, Low n (f i)) :
    Low n (∑ i ∈ s, f i) :=
  fun m hm => by rw [dh_sum]; exact sum_eq_zero fun i hi => h i hi m hm

theorem low_hK {k n : ℕ} (le : k ≤ n) : Low n (hK k) := by
  intro m hm
  rw [dh_hK, ite_eq_right]
  intro e
  have : (m.toPNat' : ℕ) = m := by
    simp only [Nat.toPNat'_coe]
    rw [ite_eq_left (by omega)]
  omega

theorem hK_zero_eq : hK 0 = 1 := by simp [hK, hPos]

/-- The proper inverse in natural indices. -/
noncomputable def lN (R : Rib D N S) (y x : ℕ) : HField :=
  SkewExistenceAyb.ent (lM R.connected R.span_eq) y x

private theorem seat_of_ne (R : Rib D N S) {y x : ℕ} (h : lN R y x ≠ 0) :
    (y < N ∧ (y : ZMod b) ∈ S) ∧ (x < N ∧ (x : ZMod b) ∈ S) := by
  unfold lN SkewExistenceAyb.ent at h
  split_ifs at h with c
  · obtain ⟨a, b'⟩ := (isProperInv_lM R.connected R.span_eq).support _ _ h
    exact ⟨(R.inputs y).1 a, (R.tests x).1 b'⟩
  · exact absurd rfl h

/-- The right inverse on the tests, as a recursion. -/
private theorem lN_right (R : Rib D N S) {y x : ℕ} (hy : y < N ∧ (y : ZMod b) ∈ S)
    (hx : x < N ∧ (x : ZMod b) ∈ S) :
    ∑ w ∈ range (y + 1), hK (y - w) * lN R w x = if y = x then 1 else 0 := by
  have yN : y < N + 1 := by omega
  have xN : x < N + 1 := by omega
  have a := (R.tests y).2 hy
  have c := (R.tests x).2 hx
  have id := (isProperInv_lM R.connected R.span_eq).right ⟨y, yN⟩ ⟨x, xN⟩ a.1 a.2 c.1 c.2
  rw [mul_apply, one_apply] at id
  simp only [Fin.mk.injEq] at id
  rw [← id]
  have term : ∀ w : Fin (N + 1), toep N hS ⟨y, yN⟩ w * lM R.connected R.span_eq w ⟨x, xN⟩
      = if (w : ℕ) ≤ y then hK (y - w) * lN R w x else 0 := by
    intro w
    have e : lM R.connected R.span_eq w ⟨x, xN⟩ = lN R w x := by
      rw [lN, ent_of_lt _ w.isLt xN]
    rw [toep, of_apply, e]
    simp only [Fin.le_def]
    split_ifs
    · rw [hS, PowerSeries.coeff_mk]
    · rw [zero_mul]
  rw [sum_congr rfl fun w _ => term w,
    Fin.sum_univ_eq_sum_range (fun w => if w ≤ y then hK (y - w) * lN R w x else 0),
    ← sum_subset (range_mono (show y + 1 ≤ N + 1 by omega)) fun w _ h => ite_eq_right (by
      rw [mem_range] at h
      omega)]
  exact sum_congr rfl fun w hw => (ite_eq_left (by rw [mem_range] at hw; omega)).symm

theorem lN_upper (R : Rib D N S) : ∀ y x : ℕ, y < x → lN R y x = 0 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x lt
    by_contra ne
    obtain ⟨hy, hx⟩ := seat_of_ne R ne
    have id := lN_right R hy hx
    rw [ite_eq_right (by omega), sum_range_succ, sum_eq_zero fun w hw => by
      rw [mem_range] at hw
      rw [ih w hw x (by omega), mul_zero], zero_add, Nat.sub_self, hK_zero_eq, one_mul] at id
    exact ne id

/-- **The recursion of the proper inverse.** -/
theorem lN_rec (R : Rib D N S) (x d : ℕ) (hy : x + d < N ∧ ((x + d : ℕ) : ZMod b) ∈ S)
    (hx : x < N ∧ (x : ZMod b) ∈ S) :
    lN R (x + d) x = (if d = 0 then 1 else 0) - ∑ m ∈ range d, hK (d - m) * lN R (x + m) x := by
  have id := lN_right R hy hx
  have e : (x + d = x) = (d = 0) := propext (by omega)
  simp only [e] at id
  rw [show x + d + 1 = x + (d + 1) by omega, sum_range_add, sum_eq_zero (s := range x)
    (fun w hw => by
      rw [mem_range] at hw
      rw [lN_upper R w x hw, mul_zero]), zero_add, sum_range_succ, Nat.sub_self, hK_zero_eq,
    one_mul] at id
  have S : ∑ w ∈ range d, hK (x + d - (x + w)) * lN R (x + w) x
      = ∑ w ∈ range d, hK (d - w) * lN R (x + w) x :=
    sum_congr rfl fun w _ => by rw [Nat.add_sub_add_left]
  rw [← id, S]
  ring

theorem lN_diag (R : Rib D N S) (x : ℕ) :
    lN R x x = if x < N ∧ (x : ZMod b) ∈ S then 1 else 0 := by
  split_ifs with h
  · have := lN_rec R x 0 h h
    simpa using this
  · by_contra ne
    exact h (seat_of_ne R ne).1

theorem lN_periodic (R : Rib D N S) :
    ∀ d x x' : ℕ, (x : ZMod b) = x' → x + d ≤ N → x' + d ≤ N →
      lN R (x + d) x = lN R (x' + d) x' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x x' res hd hd'
    have seat : ∀ {y y' : ℕ}, (y : ZMod b) = y' → y ≤ N → y' ≤ N →
        (y < N ∧ (y : ZMod b) ∈ S ↔ y' < N ∧ (y' : ZMod b) ∈ S) := by
      intro y y' r h h'
      constructor
      · rintro ⟨-, m⟩
        rw [r] at m
        refine ⟨lt_of_le_of_ne h' fun e => R.last (e ▸ m), m⟩
      · rintro ⟨-, m⟩
        rw [← r] at m
        refine ⟨lt_of_le_of_ne h fun e => R.last (e ▸ m), m⟩
    have resd : ((x + d : ℕ) : ZMod b) = (x' + d : ℕ) := by
      push_cast
      rw [res]
    have s1 := seat resd hd hd'
    have s0 := seat res (by omega) (by omega)
    by_cases h : (x + d < N ∧ ((x + d : ℕ) : ZMod b) ∈ S) ∧ (x < N ∧ (x : ZMod b) ∈ S)
    · rw [lN_rec R x d h.1 h.2, lN_rec R x' d (s1.1 h.1) (s0.1 h.2)]
      congr 1
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [ih m hm x x' res (by omega) (by omega)]
    · have z : ∀ {u d : ℕ}, ¬((u + d < N ∧ ((u + d : ℕ) : ZMod b) ∈ S) ∧
          (u < N ∧ (u : ZMod b) ∈ S)) → lN R (u + d) u = 0 := fun n => by
        by_contra ne
        exact n (seat_of_ne R ne)
      rw [z h, z fun h' => h ⟨s1.2 h'.1, s0.2 h'.2⟩]

theorem low_lN (R : Rib D N S) : ∀ d x : ℕ, Low d (lN R (x + d) x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x
    by_cases h : (x + d < N ∧ ((x + d : ℕ) : ZMod b) ∈ S) ∧ (x < N ∧ (x : ZMod b) ∈ S)
    · rw [lN_rec R x d h.1 h.2]
      refine low_sub ?_ (low_sum fun m hm => ?_)
      · split_ifs
        exacts [low_one _, low_zero _]
      · rw [mem_range] at hm
        exact low_mul (low_hK (by omega)) (low_mono (ih m hm x) hm.le)
    · have : lN R (x + d) x = 0 := by
        by_contra ne
        exact h (seat_of_ne R ne)
      rw [this]
      exact low_zero _

/-! ## The inverse input -/

theorem low_uA (R : Rib D N S) : ∀ k, Low k (uA R.connected k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [uA_zero]
      exact low_one _
    by_cases h : k < N ∧ (k : ZMod b) ∈ S
    · have t := (R.tests k).2 h
      have e := (isInput_uA R.connected).test k t.1 (R.span_eq.symm ▸ t.2)
      unfold heat at e
      rw [sum_range_succ, Nat.sub_self, hK_zero_eq, one_mul] at e
      rw [eq_neg_of_add_eq_zero_right e]
      refine low_neg (low_sum fun j hj => ?_)
      rw [mem_range] at hj
      exact low_mul (low_hK (by omega)) (low_mono (ih j hj) hj.le)
    · rw [(isInput_uA R.connected).support k fun c => h ((R.inputs k).1 ⟨c, by omega⟩)]
      exact low_zero _

/-- `1 / U_D`. -/
noncomputable def aI (R : Rib D N S) (t : ℕ) : HField := coeff t (uS R.connected)⁻¹

private theorem uS_const (R : Rib D N S) : PowerSeries.constantCoeff (uS R.connected) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]

theorem aI_zero (R : Rib D N S) : aI R 0 = 1 := by
  rw [aI, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    uS_const R, inv_one]

theorem aI_rec (R : Rib D N S) {t : ℕ} (t0 : 0 < t) :
    aI R t = -∑ j ∈ range t, uA R.connected (j + 1) * aI R (t - (j + 1)) := by
  have c0 : PowerSeries.constantCoeff (uS R.connected) ≠ 0 := by
    rw [uS_const R]
    exact one_ne_zero
  have h := congrArg (coeff t) (PowerSeries.mul_inv_cancel _ c0)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ', PowerSeries.coeff_one, ite_eq_right t0.ne', uS] at h
  simp only [PowerSeries.coeff_mk] at h
  rw [uA_zero, one_mul, Nat.sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem low_aI (R : Rib D N S) : ∀ t, Low t (aI R t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [aI_zero]
      exact low_one _
    rw [aI_rec R t0]
    refine low_neg (low_sum fun j hj => ?_)
    rw [mem_range] at hj
    exact low_mul (low_mono (low_uA R _) (by omega))
      (low_mono (ih (t - (j + 1)) (by omega)) (by omega))

/-! ## The individual entries -/

/-- The diagram read by the second multiplier. -/
theorem rotate_ribbon (R : Rib D N S) (cuts : ∀ y < N, IsCut (SkewGluing.rotate D) y) :
    Rib (SkewGluing.rotate D) N (S.image fun r => (N : ZMod b) - r) := by
  have sp : span (SkewGluing.rotate D) = N := by rw [span_rotate, R.span_eq]
  have mem : ∀ p ≤ N, ((p : ZMod b) ∈ S.image (fun r => (N : ZMod b) - r)
      ↔ ((N - p : ℕ) : ZMod b) ∈ S) := by
    intro p pN
    rw [mem_image, Nat.cast_sub pN]
    constructor
    · rintro ⟨r, hr, e⟩
      rwa [← e, sub_sub_cancel]
    · exact fun h => ⟨_, h, sub_sub_cancel _ _⟩
  have X : ∀ p, p ∈ boundaryX (SkewGluing.rotate D) ↔ p ≤ N ∧ N - p ∈ boundaryY D := by
    intro p
    rw [mem_boundaryX_rotate R.connected, R.span_eq]
  have Y : ∀ p, p ∈ boundaryY (SkewGluing.rotate D) ↔ p ≤ N ∧ N - p ∈ boundaryX D := by
    intro p
    rw [mem_boundaryY_rotate R.connected, R.span_eq]
  have zero : (0 : ZMod b) ∉ S.image fun r => (N : ZMod b) - r := by
    have := mem 0 (Nat.zero_le _)
    rw [Nat.cast_zero, Nat.sub_zero] at this
    exact fun h => R.last (this.1 h)
  have last : (N : ZMod b) ∉ S.image fun r => (N : ZMod b) - r := by
    have := mem N le_rfl
    rw [Nat.sub_self, Nat.cast_zero] at this
    exact fun h => R.zero (this.1 h)
  have flip : ∀ p, (p ≤ N ∧ (p : ZMod b) ∈ S.image fun r => (N : ZMod b) - r) →
      p < N ∧ p ≠ 0 ∧ N - p < N ∧ ((N - p : ℕ) : ZMod b) ∈ S := by
    rintro p ⟨pN, h⟩
    have p0 : p ≠ 0 := fun e => zero (by rw [e, Nat.cast_zero] at h; exact h)
    have pl : p ≠ N := fun e => last (by rwa [e] at h)
    exact ⟨by omega, p0, by omega, (mem p pN).1 h⟩
  have back : ∀ p, p < N → N - p < N → ((N - p : ℕ) : ZMod b) ∈ S →
      (p : ZMod b) ∈ S.image fun r => (N : ZMod b) - r := fun p pN _ h => (mem p pN.le).2 h
  refine ⟨isConnectedSkew_rotate R.connected, sp, fun p => ?_, fun p => ?_, zero, last, cuts⟩
  · constructor
    · rintro ⟨h, ne⟩
      obtain ⟨pN, m⟩ := (X p).1 h
      have p0 : p ≠ 0 := by
        rintro rfl
        have : N - 0 ≠ 0 := by omega
        have s := (R.inputs (N - 0)).1 ⟨m, this⟩
        omega
      have s := (R.inputs (N - p)).1 ⟨m, by omega⟩
      exact ⟨by omega, (mem p pN).2 s.2⟩
    · rintro ⟨pN, m⟩
      obtain ⟨-, p0, l, m'⟩ := flip p ⟨pN.le, m⟩
      exact ⟨(X p).2 ⟨pN.le, ((R.inputs (N - p)).2 ⟨l, m'⟩).1⟩, pN.ne⟩
  · constructor
    · rintro ⟨h, ne⟩
      obtain ⟨pN, m⟩ := (Y p).1 h
      have s := (R.tests (N - p)).1 ⟨m, by omega⟩
      have pl : p ≠ N := by
        rintro rfl
        rw [Nat.sub_self] at s
        exact R.zero (by simpa using s.2)
      exact ⟨by omega, (mem p pN).2 s.2⟩
    · rintro ⟨pN, m⟩
      obtain ⟨-, p0, l, m'⟩ := flip p ⟨pN.le, m⟩
      exact ⟨(Y p).2 ⟨pN.le, ((R.tests (N - p)).2 ⟨l, m'⟩).1⟩, p0⟩

/-- The individual entry `[C]_{i, i-g}`; `R'` is the turned ribbon. -/
noncomputable def kappa {S' : Finset (ZMod b)} {D' : Diagram} (R : Rib D N S) (R' : Rib D' N S')
    (i g : ℕ) : HField :=
  -∑ t ∈ range (g + 1), ∑ s ∈ range (g + 1),
    if t + s ≤ g then aI R t * lN R (i - t) (i - g + s) * aI R' s else 0

theorem low_kappa {S' : Finset (ZMod b)} {D' : Diagram} (R : Rib D N S) (R' : Rib D' N S')
    {i g : ℕ} (gi : g ≤ i) : Low g (kappa R R' i g) := by
  refine low_neg (low_sum fun t _ => low_sum fun s _ => ?_)
  split_ifs with h
  swap
  · exact low_zero _
  refine low_mul (low_mul (low_mono (low_aI R t) (by omega)) ?_) (low_mono (low_aI R' s) (by omega))
  rw [show i - t = i - g + s + (g - t - s) by omega]
  exact low_mono (low_lN R _ _) (by omega)

theorem kappa_periodic {S' : Finset (ZMod b)} {D' : Diagram} (R : Rib D N S) (R' : Rib D' N S')
    {i i' g : ℕ} (res : (i : ZMod b) = i') (gi : g ≤ i) (gi' : g ≤ i') (iN : i ≤ N)
    (iN' : i' ≤ N) : kappa R R' i g = kappa R R' i' g := by
  unfold kappa
  refine congrArg Neg.neg (sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_)
  split_ifs with h
  swap
  · rfl
  have r : ((i - g + s : ℕ) : ZMod b) = (i' - g + s : ℕ) := by
    push_cast [Nat.cast_sub gi, Nat.cast_sub gi']
    rw [res]
  rw [show i - t = i - g + s + (g - t - s) by omega,
    show i' - t = i' - g + s + (g - t - s) by omega,
    lN_periodic R _ _ _ r (by omega) (by omega)]

/-- **The individual entries of a ribbon.** -/
theorem ent_eq_kappa {S' : Finset (ZMod b)} (R : Rib D N S)
    (R' : Rib (SkewGluing.rotate D) N S') {i g : ℕ} (gi : g ≤ i) (iN : i ≤ N) :
    SkewExistenceAyb.ent (cM R.connected R.span_eq) i (N - (i - g)) = kappa R R' i g := by
  rw [ent_of_lt _ (by omega) (by omega), cM_eq, Matrix.neg_apply, submatrix_apply, id_eq]
  unfold kappa
  refine congrArg Neg.neg ?_
  have rv : (Fin.rev (⟨N - (i - g), by omega⟩ : Fin (N + 1))) = ⟨i - g, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [rv, mul_apply]
  set j := i - g with hj
  set f : ℕ → ℕ → HField := fun w p =>
    if j ≤ p ∧ p ≤ w ∧ w ≤ i then aI R (i - w) * lN R w p * aI R' (p - j) else 0 with hf
  have term : ∀ p w : Fin (N + 1),
      toep N (uS R.connected)⁻¹ ⟨i, by omega⟩ w * lM R.connected R.span_eq w p
        * toep N (uS (isConnectedSkew_rotate R.connected))⁻¹ p ⟨j, by omega⟩
      = f w p := by
    intro p w
    have e : lM R.connected R.span_eq w p = lN R w p := by
      rw [lN, ent_of_lt _ w.isLt p.isLt]
    have l : toep N (uS R.connected)⁻¹ ⟨i, by omega⟩ w
        = if (w : ℕ) ≤ i then aI R (i - w) else 0 := rfl
    have r : toep N (uS (isConnectedSkew_rotate R.connected))⁻¹ p ⟨j, by omega⟩
        = if j ≤ (p : ℕ) then aI R' (p - j) else 0 := rfl
    rw [e, l, r]
    simp only [hf]
    by_cases wp : (w : ℕ) < p
    · rw [lN_upper R _ _ wp, mul_zero, zero_mul, ite_eq_right (by omega)]
    split_ifs <;> first | rfl | omega | simp
  have inner : ∀ p : Fin (N + 1),
      (toep N (uS R.connected)⁻¹ * lM R.connected R.span_eq) ⟨i, by omega⟩ p
        * toep N (uS (isConnectedSkew_rotate R.connected))⁻¹ p ⟨j, by omega⟩
      = ∑ w ∈ range (N + 1), f w p := by
    intro p
    rw [mul_apply, sum_mul, sum_congr rfl fun w _ => term p w,
      Fin.sum_univ_eq_sum_range (fun w => f w p)]
  rw [sum_congr rfl fun p _ => inner p,
    Fin.sum_univ_eq_sum_range (fun p => ∑ w ∈ range (N + 1), f w p)]
  -- both indices lie in `[j, i]`
  have window : ∀ F : ℕ → HField, (∀ q, q < j ∨ i < q → F q = 0) →
      ∑ q ∈ range (N + 1), F q = ∑ s ∈ range (g + 1), F (j + s) := by
    intro F h
    rw [show N + 1 = j + ((g + 1) + (N - i)) by omega, sum_range_add,
      sum_eq_zero (s := range j) (fun q hq => h q (Or.inl (mem_range.1 hq))), zero_add,
      sum_range_add, sum_eq_zero (s := range (N - i)) (fun q _ => h _ (Or.inr (by omega))),
      add_zero]
  have zf : ∀ w p, p < j ∨ i < p ∨ w < j ∨ i < w → f w p = 0 := by
    intro w p h
    simp only [hf]
    exact ite_eq_right (by omega)
  rw [window _ fun p hp => sum_eq_zero fun w _ => zf w p (by omega),
    sum_congr rfl fun s _ => window (fun w => f w (j + s)) fun w hw => zf w _ (by omega),
    sum_comm]
  rw [← sum_range_reflect (fun w => ∑ s ∈ range (g + 1), f (j + w) (j + s))]
  refine sum_congr rfl fun t ht => sum_congr rfl fun s hs => ?_
  rw [mem_range] at ht hs
  have e : j + (g + 1 - 1 - t) = i - t := by omega
  rw [e]
  simp only [hf]
  have iff : (j ≤ j + s ∧ j + s ≤ i - t ∧ i - t ≤ i) ↔ t + s ≤ g := by omega
  simp only [iff, show i - (i - t) = t by omega, show j + s - j = s by omega]
  rfl

/-! ## Existence -/

theorem exists_ribbon (N0 : 0 < N) (z : (0 : ZMod b) ∉ S) (z' : (N : ZMod b) ∉ S) :
    ∃ F : Diagram, Rib F N S := by
  set bit : ℕ → ℤ := fun k => if (k : ZMod b) ∈ S then 1 else 0 with hbit
  set X : ℕ → ℤ := fun k => if k = 0 then 0 else if k < N then bit k else 1 with hX
  set Y : ℕ → ℤ := fun k => if k = 0 then 1 else if k < N then bit k else 0 with hY
  have height : ∀ k < N, wordHeight X Y k = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [wordHeight_zero]
      simp [hX, hY]
    | succ k ih =>
      intro hk
      rw [wordHeight_succ, ih (by omega)]
      simp [hX, hY, hk]
  have closed : ClosedWord N X Y := by
    refine ⟨N0, ?_, ?_, fun k k0 kN => ?_, fun k hk => ?_, ?_⟩
    · exact ⟨by simp [hY], by simp [hX]⟩
    · exact ⟨by simp [hY, N0.ne'], by simp [hX, N0.ne']⟩
    · simp only [hX, hY, hbit, ite_eq_right (by omega : k ≠ 0), ite_eq_left kN]
      split_ifs <;> simp
    · rw [height k hk]
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [wordHeight_succ, height m (by omega)]
      simp [hX, hY]
  obtain ⟨F, hF, sp, w, -⟩ := exists_connectedSkew_of_closedWord closed
  have seat : ∀ p, ((0 < p ∧ p < N) ∧ bit p = 1) ↔ p < N ∧ (p : ZMod b) ∈ S := by
    intro p
    simp only [hbit]
    constructor
    · rintro ⟨⟨-, pN⟩, h⟩
      exact ⟨pN, by_contra fun c => by simp [c] at h⟩
    · rintro ⟨pN, h⟩
      refine ⟨⟨Nat.pos_of_ne_zero fun e => z (by simpa [e] using h), pN⟩, by simp [h]⟩
  refine ⟨F, hF, sp, fun p => ?_, fun p => ?_, z, z', fun k hk => ⟨sp ▸ hk, ?_⟩⟩
  · rw [← seat]
    simp only [boundaryX, mem_filter, mem_range, sp]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      rw [(w p (by omega)).1] at h
      simp only [hX] at h
      by_cases p0 : p = 0
      · rw [ite_eq_left p0] at h
        exact absurd h (by decide)
      by_cases pl : p < N
      · rw [ite_eq_right p0, ite_eq_left pl] at h
        exact ⟨⟨by omega, pl⟩, h⟩
      · omega
    · rintro ⟨⟨p0, pN⟩, h⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [(w p (by omega)).1]
      simp only [hX, ite_eq_right (by omega : p ≠ 0), ite_eq_left pN, h]
  · rw [← seat]
    simp only [boundaryY, mem_filter, mem_range, sp]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      rw [(w p (by omega)).2] at h
      simp only [hY, ite_eq_right ne] at h
      by_cases pl : p < N
      · rw [ite_eq_left pl] at h
        exact ⟨⟨by omega, pl⟩, h⟩
      · rw [ite_eq_right pl] at h
        exact absurd h (by decide)
    · rintro ⟨⟨p0, pN⟩, h⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [(w p (by omega)).2]
      simp only [hY, ite_eq_right (by omega : p ≠ 0), ite_eq_left pN, h]
  · unfold heightB
    rw [← height k hk]
    unfold wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [(w j (by omega)).1, (w j (by omega)).2]

end SkewExistenceAyb.ClosingInternal
