/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutChart
import SkewExistenceAyb.Boxes.CutInstance
import SkewExistenceAyb.Induction.Heights

/-!
# Two coequal words satisfying the hypotheses of `lem:two-cuts` at `b = 3`

`F` is the ribbon of span `N` whose internal bits are `1` at the positions `1 (mod 3)`, and the
second word is its turn `F*`.  The difference of their kernels has reach `0`, the proper diagonal
`(0, 1, -1)` of least period `3`, and lists of grades `1`, `2` of period `3`; every position is a
cut.  `cut_words_satisfiable` collects the hypotheses of `Boxes.TwoCutsStatement` on this pair,
and `cut_words_satisfiable_ne` those at `c = 1`, `B 0 ≠ 0`, on the ribbon of span `16`.
-/

namespace SkewExistenceAyb.Boxes.CutWord

open Finset Function Matrix SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.Boxes.CutInstance
open PowerSeries (coeff)

/-- The internal bit. -/
def bit (k : ℕ) : ℤ := if k % 3 = 1 then 1 else 0

def wX (N k : ℕ) : ℤ := if k = 0 then 0 else if k < N then bit k else 1

def wY (N k : ℕ) : ℤ := if k = 0 then 1 else if k < N then bit k else 0

theorem height {N k : ℕ} (hk : k < N) : wordHeight (wX N) (wY N) k = 1 := by
  induction k with
  | zero =>
    have N0 : 0 < N := hk
    rw [wordHeight_zero, wX, wY, ite_eq_left rfl, ite_eq_left rfl]
    ring
  | succ k ih =>
    rw [wordHeight_succ, ih (by omega), wX, wY, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hk, ite_eq_left hk]
    ring

theorem closed {N : ℕ} (N0 : 0 < N) : ClosedWord N (wX N) (wY N) where
  pos := N0
  cap_zero := ⟨by rw [wY, ite_eq_left rfl], by rw [wX, ite_eq_left rfl]⟩
  cap_span := ⟨by rw [wY, ite_eq_right N0.ne', ite_eq_right (lt_irrefl N)],
    by rw [wX, ite_eq_right N0.ne', ite_eq_right (lt_irrefl N)]⟩
  binary k k0 kN := by
    unfold wX wY bit
    rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 0), ite_eq_left kN,
      ite_eq_left kN]
    split_ifs <;> simp
  height_pos k hk := by rw [height hk]; omega
  height_span := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [wordHeight_succ, height (Nat.lt_succ_self m), wX, wY, ite_eq_right (Nat.succ_ne_zero m),
      ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _)]
    ring

/-- The positions of the proper square. -/
def Seat (N r p : ℕ) : Prop := 0 < p ∧ p < N ∧ p % 3 = r

instance (N r p : ℕ) : Decidable (Seat N r p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A diagram of span `N` whose proper square sits on the residue `r`. -/
structure Ribbon (D : Diagram) (N r : ℕ) : Prop where
  connected : IsConnectedSkew D
  span_eq : span D = N
  tests : ∀ p, p ∈ boundaryX D ∧ p ≠ N ↔ Seat N r p
  inputs : ∀ p, p ∈ boundaryY D ∧ p ≠ 0 ↔ Seat N r p

/-- The proper inverse is the identity near the diagonal. -/
theorem lM_near {D : Diagram} {N r : ℕ} (R : Ribbon D N r) (y x : Fin (N + 1))
    (near : (y : ℕ) ≤ x + 2) :
    lM R.connected R.span_eq y x = if y = x ∧ Seat N r x then 1 else 0 := by
  set L := lM R.connected R.span_eq with hL
  have P := isProperInv_lM R.connected R.span_eq
  have zero : ∀ y x : Fin (N + 1), ¬(Seat N r y ∧ Seat N r x) → L y x = 0 := by
    intro y x n
    by_contra nz
    obtain ⟨a, b⟩ := P.support y x nz
    exact n ⟨(R.inputs y).1 a, (R.tests x).1 b⟩
  by_cases s : Seat N r y ∧ Seat N r x
  swap
  · rw [zero y x s, ite_eq_right]
    rintro ⟨rfl, sx⟩
    exact s ⟨sx, sx⟩
  -- below the diagonal, by the right inverse on the tests
  have low : ∀ n, ∀ y : Fin (N + 1), (y : ℕ) = n → Seat N r y → n ≤ x →
      L y x = if y = x then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro y yn sy nx
      have a := (R.tests y).2 sy
      have b := (R.tests x).2 s.2
      have id := P.right y x a.1 a.2 b.1 b.2
      rw [mul_apply, sum_eq_single y] at id
      · have one : toep N hS y y = 1 := by
          rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, hS, PowerSeries.coeff_mk]
          simp [hK, hPos]
        rwa [one, one_mul, one_apply] at id
      · intro w _ wy
        rcases lt_or_gt_of_ne (fun e : (w : ℕ) = y => wy (Fin.ext e)) with lt | gt
        swap
        · rw [toep, of_apply, ite_eq_right (not_le.2 (show y < w from gt)), zero_mul]
        by_cases sw : Seat N r w
        · have z : lM R.connected R.span_eq w x = if w = x then 1 else 0 :=
            IH w (by omega) w rfl sw (by omega)
          rw [z,
            ite_eq_right (fun e : w = x => by rw [e] at lt; omega), mul_zero]
        · have z : lM R.connected R.span_eq w x = 0 := zero w x (fun h => sw h.1)
          rw [z, mul_zero]
      · exact fun h => absurd (mem_univ _) h
  have le : (y : ℕ) ≤ x := by
    obtain ⟨⟨-, -, m1⟩, ⟨-, -, m2⟩⟩ := s
    omega
  rw [low y y rfl s.1 le]
  by_cases e : y = x
  · rw [ite_eq_left e, ite_eq_left ⟨e, s.2⟩]
  · rw [ite_eq_right e, ite_eq_right fun h => e h.1]

/-- `1 / U_D`. -/
noncomputable def inv {D : Diagram} (hD : IsConnectedSkew D) (t : ℕ) : HField :=
  coeff t (uS hD)⁻¹

theorem inv_zero {D : Diagram} (hD : IsConnectedSkew D) : inv hD 0 = 1 := by
  have u : PowerSeries.constantCoeff (uS hD) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  rw [inv, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, u,
    inv_one]

/-- The individual entry at `(i, i - v)`, `v ≤ 2`. -/
theorem entry {D : Diagram} {N r : ℕ} (R : Ribbon D N r) {i v : ℕ} (v2 : v ≤ 2)
    (vi : v ≤ i) (iN : i ≤ N) :
    SkewExistenceAyb.ent (cM R.connected R.span_eq) i (N - (i - v))
      = -∑ t ∈ range (v + 1), if Seat N r (i - t)
          then inv R.connected t * inv (isConnectedSkew_rotate R.connected) (v - t) else 0 := by
  rw [ent_of_lt _ (by omega) (by omega), cM_eq, Matrix.neg_apply, submatrix_apply, id_eq,
    neg_inj, mul_apply]
  have rv : (Fin.rev (⟨N - (i - v), by omega⟩ : Fin (N + 1))) = ⟨i - v, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [rv]
  set row : Fin (N + 1) := ⟨i, by omega⟩ with hrow
  set col : Fin (N + 1) := ⟨i - v, by omega⟩ with hcol
  set a := inv R.connected with ha
  set b := inv (isConnectedSkew_rotate R.connected) with hb
  have left : ∀ p : Fin (N + 1), toep N (uS R.connected)⁻¹ row p
      = if (p : ℕ) ≤ i then a (i - p) else 0 := fun p => rfl
  have right : ∀ q : Fin (N + 1),
      toep N (uS (isConnectedSkew_rotate R.connected))⁻¹ q col
        = if i - v ≤ q then b (q - (i - v)) else 0 := fun q => rfl
  -- only the diagonal of the proper inverse contributes
  have term : ∀ p : Fin (N + 1),
      (toep N (uS R.connected)⁻¹ * lM R.connected R.span_eq) row p
          * toep N (uS (isConnectedSkew_rotate R.connected))⁻¹ p col
        = if i - v ≤ p ∧ (p : ℕ) ≤ i ∧ Seat N r p then a (i - p) * b (p - (i - v)) else 0 := by
    intro p
    rw [right]
    by_cases hp : i - v ≤ (p : ℕ)
    swap
    · rw [ite_eq_right hp, mul_zero, ite_eq_right fun h => hp h.1]
    rw [ite_eq_left hp, mul_apply]
    have inner : ∀ w : Fin (N + 1), toep N (uS R.connected)⁻¹ row w
        * lM R.connected R.span_eq w p
          = if w = p then (if (p : ℕ) ≤ i ∧ Seat N r p then a (i - p) else 0) else 0 := by
      intro w
      rw [left]
      by_cases wi : (w : ℕ) ≤ i
      swap
      · rw [ite_eq_right wi, zero_mul]
        by_cases e : w = p
        · rw [ite_eq_left e, ite_eq_right fun h => wi (e ▸ h.1)]
        · rw [ite_eq_right e]
      rw [ite_eq_left wi, lM_near R w p (by omega)]
      by_cases e : w = p
      · subst e
        by_cases s : Seat N r w
        · rw [ite_eq_left ⟨rfl, s⟩, ite_eq_left rfl, ite_eq_left ⟨wi, s⟩, mul_one]
        · rw [ite_eq_right fun h => s h.2, mul_zero, ite_eq_left rfl,
            ite_eq_right fun h => s h.2]
      · rw [ite_eq_right fun h => e h.1, mul_zero, ite_eq_right e]
    rw [sum_congr rfl fun w _ => inner w, sum_ite_eq' univ p, ite_eq_left (mem_univ _)]
    by_cases s : (p : ℕ) ≤ i ∧ Seat N r p
    · rw [ite_eq_left s, ite_eq_left ⟨hp, s⟩]
    · rw [ite_eq_right s, zero_mul, ite_eq_right fun h => s h.2]
  rw [sum_congr rfl fun p _ => term p, Fin.sum_univ_eq_sum_range
    (fun p => if i - v ≤ p ∧ p ≤ i ∧ Seat N r p then a (i - p) * b (p - (i - v)) else 0)]
  -- reindex by `t = i - p`
  rw [show N + 1 = (i - v) + ((v + 1) + (N - i)) by omega, sum_range_add,
    sum_eq_zero (s := range (i - v)) (fun p hp => by
      rw [mem_range] at hp
      exact ite_eq_right fun h => by omega), zero_add, sum_range_add,
    sum_eq_zero (s := range (N - i)) (fun p _ => ite_eq_right fun h => by omega), add_zero,
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  have e : i - v + (v + 1 - 1 - t) = i - t := by omega
  rw [e, show i - (i - t) = t by omega, show i - t - (i - v) = v - t by omega]
  have iff : i - v ≤ i - t ∧ i - t ≤ i ∧ Seat N r (i - t) ↔ Seat N r (i - t) := by
    unfold Seat
    omega
  simp only [iff]

/-- On the residue `0` the coefficients `1`, `2` of `1 / U_D` vanish. -/
theorem inv_eq_zero {D : Diagram} {N : ℕ} (R : Ribbon D N 0) {v : ℕ} (v0 : 0 < v) (v3 : v < 3) :
    inv R.connected v = 0 := by
  have u : ∀ k, 0 < k → k < 3 → coeff k (uS R.connected) = 0 := by
    intro k k0 k3
    rw [uS, PowerSeries.coeff_mk]
    refine (isInput_uA R.connected).support k fun h => ?_
    have := (R.inputs k).1 ⟨h, by omega⟩
    unfold Seat at this
    omega
  have c0 : PowerSeries.constantCoeff (uS R.connected) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have e := PowerSeries.mul_inv_cancel _ c0
  have u0 : coeff 0 (uS R.connected) = 1 := by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have one : coeff 1 (uS R.connected)⁻¹ = 0 := by
    have h := congrArg (coeff 1) e
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_range_one, u0, u 1 (by omega) (by omega), PowerSeries.coeff_one,
      ite_eq_right one_ne_zero] at h
    simpa using h
  have two : coeff 2 (uS R.connected)⁻¹ = 0 := by
    have h := congrArg (coeff 2) e
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_range_succ, sum_range_one, u0, u 1 (by omega) (by omega),
      u 2 (by omega) (by omega), PowerSeries.coeff_one, ite_eq_right two_ne_zero] at h
    simpa using h
  rcases (by omega : v = 1 ∨ v = 2) with rfl | rfl
  exacts [one, two]

/-! ## The two words -/

theorem exists_first {N : ℕ} (N0 : 0 < N) :
    ∃ F : Diagram, Ribbon F N 1 ∧ ∀ k < N, heightB F k = 1 := by
  obtain ⟨F, hF, sp, w, -⟩ := exists_connectedSkew_of_closedWord (closed N0)
  refine ⟨F, ⟨hF, sp, fun p => ?_, fun p => ?_⟩, fun k hk => ?_⟩
  · simp only [boundaryX, mem_filter, mem_range, sp]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      rw [(w p (by omega)).1] at h
      unfold wX bit at h
      unfold Seat
      split_ifs at h <;> omega
    · rintro ⟨p0, pN, m⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [(w p (by omega)).1, wX, ite_eq_right (by omega : p ≠ 0), ite_eq_left pN, bit,
        ite_eq_left m]
  · simp only [boundaryY, mem_filter, mem_range, sp]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      rw [(w p (by omega)).2] at h
      unfold wY bit at h
      unfold Seat
      split_ifs at h <;> omega
    · rintro ⟨p0, pN, m⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [(w p (by omega)).2, wY, ite_eq_right (by omega : p ≠ 0), ite_eq_left pN, bit,
        ite_eq_left m]
  · unfold heightB
    rw [← height hk]
    unfold wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [(w j (by omega)).1, (w j (by omega)).2]

/-- The turn moves the proper square to the residue `(N - 1) % 3`. -/
theorem turned {F : Diagram} {N : ℕ} (R : Ribbon F N 1) :
    Ribbon (SkewGluing.rotate F) N ((N - 1) % 3) := by
  have sp : span (SkewGluing.rotate F) = N := by rw [span_rotate, R.span_eq]
  have flip : ∀ p ≤ N, Seat N ((N - 1) % 3) p ↔ Seat N 1 (N - p) := by
    intro p _
    unfold Seat
    omega
  refine ⟨isConnectedSkew_rotate R.connected, sp, fun p => ?_, fun p => ?_⟩
  · have m : p ∈ boundaryX (SkewGluing.rotate F) ↔ p ≤ N ∧ N - p ∈ boundaryY F := by
      have := mem_boundaryY_rotate (isConnectedSkew_rotate R.connected) (k := N - p)
      rw [SkewGluing.rotate_rotate, sp] at this
      constructor
      · intro h
        have pN : p ≤ N := by
          simp only [boundaryX, mem_filter, mem_range, sp] at h
          omega
        exact ⟨pN, this.2 ⟨by omega, by rwa [show N - (N - p) = p by omega]⟩⟩
      · rintro ⟨pN, h⟩
        have z := (this.1 h).2
        rwa [show N - (N - p) = p by omega] at z
    rw [m]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      exact (flip p pN).2 ((R.inputs (N - p)).1 ⟨h, by omega⟩)
    · intro s
      have pN : p ≤ N := le_of_lt s.2.1
      exact ⟨⟨pN, ((R.inputs (N - p)).2 ((flip p pN).1 s)).1⟩, ne_of_lt s.2.1⟩
  · have m := mem_boundaryY_rotate R.connected (k := p)
    rw [R.span_eq] at m
    rw [m]
    constructor
    · rintro ⟨⟨pN, h⟩, ne⟩
      exact (flip p pN).2 ((R.tests (N - p)).1 ⟨h, by omega⟩)
    · intro s
      have pN : p ≤ N := le_of_lt s.2.1
      exact ⟨⟨pN, ((R.tests (N - p)).2 ((flip p pN).1 s)).1⟩, ne_of_gt s.1⟩

/-- The cycle: `1` on the residue `1`, `-1` on the residue of the turn. -/
noncomputable def cycle (N : ℕ) (z : ZMod 3) : HField :=
  ((if z = 1 then 1 else 0) - if z = ((N - 1 : ℕ) : ZMod 3) then 1 else 0 : ℤ)

theorem cast_seat (i r : ℕ) (r3 : r < 3) : (i : ZMod 3) = r ↔ i % 3 = r := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt r3]

/-- Everything but the cycle: two coequal words of span `N` with the hypotheses of the lemma. -/
theorem words {N : ℕ} (N0 : 3 ≤ N) :
    ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) N)
      (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0),
      LowerFacts (h.board 0 hreach) 3 (N % 3) (cycle N) ∧
        (∀ c, LargeZero (h.board 0 hreach) 3 c) ∧ (∀ k < N, heightB F k = 1) := by
  obtain ⟨F, R, cuts⟩ := exists_first (N := N) (by omega)
  have R' := turned R
  have h : Coequal F (SkewGluing.rotate F) N :=
    ⟨R.connected, R'.connected, (cellSchur_rotate F).symm, R.span_eq⟩
  have large : ∀ hreach c, LargeZero (h.board 0 hreach) 3 c := fun hreach c =>
    largeZero_of_cuts fun x hx => ⟨x, le_rfl, by omega, cuts x (by omega)⟩
  have hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0 := by
    intro i j ij
    have across : ∀ {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N),
        heightB D i = 1 → SkewExistenceAyb.ent (cM hD hN) i j = 0 := by
      intro D hD hN hi
      have := cM_eq_zero_of_cut hD hN (c := i) (i := i) (j := N - j)
        ⟨by rw [hN]; omega, hi⟩ le_rfl (by omega) (by omega)
      rwa [show N - (N - j) = j by omega] at this
    have turn : heightB (SkewGluing.rotate F) i = 1 := by
      rw [Induction.heightB_rotate R.connected (by rw [R.span_eq]; omega), R.span_eq]
      exact cuts _ (by omega)
    have e : SkewExistenceAyb.ent h.xM i j
        = SkewExistenceAyb.ent (cM h.right h.span_right) i j
          - SkewExistenceAyb.ent (cM h.left h.span_left) i j := by
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega)]
      rfl
    rw [e, across h.right h.span_right turn, across h.left h.span_left (cuts i (by omega)),
      sub_self]
  have value : ∀ v i : ℕ, v ≤ 2 → v ≤ i → i ≤ N → (h.board 0 hreach).arm v i
      = (-∑ t ∈ Finset.range (v + 1), if Seat N ((N - 1) % 3) (i - t)
            then inv R'.connected t * inv (isConnectedSkew_rotate R'.connected) (v - t) else 0)
        - -∑ t ∈ Finset.range (v + 1), if Seat N 1 (i - t)
            then inv R.connected t * inv (isConnectedSkew_rotate R.connected) (v - t) else 0 := by
    intro v i v2 vi iN
    have e : SkewExistenceAyb.ent h.xM i (N - (i - v))
        = SkewExistenceAyb.ent (cM R'.connected R'.span_eq) i (N - (i - v))
          - SkewExistenceAyb.ent (cM R.connected R.span_eq) i (N - (i - v)) := by
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega)]
      rfl
    rw [arm_eq_ent vi iN, e, entry R' v2 vi iN, entry R v2 vi iN]
  -- at the grades `1`, `2` the two ends of the span do not matter
  have full : ∀ {D : Diagram} {r : ℕ} (S : Ribbon D N r),
      Ribbon (SkewGluing.rotate D) N ((N - r) % 3) → ∀ v i : ℕ, 0 < v → v ≤ 2 → v ≤ i → i ≤ N →
      (∑ t ∈ Finset.range (v + 1), if Seat N r (i - t)
          then inv S.connected t * inv (isConnectedSkew_rotate S.connected) (v - t) else 0)
        = ∑ t ∈ Finset.range (v + 1), if (i - t) % 3 = r
          then inv S.connected t * inv (isConnectedSkew_rotate S.connected) (v - t) else 0 := by
    intro D r S S' v i v0 v2 vi iN
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases m : (i - t) % 3 = r
    swap
    · rw [ite_eq_right m, ite_eq_right fun s => m s.2.2]
    rw [ite_eq_left m]
    by_cases s : Seat N r (i - t)
    · rw [ite_eq_left s]
    rw [ite_eq_right s]
    unfold Seat at s
    rcases (by omega : i - t = 0 ∨ i - t = N) with z | z
    · have r0 : r = 0 := by omega
      subst r0
      have : t = v := by omega
      rw [this, inv_eq_zero S v0 (by omega), zero_mul]
    · have t0 : t = 0 := by omega
      have r0 : (N - r) % 3 = 0 := by omega
      rw [r0] at S'
      have z' : inv (isConnectedSkew_rotate S.connected) v = 0 := inv_eq_zero S' v0 (by omega)
      rw [t0, Nat.sub_zero, z', mul_zero]
  have diag : ∀ i, 0 < i → i < N → (h.board 0 hreach).arm 0 i = cycle N i := by
    intro i i0 iN
    rw [value 0 i (by omega) (by omega) iN.le]
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, inv_zero, mul_one]
    have a : Seat N ((N - 1) % 3) i ↔ (i : ZMod 3) = ((N - 1 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff']
      unfold Seat
      omega
    have b : Seat N 1 i ↔ (i : ZMod 3) = 1 := by
      have e := cast_seat i 1 (by omega)
      rw [Nat.cast_one] at e
      rw [e]
      unfold Seat
      omega
    simp only [cycle, a, b, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
    ring
  refine ⟨F, h, hreach, ?_, large hreach, cuts⟩
  refine
    { zero := rfl
      deriv := fun _ _ _ _ _ e => ?_
      span := show (N : ZMod 3) = ((N % 3 : ℕ) : ZMod 3) from (ZMod.natCast_mod N 3).symm
      odd := fun z => ?_
      diag := fun i i0 il _ => diag i i0 il
      arms := fun v v0 vb i vi il _ => ?_ }
  · change SkewExistenceAyb.ent h.xM _ _ = SkewExistenceAyb.ent h.xM _ _ at e
    exact congrArg (fun z => ∑ n ∈ Finset.Ico 1 N,
      SkewExistenceAyb.ent (hankelInv N (wS h.left)) n _ * dh n.toPNat' z) e
  · have c : ((N % 3 : ℕ) : ZMod 3) = ((N - 1 : ℕ) : ZMod 3) + 1 := by
      rw [← Nat.cast_add_one, ZMod.natCast_eq_natCast_iff']
      omega
    have flip : ∀ a z : ZMod 3, (a + 1 - z = 1 ↔ z = a) ∧ (a + 1 - z = a ↔ z = 1) := by decide
    rw [c]
    simp only [cycle, (flip _ z).1, (flip _ z).2, ← Int.cast_neg, neg_sub]
  · change i + 3 ≤ N at il
    have S' : Ribbon (SkewGluing.rotate (SkewGluing.rotate F)) N ((N - (N - 1) % 3) % 3) := by
      rw [SkewGluing.rotate_rotate, show (N - (N - 1) % 3) % 3 = 1 by omega]
      exact R
    have S : Ribbon (SkewGluing.rotate F) N ((N - 1) % 3) := R'
    rw [value v (i + 3) (by omega) (by omega) (by omega), value v i (by omega) vi (by omega),
      full R' S' v (i + 3) v0 (by omega) (by omega) (by omega),
      full R' S' v i v0 (by omega) vi (by omega),
      full R S v (i + 3) v0 (by omega) (by omega) (by omega),
      full R S v i v0 (by omega) vi (by omega)]
    have shift : ∀ t ∈ Finset.range (v + 1), (i + 3 - t) % 3 = (i - t) % 3 := by
      intro t ht
      rw [Finset.mem_range] at ht
      omega
    congr 1
    · exact congrArg _ (Finset.sum_congr rfl fun t ht => by rw [shift t ht])
    · exact congrArg _ (Finset.sum_congr rfl fun t ht => by rw [shift t ht])

end SkewExistenceAyb.Boxes.CutWord

namespace SkewExistenceAyb.Boxes

open Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.Boxes.CutInstance CutWord

/-- A cycle with `B 1 = 1` has least period `3` when it vanishes at most once. -/
theorem cycle_least (N : ℕ) (B1 : CutWord.cycle N 1 ≠ 0)
    (ne : CutWord.cycle N 0 ≠ CutWord.cycle N 1 ∨ CutWord.cycle N 2 ≠ CutWord.cycle N 1) :
    CutWord.cycle N ≠ 0 ∧ ∀ p, Periodic (CutWord.cycle N) p → p = 0 := by
  refine ⟨fun h => B1 (congrFun h 1), fun p hp => ?_⟩
  have all : ∀ q : ZMod 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  have gen : ∀ q : ZMod 3, q ≠ 0 → Periodic (CutWord.cycle N) q →
      ∀ z, CutWord.cycle N z = CutWord.cycle N 1 := by
    intro q q0 per z
    have reach : ∀ q z : ZMod 3, q ≠ 0 → z = 1 ∨ z = 1 + q ∨ z = 1 + q + q := by decide
    rcases reach q z q0 with e | e | e
    · rw [e]
    · rw [e, per]
    · rw [e, per, per]
  by_contra p0
  rcases ne with n | n
  exacts [n (gen p p0 hp 0), n (gen p p0 hp 2)]

/-- **The hypotheses of `lem:two-cuts` at `b = 3`, `c = 0`, on two coequal words** of span `12`:
a nonzero cycle of least period `3`, `LowerFacts`, `LargeZero`, and the cuts before `3` and after
`3`. -/
theorem cut_words_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 12)
      (hreach : ∀ i j, i + j + 0 < 12 → SkewExistenceAyb.ent h.xM i j = 0)
      (B : ZMod 3 → HField),
      B ≠ 0 ∧ (∀ p, Periodic B p → p = 0) ∧ LowerFacts (h.board 0 hreach) 3 0 B ∧
        LargeZero (h.board 0 hreach) 3 0 ∧ heightB F (3 - 1) = 1 ∧ heightB F 3 = 1 := by
  obtain ⟨F, h, hreach, L, Z, cuts⟩ := words (N := 12) (by omega)
  have c : ((12 - 1 : ℕ) : ZMod 3) = 2 := by decide
  have v1 : CutWord.cycle 12 1 = 1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_left rfl, ite_eq_right (show ¬(1 : ZMod 3) = 2 by decide), sub_zero,
      Int.cast_one]
  have v0 : CutWord.cycle 12 0 = 0 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(0 : ZMod 3) = 1 by decide),
      ite_eq_right (show ¬(0 : ZMod 3) = 2 by decide), sub_zero, Int.cast_zero]
  obtain ⟨n0, least⟩ := cycle_least 12 (by rw [v1]; exact one_ne_zero)
    (Or.inl (by rw [v0, v1]; exact zero_ne_one))
  exact ⟨F, _, h, hreach, CutWord.cycle 12, n0, least, L, Z 0, cuts _ (by omega),
    cuts _ (by omega)⟩

/-- **The same at `c = 1`, with `B 0 ≠ 0`**, on two coequal words of span `16`, with the cuts
before `3` and after `4`. -/
theorem cut_words_satisfiable_ne :
    ∃ (F G : Diagram) (h : Coequal F G 16)
      (hreach : ∀ i j, i + j + 0 < 16 → SkewExistenceAyb.ent h.xM i j = 0)
      (B : ZMod 3 → HField),
      B 0 ≠ 0 ∧ (∀ p, Periodic B p → p = 0) ∧ LowerFacts (h.board 0 hreach) 3 1 B ∧
        LargeZero (h.board 0 hreach) 3 1 ∧ heightB F (3 - 1) = 1 ∧ heightB F 4 = 1 := by
  obtain ⟨F, h, hreach, L, Z, cuts⟩ := words (N := 16) (by omega)
  have c : ((16 - 1 : ℕ) : ZMod 3) = 0 := by decide
  have v1 : CutWord.cycle 16 1 = 1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_left rfl, ite_eq_right (show ¬(1 : ZMod 3) = 0 by decide), sub_zero,
      Int.cast_one]
  have v0 : CutWord.cycle 16 0 = -1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(0 : ZMod 3) = 1 by decide), ite_eq_left rfl, zero_sub,
      Int.cast_neg, Int.cast_one]
  have v2 : CutWord.cycle 16 2 = 0 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(2 : ZMod 3) = 1 by decide),
      ite_eq_right (show ¬(2 : ZMod 3) = 0 by decide), sub_zero, Int.cast_zero]
  obtain ⟨-, least⟩ := cycle_least 16 (by rw [v1]; exact one_ne_zero)
    (Or.inr (by rw [v2, v1]; exact zero_ne_one))
  exact ⟨F, _, h, hreach, CutWord.cycle 16, by rw [v0]; exact neg_ne_zero.2 one_ne_zero, least,
    L, Z 1, cuts _ (by omega), cuts _ (by omega)⟩

/-- **The hypotheses of the free closing at `c = 1`, `B 0 ≠ 0`** on the pair of span `16`, with its
conclusion. -/
theorem cut_words_closing :
    ∃ (F G : Diagram) (h : Coequal F G 16)
      (hreach : ∀ i j, i + j + 0 < 16 → SkewExistenceAyb.ent h.xM i j = 0),
      ∀ T, 0 < T → T < 3 → T ≠ 1 → Closed (h.board 0 hreach) 3 1 T := by
  obtain ⟨F, h, hreach, L, Z, cuts⟩ := words (N := 16) (by omega)
  have c : ((16 - 1 : ℕ) : ZMod 3) = 0 := by decide
  have v1 : CutWord.cycle 16 1 = 1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_left rfl, ite_eq_right (show ¬(1 : ZMod 3) = 0 by decide), sub_zero,
      Int.cast_one]
  have v2 : CutWord.cycle 16 2 = 0 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(2 : ZMod 3) = 1 by decide),
      ite_eq_right (show ¬(2 : ZMod 3) = 0 by decide), sub_zero, Int.cast_zero]
  obtain ⟨-, least⟩ := cycle_least 16 (by rw [v1]; exact one_ne_zero)
    (Or.inr (by rw [v2, v1]; exact zero_ne_one))
  exact ⟨F, _, h, hreach, free_closing_of_reach (A := 3) (C := 4) L (by omega) ⟨5, rfl⟩ (by omega)
    (by decide) least (by omega) (by omega) ⟨1, rfl⟩ (by omega) (by omega) ⟨4, rfl⟩
    (cuts _ (by omega)) (cuts _ (by omega)) (Z 1)
    (columnsFree_of_cuts fun x hx => ⟨x, le_rfl, by omega, cuts x (by omega)⟩)⟩

/-- **`lem:two-cuts` applies to the pair of span `16`** (`c = 1`, `B 0 ≠ 0`): the first word has a
proper chart of period `3`. -/
theorem cut_words_chart :
    ∃ (F G : Diagram), Coequal F G 16 ∧
      ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = 3 := by
  obtain ⟨F, h, hreach, L, -, cuts⟩ := words (N := 16) (by omega)
  have c : ((16 - 1 : ℕ) : ZMod 3) = 0 := by decide
  have v1 : CutWord.cycle 16 1 = 1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_left rfl, ite_eq_right (show ¬(1 : ZMod 3) = 0 by decide), sub_zero,
      Int.cast_one]
  have v2 : CutWord.cycle 16 2 = 0 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(2 : ZMod 3) = 1 by decide),
      ite_eq_right (show ¬(2 : ZMod 3) = 0 by decide), sub_zero, Int.cast_zero]
  obtain ⟨n0, least⟩ := cycle_least 16 (by rw [v1]; exact one_ne_zero)
    (Or.inr (by rw [v2, v1]; exact zero_ne_one))
  exact ⟨F, _, h, two_cuts_of_cuts (b := 3) (c := 1) (A := 3) (C := 4) L (by omega) ⟨5, rfl⟩
    (by omega)
    (by decide)
    least n0 (by omega) (by omega) ⟨1, rfl⟩ (by omega) (by omega) ⟨4, rfl⟩ (cuts _ (by omega))
    (cuts _ (by omega)) fun x hx => ⟨x, le_rfl, by omega, cuts x (by omega)⟩⟩

/-- The individual differences of this pair vanish at every reach below `3`. -/
theorem cut_words_vanish :
    ∃ (F G : Diagram) (h : Coequal F G 12)
      (hreach : ∀ i j, i + j + 0 < 12 → SkewExistenceAyb.ent h.xM i j = 0),
      (h.board 0 hreach).arm 0 1 ≠ 0 ∧
        ∀ T < 3, ∀ x, cutDiff (h.board 0 hreach) 3 0 T x = 0 := by
  obtain ⟨F, G, h, hreach, B, B0, least, L, Z, cutA, cutC⟩ := cut_words_satisfiable
  refine ⟨F, G, h, hreach, ?_, lower_differences_vanish_of_reach (A := 3) (C := 3) L (by omega)
    ⟨4, rfl⟩ (by omega) (by decide) least (by omega) (by omega) ⟨1, rfl⟩ (by omega) (by omega)
    ⟨3, rfl⟩ cutA cutC Z⟩
  intro z
  have d := L.diag 1 Nat.one_pos (show 1 < 12 by omega) (fun _ => by omega)
  rw [z] at d
  refine B0 (funext fun i => ?_)
  have b1 : B 1 = 0 := by exact_mod_cast d.symm
  have b0 : B 0 = 0 := by
    have o := L.odd 0
    rw [Nat.cast_zero, sub_zero] at o
    have : (2 : HField) * B 0 = 0 := by linear_combination o
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have b2 : B 2 = 0 := by
    have o := L.odd 1
    rw [show ((0 : ℕ) : ZMod 3) - 1 = 2 by decide, b1, neg_zero] at o
    exact o
  have all : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases all i with e | e | e <;> rw [e] <;> assumption

end SkewExistenceAyb.Boxes
