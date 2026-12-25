/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutHigher
import SkewExistenceAyb.Placements.Idempotence

/-!
# Compensated idempotence on the lower comparison

`(B x + B (x + T)) D x = 0` of `eq:cut-difference` is derived on the matrices from
`-C M Y - Y M C = Y + Y M Y`, where `M = H_W T_H` has the entry `(W H)[N - p - q]`: the multiplier
of a left extension to a position of phase `0`, and of a right extension to a position of phase `c`,
is a zeroth column of `Y M`, which vanishes by heat annihilation (`column_zero`).

`lower_differences_vanish_of_reach` then has the single input `LargeZero`, and `LargeZero` holds
when every `b` consecutive positions contain a cut (`largeZero_of_cuts`).

**Differs from the paper's route.**  No domain and no gauge is used: the long entries enter only
through `LargeZero`.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function Matrix SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements
open PowerSeries (coeff)

variable {F G : Diagram} {N b c A C T : ℕ} {B : ZMod b → HField}

/-- The coefficients of `W H`, the entries of the compensator. -/
noncomputable def compW (h : Coequal F G N) (n : ℕ) : HField := coeff n (wS h.left * hS)

theorem compW_zero (h : Coequal F G N) : compW h 0 = 1 := by
  have u : ∀ {D : Diagram} (hD : IsConnectedSkew D), PowerSeries.constantCoeff (uS hD) = 1 := by
    intro D hD
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
  have hh : PowerSeries.constantCoeff hS = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, PowerSeries.coeff_mk]
    simp [hK, hPos]
  rw [compW, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, wS, map_mul, u, u, hh]
  ring

theorem compensator_apply (h : Coequal F G N) (p q : Fin (N + 1)) :
    h.compensator p q
      = if (p : ℕ) + q ≤ N then compW h (N - p - q) else 0 := by
  have e : h.compensator = (toep N (wS h.left * hS)).submatrix Fin.rev id := by
    rw [← toep_mul]
    rfl
  have rv : (p.rev : ℕ) = N - p := by
    rw [Fin.val_rev]
    omega
  have pN := p.isLt
  rw [e, submatrix_apply, toep, of_apply, id_eq]
  by_cases hq : (p : ℕ) + q ≤ N
  · rw [ite_eq_left (show q ≤ p.rev from by rw [Fin.le_def, rv]; omega), ite_eq_left hq, rv]
    rfl
  · rw [ite_eq_right (show ¬q ≤ p.rev from by rw [Fin.le_def, rv]; omega), ite_eq_right hq]

/-- **Heat annihilation**: the zeroth column of `C_A H_W T_H` vanishes. -/
theorem cM_compensator_column {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N)
    (p : Fin (N + 1)) : (cM hD hN * (hankelW N (wS hD) * toep N hS)) p 0 = 0 := by
  have hw : PowerSeries.constantCoeff (wS hD) ≠ 0 := constantCoeff_wS _
  have e : cM hD hN * (hankelW N (wS hD) * toep N hS)
      = -(toep N (uS hD)⁻¹ * (lM hD hN * toep N (uS hD * hS))) := by
    rw [cM, Matrix.mul_assoc, ← Matrix.mul_assoc (hankelInv N (wS hD)), hankelInv_mul hw,
      Matrix.one_mul, qM, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, toep_mul]
  have zero : ∀ y, (lM hD hN * toep N (uS hD * hS)) y 0 = 0 := by
    intro y
    rw [mul_apply]
    refine sum_eq_zero fun x _ => ?_
    by_cases nz : lM hD hN y x = 0
    · rw [nz, zero_mul]
    obtain ⟨-, xX, xN⟩ := (isProperInv_lM hD hN).support y x nz
    have v : toep N (uS hD * hS) x 0 = vA hD x := by
      rw [toep, of_apply, ite_eq_left (Fin.zero_le x), Fin.val_zero, Nat.sub_zero, mul_comm,
        coeff_hS_mul_uS]
    rw [v, show vA hD x = 0 from (isInput_uA hD).test x xX (by omega), mul_zero]
  rw [e, Matrix.neg_apply, mul_apply, neg_eq_zero]
  exact sum_eq_zero fun y _ => by rw [zero, mul_zero]

theorem column_zero (h : Coequal F G N) (p : Fin (N + 1)) : (h.xM * h.compensator) p 0 = 0 := by
  have e : hankelW N (wS h.right) = hankelW N (wS h.left) := by
    unfold hankelW
    rw [← toep_wS_eq h.left h.right h.schur h.span_left]
  have r := cM_compensator_column h.right h.span_right p
  rw [e] at r
  rw [Coequal.xM, Matrix.sub_mul, Matrix.sub_apply, Coequal.compensator, r,
    cM_compensator_column h.left h.span_left p, sub_zero]

/-! ## The entry of the identity -/

variable {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}

/-- The multiplier of the left extensions of total offset `s` at the start `x`. -/
noncomputable def mulL (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (s x : ℕ) : HField :=
  ∑ u ∈ range (s + 1), compW h (s - u) * (h.board 0 hreach).arm u x

/-- The multiplier of the right extensions of total offset `s` at the closing `j`. -/
noncomputable def mulR (h : Coequal F G N)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0) (s j : ℕ) : HField :=
  ∑ u ∈ range (s + 1), compW h (s - u) * (h.board 0 hreach).arm u (j + u)

/-- `arm u i` as an entry of `Y`. -/
theorem arm_eq_ent {u i : ℕ} (ui : u ≤ i) (iN : i ≤ N) :
    (h.board 0 hreach).arm u i = SkewExistenceAyb.ent h.xM i (N - (i - u)) := by
  change (if i + 0 ≤ N + u then SkewExistenceAyb.ent h.xM i (N + u - 0 - i) else 0) = _
  rw [ite_eq_left (by omega), show N + u - 0 - i = N - (i - u) by omega]

theorem arm_pad {u i : ℕ} (ui : i < u) : (h.board 0 hreach).arm u i = 0 :=
  Board.arm_eq_zero _ (by change 0 + i < u; omega)

/-- Heat annihilation on the arms. -/
theorem mulL_self {x : ℕ} (xN : x ≤ N) : mulL h hreach x x = 0 := by
  have z := column_zero h ⟨x, by omega⟩
  rw [mul_apply] at z
  have e : ∀ p : Fin (N + 1), h.xM ⟨x, by omega⟩ p * h.compensator p 0
      = SkewExistenceAyb.ent h.xM x p * compW h (N - p) := by
    intro p
    have pN := p.isLt
    rw [compensator_apply]
    simp only [Fin.val_zero, Nat.add_zero, Nat.sub_zero]
    rw [ent_of_lt _ (by omega) p.isLt]
    exact congrArg _ (ite_eq_left (show (p : ℕ) ≤ N by omega))
  rw [sum_congr rfl fun p _ => e p,
    Fin.sum_univ_eq_sum_range (fun p => SkewExistenceAyb.ent h.xM x p * compW h (N - p))] at z
  -- only the positions `p ≥ N - x` contribute
  rw [show N + 1 = (N - x) + (x + 1) by omega, sum_range_add,
    sum_eq_zero (s := range (N - x)) (fun p hp => by
      rw [mem_range] at hp
      rw [hreach x p (by omega), zero_mul]), zero_add] at z
  unfold mulL
  refine Eq.trans (sum_congr rfl fun u hu => ?_) z
  rw [mem_range] at hu
  rw [arm_eq_ent (by omega) xN, show N - (x - u) = N - x + u by omega,
    show N - (N - x + u) = x - u by omega, mul_comm]

/-- **The entry of `-C M Y - Y M C = Y + Y M Y`** at `(x, x + T)`. -/
theorem idempotence_entry {x : ℕ} (xT : x + T ≤ N) :
    -(∑ s ∈ range (N + 1), mulR h hreach s (x + T) * (h.board 0 hreach).ent x (x + T + s : ℕ))
      - ∑ s ∈ range (N + 1), mulL h hreach s x
          * (h.board 0 hreach).ent ((x : ℤ) - s) (x + T : ℕ)
      = if T = 0 then (h.board 0 hreach).arm 0 x + (h.board 0 hreach).arm 0 x ^ 2 else 0 := by
  set Bd := h.board 0 hreach with hBd
  have lN : Bd.l = N := rfl
  have xN : x ≤ N := by omega
  set row : Fin (N + 1) := ⟨x, by omega⟩ with hrow
  set col : Fin (N + 1) := ⟨N - (x + T), by omega⟩ with hcol
  have I := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) HField => M row col)
    h.xM_idempotence
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply] at I
  -- the entries in interval coordinates
  have cE : ∀ (i j : ℕ) (hi : i < N + 1) (hj : j ≤ N),
      cM h.left h.span_left ⟨i, hi⟩ ⟨N - j, by omega⟩ = Bd.ent i j := by
    intro i j hi hj
    change _ = cint (SkewExistenceAyb.ent (cM h.left h.span_left)) i ((N : ℤ) - j)
    rw [cint, ite_eq_left (by omega), show ((i : ℤ)).toNat = i by omega,
      show ((N : ℤ) - j).toNat = N - j by omega, ent_of_lt _ hi (by omega)]
  have yE : ∀ (i j : ℕ) (hi : i < N + 1) (hj : j < N + 1),
      h.xM ⟨i, hi⟩ ⟨j, hj⟩ = SkewExistenceAyb.ent h.xM i j := fun i j hi hj =>
    (ent_of_lt _ hi hj).symm
  -- the first product
  have first : (cM h.left h.span_left * h.compensator * h.xM) row col
      = ∑ s ∈ range (N + 1), mulR h hreach s (x + T) * Bd.ent x (x + T + s : ℕ) := by
    set t : ℕ → ℕ → HField := fun u v =>
      compW h v * Bd.arm u (x + T + u) * Bd.ent x (x + T + u + v : ℕ) with ht
    have inner : ∀ m ≤ N, (∑ q ∈ range (N + 1),
          (if q ≤ m then compW h (m - q) else 0) * SkewExistenceAyb.ent h.xM q (N - (x + T)))
        = ∑ u ∈ range (N + 1), if x + T + u ≤ m
            then compW h (m - (x + T + u)) * Bd.arm u (x + T + u) else 0 := by
      intro m mN
      rw [show N + 1 = (x + T) + (N - (x + T) + 1) by omega, sum_range_add,
        sum_eq_zero (s := range (x + T)) (fun q hq => by
          rw [mem_range] at hq
          rw [hreach q (N - (x + T)) (by omega), mul_zero]), zero_add,
        show x + T + (N - (x + T) + 1) = N - (x + T) + 1 + (x + T) by omega,
        sum_range_add _ (N - (x + T) + 1),
        sum_eq_zero (s := range (x + T)) (fun u _ => by
          rw [ite_eq_right (by omega : ¬x + T + (N - (x + T) + 1 + u) ≤ m)]), add_zero]
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [ite_mul, zero_mul, arm_eq_ent (by omega) (by omega),
        show N - (x + T + u - u) = N - (x + T) by omega]
    have e : (cM h.left h.span_left * h.compensator * h.xM) row col
        = ∑ m ∈ range (N + 1), Bd.ent x m * ∑ q ∈ range (N + 1),
            (if q ≤ m then compW h (m - q) else 0)
              * SkewExistenceAyb.ent h.xM q (N - (x + T)) := by
      rw [Matrix.mul_assoc, mul_apply, ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun p _ => ?_
      have pN := p.isLt
      have m : N + 1 - 1 - (p : ℕ) = N - p := by omega
      rw [m, ← cE x (N - p) (by omega) (by omega)]
      congr 1
      · exact congrArg _ (Fin.ext (by simp only; omega))
      rw [mul_apply, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun q _ => ?_
      have qN := q.isLt
      rw [compensator_apply, yE q (N - (x + T)) q.isLt]
      by_cases hq : (p : ℕ) + q ≤ N
      · rw [ite_eq_left hq, ite_eq_left (by omega : (q : ℕ) ≤ N - p),
          show N - (p : ℕ) - q = N - p - q from rfl]
      · rw [ite_eq_right hq, ite_eq_right (by omega : ¬(q : ℕ) ≤ N - p)]
    have swap : ∑ m ∈ range (N + 1), Bd.ent x m * ∑ q ∈ range (N + 1),
            (if q ≤ m then compW h (m - q) else 0) * SkewExistenceAyb.ent h.xM q (N - (x + T))
        = ∑ u ∈ range (N + 1), ∑ v ∈ range (N + 1), t u v := by
      rw [sum_congr rfl fun m hm => by
        rw [inner m (by rw [mem_range] at hm; omega), mul_sum]]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have past : ∀ v, N < x + T + u + v → t u v = 0 := by
        intro v big
        rw [ht]
        dsimp only
        rw [ent_past (Bd := Bd) (y := ((x + T + u + v : ℕ) : ℤ)) (by rw [lN]; exact_mod_cast big),
          mul_zero]
      rcases le_or_gt (x + T + u) N with le | gt
      swap
      · rw [sum_eq_zero fun m hm => by
          rw [mem_range] at hm
          rw [ite_eq_right (by omega : ¬x + T + u ≤ m), mul_zero],
          sum_eq_zero fun v _ => past v (by omega)]
      rw [show N + 1 = (x + T + u) + (N - (x + T + u) + 1) by omega, sum_range_add,
        sum_eq_zero (s := range (x + T + u)) (fun m hm => by
          rw [mem_range] at hm
          rw [ite_eq_right (by omega : ¬x + T + u ≤ m), mul_zero]), zero_add]
      rw [show x + T + u + (N - (x + T + u) + 1) = N - (x + T + u) + 1 + (x + T + u) by omega,
        sum_range_add _ (N - (x + T + u) + 1),
        sum_eq_zero (s := range (x + T + u)) (fun v _ => past _ (by omega)), add_zero]
      refine sum_congr rfl fun v _ => ?_
      rw [ite_eq_left (by omega : x + T + u ≤ x + T + u + v),
        show x + T + u + v - (x + T + u) = v by omega, ht]
      ring
    rw [e, swap]
    -- group by the total offset
    have anti : ∑ u ∈ range (N + 1), ∑ v ∈ range (N + 1), t u v
        = ∑ s ∈ range (N + 1), ∑ u ∈ range (s + 1), t u (s - u) := by
      rw [sum_range_diag_flip (N + 1) t]
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [show N + 1 = N + 1 - u + u by omega, sum_range_add,
        show N + 1 - u + u - u = N + 1 - u by omega]
      refine (add_eq_left.2 (sum_eq_zero fun v _ => ?_))
      rw [ht]
      dsimp only
      rw [ent_past (Bd := Bd) (y := ((x + T + u + (N + 1 - u + v) : ℕ) : ℤ)) (by rw [lN]; omega),
        mul_zero]
    rw [anti]
    refine sum_congr rfl fun s _ => ?_
    unfold mulR
    rw [sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [ht]
    dsimp only
    rw [← hBd, show x + T + u + (s - u) = x + T + s by omega]
  -- the second product
  have second : (h.xM * h.compensator * cM h.left h.span_left) row col
      = ∑ s ∈ range (N + 1), mulL h hreach s x * Bd.ent ((x : ℤ) - s) (x + T : ℕ) := by
    set t : ℕ → ℕ → HField := fun u v =>
      Bd.arm u x * compW h v * Bd.ent ((x : ℤ) - u - v) (x + T : ℕ) with ht
    have e : (h.xM * h.compensator * cM h.left h.span_left) row col
        = ∑ p ∈ range (N + 1), SkewExistenceAyb.ent h.xM x p * ∑ q ∈ range (N + 1),
            (if p + q ≤ N then compW h (N - p - q) else 0) * Bd.ent q (x + T : ℕ) := by
      rw [Matrix.mul_assoc, mul_apply, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun p _ => ?_
      rw [yE x p (by omega) p.isLt, mul_apply, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      rw [compensator_apply, ← cE q (x + T) q.isLt xT]
    have swap : ∑ p ∈ range (N + 1), SkewExistenceAyb.ent h.xM x p * ∑ q ∈ range (N + 1),
            (if p + q ≤ N then compW h (N - p - q) else 0) * Bd.ent q (x + T : ℕ)
        = ∑ u ∈ range (N + 1), ∑ v ∈ range (N + 1), t u v := by
      have zt : ∀ u v, x < u + v → t u v = 0 := by
        intro u v big
        rw [ht]
        dsimp only
        rw [ent_neg (by omega : (x : ℤ) - u - v < 0), mul_zero]
      rw [show N + 1 = (N - x) + (x + 1) by omega, sum_range_add,
        sum_eq_zero (s := range (N - x)) (fun p hp => by
          rw [mem_range] at hp
          rw [hreach x p (by omega), zero_mul]), zero_add,
        show N - x + (x + 1) = x + 1 + (N - x) by omega,
        sum_range_add (fun u => ∑ v ∈ range (x + 1 + (N - x)), t u v) (x + 1),
        sum_eq_zero (s := range (N - x)) (fun u _ => sum_eq_zero fun v _ => zt _ _ (by omega)),
        add_zero]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      have m : N - (N - x + p) = x - p := by omega
      have qs : x + 1 + (N - x) = (x - p + 1) + (N - (x - p)) := by omega
      rw [qs, sum_range_add,
        sum_eq_zero (s := range (N - (x - p))) (fun q _ => by
          rw [ite_eq_right (by omega : ¬N - x + p + (x - p + 1 + q) ≤ N), zero_mul]), add_zero,
        sum_range_add (fun v => t p v) (x - p + 1),
        sum_eq_zero (s := range (N - (x - p))) (fun v _ => zt _ _ (by omega)), add_zero,
        mul_sum, ← sum_range_reflect (fun v => t p v)]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_range] at hq
      have ev : x - p + 1 - 1 - q = x - p - q := by omega
      rw [ite_eq_left (by omega : N - x + p + q ≤ N), ht]
      dsimp only
      rw [ev, arm_eq_ent (by omega) xN, show N - (x - p) = N - x + p by omega,
        show N - (N - x + p) - q = x - p - q by omega,
        show (x : ℤ) - (p : ℕ) - (x - p - q : ℕ) = q by omega]
      ring
    rw [e, swap]
    have anti : ∑ u ∈ range (N + 1), ∑ v ∈ range (N + 1), t u v
        = ∑ s ∈ range (N + 1), ∑ u ∈ range (s + 1), t u (s - u) := by
      rw [sum_range_diag_flip (N + 1) t]
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [show N + 1 = N + 1 - u + u by omega, sum_range_add,
        show N + 1 - u + u - u = N + 1 - u by omega]
      refine (add_eq_left.2 (sum_eq_zero fun v _ => ?_))
      rw [ht]
      dsimp only
      rw [ent_neg (by omega : (x : ℤ) - u - (N + 1 - u + v : ℕ) < 0), mul_zero]
    rw [anti]
    refine sum_congr rfl fun s _ => ?_
    unfold mulL
    rw [sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [ht]
    dsimp only
    rw [← hBd, show (x : ℤ) - u - (s - u : ℕ) = (x : ℤ) - s by omega]
    ring
  -- the right side
  have right : h.xM row col + (h.xM * h.compensator * h.xM) row col
      = if T = 0 then Bd.arm 0 x + Bd.arm 0 x ^ 2 else 0 := by
    have prod : (h.xM * h.compensator * h.xM) row col
        = if T = 0 then Bd.arm 0 x ^ 2 else 0 := by
      have term : ∀ p q : Fin (N + 1),
          h.xM row p * h.compensator p q * h.xM q col
            = if T = 0 ∧ (p : ℕ) = N - x ∧ (q : ℕ) = x then Bd.arm 0 x ^ 2 else 0 := by
        intro p q
        have pN := p.isLt
        have qN := q.isLt
        rw [compensator_apply, yE x p (by omega) p.isLt, yE q (N - (x + T)) q.isLt]
        by_cases s : T = 0 ∧ (p : ℕ) = N - x ∧ (q : ℕ) = x
        · obtain ⟨s1, s2, s3⟩ := s
          have a : Bd.arm 0 x = SkewExistenceAyb.ent h.xM x (N - x) := by
            rw [arm_eq_ent (Nat.zero_le _) xN, Nat.sub_zero]
          rw [ite_eq_left (by omega : (p : ℕ) + q ≤ N),
            ite_eq_left (show T = 0 ∧ (p : ℕ) = N - x ∧ (q : ℕ) = x from ⟨s1, s2, s3⟩), s1, s2, s3,
            Nat.add_zero, show N - (N - x) - x = 0 by omega, compW_zero, a]
          ring
        rw [ite_eq_right s]
        rcases lt_or_ge (x + p) N with a | a
        · rw [hreach x p (by omega), zero_mul, zero_mul]
        rcases lt_or_ge (q + (N - (x + T))) N with b' | b'
        · rw [hreach q (N - (x + T)) (by omega), mul_zero]
        rw [ite_eq_right (fun le : (p : ℕ) + q ≤ N => s (by omega)), mul_zero, zero_mul]
      rw [mul_apply, sum_congr rfl fun q _ => by rw [mul_apply, sum_mul], sum_comm,
        sum_congr rfl fun p _ => sum_congr rfl fun q _ => term p q]
      by_cases s : T = 0
      · rw [ite_eq_left s, sum_eq_single (⟨N - x, by omega⟩ : Fin (N + 1)),
          sum_eq_single (⟨x, by omega⟩ : Fin (N + 1))]
        · rw [ite_eq_left ⟨s, rfl, rfl⟩]
        · exact fun q _ ne => ite_eq_right fun d => ne (Fin.ext d.2.2)
        · exact fun d => absurd (mem_univ _) d
        · exact fun p _ ne => sum_eq_zero fun q _ => ite_eq_right fun d => ne (Fin.ext d.2.1)
        · exact fun d => absurd (mem_univ _) d
      · rw [ite_eq_right s]
        exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => ite_eq_right fun d => s d.1
    rw [prod, yE x (N - (x + T)) (by omega) (by omega)]
    by_cases s : T = 0
    · rw [ite_eq_left s, ite_eq_left s, arm_eq_ent (Nat.zero_le _) xN, Nat.sub_zero, s,
        Nat.add_zero]
    · rw [ite_eq_right s, ite_eq_right s, hreach x (N - (x + T)) (by omega), add_zero]
  rw [first, second, right] at I
  exact I

/-! ## The diagonal identity -/

/-- **`(B x + B (x + T)) D x = 0`**, the second identity of `eq:cut-difference`. -/
theorem cut_diagonal (L : LowerFacts (h.board 0 hreach) b c B)
    (K : BoardCuts (h.board 0 hreach) b A C) (cb : c < b) (Tb : T < b)
    (Z : LargeZero (h.board 0 hreach) b c) (ih : Above (h.board 0 hreach) b c T) (x : ℕ) :
    (B x + B ((x : ZMod b) + T)) * cutDiff (h.board 0 hreach) b c T x = 0 := by
  by_cases priv : 0 < x ∧ x + b + T < (h.board 0 hreach).l ∧ (x : ZMod b) ≠ 0 ∧
      (x : ZMod b) + T ≠ c
  swap
  · rw [cutDiff, ite_eq_right priv, mul_zero]
  obtain ⟨x0, fit, x1, x2⟩ := priv
  set Bd := h.board 0 hreach with hBd
  have lN : Bd.l = N := rfl
  rw [lN] at fit
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have xb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, self, add_zero]
  have lc : (N : ZMod b) = c := L.span
  have nd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  have per : ∀ u i : ℕ, 0 < u → u < b → u ≤ i → ¬b ∣ i → ∀ k, i + k * b ≤ N →
      Bd.arm u (i + k * b) = Bd.arm u i := fun u i u0 ub ui ni k le =>
    arm_period L u0 ub ui (fun _ _ => ni) k le
  -- the multiplier at phase `0` vanishes
  have zeroL : ∀ s y : ℕ, 0 < s → s < b → s ≤ y → y < N → ((y - s : ℕ) : ZMod b) = 0 →
      mulL h hreach s y = 0 := by
    intro s y s0 sb sy yN ph
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (y - s) b).1 ph
    rw [mul_comm] at hk
    have ey : y = s + k * b := by omega
    refine Eq.trans (sum_congr rfl fun u hu => ?_) (mulL_self (h := h) (hreach := hreach)
      (x := s) (by omega))
    rw [mem_range] at hu
    rw [← hBd]
    rcases Nat.eq_zero_or_pos u with u0 | u0
    · rcases Nat.eq_zero_or_pos k with k0 | k0
      · rw [ey, k0, zero_mul, add_zero]
      subst u0
      rw [ey, L.diag (s + k * b) (by omega) (by rw [lN]; omega) (fun _ => nd _ (by
          rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
          exact small s s0 sb)),
        L.diag s s0 (by rw [lN]; omega) (fun _ => nd _ (small s s0 sb)),
        Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
    rw [ey, per u s u0 (by omega) (by omega) (nd _ (small s s0 sb)) k (by omega)]
  have ni1 : c = 0 → ¬b ∣ x := fun _ => nd _ x1
  have niT : ∀ i : ℕ, (i : ZMod b) = x + T → c = 0 → ¬b ∣ i := fun i e c0 =>
    nd i (by rw [e]; rwa [c0, Nat.cast_zero] at x2)
  have armB : ∀ i : ℕ, 0 < i → i < N → (c = 0 → ¬b ∣ i) → Bd.arm 0 i = B i := fun i i0 iN ni =>
    L.diag i i0 (by rw [lN]; exact iN) ni
  -- the left extensions
  have left : ∀ s ∈ range (N + 1), 0 < s →
      mulL h hreach s x * Bd.ent ((x : ℤ) - s) (x + T : ℕ)
        = mulL h hreach s (x + b) * Bd.ent (((x + b : ℕ) : ℤ) - s) (x + b + T : ℕ) := by
    intro s _ s0
    rcases lt_or_ge (s + T) b with sm | big
    swap
    · have z : ∀ y : ℕ, (y : ZMod b) = x → y + T ≤ N → Bd.ent ((y : ℤ) - s) (y + T : ℕ) = 0 := by
        intro y ey yT
        rcases lt_or_ge y s with a | a
        · exact ent_neg (by omega)
        have := Z (y - s) (s + T) big (by rw [lN]; omega) (Or.inr (by
          rw [← Nat.cast_add, show y - s + (s + T) = y + T by omega, Nat.cast_add, ey]
          exact x2))
        rwa [show y - s + (s + T) = y + T by omega,
          show ((y - s : ℕ) : ℤ) = (y : ℤ) - s by omega] at this
      rw [z x rfl (by omega), z (x + b) xb (by omega), mul_zero, mul_zero]
    have sb : s < b := by omega
    rcases lt_or_ge x s with xs | sx
    · rw [ent_neg (by omega : (x : ℤ) - s < 0), mul_zero]
      have zc : ((x + b - s : ℕ) : ZMod b) ≠ 0 := by
        intro e
        rw [show x + b - s = b - (s - x) by omega] at e
        exact small (b - (s - x)) (by omega) (by omega) e
      obtain ⟨m, hm⟩ := K.dA
      have bA := K.bA
      have AN := K.AN
      rw [lN] at AN
      have m0 : 0 < m := by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e, mul_zero] at hm
        omega
      have Am : (m - 1) * b + b = A := by
        rw [Nat.sub_one_mul, hm, mul_comm b m]
        have := Nat.le_mul_of_pos_left b m0
        omega
      have end_ : x + b - s + (s + T) = x + T + b := by omega
      have t := ent_translate ih (r := s + T) (by omega) (by omega) (z := x + b - s) (by omega) zc
        (by rw [← Nat.cast_add, end_, Nat.cast_add, self, add_zero, Nat.cast_add]; exact x2)
        (m - 1) (by rw [lN]; omega)
      rw [K.zA (x + b - s + (m - 1) * b) _ (by omega) (by omega) (by rw [lN]; omega), end_] at t
      rw [show ((x + b : ℕ) : ℤ) - s = ((x + b - s : ℕ) : ℤ) by omega,
        show x + b + T = x + T + b by omega, t, mul_zero]
    by_cases mix : ((x - s : ℕ) : ZMod b) = 0
    · rw [zeroL s x s0 sb sx (by omega) mix, zeroL s (x + b) s0 sb (by omega) (by omega) (by
        rw [show x + b - s = x - s + b by omega, Nat.cast_add, mix, self, add_zero]),
        zero_mul, zero_mul]
    have sx' : s < x := by
      refine lt_of_le_of_ne sx fun e => mix ?_
      rw [e, Nat.sub_self, Nat.cast_zero]
    have m : mulL h hreach s x = mulL h hreach s (x + b) := by
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [← hBd]
      congr 1
      rcases Nat.eq_zero_or_pos u with u0 | u0
      · rw [u0, armB x x0 (by omega) ni1,
          armB (x + b) (by omega) (by omega) (fun _ => nd _ (xb.symm ▸ x1)), xb]
      have := per u x u0 (by omega) (by omega) (nd _ x1) 1 (by omega)
      rwa [one_mul, eq_comm] at this
    have t := ent_translate ih (r := s + T) (by omega) (by omega) (z := x - s) (by omega) mix
      (by rw [← Nat.cast_add, show x - s + (s + T) = x + T by omega, Nat.cast_add]; exact x2) 1
      (by rw [lN]; omega)
    rw [m, show (x : ℤ) - s = ((x - s : ℕ) : ℤ) by omega,
      show ((x + b : ℕ) : ℤ) - s = ((x - s + 1 * b : ℕ) : ℤ) by omega,
      show x + T = x - s + (s + T) by omega,
      show x + b + T = x - s + 1 * b + (s + T) by omega, t]
  -- the right extensions
  have right : ∀ s ∈ range (N + 1), 0 < s →
      mulR h hreach s (x + T) * Bd.ent x (x + T + s : ℕ)
        = mulR h hreach s (x + b + T) * Bd.ent (x + b : ℕ) (x + b + T + s : ℕ) := by
    intro s _ s0
    rcases lt_or_ge (s + T) b with sm | big
    swap
    · have z : ∀ y : ℕ, (y : ZMod b) = x → y ≤ N → Bd.ent y (y + T + s : ℕ) = 0 := by
        intro y ey yN
        rcases lt_or_ge N (y + T + s) with a | a
        · exact ent_past (by rw [lN]; exact_mod_cast a)
        have := Z y (s + T) big (by rw [lN]; omega) (Or.inl (by rw [ey]; exact x1))
        rwa [show y + (s + T) = y + T + s by omega] at this
      rw [z x rfl (by omega), z (x + b) xb (by omega), mul_zero, mul_zero]
    have sb : s < b := by omega
    have z1 : (x : ZMod b) + (s + T : ℕ) = (x + T + s : ℕ) := by push_cast; ring
    by_cases clos : ((x + T + s : ℕ) : ZMod b) = c
    · have zero : ∀ j : ℕ, (j : ZMod b) = (x + T : ℕ) → 0 < j → j < N → j + s ≤ N →
          mulR h hreach s j = 0 := by
        intro j ej j0 jN' js
        have jN := jN'.le
        have d : b ∣ N - j - s := by
          refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
          rw [Nat.cast_sub (by omega), Nat.cast_sub jN, lc, ej, ← clos]
          push_cast
          ring
        obtain ⟨k, hk⟩ := d
        rw [mul_comm] at hk
        have e : N - j = s + k * b := by omega
        have neg : ∀ u ∈ range (s + 1), compW h (s - u) * Bd.arm u (j + u)
            = -(compW h (s - u) * Bd.arm u s) := by
          intro u hu
          rw [mem_range] at hu
          have sk := Bd.arm_skew (u := u) (i := j + u) (j := N - j)
            (by change j + u + (N - j) + 0 = N + u; omega)
          have p : Bd.arm u (N - j) = Bd.arm u s := by
            rcases Nat.eq_zero_or_pos u with u0 | u0
            · rcases Nat.eq_zero_or_pos k with k0 | k0
              · rw [e, k0, zero_mul, add_zero]
              have ns : ((s + k * b : ℕ) : ZMod b) ≠ 0 := by
                rw [Nat.cast_add, Nat.cast_mul, self, mul_zero, add_zero]
                exact small s s0 sb
              rw [u0, e, armB _ (by omega) (by omega) (fun _ => nd _ ns),
                armB s s0 (by omega) (fun _ => nd _ (small s s0 sb)), Nat.cast_add, Nat.cast_mul,
                self, mul_zero, add_zero]
            rw [e, per u s u0 (by omega) (by omega) (nd _ (small s s0 sb)) k (by omega)]
          rw [sk, p, mul_neg]
        unfold mulR
        rw [← hBd, sum_congr rfl neg, sum_neg_distrib, neg_eq_zero]
        exact mulL_self (h := h) (hreach := hreach) (x := s) (by omega)
      have le : x + b + T + s ≤ N := by
        have d : ((N - (x + T + s) : ℕ) : ZMod b) = 0 := by
          rw [Nat.cast_sub (by omega), lc, clos, sub_self]
        have pos : 0 < N - (x + T + s) := by omega
        have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ b).1 d)
        omega
      rw [zero (x + T) rfl (by omega) (by omega) (by omega),
        zero (x + b + T) (by push_cast; rw [self]; ring) (by omega) (by omega) le, zero_mul,
        zero_mul]
    have z2 : (x : ZMod b) + (s + T : ℕ) ≠ c := by rwa [z1]
    have ne' : x + b + T + s ≠ N := by
      intro e
      have := congrArg (fun n : ℕ => (n : ZMod b)) e
      simp only [lc] at this
      exact clos (by rw [← this]; push_cast; rw [self]; ring)
    rcases ne'.lt_or_gt with inside | past
    · have m : mulR h hreach s (x + T) = mulR h hreach s (x + b + T) := by
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        rw [← hBd]
        congr 1
        have xT0 : ((x + T : ℕ) : ZMod b) = x + T := by push_cast; ring
        rcases Nat.eq_zero_or_pos u with u0 | u0
        · rw [u0, Nat.add_zero, Nat.add_zero, armB (x + T) (by omega) (by omega) (niT _ xT0),
            armB (x + b + T) (by omega) (by omega) (niT _ (by push_cast; rw [self]; ring))]
          congr 1
          push_cast
          rw [self]
          ring
        have ex : 0 < c → u = b - c → ¬b ∣ x + T + u := by
          intro _ uc d
          have z := (ZMod.natCast_eq_zero_iff _ b).2 d
          refine x2 ?_
          push_cast at z
          rw [uc, Nat.cast_sub cb.le, self, zero_sub] at z
          linear_combination z
        have := arm_period L u0 (by omega) (i := x + T + u) (by omega) ex 1 (by rw [lN]; omega)
        rwa [one_mul, show x + T + u + b = x + b + T + u by omega, eq_comm] at this
      have t := ent_translate ih (r := s + T) (by omega) (by omega) (z := x) x0 x1 z2 1
        (by rw [lN]; omega)
      rw [m, show x + T + s = x + (s + T) by omega, t,
        show x + b + T + s = x + 1 * b + (s + T) by omega, one_mul]
    · rw [ent_past (Bd := Bd) (y := ((x + b + T + s : ℕ) : ℤ))
        (by rw [lN]; exact_mod_cast past), mul_zero]
      obtain ⟨m, hm⟩ := K.dC
      have CN := K.CN
      have bC := K.bC
      rw [lN] at hm CN
      have m0 : 0 < m := by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e, mul_zero] at hm
        omega
      have mb : (m - 1) * b + b + C = N := by
        rw [Nat.sub_one_mul]
        have := Nat.le_mul_of_pos_left b m0
        rw [mul_comm m b] at this ⊢
        omega
      have zc : ((x - (m - 1) * b : ℕ) : ZMod b) = x := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, self, mul_zero, sub_zero]
      have back : x - (m - 1) * b + (m - 1) * b = x := by omega
      have t := ent_translate ih (r := s + T) (by omega) (by omega)
        (z := x - (m - 1) * b) (by omega) (zc.symm ▸ x1) (zc.symm ▸ z2) (m - 1)
        (by rw [lN]; omega)
      rw [K.zC (x - (m - 1) * b) _ (by omega) (by omega) (by rw [lN]; omega), back] at t
      rw [show x + T + s = x + (s + T) by omega, ← t, mul_zero]
  have e1 := idempotence_entry (h := h) (hreach := hreach) (T := T) (x := x) (by omega)
  have e2 := idempotence_entry (h := h) (hreach := hreach) (T := T) (x := x + b) (by omega)
  rw [← hBd] at e1 e2
  have rhs : Bd.arm 0 (x + b) = Bd.arm 0 x := by
    rw [armB x x0 (by omega) ni1,
      armB (x + b) (by omega) (by omega) (fun _ => nd _ (xb.symm ▸ x1)), xb]
  rw [rhs] at e2
  have E := e1.trans e2.symm
  rw [sum_range_succ' (fun s => mulR h hreach s (x + T) * Bd.ent x (x + T + s : ℕ)),
    sum_range_succ' (fun s => mulL h hreach s x * Bd.ent ((x : ℤ) - s) (x + T : ℕ)),
    sum_range_succ' (fun s => mulR h hreach s (x + b + T)
      * Bd.ent (x + b : ℕ) (x + b + T + s : ℕ)),
    sum_range_succ' (fun s => mulL h hreach s (x + b)
      * Bd.ent (((x + b : ℕ) : ℤ) - s) (x + b + T : ℕ))] at E
  rw [sum_congr rfl fun s hs => right (s + 1) (by rw [mem_range] at hs ⊢; omega) (Nat.succ_pos s),
    sum_congr rfl fun s hs => left (s + 1) (by rw [mem_range] at hs ⊢; omega) (Nat.succ_pos s)]
    at E
  have m0 : ∀ y : ℕ, mulL h hreach 0 y = Bd.arm 0 y ∧ mulR h hreach 0 y = Bd.arm 0 y := by
    intro y
    simp [mulL, mulR, compW_zero, hBd]
  rw [(m0 x).1, (m0 (x + T)).2, (m0 (x + b)).1, (m0 (x + b + T)).2] at E
  have v1 : Bd.arm 0 x = B x := armB x x0 (by omega) ni1
  have v2 : Bd.arm 0 (x + T) = B ((x : ZMod b) + T) := by
    rw [armB (x + T) (by omega) (by omega) (niT _ (by push_cast; ring)), Nat.cast_add]
  have v3 : Bd.arm 0 (x + b + T) = B ((x : ZMod b) + T) := by
    rw [armB (x + b + T) (by omega) (by omega) (niT _ (by push_cast; rw [self]; ring))]
    congr 1
    push_cast
    rw [self]
    ring
  rw [rhs, v1, v2, v3, Nat.cast_zero, sub_zero, sub_zero, Nat.add_zero, Nat.add_zero] at E
  rw [cutDiff, ite_eq_left ⟨x0, by rw [lN]; exact fit, x1, x2⟩]
  linear_combination -E

/-! ## The conclusion -/

/-- `LargeZero` when every `b` consecutive positions contain a cut of the first word. -/
theorem largeZero_of_cuts
    (cuts : ∀ x, x + b ≤ N → ∃ k, x ≤ k ∧ k < x + b ∧ heightB F k = 1) :
    LargeZero (h.board 0 hreach) b c := by
  intro x r br le _
  have le' : x + r ≤ N := le
  obtain ⟨k, k1, k2, kh⟩ := cuts x (by omega)
  exact board_ent_cut kh (by omega) k1 (by omega) le'

/-- **The individual differences vanish** (`lem:two-cuts`), from the two cuts of the first word
and the vanishing of the long individual entries with a private endpoint. -/
theorem lower_differences_vanish_of_reach
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1)
    (Z : LargeZero (h.board 0 hreach) b c) :
    ∀ T < b, ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 := by
  have b0 : 0 < b := by omega
  have NZ : (N : ZMod b) = c := by
    have := (ZMod.natCast_eq_zero_iff (N - c) b).2 NL
    rwa [Nat.cast_sub cN, sub_eq_zero] at this
  have K := boardCuts (h := h) (hreach := hreach) bA AN bdA bC CN bdC b0 cutA cutC
  refine lower_differences_vanish_of_largeZero L cb NL cN long least bA AN bdA bC CN bdC cutA cutC
    Z fun T Tb up up' x => ⟨cut_diagonal L K cb Tb Z up x, ?_⟩
  exact cut_diagonal (B := fun i => -B i) (L.turned (h := h) (hreach := hreach)) (K.turned b0) cb
    Tb (Z.turned NZ) up' x

end SkewExistenceAyb.Boxes
