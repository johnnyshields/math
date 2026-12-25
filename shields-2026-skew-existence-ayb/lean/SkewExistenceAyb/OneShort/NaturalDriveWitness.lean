/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalDrive
import SkewExistenceAyb.Coefficient.Opening

/-!
# An instance of the two natural heads

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`, `subsec:no-drop`: a diagram of
span 16 against its turn satisfies every hypothesis of `ratio_of_second_head` and of the stopping
data `StopData`, with `m = 15`, `H = 1`, `p = Q = 3`, cutoff `c = 2 > H` and an interior head at
`a = 6`.  The two inputs are series in `z^3`, so the carrier is supported on the multiples of `3`;
the entry `(6, 9)` is `1 / h_1`.
-/

namespace SkewExistenceAyb.OneShort.NaturalDriveWitness

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff X)

/-! ### Series in `z^3` -/

private def Grid (f : PowerSeries HField) : Prop := ∀ n, ¬3 ∣ n → coeff n f = 0

private theorem Grid.mul {f g : PowerSeries HField} (hf : Grid f) (hg : Grid g) :
    Grid (f * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  by_cases d : 3 ∣ p.1
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 d, zero_mul]

private theorem Grid.inv {f : PowerSeries HField} (hf : Grid f)
    (f0 : PowerSeries.constantCoeff f = 1) : Grid f⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have e := congrArg (coeff n) (PowerSeries.mul_inv_cancel f (by rw [f0]; exact one_ne_zero))
    rw [PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0), PowerSeries.coeff_mul,
      sum_eq_single (0, n)] at e
    · rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, f0, one_mul] at e
    · intro p hp ne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have p0 : p.1 ≠ 0 := fun c => ne (Prod.ext c (by simp only; omega))
      by_cases d : 3 ∣ p.1
      · rw [ih p.2 (by omega) (by omega), mul_zero]
      · rw [hf p.1 d, zero_mul]
    · intro c
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) c

/-! ### Lists with three terms -/

private noncomputable def three (p q : ℕ) (a b : HField) (k : ℕ) : HField :=
  if k = 0 then 1 else if k = p then a else if k = q then b else 0

private theorem heat_three (p q x : ℕ) (a b : HField) (p0 : p ≠ 0) (q0 : q ≠ 0) (pq : p ≠ q) :
    heat (three p q a b) x = hK x + (if p ≤ x then hK (x - p) * a else 0)
      + (if q ≤ x then hK (x - q) * b else 0) := by
  have split : ∀ j, hK (x - j) * three p q a b j
      = (if j = 0 then hK x else 0) + (if j = p then hK (x - p) * a else 0)
        + (if j = q then hK (x - q) * b else 0) := by
    intro j
    unfold three
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right p0.symm, ite_eq_right q0.symm,
        Nat.sub_zero, mul_one, add_zero, add_zero]
    by_cases h1 : j = p
    · subst h1
      rw [ite_eq_right h0, ite_eq_left rfl, ite_eq_right h0, ite_eq_left rfl, ite_eq_right pq,
        zero_add, add_zero]
    by_cases h2 : j = q
    · subst h2
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl, ite_eq_right h0, ite_eq_right h1,
        ite_eq_left rfl, zero_add, zero_add]
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h2, mul_zero, add_zero, add_zero]
  unfold heat
  simp only [split, sum_add_distrib, sum_ite_eq', mem_range, Nat.lt_succ_iff, Nat.zero_le,
    ite_true]

private theorem coeff_three (p q n : ℕ) (a b : HField) :
    coeff n (PowerSeries.mk (three p q a b)) = three p q a b n := PowerSeries.coeff_mk _ _

private theorem grid_three {p q : ℕ} (hp : 3 ∣ p) (hq : 3 ∣ q) (a b : HField) :
    Grid (PowerSeries.mk (three p q a b)) := by
  intro n hn
  rw [coeff_three]
  unfold three
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem hK_one_ne : (hK 1 : HField) ≠ 0 := by
  intro c
  have := Coefficient.dh_hK_self (1 : ℕ+)
  rw [show hK ((1 : ℕ+) : ℕ) = hK 1 from rfl, c, dh_zero] at this
  exact zero_ne_one this

/-! ### The pair -/

private def xC (k : ℕ) : ℤ := if k = 7 ∨ k = 13 ∨ k = 16 then 1 else 0

private def yC (k : ℕ) : ℤ := if k = 0 ∨ k = 6 ∨ k = 12 then 1 else 0

private theorem closedC : ClosedWord 16 xC yC := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · decide

/-- **The hypotheses of the two natural heads are satisfiable**: every hypothesis of
`ratio_of_second_head` and of `ratio_of_far_head` (the vanishing caps included) at `m = 15`,
`H = 1`, `Q = 3`, `c = 2`, `a = 6`, and the stopping data, on a diagram
of span 16 against its turn. -/
theorem instance_exists :
    ∃ (F : Diagram) (h : Coequal F (rotate F) 16),
      (VanishesBelow (ent h.xM) 16 15) ∧
      (∀ i j, i + j ≤ 16 → substXY X (ent h.xM) i j
        = if i + j = 15 then ent h.xM i j else 0) ∧
      ent h.xM 3 (15 - 3) ≠ 0 ∧ (∀ i < 3, ent h.xM i (15 - i) = 0) ∧
      (∀ i ≤ 15, ent h.xM i (15 - i) ≠ 0 → 3 ∣ i) ∧
      (∀ i < 3, uA h.left i = uA h.right i) ∧ uA h.left 3 ≠ uA h.right 3 ∧
      (∀ i j, i + 3 ≤ 15 → j + 3 ≤ 15 → 15 < i + j → i + j ≤ 15 + 2 →
        substXY X (ent h.xM) i j = 0) ∧
      (∀ i, 15 - 3 + 1 < i → i ≤ 15 - 3 + 2 → substXY X (ent h.xM) i 3 = 0) ∧
      ent h.xM 6 (15 - 6) ≠ 0 ∧ h.Covers 6 1 6 (6 + 1) ∧
      StopData h X 15 3 3 1 2 := by
  obtain ⟨F, hF, hN, words, -⟩ := exists_connectedSkew_of_closedWord closedC
  have hG := isConnectedSkew_rotate hF
  have h : Coequal F (rotate F) 16 := ⟨hF, hG, (cellSchur_rotate F).symm, hN⟩
  have hGN : span (rotate F) = 16 := h.span_right
  have xF : ∀ k ≤ 16, wordX F k = xC k := fun k hk => (words k hk).1
  have yF : ∀ k ≤ 16, wordY F k = yC k := fun k hk => (words k hk).2
  have xG : ∀ k ≤ 16, wordX (rotate F) k = yC (16 - k) := fun k hk => by
    rw [wordX_rotate hF (by omega), hN, yF _ (by omega)]
  have yG : ∀ k ≤ 16, wordY (rotate F) k = xC (16 - k) := fun k hk => by
    rw [wordY_rotate hF (by omega), hN, xF _ (by omega)]
  have a0 := hK_one_ne
  set a : HField := -hK 7 / hK 1 with ha
  set b : HField := -(hK 13 + hK 7 * a) / hK 1 with hb
  set c : HField := -hK 4 / hK 1 with hc
  set d : HField := -(hK 10 + hK 7 * c) / hK 1 with hd
  have h0 : hK 0 = 1 := by simp [hK]
  -- the two inputs
  have inF : IsInput F (three 6 12 a b) := by
    refine ⟨fun k hk => ?_, by simp [three], fun x hx ne => ?_⟩
    · unfold three
      split_ifs with e0 e1 e2
      · subst e0
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yF 0 (by omega)]; decide⟩) hk
      · subst e1
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yF 6 (by omega)]; decide⟩) hk
      · subst e2
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yF 12 (by omega)]; decide⟩) hk
      · rfl
    · rw [boundaryX, mem_filter, mem_range] at hx
      obtain ⟨x16, e⟩ := hx
      rw [hN] at x16 ne
      rw [xF x (by omega)] at e
      have : x = 7 ∨ x = 13 := by
        unfold xC at e
        split_ifs at e with c'
        all_goals omega
      rw [heat_three 6 12 x a b (by omega) (by omega) (by omega)]
      rcases this with rfl | rfl
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
          show 7 - 6 = 1 from rfl, ha]
        field_simp
        ring
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show 13 - 6 = 7 from rfl,
          show 13 - 12 = 1 from rfl, hb]
        field_simp
        ring
  have inG : IsInput (rotate F) (three 3 9 c d) := by
    refine ⟨fun k hk => ?_, by simp [three], fun x hx ne => ?_⟩
    · unfold three
      split_ifs with e0 e1 e2
      · subst e0
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yG 0 (by omega)]; decide⟩) hk
      · subst e1
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yG 3 (by omega)]; decide⟩) hk
      · subst e2
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), by
          rw [yG 9 (by omega)]; decide⟩) hk
      · rfl
    · rw [boundaryX, mem_filter, mem_range] at hx
      obtain ⟨x16, e⟩ := hx
      rw [hGN] at x16 ne
      rw [xG x (by omega)] at e
      have : x = 4 ∨ x = 10 := by
        unfold yC at e
        split_ifs at e with c'
        all_goals omega
      rw [heat_three 3 9 x c d (by omega) (by omega) (by omega)]
      rcases this with rfl | rfl
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
          show 4 - 3 = 1 from rfl, hc]
        field_simp
        ring
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show 10 - 3 = 7 from rfl,
          show 10 - 9 = 1 from rfl, hd]
        field_simp
        ring
  have eF : uA h.left = three 6 12 a b := (eq_uA h.left inF).symm
  have eG : uA h.right = three 3 9 c d := (eq_uA h.right inG).symm
  have sF : uS h.left = PowerSeries.mk (three 6 12 a b) := by rw [uS, eF]
  have sG : uS h.right = PowerSeries.mk (three 3 9 c d) := by rw [uS, eG]
  have gF : Grid (uS h.left) := sF ▸ grid_three (by norm_num) (by norm_num) a b
  have gG : Grid (uS h.right) := sG ▸ grid_three (by norm_num) (by norm_num) c d
  have cF : PowerSeries.constantCoeff (uS h.left) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have cG : PowerSeries.constantCoeff (uS h.right) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have iF := gF.inv cF
  have iG := gG.inv cG
  -- rows and columns off the multiples of `3`
  have logGrid : ∀ {A : Diagram} (hA : IsConnectedSkew A), Grid (uS hA) →
      PowerSeries.constantCoeff (uS hA) = 1 → Grid (zlog hA) := by
    intro A hA g g0
    refine Grid.mul (fun n hn => ?_) (g.inv g0)
    cases n with
    | zero => simp
    | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, g _ hn, zero_mul]
  have row : ∀ i j, ¬3 ∣ i → ent h.xM i j = 0 := by
    intro i j hi
    by_cases r : i ≤ 16 ∧ j ≤ 16
    · refine (h.row_eq_zero_iff r.1 (by omega)).2 ?_ j r.2
      rw [logGrid h.right gG cG i hi, logGrid h.left gF cF i hi]
    · unfold SkewExistenceAyb.ent
      rw [dite_eq_right (by omega)]
  have off : ∀ i j, ¬3 ∣ i ∨ ¬3 ∣ j → ent h.xM i j = 0 := by
    intro i j d'
    rcases d' with d' | d'
    · exact row i j d'
    · rw [h.ent_skew, row j i d', neg_zero]
  have charZ : CharZero HField :=
    charZero_of_injective_algebraMap (algebraMap ℚ HField).injective
  have diag : ∀ i, ent h.xM i i = 0 := fun i => by
    have e : ent h.xM i i + ent h.xM i i = 0 := by
      nth_rewrite 2 [h.ent_skew]
      exact add_neg_cancel _
    exact add_self_eq_zero.1 e
  have row0 : ∀ j, ent h.xM 0 j = 0 := by
    intro j
    by_cases r : j ≤ 16
    · rw [ent_of_lt _ (by omega) (by omega)]
      exact h.xM_zero_row _
    · unfold SkewExistenceAyb.ent
      rw [dite_eq_right (by omega)]
  have col0 : ∀ i, ent h.xM i 0 = 0 := fun i => by rw [h.ent_skew, row0, neg_zero]
  -- the rows `3` and `6` through the log rows
  have wG : Grid (wS h.left) := by
    refine gF.mul ?_
    have e : uS (isConnectedSkew_rotate h.left) = uS h.right := rfl
    rw [e]
    exact gG
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, cF]
    have e : uS (isConnectedSkew_rotate h.left) = uS h.right := rfl
    rw [e, cG, one_mul]
  have dS0 : ∀ {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) (n : ℕ),
      coeff n (dS ℓ (uS hA)) = dh ℓ (uA hA n) := fun hA ℓ n => by
    rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
  have dh1 : ∀ ℓ : ℕ+, dh ℓ (1 : HField) = 0 := fun ℓ => by simpa using dh_algebraMap ℓ 1
  have low : ∀ {A : Diagram} (hA : IsConnectedSkew A) (p q : ℕ) (u v : HField), 3 ≤ p → 3 < q →
      uA hA = three p q u v → PowerSeries.constantCoeff (uS hA) = 1 → ∀ ℓ : ℕ+,
      coeff 3 (qS hA ℓ) = dh ℓ (three p q u v 3) := by
    intro A hA p q u v p3 q3 e u0 ℓ
    rw [qS, PowerSeries.coeff_mul, sum_eq_single (3, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, u0,
        inv_one, mul_one, dS0, e]
    · intro x hx ne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have x2 : x.1 < 3 := by
        have : x.1 ≠ 3 := fun c' => ne (Prod.ext c' (by simp only; omega))
        omega
      have z : dh ℓ (three p q u v x.1) = 0 := by
        unfold three
        split_ifs
        · exact dh1 ℓ
        · omega
        · omega
        · exact dh_zero ℓ
      rw [dS0, e, z, zero_mul]
    · intro c'
      exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by norm_num)) c'
  have q3 : ∀ ℓ : ℕ+, coeff 3 (qS h.right ℓ) - coeff 3 (qS h.left ℓ) = dh ℓ c := by
    intro ℓ
    rw [low h.right 3 9 c d le_rfl (by omega) eG cG, low h.left 6 12 a b (by omega) (by omega)
      eF cF]
    rw [show three 3 9 c d 3 = c by simp [three], show three 6 12 a b 3 = 0 by simp [three],
      dh_zero, sub_zero]
  have dc : ∀ ℓ : ℕ+, dh ℓ c = if (ℓ : ℕ) = 4 then -(hK 1)⁻¹ else
      if (ℓ : ℕ) = 1 then hK 4 / hK 1 ^ 2 else 0 := by
    intro ℓ
    have e : c * hK 1 = -hK 4 := by rw [hc]; field_simp
    have D := congrArg (dh ℓ) e
    have neg : dh ℓ (-hK 4) = -dh ℓ (hK 4) := by
      rw [show (-hK 4 : HField) = 0 - hK 4 by ring, dh_sub, dh_zero, zero_sub]
    rw [dh_mul, neg, dh_hK, dh_hK] at D
    by_cases h4 : (ℓ : ℕ) = 4
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), mul_zero, add_zero] at D
      rw [ite_eq_left h4]
      field_simp
      linear_combination D
    by_cases h1 : (ℓ : ℕ) = 1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_one, neg_zero] at D
      rw [ite_eq_right h4, ite_eq_left h1]
      rw [hc] at D ⊢
      field_simp at D ⊢
      linear_combination D
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero, neg_zero] at D
      rw [ite_eq_right h4, ite_eq_right h1]
      exact (mul_eq_zero.1 D).resolve_right a0
  have sum3 : ∀ (f : ℕ → HField) (n : ℕ), (∀ k < n, ¬3 ∣ k → f k = 0) →
      ∑ k ∈ range n, f k = ∑ k ∈ (range n).filter (3 ∣ ·), f k := by
    intro f n z
    refine (sum_filter_of_ne fun k hk ne => ?_).symm
    by_contra c'
    exact ne (z k (mem_range.1 hk) c')
  have r36 : ent h.xM 3 6 = 0 := by
    have e := h.log_row 10 (by decide) (i := 3) (by omega)
    rw [q3, dc, ite_eq_right (by decide), ite_eq_right (by decide),
      sum3 _ _ (fun k _ hk => by rw [off 3 k (Or.inr hk), zero_mul]),
      show (range (16 - ((10 : ℕ+) : ℕ) + 1)).filter (3 ∣ ·) = {0, 3, 6} by decide] at e
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, col0, diag,
      zero_mul, zero_mul, zero_add, zero_add,
      show 16 - ((10 : ℕ+) : ℕ) - 6 = 0 by decide, w0, mul_one] at e
    exact e.symm
  have r39 : ent h.xM 3 9 = 0 := by
    have e := h.log_row 7 (by decide) (i := 3) (by omega)
    rw [q3, dc, ite_eq_right (by decide), ite_eq_right (by decide),
      sum3 _ _ (fun k _ hk => by rw [off 3 k (Or.inr hk), zero_mul]),
      show (range (16 - ((7 : ℕ+) : ℕ) + 1)).filter (3 ∣ ·) = {0, 3, 6, 9} by decide] at e
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      col0, diag, r36, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
      show 16 - ((7 : ℕ+) : ℕ) - 9 = 0 by decide, w0, mul_one] at e
    exact e.symm
  have active : ent h.xM 3 12 ≠ 0 := by
    intro z
    have e := h.log_row 4 (by decide) (i := 3) (by omega)
    rw [q3, dc, ite_eq_left (by decide),
      sum3 _ _ (fun k _ hk => by rw [off 3 k (Or.inr hk), zero_mul]),
      show (range (16 - ((4 : ℕ+) : ℕ) + 1)).filter (3 ∣ ·) = {0, 3, 6, 9, 12} by decide] at e
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, col0, diag, r36, r39, z] at e
    simp only [zero_mul, add_zero] at e
    exact neg_ne_zero.2 (inv_ne_zero a0) e
  have active6 : ent h.xM 6 9 ≠ 0 := by
    have e := h.log_row 7 (by decide) (i := 6) (by omega)
    have r63 : ent h.xM 6 3 = 0 := by rw [h.ent_skew, r36, neg_zero]
    have c7 : dh 7 c = 0 := by
      rw [dc, ite_eq_right (by decide), ite_eq_right (by decide)]
    have a7 : dh 7 a = -(hK 1)⁻¹ := by
      have e' : a * hK 1 = -hK 7 := by rw [ha]; field_simp
      have D := congrArg (dh 7) e'
      have neg : dh 7 (-hK 7) = -dh 7 (hK 7) := by
        rw [show (-hK 7 : HField) = 0 - hK 7 by ring, dh_sub, dh_zero, zero_sub]
      rw [dh_mul, neg, dh_hK, dh_hK, ite_eq_right (by decide), ite_eq_left (by decide),
        mul_zero, add_zero] at D
      field_simp
      linear_combination D
    have qG : coeff 6 (qS h.right 7) = 0 := by
      rw [qS, PowerSeries.coeff_mul]
      refine sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have z : dh 7 (three 3 9 c d x.1) = 0 := by
        unfold three
        split_ifs
        · exact dh1 7
        · exact c7
        · omega
        · exact dh_zero 7
      rw [dS0, eG, z, zero_mul]
    have qF : coeff 6 (qS h.left 7) = -(hK 1)⁻¹ := by
      rw [qS, PowerSeries.coeff_mul, sum_eq_single (6, 0)]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, cF,
          inv_one, mul_one, dS0, eF, show three 6 12 a b 6 = a by simp [three], a7]
      · intro x hx ne
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have x6 : x.1 < 6 := by
          have : x.1 ≠ 6 := fun c' => ne (Prod.ext c' (by simp only; omega))
          omega
        have z : dh 7 (three 6 12 a b x.1) = 0 := by
          unfold three
          split_ifs
          · exact dh1 7
          · omega
          · omega
          · exact dh_zero 7
        rw [dS0, eF, z, zero_mul]
      · intro c'
        exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by norm_num)) c'
    rw [qG, qF, sum3 _ _ (fun k _ hk => by rw [off 6 k (Or.inr hk), zero_mul]),
      show (range (16 - ((7 : ℕ+) : ℕ) + 1)).filter (3 ∣ ·) = {0, 3, 6, 9} by decide] at e
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      col0, diag, r63, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
      show 16 - ((7 : ℕ+) : ℕ) - 9 = 0 by decide, w0, mul_one, zero_sub, neg_neg] at e
    rw [← e]
    exact inv_ne_zero a0
  have below : VanishesBelow (ent h.xM) 16 15 := by
    intro i j _ _ t
    by_cases hi : 3 ∣ i
    swap
    · exact off i j (Or.inl hi)
    by_cases hj : 3 ∣ j
    swap
    · exact off i j (Or.inr hj)
    obtain ⟨p, rfl⟩ := hi
    obtain ⟨q, rfl⟩ := hj
    have p4 : p ≤ 4 := by omega
    have q4 : q ≤ 4 := by omega
    have cases : p = 0 ∨ q = 0 ∨ p = q ∨ p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1
        ∨ p = 1 ∧ q = 3 ∨ p = 3 ∧ q = 1 := by omega
    rcases cases with rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact row0 _
    · exact col0 _
    · exact diag _
    · exact r36
    · change ent h.xM 6 3 = 0
      rw [h.ent_skew, r36, neg_zero]
    · exact r39
    · change ent h.xM 9 3 = 0
      rw [h.ent_skew, r39, neg_zero]
  have lead : ∀ i j, i + j ≤ 16 → substXY X (ent h.xM) i j
      = if i + j = 15 then ent h.xM i j else 0 := by
    intro i j t
    rw [substXY_X]
    split_ifs with e
    · rfl
    rcases lt_or_gt_of_ne e with e | e
    · exact below i j (by omega) (by omega) e
    · exact off i j (by omega)
  have period : ∀ i ≤ 15, ent h.xM i (15 - i) ≠ 0 → 3 ∣ i := by
    intro i _ ne
    by_contra c'
    exact ne (off _ _ (Or.inl c'))
  have least : ∀ i < 3, ent h.xM i (15 - i) = 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · exact row0 _
    · exact off _ _ (Or.inl (by omega))
  have agree : ∀ i < 3, uA h.left i = uA h.right i := by
    intro i hi
    rw [eF, eG]
    unfold three
    split_ifs <;> first | rfl | omega
  have ne3 : uA h.left 3 ≠ uA h.right 3 := by
    rw [eF, eG, show three 6 12 a b 3 = 0 by simp [three],
      show three 3 9 c d 3 = c by simp [three]]
    intro z
    have := dc 4
    rw [← z, dh_zero, ite_eq_left (by decide)] at this
    exact neg_ne_zero.2 (inv_ne_zero a0) this.symm
  have vanish : ∀ i j, i + 3 ≤ 15 → j + 3 ≤ 15 → 15 < i + j → i + j ≤ 15 + 2 →
      substXY X (ent h.xM) i j = 0 := by
    intro i j _ _ t1 t2
    rw [substXY_X]
    exact off i j (by omega)
  have caps : ∀ i, 15 - 3 + 1 < i → i ≤ 15 - 3 + 2 → substXY X (ent h.xM) i 3 = 0 := by
    intro i t1 t2
    rw [substXY_X]
    exact off i 3 (by omega)
  have height : ∀ k ≤ 16, heightB F k = wordHeight xC yC k := by
    intro k hk
    unfold heightB wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [xF j (by omega), yF j (by omega)]
  have cut : ∀ k < 16, wordHeight xC yC k = 1 → IsCut F k := fun k hk e =>
    ⟨by rw [hN]; exact hk, (height k (by omega)).trans e⟩
  have cover : h.Covers 6 1 6 (6 + 1) := by
    refine ⟨Or.inl ⟨by norm_num, by norm_num, ?_, ?_, fun k k1 k2 => ?_⟩, by norm_num,
      le_rfl, le_rfl⟩
    · change heightB F (6 - 1) = 1
      rw [height _ (by omega)]
      decide
    · change heightB F (6 + 1) = 1
      rw [height _ (by omega)]
      decide
    · change 1 < heightB F k
      obtain rfl : k = 6 := by omega
      rw [height _ (by omega)]
      decide
  have S : StopData h X 15 3 3 1 2 :=
    { zero := PowerSeries.constantCoeff_X
      one := PowerSeries.coeff_one_X
      span := rfl
      HP := by norm_num
      PQ := dvd_rfl
      Pm := by norm_num
      Q0 := by norm_num
      room := by norm_num
      tP := by norm_num
      below := below
      period := period
      lead := lead
      vanish := vanish
      low := fun _ _ => rfl
      lag := agree
      headLo := cut 2 (by omega) (by decide)
      farLo := cut 11 (by omega) (by decide)
      farHi := cut 13 (by omega) (by decide)
      active := active }
  exact ⟨F, h, below, lead, active, least, period, agree, ne3, vanish, caps, active6, cover, S⟩

end SkewExistenceAyb.OneShort.NaturalDriveWitness
