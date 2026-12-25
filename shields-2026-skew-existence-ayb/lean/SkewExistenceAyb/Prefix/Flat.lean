/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Principal

/-!
# Words with no positive item

A connected word all of whose proper letters are scalar (a ribbon) has a unitriangular proper
square: its input is given by a recursion, its Schur function is its last signal, and for two
such coequal words `[X]` is lower triangular with diagonal the difference of the two supports.

A coequal pair of span `15` of this kind satisfies the hypotheses of `lem:principal-prefix` of
`shields-2026-skew-existence-ayb.tex` with `p = 3`, `M = 5`, `c = 2`, with further nonzero
diagonal entries, so that the second alternative of the lemma is not empty.  It also satisfies the
hypotheses on the pair of the results of `sec:top` stated on a full diagonal.
-/

namespace SkewExistenceAyb.Flat

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb Matrix
open PowerSeries (coeff X)
open MvPolynomial (pderiv)

variable {N : ℕ} {S T : Finset ℕ} {A B F G : Diagram}

/-- A connected word of span `N` whose proper letters are all scalar, with letter `(1,1)` on `S`
and `(0,0)` elsewhere. -/
structure IsFlat (A : Diagram) (N : ℕ) (S : Finset ℕ) : Prop where
  connected : IsConnectedSkew A
  span_eq : span A = N
  proper : ∀ k ∈ S, 0 < k ∧ k < N
  letters : ∀ k, 0 < k → k < N →
    wordX A k = (if k ∈ S then 1 else 0) ∧ wordY A k = (if k ∈ S then 1 else 0)

theorem exists_isFlat (hN : 0 < N) (hS : ∀ k ∈ S, 0 < k ∧ k < N) : ∃ A, IsFlat A N S := by
  set X' : ℕ → ℤ := fun k => if k = N then 1 else if k ∈ S then 1 else 0 with hX
  set Y' : ℕ → ℤ := fun k => if k = 0 then 1 else if k ∈ S then 1 else 0 with hY
  have n0 : (0 : ℕ) ∉ S := fun c => (hS 0 c).1.false
  have nN : N ∉ S := fun c => (hS N c).2.false
  have hh : ∀ k < N, wordHeight X' Y' k = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [wordHeight, Finset.sum_range_one, hX, hY]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right hN.ne, ite_eq_right n0, sub_zero]
    | succ k ih =>
      intro hk
      rw [wordHeight_succ, ih (by omega), hX, hY]
      dsimp only
      rw [ite_eq_right (show k + 1 ≠ N by omega), ite_eq_right (Nat.succ_ne_zero k), sub_self,
        add_zero]
  have word : ClosedWord N X' Y' := by
    refine ⟨hN, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · rw [hX, hY]; dsimp only
      exact ⟨ite_eq_left rfl, by rw [ite_eq_right hN.ne, ite_eq_right n0]⟩
    · rw [hX, hY]; dsimp only
      exact ⟨by rw [ite_eq_right hN.ne', ite_eq_right nN], ite_eq_left rfl⟩
    · rw [hX, hY]; dsimp only
      rw [ite_eq_right (show k ≠ N by omega), ite_eq_right (show k ≠ 0 by omega)]
      split_ifs <;> exact ⟨by simp, by simp⟩
    · rw [hh k hk]; exact one_pos
    · obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      rw [wordHeight_succ, hh j (by omega), hX, hY]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right nN]
      rfl
  obtain ⟨A, hA, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  refine ⟨A, hA, hs, hS, fun k h0 hk => ?_⟩
  obtain ⟨h1, h2⟩ := hw k hk.le
  rw [h1, h2, hX, hY]
  dsimp only
  rw [ite_eq_right hk.ne, ite_eq_right h0.ne']
  exact ⟨rfl, rfl⟩

theorem IsFlat.rot (f : IsFlat A N S) : IsFlat (rotate A) N (S.image (N - ·)) := by
  have mem : ∀ k, 0 < k → k < N → (k ∈ S.image (N - ·) ↔ N - k ∈ S) := by
    intro k h0 hk
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := f.proper j hj
      rwa [show N - (N - j) = j by omega]
    · exact fun h => ⟨N - k, h, by omega⟩
  refine ⟨isConnectedSkew_rotate f.connected, (span_rotate (D := A)).trans f.span_eq,
    fun k hk => ?_, fun k h0 hk => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have := f.proper j hj
    omega
  have kA : k ≤ span A := by rw [f.span_eq]; omega
  obtain ⟨h1, h2⟩ := f.letters (N - k) (by omega) (by omega)
  rw [wordX_rotate f.connected kA, wordY_rotate f.connected kA, f.span_eq, h1, h2]
  simp [mem k h0 hk]

private theorem mem_boundaryY (f : IsFlat A N S) (k : ℕ) :
    k ∈ boundaryY A ↔ k = 0 ∨ k ∈ S := by
  simp only [boundaryY, Finset.mem_filter, Finset.mem_range, f.span_eq]
  constructor
  · rintro ⟨hk, h1⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    rcases (show k ≤ N by omega).lt_or_eq with q | q
    · rw [(f.letters k h0 q).2] at h1
      split_ifs at h1 with c
      · exact Or.inr c
      · exact absurd h1 zero_ne_one
    · rw [q, ← f.span_eq, wordY_span f.connected] at h1
      exact absurd h1 zero_ne_one
  · rintro (rfl | h)
    · exact ⟨by omega, wordY_zero A⟩
    · have := f.proper k h
      exact ⟨by omega, by rw [(f.letters k this.1 this.2).2, ite_eq_left h]⟩

private theorem mem_boundaryX (f : IsFlat A N S) (k : ℕ) :
    k ∈ boundaryX A ↔ k = N ∨ k ∈ S := by
  simp only [boundaryX, Finset.mem_filter, Finset.mem_range, f.span_eq]
  constructor
  · rintro ⟨hk, h1⟩
    rcases (show k ≤ N by omega).lt_or_eq with q | q
    swap
    · exact Or.inl q
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, wordX_zero] at h1
      exact absurd h1 zero_ne_one
    rw [(f.letters k h0 q).1] at h1
    split_ifs at h1 with c
    · exact Or.inr c
    · exact absurd h1 zero_ne_one
  · rintro (rfl | h)
    · refine ⟨by omega, ?_⟩
      have := wordX_span f.connected
      rwa [f.span_eq] at this
    · have := f.proper k h
      exact ⟨by omega, by rw [(f.letters k this.1 this.2).1, ite_eq_left h]⟩

/-! ## The input -/

/-- The input of a flat word, by recursion. -/
noncomputable def U (S : Finset ℕ) : ℕ → HField
  | k => if k = 0 then 1 else if k ∈ S then -∑ j : Fin k, hK (k - j) * U S j else 0
termination_by k => k
decreasing_by exact j.2

theorem U_eq (S : Finset ℕ) (k : ℕ) : U S k
    = if k = 0 then 1 else if k ∈ S then -∑ j ∈ Finset.range k, hK (k - j) * U S j else 0 := by
  rw [U, Fin.sum_univ_eq_sum_range (fun j => hK (k - j) * U S j)]

private theorem hK_zero : hK 0 = 1 := by rw [hK, hPos_zero, map_one]

theorem uA_eq (f : IsFlat A N S) : uA f.connected = U S := by
  refine (eq_uA f.connected ?_).symm
  refine ⟨fun k hk => ?_, by rw [U_eq]; rfl, fun k hk hkN => ?_⟩
  · rw [mem_boundaryY f, not_or] at hk
    rw [U_eq, ite_eq_right hk.1, ite_eq_right hk.2]
  · have kS : k ∈ S := ((mem_boundaryX f k).mp hk).resolve_left (f.span_eq ▸ hkN)
    have k0 := (f.proper k kS).1
    rw [heat, Finset.sum_range_succ, Nat.sub_self, hK_zero, one_mul]
    conv_lhs => arg 2; rw [U_eq, ite_eq_right k0.ne', ite_eq_left kS]
    rw [add_neg_cancel]

/-- The letters of `U[t]` are at most `t`. -/
theorem dh_U (s : ℕ+) : ∀ t < (s : ℕ), dh s (U S t) = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  rw [U_eq]
  split_ifs
  · exact dh_one s
  · rw [dh_neg, dh_sum, Finset.sum_eq_zero, neg_zero]
    intro j hj
    have := Finset.mem_range.mp hj
    rw [dh_mul, dh_hK, ite_eq_right (by omega), zero_mul, zero_add, ih j this (by omega),
      mul_zero]
  · exact dh_zero s

theorem dh_U_top (s : ℕ+) : dh s (U S s) = if (s : ℕ) ∈ S then -1 else 0 := by
  rw [U_eq, ite_eq_right s.pos.ne']
  split_ifs
  swap
  · exact dh_zero s
  have term : ∀ j ∈ Finset.range (s : ℕ), dh s (hK ((s : ℕ) - j) * U S j)
      = if j = 0 then 1 else 0 := by
    intro j hj
    have := Finset.mem_range.mp hj
    rw [dh_mul, dh_hK, dh_U s j this, mul_zero, add_zero]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [ite_eq_left (by omega), ite_eq_left rfl, one_mul, U_eq, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), zero_mul, ite_eq_right j0.ne']
  rw [dh_neg, dh_sum, Finset.sum_congr rfl term, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr s.pos)]

/-! ## The Schur function -/

/-- The Schur function of a flat word is its last signal, up to the sign `(-1)^{|S|}`. -/
theorem cellSchur_eq (f : IsFlat A N S) :
    algebraMap Lambda HField (cellSchur A)
      = heat (U S) N * (-1) ^ S.card := by
  obtain ⟨Z⟩ := nonempty_seats f.connected
  have nS : N ∉ S := fun c => (f.proper N c).2.false
  have z0 : (0 : ℕ) ∉ S := fun c => (f.proper 0 c).1.false
  have card : ∀ {k : ℕ} (g : Fin k → ℕ), StrictMono g → (Finset.univ.image g).card = k :=
    fun g hg => by rw [Finset.card_image_of_injective _ hg.injective, Finset.card_fin]
  have iX : Finset.univ.image Z.properX = S := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      have m : Z.x i.castSucc ∈ boundaryX A := Z.image_x ▸ Finset.mem_image_of_mem _
        (Finset.mem_univ _)
      refine ((mem_boundaryX f _).mp m).resolve_left fun c => ?_
      have := Z.x_mono (Fin.castSucc_lt_last i)
      rw [Z.x_last, f.span_eq] at this
      exact this.ne c
    · intro hk
      have m : k ∈ boundaryX A := (mem_boundaryX f _).mpr (Or.inr hk)
      rw [← Z.image_x, Finset.mem_image] at m
      obtain ⟨i, -, e⟩ := m
      have ne : i ≠ Fin.last Z.rows := fun c => by
        rw [c, Z.x_last, f.span_eq] at e
        exact nS (e ▸ hk)
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr ne
      exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, e⟩
  have iY : Finset.univ.image Z.properY = S := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      have m : Z.y i.succ ∈ boundaryY A := Z.image_y ▸ Finset.mem_image_of_mem _
        (Finset.mem_univ _)
      refine ((mem_boundaryY f _).mp m).resolve_left fun c => ?_
      have := Z.y_mono (Fin.succ_pos i)
      rw [Z.y_zero] at this
      exact this.ne' c
    · intro hk
      have m : k ∈ boundaryY A := (mem_boundaryY f _).mpr (Or.inr hk)
      rw [← Z.image_y, Finset.mem_image] at m
      obtain ⟨i, -, e⟩ := m
      have ne : i ≠ 0 := fun c => by
        rw [c, Z.y_zero] at e
        exact z0 (e ▸ hk)
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr ne
      exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, e⟩
  have rows : Z.rows = S.card := by
    rw [← iX, card Z.properX Z.properX_mono]
  have eq : Z.properY = Z.properX := by
    have c : S.card = Z.rows := rows.symm
    have u : ∀ g : Fin Z.rows → ℕ, StrictMono g → Finset.univ.image g = S →
        g = S.orderEmbOfFin c := fun g hg e =>
      Finset.orderEmbOfFin_unique c
        (fun i => e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hg
    exact (u _ Z.properY_mono iY).trans (u _ Z.properX_mono iX).symm
  have det : Z.properDet = 1 := by
    rw [Seats.properDet, eq, jtDet, Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [hh, hPos_zero]
    · intro i j hij
      have lt : i < j := hij
      have := Z.properX_mono lt
      rw [Matrix.of_apply, hh, ite_eq_left (by omega)]
  have chiEq : chi f.connected = heat (U S) N := by
    rw [← vA_span f.connected, vA, uA_eq f, f.span_eq]
  have d := Z.pderiv_cellSchur f.connected
  rw [det, mul_one, rows] at d
  have ne : algebraMap Lambda HField (pderiv (lastLetter f.connected) (cellSchur A)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (Z.pderiv_cellSchur_ne_zero f.connected)
  have e := chiEq
  rw [chi, div_eq_iff ne, d] at e
  rw [e]
  congr 1
  rw [show (MvPolynomial.C ((-1 : ℚ) ^ S.card) : Lambda) = (-1) ^ S.card by
    rw [map_pow, map_neg, map_one], map_pow, map_neg, map_one]

/-! ## The matrix of a flat pair -/

private theorem coeff_qS_low (f : IsFlat A N S) (s : ℕ+) {i : ℕ} (hi : i < (s : ℕ)) :
    coeff i (qS f.connected s) = 0 := by
  rw [qS, PowerSeries.coeff_mul, Finset.sum_eq_zero]
  intro q hq
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, uA_eq f, dh_U s _ (by omega), zero_mul]

private theorem coeff_qS_top (f : IsFlat A N S) (s : ℕ+) :
    coeff s (qS f.connected s) = if (s : ℕ) ∈ S then -1 else 0 := by
  have cc : coeff 0 (uS f.connected)⁻¹ = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  rw [qS, PowerSeries.coeff_mul, Finset.sum_eq_single ((s : ℕ), 0)]
  · rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, uA_eq f, dh_U_top]
    have c' : coeff 0 (PowerSeries.mk (U S))⁻¹ = 1 := by
      rw [← uA_eq f]; exact cc
    change _ * coeff 0 (PowerSeries.mk (U S))⁻¹ = _
    rw [c', mul_one]
  · rintro ⟨x, y⟩ hq hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have x_lt : x < (s : ℕ) := by
      rcases (show x ≤ (s : ℕ) by omega).lt_or_eq with q | q
      · exact q
      · exact absurd (by rw [Prod.mk.injEq]; omega) hne
    rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, uA_eq f, dh_U s _ x_lt, zero_mul]
  · exact fun c => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero _)) c

/-- A row of `[X]` whose raw rows vanish from column `1` on vanishes from column `1` on. -/
theorem row_zero (h : Coequal F G N) {i b : ℕ} (hi : i ≤ N) (hb : 0 < b)
    (raw : ∀ s : ℕ+, b ≤ (s : ℕ) → (s : ℕ) ≤ N →
      coeff i (qS h.right s) - coeff i (qS h.left s) = 0) :
    ∀ j, b ≤ j → h.rx i j = 0 := by
  have w0 : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
  have key : ∀ k j, N < j + k → b ≤ j → h.rx i j = 0 := by
    intro k
    induction k with
    | zero => exact fun j hj _ => h.rx_top i (by omega)
    | succ k ih =>
      intro j hj bj
      rcases Nat.lt_or_ge j N with q | q
      swap
      · exact h.rx_top i q
      set s : ℕ+ := ⟨j, by omega⟩ with hs
      have sv : (s : ℕ) = j := rfl
      have e := h.log_row s (i := i) (by omega) hi
      rw [raw s (by omega) (by omega), ← Finset.sum_range_reflect] at e
      rw [Finset.sum_eq_single 0] at e
      · rw [w0.symm.trans rfl] at w0
        rw [Coequal.rx]
        rw [show N - (s : ℕ) + 1 - 1 - 0 = N - j by omega,
          show N - (s : ℕ) - (N - j) = 0 by omega] at e
        rw [show coeff 0 (wS h.left) = 1 by rw [coeff_wS, pairedW]; simp [uA_zero], mul_one] at e
        exact e.symm
      · intro t ht t0
        have := Finset.mem_range.mp ht
        have z := ih (j + t) (by omega) (by omega)
        rw [Coequal.rx] at z
        rw [show N - (s : ℕ) + 1 - 1 - t = N - (j + t) by omega, z, zero_mul]
      · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c
  exact fun j bj => key (N + 1) j (by omega) bj

/-- **`[X]` of a flat pair is lower triangular.** -/
theorem lower (h : Coequal F G N) (f : IsFlat F N S) (g : IsFlat G N T) : h.Lower := by
  intro i j hij hj
  have := row_zero h (i := i) (b := i + 1) (by omega) (Nat.succ_pos i) (fun s hs _ => by
    rw [coeff_qS_low g s (by omega), coeff_qS_low f s (by omega), sub_self]) j (by omega)
  exact this

/-- **The diagonal of a flat pair** is the difference of the two supports. -/
theorem diag (h : Coequal F G N) (f : IsFlat F N S) (g : IsFlat G N T) {i : ℕ} (hi0 : 0 < i)
    (hi : i < N) : h.diagK i = (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0) := by
  set s : ℕ+ := ⟨i, hi0⟩ with hs
  have sv : (s : ℕ) = i := rfl
  have e := h.log_row s (i := i) (by omega) hi.le
  have lhs : coeff i (qS h.right s) - coeff i (qS h.left s)
      = (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0) := by
    have a := coeff_qS_top g s
    have b := coeff_qS_top f s
    rw [sv] at a b
    rw [a, b]
    split_ifs <;> ring
  rw [lhs, ← Finset.sum_range_reflect, Finset.sum_eq_single 0] at e
  · rw [e, Coequal.diagK,
      show N - (s : ℕ) + 1 - 1 - 0 = N - i by omega,
      show N - (s : ℕ) - (N - i) = 0 by omega,
      show coeff 0 (wS h.left) = 1 by rw [coeff_wS, pairedW]; simp [uA_zero], mul_one]
  · intro t ht t0
    have := Finset.mem_range.mp ht
    have z := lower h f g i (i + t) (by omega) (by omega)
    rw [show N - (s : ℕ) + 1 - 1 - t = N - (i + t) by omega, z, zero_mul]
  · exact fun c => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) c

/-- Rows off a grid vanish, when both inputs lie on the grid. -/
theorem row_off_grid (h : Coequal F G N) (f : IsFlat F N S) (g : IsFlat G N T) {p : ℕ}
    (hp : 0 < p) (hS : ∀ k ∈ S, p ∣ k) (hT : ∀ k ∈ T, p ∣ k) {i : ℕ} (hi : i ≤ N)
    (pi : ¬ p ∣ i) {j : ℕ} (hj : 1 ≤ j) : h.rx i j = 0 := by
  have grid : ∀ {E : Diagram} {R : Finset ℕ} (e : IsFlat E N R), (∀ k ∈ R, p ∣ k) →
      ∀ s : ℕ+, coeff i (qS e.connected s) = 0 := by
    intro E R e hR s
    set v : PowerSeries HField := PowerSeries.mk fun n => uA e.connected (p * n) with hv
    have ex : uS e.connected = PowerSeries.expand p hp.ne' v := by
      ext n
      rw [PowerSeries.coeff_expand, uS, PowerSeries.coeff_mk]
      split_ifs with d
      · rw [hv, PowerSeries.coeff_mk, Nat.mul_div_cancel' d]
      · refine (isInput_uA e.connected).support n fun c => ?_
        rcases (mem_boundaryY e n).mp c with rfl | c
        · exact d (dvd_zero p)
        · exact d (hR n c)
    have cc : PowerSeries.constantCoeff v ≠ 0 := by
      rw [hv, PowerSeries.constantCoeff_mk, mul_zero, uA_zero]; exact one_ne_zero
    have inv : (uS e.connected)⁻¹ = PowerSeries.expand p hp.ne' v⁻¹ := by
      rw [ex, PowerSeries.inv_eq_iff_mul_eq_one (by
        rw [PowerSeries.constantCoeff_expand]; exact cc), ← map_mul,
        PowerSeries.inv_mul_cancel _ cc, map_one]
    have d : dS s (uS e.connected)
        = PowerSeries.expand p hp.ne' (PowerSeries.mk fun n => dh s (uA e.connected (p * n))) := by
      ext n
      rw [dS, PowerSeries.coeff_mk, ex, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      split_ifs
      · rw [hv, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      · exact dh_zero s
    rw [qS, d, inv, ← map_mul, PowerSeries.coeff_expand, ite_eq_right pi]
  exact row_zero h hi one_pos (fun s _ _ => by
    rw [grid g hT s, grid f hS s, sub_self]) j hj

end SkewExistenceAyb.Flat
