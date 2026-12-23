-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SeamHighQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SeamHighQuotient.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SeamHighQuotient.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SeamHighBoard

/-!
# Discrete-source high quotients

Formalizes `shields-2026-skew-period-comparison.tex`, «Discrete-source entry and high identities»
(`sec:recovered-entry`, `lem:high-quotients`), the source half: for a discrete source `D` with
`t` positive seams, section areas `1 + b k_i` and `K = ∑ k_i`,
`R = h_1^{-t} (p V_{b(K-1)} + ρ δ_{b(K-1)}) s_D` is a polynomial of weight `b + 1`, its top
coefficient is, up to the corner sign `(-1)^{r_D - 1}`, one of `(b + 1) p + (1 - u₀ - v₀) ρ`,
`b p + (e - v₀) ρ`, `(b - 1) p + (r₀ + s₀ - 1) ρ` with bits in `{0, 1}`, and for `|ρ| < p` the
top is nonzero, so `h_1 ∤ R`.  The bits are explicit (`SeamBoard.sum_topC`): `u₀` (`v₀`) counts
the rows (columns) of the first (last) section at distance `b + 1` from the top (bottom) corner;
with one minimal end, `e` tests that the opposite endpoint row is a singleton; with two,
`r₀`, `s₀` test the two ends.

The statement is proved for a general window: span `N + L`, `N ≥ 3`, `L ≥ 2`, endpoint
sections of area `N` or at least `N + 2` (`source_high_quotient`); the paper's parameters are
`N = b + 1`, `L = b (K - 1)` (`source_high_quotient_spacing`).

**Differs from the paper's route.**  Instead of the consecutive-block expansion at the seams,
the derivation is expanded over the marked entries, `D s = ∑_{i,j} D(h_{x_i - z_j}) cof_{ij}`,
and each Hessenberg cofactor splits as leading block × seam factors × trailing block
(`cof_hessenberg`).  Every surviving entry has its row in the first section and its column in
the last, so the cofactor carries every positive seam and `h_1^t` divides it entrywise
(`term_spec`); the top coefficient is read off entry by entry, with the minimal-end entries
supplying the corrections `p + ρ` and the residual-singleton terms `ρ`.

Covered: integrality, weight, the three top coefficients, nonvanishing for `|ρ| < p` and no
factor `h_1`.  Not covered: the candidate quotient `T`, the mixed covariance, and the
substitution through the composition map.

Sorry-free.
-/

namespace SkewPeriodComparison.SeamHigh

open SkewRibbonPeriod SkewJacobiNegative SkewGluing MvPolynomial Finset

/-- A discrete source board: beta lists `x`, `z` of `n + 1` rows (indexed by `ℕ`, read on
`0, …, n`), row gaps `x_{k+1} - z_k` in `{0, 1}`, upper Hessenberg (thick), with first and last
positive seams `f ≤ l`. -/
structure SeamBoard where
  /-- The number of rows minus one. -/
  n : ℕ
  /-- The list `ξ`. -/
  x : ℕ → ℤ
  /-- The list `ζ`. -/
  z : ℕ → ℤ
  /-- The first positive seam. -/
  f : ℕ
  /-- The last positive seam. -/
  l : ℕ
  row_pos : ∀ r, r ≤ n → z r < x r
  gap : ∀ k, k < n → x (k + 1) - z k = 0 ∨ x (k + 1) - z k = 1
  x_lt : ∀ k, k < n → x (k + 1) < x k
  z_lt : ∀ k, k < n → z (k + 1) < z k
  hess : ∀ r c, r ≤ n → c + 1 < r → x r - z c < 0
  f_le_l : f ≤ l
  l_lt : l < n
  seam_f : x (f + 1) - z f = 1
  seam_l : x (l + 1) - z l = 1
  before_f : ∀ k, k < f → x (k + 1) - z k = 0
  after_l : ∀ k, l < k → k < n → x (k + 1) - z k = 0

/-! ### Single-variable coefficients -/

theorem coeff_zero_mul' (A G : CompleteRing) : (A * G).coeff 0 = A.coeff 0 * G.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_zero, sum_singleton]

theorem coeff_single_mul' (A G : CompleteRing) (k : ℕ+) :
    (A * G).coeff (Finsupp.single k 1) =
      A.coeff 0 * G.coeff (Finsupp.single k 1) + A.coeff (Finsupp.single k 1) * G.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, sum_map]
  rw [show antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  rw [sum_insert (by decide), sum_singleton]
  simp

theorem exists_pnat_of_pos {e : ℤ} (h : 0 < e) : ∃ v : ℕ+, (v : ℤ) = e :=
  ⟨⟨e.toNat, by omega⟩, by simp only [PNat.mk_coe]; omega⟩

theorem complete_coeff_zero (e : ℤ) : (complete e).coeff 0 = if e = 0 then 1 else 0 := by
  rcases lt_trichotomy e 0 with h | h | h
  · rw [complete_of_neg h, ite_eq_right h.ne]; simp
  · subst h; simp [complete_zero]
  · obtain ⟨v, hv⟩ := exists_pnat_of_pos h
    rw [complete_eq_X hv, coeff_zero_X, ite_eq_right h.ne']

theorem complete_coeff_single (e : ℤ) (w : ℕ+) :
    (complete e).coeff (Finsupp.single w 1) = if e = w then 1 else 0 := by
  classical
  have hw : (0 : ℤ) < w := by exact_mod_cast w.pos
  rcases lt_trichotomy e 0 with h | h | h
  · rw [complete_of_neg h, ite_eq_right (by omega)]; simp
  · subst h
    rw [complete_zero, coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      ite_eq_right (by omega)]
  · obtain ⟨v, hv⟩ := exists_pnat_of_pos h
    rw [complete_eq_X hv, coeff_X]
    by_cases he : e = w
    · rw [ite_eq_left he, ite_eq_left]
      congr 1
      exact PNat.coe_injective (by exact_mod_cast hv.trans he)
    · rw [ite_eq_right he, ite_eq_right]
      intro h'
      have := (Finsupp.single_left_inj one_ne_zero).mp h'
      apply he
      rw [← hv, this]

theorem weight_single (w : ℕ+) : Finsupp.weight lambdaWeight (Finsupp.single w 1) = w := by
  simp [Finsupp.weight_apply, lambdaWeight]

theorem coeff_term (k : ℕ) (c : ℚ) (E A G : CompleteRing) (w : ℕ+) :
    ((-1 : CompleteRing) ^ k * (C c * (E * (A * G)))).coeff (Finsupp.single w 1) =
      (-1) ^ k * c * (E.coeff 0 * (A.coeff 0 * G.coeff (Finsupp.single w 1) +
        A.coeff (Finsupp.single w 1) * G.coeff 0) +
        E.coeff (Finsupp.single w 1) * (A.coeff 0 * G.coeff 0)) := by
  rw [coeff_neg_one_pow_mul, coeff_C_mul, coeff_single_mul', coeff_single_mul', coeff_zero_mul']
  ring

theorem coeff_term' (k : ℕ) (c : ℚ) (A : CompleteRing) (w : ℕ+) :
    ((-1 : CompleteRing) ^ k * (C c * A)).coeff (Finsupp.single w 1) =
      (-1) ^ k * c * A.coeff (Finsupp.single w 1) := by
  rw [coeff_neg_one_pow_mul, coeff_C_mul]
  ring

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℚ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem sgn {a b c : ℕ} (h : (a + b) % 2 = c % 2) : (-1 : ℚ) ^ a * (-1) ^ b = (-1) ^ c := by
  rw [← pow_add]
  exact neg_one_pow_congr h

theorem sgn_neg {a b c : ℕ} (h : (a + b) % 2 = (c + 1) % 2) :
    (-1 : ℚ) ^ a * (-1) ^ b = -(-1) ^ c := by
  rw [sgn h, pow_succ]
  ring

/-- Divisibility by `h_1^t` with a weighted homogeneous quotient and a prescribed `h_N`
coefficient is closed under finite sums. -/
theorem exists_quot_sum {ι : Type*} (s : Finset ι) (F : ι → CompleteRing) (c : ι → ℚ)
    (t N : ℕ) (w : ℕ+)
    (h : ∀ i ∈ s, ∃ U, F i = X 1 ^ t * U ∧ IsWeightedHomogeneous lambdaWeight U N ∧
      U.coeff (Finsupp.single w 1) = c i) :
    ∃ U, ∑ i ∈ s, F i = X 1 ^ t * U ∧ IsWeightedHomogeneous lambdaWeight U N ∧
      U.coeff (Finsupp.single w 1) = ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, isWeightedHomogeneous_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, hU1, hU2, hU3⟩ := h a (mem_insert_self a s)
    obtain ⟨V, hV1, hV2, hV3⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    refine ⟨U + V, ?_, hU2.add hV2, ?_⟩
    · rw [sum_insert ha, hU1, hV1]; ring
    · rw [sum_insert ha, coeff_add', hU3, hV3]

/-- A polynomial with a nonzero coefficient at `h_w`, `w ≠ 1`, is not divisible by `h_1`. -/
theorem not_X_one_dvd {R : CompleteRing} {w : ℕ+} (hw : w ≠ 1)
    (h : R.coeff (Finsupp.single w 1) ≠ 0) : ¬ (X 1 : CompleteRing) ∣ R := by
  classical
  rintro ⟨R', rfl⟩
  apply h
  rw [coeff_X_mul', ite_eq_right]
  rw [Finsupp.mem_support_iff, Finsupp.single_apply, ite_eq_right hw]
  exact fun h => h rfl

namespace SeamBoard

variable (B : SeamBoard)

theorem x_anti {a b : ℕ} (hab : a ≤ b) (hb : b ≤ B.n) : B.x b + ((b - a : ℕ) : ℤ) ≤ B.x a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + d - a = d by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := B.x_lt (a + d) (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega]
    push_cast
    omega

theorem z_anti {a b : ℕ} (hab : a ≤ b) (hb : b ≤ B.n) : B.z b + ((b - a : ℕ) : ℤ) ≤ B.z a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + d - a = d by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := B.z_lt (a + d) (by omega)
    rw [show a + (d + 1) = a + d + 1 by omega]
    push_cast
    omega

/-- The row after the first seam drops by at least two. -/
theorem x_after_f {i : ℕ} (hi : B.f + 2 ≤ i) (hin : i ≤ B.n) : B.x i + 2 ≤ B.x (B.f + 1) := by
  have h1 := B.x_anti hi hin
  have h2 := B.hess (B.f + 2) B.f (by omega) (by omega)
  have h3 := B.seam_f
  omega

/-- The column before the last seam rises by at least two. -/
theorem z_before_l {j : ℕ} (hj : j < B.l) : B.z B.l + 2 ≤ B.z j := by
  have h1 := B.z_anti (show j ≤ B.l - 1 by omega) (by have := B.l_lt; omega)
  have h2 := B.hess (B.l + 1) (B.l - 1) (by have := B.l_lt; omega) (by omega)
  have h3 := B.seam_l
  omega

/-- The number `t` of positive seams. -/
def t : ℕ := gc B.x B.z 0 B.n

theorem gc_eq_sum' (x z : ℕ → ℤ) (i j : ℕ) :
    gc x z i j = ∑ k ∈ Ico i j, if x (k + 1) - z k = 1 then 1 else 0 := by
  unfold gc
  rw [card_filter]

theorem gc_left {i : ℕ} (hi : i ≤ B.f) : gc B.x B.z 0 i = 0 :=
  gc_eq_zero _ _ fun k _ hk => by rw [B.before_f k (by omega)]; norm_num

theorem gc_first : gc B.x B.z 0 (B.f + 1) = 1 := by
  rw [← gc_add B.x B.z (Nat.zero_le B.f) (Nat.le_succ B.f), B.gc_left le_rfl, gc_succ,
    ite_eq_left B.seam_f]

theorem gc_right {j : ℕ} (hj : B.l < j) : gc B.x B.z j B.n = 0 :=
  gc_eq_zero _ _ fun k hk1 hk2 => by rw [B.after_l k (by omega) hk2]; norm_num

theorem gc_last : gc B.x B.z B.l B.n = 1 := by
  have := B.l_lt
  rw [← gc_add B.x B.z (Nat.le_succ B.l) (by omega : B.l + 1 ≤ B.n), gc_succ,
    ite_eq_left B.seam_l, B.gc_right (Nat.lt_succ_self B.l)]

/-- The leading block of rows `0, …, i - 1`. -/
noncomputable def lead (i : ℕ) : CompleteRing := leadDet (bd B.x B.z) i

/-- The trailing block of rows `j + 1, …, n`. -/
noncomputable def trail (j : ℕ) : CompleteRing :=
  leadDet (fun r c => bd B.x B.z (j + 1 + r) (j + 1 + c)) (B.n - j)

theorem leadDet_one {R : Type*} [CommRing R] (a : ℕ → ℕ → R) : leadDet a 1 = a 0 0 := by
  unfold leadDet
  rw [Matrix.det_fin_one]
  rfl

theorem lead_zero : B.lead 0 = 1 := leadDet_zero _

theorem trail_n : B.trail B.n = 1 := by
  unfold trail
  rw [Nat.sub_self, leadDet_zero]

theorem lead_one : B.lead 1 = complete (B.x 0 - B.z 0) := by
  unfold lead
  rw [leadDet_one]
  rfl

theorem trail_pred {j : ℕ} (hj : j + 1 = B.n) : B.trail j = complete (B.x B.n - B.z B.n) := by
  unfold trail
  rw [show B.n - j = 1 by omega, leadDet_one]
  unfold bd
  rw [show j + 1 + 0 = B.n by omega]

theorem lead_homog {i : ℕ} (hi : i ≤ B.n) :
    IsWeightedHomogeneous lambdaWeight (B.lead i) (B.x 0 - B.x i + gc B.x B.z 0 i).toNat := by
  have h1 := sum_rows_head B.x B.z i (fun k hk => B.gap k (by omega))
  have h2 := B.x_anti (Nat.zero_le i) hi
  exact leadDet_bd_homog _ _ _ _ (by rw [h1]; omega)

theorem trail_homog {j : ℕ} (hj : j ≤ B.n) :
    IsWeightedHomogeneous lambdaWeight (B.trail j) (B.z j - B.z B.n + gc B.x B.z j B.n).toNat := by
  have h1 := sum_rows_tail B.x B.z j (B.n - j) (fun k hk1 hk2 => B.gap k (by omega))
  rw [show j + (B.n - j) = B.n by omega] at h1
  have h2 := B.z_anti hj le_rfl
  exact leadDet_bd_homog (fun r => B.x (j + 1 + r)) (fun c => B.z (j + 1 + c)) _ _
    (by rw [h1]; omega)

/-- The top coefficient of a leading block inside the first section. -/
theorem lead_top {i : ℕ} (hi : 1 ≤ i) (hif : i ≤ B.f + 1) (w : ℕ+)
    (hw : (w : ℤ) = B.x 0 - B.z (i - 1)) :
    (B.lead i).coeff (Finsupp.single w 1) = (-1) ^ (i - 1) := by
  have hl := B.l_lt
  have hfl := B.f_le_l
  unfold lead
  rw [show i = i - 1 + 1 by omega]
  exact ribbon_top B.x B.z (i - 1) (fun q hq => by have := B.before_f q (by omega); omega)
    (fun r c hr hrc => B.hess r c (by omega) hrc) (fun r hr => B.row_pos r (by omega)) w hw

/-- The top coefficient of a trailing block inside the last section. -/
theorem trail_top {j : ℕ} (hlj : B.l ≤ j) (hjn : j < B.n) (w : ℕ+)
    (hw : (w : ℤ) = B.x (j + 1) - B.z B.n) :
    (B.trail j).coeff (Finsupp.single w 1) = (-1) ^ (B.n - j - 1) := by
  unfold trail
  rw [show B.n - j = B.n - j - 1 + 1 by omega]
  exact ribbon_top (fun r => B.x (j + 1 + r)) (fun c => B.z (j + 1 + c)) (B.n - j - 1)
    (fun q hq => by
      have := B.after_l (j + 1 + q) (by omega) (by omega)
      rw [show j + 1 + (q + 1) = j + 1 + q + 1 by omega]
      omega)
    (fun r c hr hrc => B.hess _ _ (by omega) (by omega))
    (fun r hr => B.row_pos _ (by omega)) w
    (by rw [show j + 1 + 0 = j + 1 by omega, show j + 1 + (B.n - j - 1) = B.n by omega]; exact hw)

/-! ### Coefficients of the blocks -/

variable {B}

theorem lead_c0 {i : ℕ} (hi : i ≤ B.n) : (B.lead i).coeff 0 = if i = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [B.lead_zero, ite_eq_left rfl]; simp
  · rw [ite_eq_right (by omega)]
    have := B.x_anti (Nat.zero_le i) hi
    exact coeff_zero_of_pos (B.lead_homog hi) (by omega)

theorem trail_c0 {j : ℕ} (hj : j ≤ B.n) : (B.trail j).coeff 0 = if j = B.n then 1 else 0 := by
  rcases eq_or_lt_of_le hj with rfl | hjn
  · rw [B.trail_n, ite_eq_left rfl]; simp
  · rw [ite_eq_right (by omega)]
    have := B.z_anti (le_of_lt hjn) le_rfl
    exact coeff_zero_of_pos (B.trail_homog hj) (by omega)

theorem lead_cN {i : ℕ} (hi : i ≤ B.f) {w : ℕ+} :
    (B.lead i).coeff (Finsupp.single w 1) =
      if 1 ≤ i ∧ B.x 0 - B.x i = (w : ℕ) then (-1) ^ (i - 1) else 0 := by
  have hfn := B.l_lt
  have hfl := B.f_le_l
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [B.lead_zero, coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      ite_eq_right (by omega)]
  · by_cases hα : B.x 0 - B.x i = (w : ℕ)
    · rw [ite_eq_left ⟨hi1, hα⟩]
      apply B.lead_top hi1 (by omega)
      have := B.before_f (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      omega
    · rw [ite_eq_right (fun h => hα h.2)]
      apply (B.lead_homog (show i ≤ B.n by omega)).coeff_eq_zero
      rw [weight_single, B.gc_left hi]
      have := B.x_anti (Nat.zero_le i) (show i ≤ B.n by omega)
      push_cast
      omega

theorem trail_cN {j : ℕ} (hlj : B.l < j) (hj : j ≤ B.n) {w : ℕ+} :
    (B.trail j).coeff (Finsupp.single w 1) =
      if j < B.n ∧ B.z j - B.z B.n = (w : ℕ) then (-1) ^ (B.n - j - 1) else 0 := by
  rcases eq_or_lt_of_le hj with rfl | hjn
  · rw [B.trail_n, coeff_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      ite_eq_right (by omega)]
  · by_cases hβ : B.z j - B.z B.n = (w : ℕ)
    · rw [ite_eq_left ⟨hjn, hβ⟩]
      apply B.trail_top (le_of_lt hlj) hjn
      have := B.after_l j hlj hjn
      omega
    · rw [ite_eq_right (fun h => hβ h.2)]
      apply (B.trail_homog hj).coeff_eq_zero
      rw [weight_single, B.gc_right hlj]
      have := B.z_anti hj le_rfl
      push_cast
      omega

variable (B)

/-! ### The shift -/

/-- The window hypotheses at weight `N` and shift `L`: the span is `N + L`, and each endpoint
section has area `N` or at least `N + 2`. -/
structure Shift (N L : ℕ) : Prop where
  three : 3 ≤ N
  two : 2 ≤ L
  span : B.x 0 - B.z B.n = N + L
  first : B.x 0 - B.x (B.f + 1) = N - 1 ∨ (N : ℤ) + 1 ≤ B.x 0 - B.x (B.f + 1)
  last : B.z B.l - B.z B.n = N - 1 ∨ (N : ℤ) + 1 ≤ B.z B.l - B.z B.n

variable {B} {N L : ℕ}

theorem xfacts (hS : B.Shift N L) {i : ℕ} (hi : i ≤ B.n) :
    (B.f + 2 ≤ i → (N : ℤ) + 1 ≤ B.x 0 - B.x i) ∧
    (i = B.f + 1 → B.x 0 - B.x i = N - 1 ∨ (N : ℤ) + 1 ≤ B.x 0 - B.x i) ∧
    (1 ≤ i → 1 ≤ B.x 0 - B.x i) ∧ (2 ≤ i → 2 ≤ B.x 0 - B.x i) ∧
    (i = 0 → B.x 0 - B.x i = 0) ∧ (1 ≤ B.f → i = 1 → B.x i = B.z 0) := by
  have ha := B.x_anti (Nat.zero_le i) hi
  rw [Nat.sub_zero] at ha
  refine ⟨fun h => ?_, fun h => by subst h; exact hS.first, fun h => by omega, fun h => by omega,
    fun h => by subst h; simp, fun h1 h2 => ?_⟩
  · have := B.x_after_f h hi
    have := hS.first
    omega
  · subst h2
    have := B.before_f 0 (by omega)
    rw [zero_add] at this
    omega

theorem zfacts (hS : B.Shift N L) {j : ℕ} (hj : j ≤ B.n) :
    (j < B.l → (N : ℤ) + 1 ≤ B.z j - B.z B.n) ∧
    (j = B.l → B.z j - B.z B.n = N - 1 ∨ (N : ℤ) + 1 ≤ B.z j - B.z B.n) ∧
    (j < B.n → 1 ≤ B.z j - B.z B.n) ∧ (j + 2 ≤ B.n → 2 ≤ B.z j - B.z B.n) ∧
    (j = B.n → B.z j - B.z B.n = 0) ∧ (B.l + 1 < B.n → j + 1 = B.n → B.z j = B.x B.n) := by
  have ha := B.z_anti hj le_rfl
  refine ⟨fun h => ?_, fun h => by subst h; exact hS.last, fun h => by omega, fun h => by omega,
    fun h => by subst h; simp, fun h1 h2 => ?_⟩
  · have := B.z_before_l h
    have := hS.last
    omega
  · have := B.after_l j (by omega) (by omega)
    rw [h2] at this
    omega

theorem lower_le_one {i j : ℕ} (hji : j < i) (hi : i ≤ B.n) : B.x i - B.z j ≤ 1 := by
  by_cases h : i = j + 1
  · subst h
    rcases B.gap j (by omega) with h | h <;> omega
  · have := B.hess i j hi (by omega)
    omega

variable (B L) (p ρ : ℚ)

/-- The derivation `p V_L + ρ δ_L`. -/
noncomputable def derv : Derivation ℚ CompleteRing CompleteRing :=
  p • weightDer L + ρ • hallDer L

/-- The expansion term of the entry `(i, j)`. -/
noncomputable def T (i j : ℕ) : CompleteRing :=
  (-1 : CompleteRing) ^ (i + j) *
    (C (p * ((B.x i - B.z j - L : ℤ) : ℚ) + ρ) * complete (B.x i - B.z j - L)) *
    (B.lead i * X 1 ^ gc B.x B.z i j * B.trail j)

/-- **Marked-entry expansion.**  `(p V_L + ρ δ_L) s = ∑_{i,j} T_{ij}`. -/
theorem derv_det (hL : 2 ≤ L) :
    derv L p ρ (leadDet (bd B.x B.z) (B.n + 1)) =
      ∑ i ∈ range (B.n + 1), ∑ j ∈ range (B.n + 1), B.T L p ρ i j := by
  have hH : ∀ r c, r < B.n + 1 → c + 1 < r → bd B.x B.z r c = 0 := fun r c hr hrc =>
    complete_of_neg (B.hess r c (by omega) hrc)
  have key : ∀ i j : Fin (B.n + 1),
      derv L p ρ ((Matrix.of fun r c : Fin (B.n + 1) => bd B.x B.z r c) i j) *
        cof (Matrix.of fun r c : Fin (B.n + 1) => bd B.x B.z r c) i j = B.T L p ρ i j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.of_apply]
    unfold derv
    rw [show bd B.x B.z i j = complete (B.x i - B.z j) from rfl, derv_complete p ρ (by omega),
      smul_eq_C_mul]
    unfold T
    by_cases hij : i ≤ j
    · rw [cof_hessenberg (bd B.x B.z) hH hij hj, prod_bd_gap B.x B.z
        (fun k _ hk => B.gap k (by omega))]
      unfold lead trail
      ring
    · have hneg : B.x i - B.z j - L < 0 := by
        have := lower_le_one (B := B) (show j < i by omega) (by omega)
        omega
      rw [complete_of_neg hneg]
      ring
  unfold leadDet
  rw [derivation_det]
  calc ∑ i : Fin (B.n + 1), ∑ j : Fin (B.n + 1),
        derv L p ρ ((Matrix.of fun r c : Fin (B.n + 1) => bd B.x B.z r c) i j) *
          cof (Matrix.of fun r c : Fin (B.n + 1) => bd B.x B.z r c) i j
      = ∑ i : Fin (B.n + 1), ∑ j ∈ range (B.n + 1), B.T L p ρ i j :=
        sum_congr rfl fun i _ => by
          rw [← Fin.sum_univ_eq_sum_range (fun j => B.T L p ρ i j)]
          exact sum_congr rfl fun j _ => key i j
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (B.n + 1), B.T L p ρ i j) _

/-- The top coefficient contributed by the entry `(i, j)`. -/
def topC (N : ℕ) (p ρ : ℚ) (i j : ℕ) : ℚ :=
  (if j = B.n ∧ i = 0 then (-1) ^ B.n * (p * N + ρ) else 0) +
  (if j = B.n ∧ (1 ≤ i ∧ i ≤ B.f ∧ B.x 0 - B.x i = N) then -((-1) ^ B.n * ρ) else 0) +
  (if i = 0 ∧ (B.l + 1 ≤ j ∧ j < B.n ∧ B.z j - B.z B.n = N) then -((-1) ^ B.n * ρ) else 0) +
  (if j = B.n ∧ (i = B.f + 1 ∧ B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1) then
    -((-1) ^ B.n * (p + ρ)) else 0) +
  (if j = B.n - 1 ∧ (i = B.f + 1 ∧ B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 ∧ B.l + 1 < B.n ∧
    B.x B.n - B.z B.n = 1) then (-1) ^ B.n * ρ else 0) +
  (if i = 0 ∧ (j = B.l ∧ B.z B.l - B.z B.n = (N : ℤ) - 1) then -((-1) ^ B.n * (p + ρ)) else 0) +
  (if i = 1 ∧ (j = B.l ∧ B.z B.l - B.z B.n = (N : ℤ) - 1 ∧ 1 ≤ B.f ∧ B.x 0 - B.z 0 = 1) then
    (-1) ^ B.n * ρ else 0)

/-- The number `u₀` of rows inside the first section at distance `N` from the top. -/
def u0 (N : ℕ) : ℕ := ((range (B.n + 1)).filter fun i => 1 ≤ i ∧ i ≤ B.f ∧ B.x 0 - B.x i = N).card

/-- The number `v₀` of columns inside the last section at distance `N` from the bottom. -/
def v0 (N : ℕ) : ℕ :=
  ((range (B.n + 1)).filter fun j => B.l + 1 ≤ j ∧ j < B.n ∧ B.z j - B.z B.n = N).card

theorem sum_ite3 (s : Finset ℕ) (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (c : ℚ) :
    ∑ x ∈ s, (if P x then if Q x then if R x then c else 0 else 0 else 0) =
      (s.filter fun x => P x ∧ Q x ∧ R x).card * c := by
  simp only [← ite_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The sum of the entry tops. -/
theorem sum_topC (N : ℕ) (p ρ : ℚ) :
    ∑ i ∈ range (B.n + 1), ∑ j ∈ range (B.n + 1), B.topC N p ρ i j =
      (-1) ^ B.n * (p * N + ρ - B.u0 N * ρ - B.v0 N * ρ
        - (if B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 then p + ρ else 0)
        + (if B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 ∧ B.l + 1 < B.n ∧
            B.x B.n - B.z B.n = 1 then ρ else 0)
        - (if B.z B.l - B.z B.n = (N : ℤ) - 1 then p + ρ else 0)
        + (if B.z B.l - B.z B.n = (N : ℤ) - 1 ∧ 1 ≤ B.f ∧ B.x 0 - B.z 0 = 1 then ρ else 0)) := by
  have hfn : B.f + 1 < B.n + 1 := by have := B.f_le_l; have := B.l_lt; omega
  have hln : B.l < B.n + 1 := by have := B.l_lt; omega
  have h1 : B.n - 1 < B.n + 1 := by omega
  unfold topC
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = 0 ∧ (B.l + 1 ≤ j ∧ j < B.n ∧ B.z j - B.z B.n = N) then
      -((-1 : ℚ) ^ B.n * ρ) else 0),
    sum_comm (f := fun i j => if i = 0 ∧ (j = B.l ∧ B.z B.l - B.z B.n = (N : ℤ) - 1) then
      -((-1 : ℚ) ^ B.n * (p + ρ)) else 0),
    sum_comm (f := fun i j => if i = 1 ∧ (j = B.l ∧ B.z B.l - B.z B.n = (N : ℤ) - 1 ∧ 1 ≤ B.f ∧
      B.x 0 - B.z 0 = 1) then (-1 : ℚ) ^ B.n * ρ else 0)]
  simp only [ite_and, sum_ite_eq', mem_range, hfn, hln, h1, lt_add_one, ite_true,
    Nat.lt_add_left_iff_pos, Nat.zero_lt_succ]
  have hpos : 0 < B.n := by have := B.l_lt; omega
  simp only [hpos, ite_true, sum_ite_eq', mem_range, hln]
  rw [sum_ite3, sum_ite3]
  unfold u0 v0
  split_ifs <;> ring

variable {B L p ρ}

theorem t_split {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.n) :
    B.t = gc B.x B.z 0 i + gc B.x B.z i j + gc B.x B.z j B.n := by
  unfold t
  rw [gc_add B.x B.z (Nat.zero_le i) hij, gc_add B.x B.z (Nat.zero_le j) hj]

/-- **Per-entry divisibility.**  Every expansion term is `h_1^t` times a polynomial of weight
`N` whose `h_N`-coefficient is `topC`. -/
theorem term_spec (hS : B.Shift N L) {w : ℕ+} (hw : (w : ℕ) = N) {i j : ℕ}
    (hi : i ≤ B.n) (hj : j ≤ B.n) :
    ∃ U, B.T L p ρ i j = X 1 ^ B.t * U ∧ IsWeightedHomogeneous lambdaWeight U N ∧
      U.coeff (Finsupp.single w 1) = B.topC N p ρ i j := by
  obtain ⟨xa, xb, xc, xd, xe, xf⟩ := xfacts hS hi
  obtain ⟨za, zb, zc, zd, ze, zf⟩ := zfacts hS hj
  have hspan := hS.span
  have h3 := hS.three
  have hfl := B.f_le_l
  have hln := B.l_lt
  have hwN : ((w : ℕ) : ℤ) = N := by exact_mod_cast hw
  by_cases he : B.x i - B.z j - L < 0
  · refine ⟨0, ?_, isWeightedHomogeneous_zero _ _ _, ?_⟩
    · unfold T; rw [complete_of_neg he]; ring
    · rw [show (0 : CompleteRing).coeff (Finsupp.single w 1) = 0 by simp]; unfold topC
      clear xa xb xc xd xe xf za zb zc zd ze zf
      have hxa := B.x_anti (Nat.zero_le i) hi
      have hza := B.z_anti hj le_rfl
      rw [ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, -, -, h⟩; omega),
        ite_eq_right (by rintro ⟨rfl, -, -, h⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl, h⟩; omega),
        ite_eq_right (by
          rintro ⟨rfl, rfl, h1, h2, h3⟩
          have := B.after_l (B.n - 1) (by omega) (by omega)
          rw [show B.n - 1 + 1 = B.n by omega] at this
          omega),
        ite_eq_right (by rintro ⟨rfl, rfl, h⟩; omega),
        ite_eq_right (by
          rintro ⟨rfl, rfl, h1, h2, h3⟩
          have := B.before_f 0 (by omega)
          rw [zero_add] at this
          omega)]
      ring
  have hi' : i ≤ B.f + 1 := by omega
  have hj' : B.l ≤ j := by omega
  rcases Nat.lt_or_ge B.f i with hif | hif
  · -- `i = f + 1`: the first section is minimal
    have hi1 : i = B.f + 1 := by omega
    subst hi1
    have hα : B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 := by omega
    have hjl : B.l < j := by
      rcases eq_or_lt_of_le hj' with h | h
      · subst h; omega
      · exact h
    have hgc := t_split (B := B) (show B.f + 1 ≤ j by omega) hj
    rw [B.gc_first, B.gc_right hjl] at hgc
    have hsf := B.seam_f
    have hA := B.lead_homog (show B.f + 1 ≤ B.n by omega)
    rw [B.gc_first] at hA
    have hAt := B.lead_top (i := B.f + 1) (by omega) le_rfl w (by
      rw [show B.f + 1 - 1 = B.f by omega]; omega)
    rw [show B.f + 1 - 1 = B.f by omega] at hAt
    rcases eq_or_lt_of_le hj with hjn | hjn
    · subst hjn
      have he1 : B.x (B.f + 1) - B.z B.n - L = 1 := by omega
      refine ⟨(-1) ^ (B.f + 1 + B.n) * (C (p * ((B.x (B.f + 1) - B.z B.n - L : ℤ) : ℚ) + ρ) *
        B.lead (B.f + 1)), ?_, ?_, ?_⟩
      · unfold T
        rw [he1, complete_one, B.trail_n, hgc]
        ring
      · have := homog_neg_one_pow_mul (hA.C_mul (p * ((1 : ℤ) : ℚ) + ρ)) (B.f + 1 + B.n)
        rw [he1]
        convert this using 1
        omega
      · rw [coeff_term', hAt, he1]
        unfold topC
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
        push_cast
        linear_combination (p + ρ) * sgn_neg (a := B.f + 1 + B.n) (b := B.f) (c := B.n)
          (by omega)
    · have hjn1 : j = B.n - 1 := by omega
      subst hjn1
      have hβ : B.z (B.n - 1) - B.z B.n = 1 := by omega
      have hxn : B.x B.n - B.z B.n = 1 := by
        have := B.after_l (B.n - 1) hjl hjn
        rw [show B.n - 1 + 1 = B.n by omega] at this
        omega
      have he0 : B.x (B.f + 1) - B.z (B.n - 1) - L = 0 := by omega
      refine ⟨(-1) ^ (B.f + 1 + (B.n - 1)) *
        (C (p * ((B.x (B.f + 1) - B.z (B.n - 1) - L : ℤ) : ℚ) + ρ) * B.lead (B.f + 1)),
        ?_, ?_, ?_⟩
      · unfold T
        rw [he0, complete_zero, B.trail_pred (by omega), hxn, complete_one, hgc]
        ring
      · have := homog_neg_one_pow_mul (hA.C_mul (p * ((0 : ℤ) : ℚ) + ρ)) (B.f + 1 + (B.n - 1))
        rw [he0]
        convert this using 1
        omega
      · rw [coeff_term', hAt, he0]
        unfold topC
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
        push_cast
        linear_combination ρ * sgn (a := B.f + 1 + (B.n - 1)) (b := B.f) (c := B.n) (by omega)
  rcases eq_or_lt_of_le hj' with hjl | hjl
  · -- `j = l`: the last section is minimal
    subst hjl
    have hβ : B.z B.l - B.z B.n = (N : ℤ) - 1 := by omega
    have hgc := t_split (B := B) (show i ≤ B.l by omega) (show B.l ≤ B.n by omega)
    rw [B.gc_left hif, B.gc_last] at hgc
    have hsl := B.seam_l
    have hG := B.trail_homog (show B.l ≤ B.n by omega)
    rw [B.gc_last] at hG
    have hGt := B.trail_top (j := B.l) le_rfl hln w (by omega)
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have he1 : B.x 0 - B.z B.l - L = 1 := by omega
      refine ⟨(-1) ^ (0 + B.l) * (C (p * ((B.x 0 - B.z B.l - L : ℤ) : ℚ) + ρ) * B.trail B.l),
        ?_, ?_, ?_⟩
      · unfold T
        rw [he1, complete_one, B.lead_zero, hgc]
        ring
      · have := homog_neg_one_pow_mul (hG.C_mul (p * ((1 : ℤ) : ℚ) + ρ)) (0 + B.l)
        rw [he1]
        convert this using 1
        omega
      · rw [coeff_term', hGt, he1]
        unfold topC
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and, and_true]
        push_cast
        linear_combination (p + ρ) * sgn_neg (a := 0 + B.l) (b := B.n - B.l - 1) (c := B.n)
          (by omega)
    · have hi1 : i = 1 := by omega
      subst hi1
      have hx1 := xf (by omega) rfl
      have he0 : B.x 1 - B.z B.l - L = 0 := by omega
      refine ⟨(-1) ^ (1 + B.l) * (C (p * ((B.x 1 - B.z B.l - L : ℤ) : ℚ) + ρ) * B.trail B.l),
        ?_, ?_, ?_⟩
      · unfold T
        rw [he0, complete_zero, B.lead_one, show B.x 0 - B.z 0 = 1 by omega, complete_one, hgc]
        ring
      · have := homog_neg_one_pow_mul (hG.C_mul (p * ((0 : ℤ) : ℚ) + ρ)) (1 + B.l)
        rw [he0]
        convert this using 1
        omega
      · rw [coeff_term', hGt, he0]
        unfold topC
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
        push_cast
        linear_combination ρ * sgn (a := 1 + B.l) (b := B.n - B.l - 1) (c := B.n) (by omega)
  · -- the general term
    have hgc := t_split (B := B) (show i ≤ j by omega) hj
    rw [B.gc_left hif, B.gc_right hjl, zero_add, add_zero] at hgc
    have hA := B.lead_homog hi
    rw [B.gc_left hif] at hA
    have hG := B.trail_homog hj
    rw [B.gc_right hjl] at hG
    have hE := complete_isWeightedHomogeneous (B.x i - B.z j - L)
    refine ⟨(-1) ^ (i + j) * (C (p * ((B.x i - B.z j - L : ℤ) : ℚ) + ρ) *
      (complete (B.x i - B.z j - L) * (B.lead i * B.trail j))), ?_, ?_, ?_⟩
    · unfold T
      rw [hgc]
      ring
    · have := homog_neg_one_pow_mul ((hE.mul (hA.mul hG)).C_mul
        (p * ((B.x i - B.z j - L : ℤ) : ℚ) + ρ)) (i + j)
      convert this using 1
      push_cast
      omega
    · rw [coeff_term, B.lead_c0 hi, B.trail_c0 hj, B.lead_cN hif, B.trail_cN hjl hj,
        complete_coeff_zero, complete_coeff_single]
      unfold topC
      rcases Nat.eq_zero_or_pos i with hi0 | hi0 <;>
        rcases eq_or_lt_of_le hj with hjn | hjn
      · subst hi0; subst hjn
        have he1 : B.x 0 - B.z B.n - L = N := by omega
        rw [he1]
        simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and, and_true]
        push_cast
        ring
      · subst hi0
        by_cases hβ : B.z j - B.z B.n = N
        · have he0 : B.x 0 - B.z j - L = 0 := by omega
          rw [he0]
          simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and, and_true]
          push_cast
          linear_combination ρ * sgn_neg (a := 0 + j) (b := B.n - j - 1) (c := B.n) (by omega)
        · simp (disch := omega) only [ite_eq_right, true_and, and_true]
          ring
      · subst hjn
        by_cases hα : B.x 0 - B.x i = N
        · have he0 : B.x i - B.z B.n - L = 0 := by omega
          rw [he0]
          simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and]
          push_cast
          linear_combination ρ * sgn_neg (a := i + B.n) (b := i - 1) (c := B.n) (by omega)
        · simp (disch := omega) only [ite_eq_right, true_and]
          ring
      · simp (disch := omega) only [ite_eq_right]
        ring

/-! ### The top coefficient in closed form -/

variable (B)

theorem u0_le_one (N : ℕ) : B.u0 N ≤ 1 := by
  unfold u0
  rw [card_le_one]
  intro a ha c hc
  simp only [mem_filter, mem_range] at ha hc
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := B.x_lt a (by have := B.f_le_l; have := B.l_lt; omega)
    have := B.x_anti (show a + 1 ≤ c by omega) (by omega)
    omega
  · have := B.x_lt c (by have := B.f_le_l; have := B.l_lt; omega)
    have := B.x_anti (show c + 1 ≤ a by omega) (by omega)
    omega

theorem v0_le_one (N : ℕ) : B.v0 N ≤ 1 := by
  unfold v0
  rw [card_le_one]
  intro a ha c hc
  simp only [mem_filter, mem_range] at ha hc
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := B.z_lt a (by omega)
    have := B.z_anti (show a + 1 ≤ c by omega) (by omega)
    omega
  · have := B.z_lt c (by omega)
    have := B.z_anti (show c + 1 ≤ a by omega) (by omega)
    omega

theorem u0_eq_zero {N : ℕ} (h : B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1) : B.u0 N = 0 := by
  unfold u0
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro i hi ⟨h1, h2, h3⟩
  have := B.x_anti (show i ≤ B.f + 1 by omega) (by have := B.f_le_l; have := B.l_lt; omega)
  omega

theorem v0_eq_zero {N : ℕ} (h : B.z B.l - B.z B.n = (N : ℤ) - 1) : B.v0 N = 0 := by
  unfold v0
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro j hj ⟨h1, h2, h3⟩
  have := B.z_anti (show B.l ≤ j by omega) (by omega)
  have := B.z_lt B.l B.l_lt
  have := B.z_anti (show B.l + 1 ≤ j by omega) (by omega)
  omega

theorem bit_cast {a : ℕ} (h : a ≤ 1) : (a : ℚ) = 0 ∨ (a : ℚ) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp

theorem ite_bit (P : Prop) [Decidable P] : (if P then (1 : ℚ) else 0) = 0 ∨
    (if P then (1 : ℚ) else 0) = 1 := by
  split_ifs <;> simp

/-- **The four top-coefficient cases.**  With the first and last sections minimal (`a₀ = N`,
`a_t = N`) or not, the sum of the entry tops is `(-1)^n c` with `c` one of
`N p + (1 - u₀ - v₀) ρ`, `(N - 1) p + (e - v₀) ρ`, `(N - 1) p + (e - u₀) ρ`,
`(N - 2) p + (r₀ + s₀ - 1) ρ`, all bits in `{0, 1}`. -/
theorem sum_topC_cases (N : ℕ) (p ρ : ℚ) :
    ∃ c : ℚ, ∑ i ∈ range (B.n + 1), ∑ j ∈ range (B.n + 1), B.topC N p ρ i j = (-1) ^ B.n * c ∧
      ∃ u₀ v₀ e r₀ s₀ : ℚ, (u₀ = 0 ∨ u₀ = 1) ∧ (v₀ = 0 ∨ v₀ = 1) ∧ (e = 0 ∨ e = 1) ∧
        (r₀ = 0 ∨ r₀ = 1) ∧ (s₀ = 0 ∨ s₀ = 1) ∧
        ((B.x 0 - B.x (B.f + 1) ≠ (N : ℤ) - 1 ∧ B.z B.l - B.z B.n ≠ (N : ℤ) - 1 ∧
            c = N * p + (1 - u₀ - v₀) * ρ) ∨
          (B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 ∧ B.z B.l - B.z B.n ≠ (N : ℤ) - 1 ∧
            c = (N - 1) * p + (e - v₀) * ρ) ∨
          (B.x 0 - B.x (B.f + 1) ≠ (N : ℤ) - 1 ∧ B.z B.l - B.z B.n = (N : ℤ) - 1 ∧
            c = (N - 1) * p + (e - u₀) * ρ) ∨
          (B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 ∧ B.z B.l - B.z B.n = (N : ℤ) - 1 ∧
            c = (N - 2) * p + (r₀ + s₀ - 1) * ρ)) := by
  rw [B.sum_topC]
  set e1 : ℚ := if B.l + 1 < B.n ∧ B.x B.n - B.z B.n = 1 then 1 else 0 with he1
  set e2 : ℚ := if 1 ≤ B.f ∧ B.x 0 - B.z 0 = 1 then 1 else 0 with he2
  have hu := bit_cast (B.u0_le_one N)
  have hv := bit_cast (B.v0_le_one N)
  by_cases hα : B.x 0 - B.x (B.f + 1) = (N : ℤ) - 1 <;>
    by_cases hβ : B.z B.l - B.z B.n = (N : ℤ) - 1
  · refine ⟨(N - 2) * p + (e1 + e2 - 1) * ρ, ?_, 0, 0, 0, e1, e2, Or.inl rfl, Or.inl rfl,
      Or.inl rfl, ite_bit _, ite_bit _, Or.inr (Or.inr (Or.inr ⟨hα, hβ, rfl⟩))⟩
    rw [B.u0_eq_zero hα, B.v0_eq_zero hβ, he1, he2]
    simp only [hα, hβ, true_and, ite_true]
    split_ifs <;> push_cast <;> ring
  · refine ⟨(N - 1) * p + (e1 - B.v0 N) * ρ, ?_, 0, B.v0 N, e1, 0, 0, Or.inl rfl, hv,
      ite_bit _, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl ⟨hα, hβ, rfl⟩)⟩
    rw [B.u0_eq_zero hα, he1]
    simp only [hα, hβ, true_and, false_and, ite_true, ite_false]
    split_ifs <;> push_cast <;> ring
  · refine ⟨(N - 1) * p + (e2 - B.u0 N) * ρ, ?_, B.u0 N, 0, e2, 0, 0, hu, Or.inl rfl,
      ite_bit _, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨hα, hβ, rfl⟩))⟩
    rw [B.v0_eq_zero hβ, he2]
    simp only [hα, hβ, true_and, false_and, ite_true, ite_false]
    split_ifs <;> push_cast <;> ring
  · refine ⟨N * p + (1 - B.u0 N - B.v0 N) * ρ, ?_, B.u0 N, B.v0 N, 0, 0, 0, hu, hv,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl ⟨hα, hβ, rfl⟩⟩
    simp only [hα, hβ, false_and, ite_false]
    ring

/-- Every top is nonzero for `|ρ| < p`. -/
theorem top_ne_zero {N : ℕ} (hN : 3 ≤ N) {p ρ c k : ℚ} (hρ : |ρ| < p)
    (hk : k = N ∨ k = N - 1 ∨ k = N - 2) (hc : -1 ≤ c ∧ c ≤ 1) : k * p + c * ρ ≠ 0 := by
  have hN' : (3 : ℚ) ≤ N := by exact_mod_cast hN
  have hp : 0 < p := lt_of_le_of_lt (abs_nonneg ρ) hρ
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> linarith
  have h1 : |c * ρ| ≤ |ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg ρ) (abs_le.mpr hc)
  have h2 : p ≤ k * p := by nlinarith
  intro h0
  have : c * ρ = -(k * p) := by linarith
  rw [this, abs_neg, abs_of_pos (by nlinarith)] at h1
  linarith

/-- **`lem:high-quotients`, source half, on the board.**  Under the window hypotheses,
`(p V_L + ρ δ_L) s = h_1^t R` with `R` weighted homogeneous of weight `N` and
`[h_N] R = (-1)^n (N p + ρ - u₀ρ - v₀ρ - [a₀ = N](p + ρ) + … )`. -/
theorem derv_eq (hS : B.Shift N L) {w : ℕ+} (hw : (w : ℕ) = N) :
    ∃ R, derv L p ρ (leadDet (bd B.x B.z) (B.n + 1)) = X 1 ^ B.t * R ∧
      IsWeightedHomogeneous lambdaWeight R N ∧
      R.coeff (Finsupp.single w 1) =
        ∑ i ∈ range (B.n + 1), ∑ j ∈ range (B.n + 1), B.topC N p ρ i j := by
  rw [derv_det B L p ρ hS.two]
  refine exists_quot_sum _ _ _ _ _ _ fun i hi => ?_
  refine exists_quot_sum _ _ _ _ _ _ fun j hj => ?_
  simp only [mem_range] at hi hj
  exact term_spec hS hw (by omega) (by omega)

end SeamBoard

/-! ### Profiles -/

open SkewGluing

variable {n : ℕ}

/-- A profile's beta lists, read on `ℕ`. -/
def extXi (P : Profile n) (r : ℕ) : ℤ := if h : r < n + 1 then P.xi ⟨r, h⟩ else 0

/-- See `extXi`. -/
def extZeta (P : Profile n) (r : ℕ) : ℤ := if h : r < n + 1 then P.zeta ⟨r, h⟩ else 0

theorem extXi_fin (P : Profile n) (i : Fin (n + 1)) : extXi P i = P.xi i := by
  simp [extXi, i.isLt]

theorem extZeta_fin (P : Profile n) (i : Fin (n + 1)) : extZeta P i = P.zeta i := by
  simp [extZeta, i.isLt]

theorem extXi_of_lt (P : Profile n) {r : ℕ} (h : r < n + 1) : extXi P r = P.xi ⟨r, h⟩ := by
  simp [extXi, h]

theorem extZeta_of_lt (P : Profile n) {r : ℕ} (h : r < n + 1) :
    extZeta P r = P.zeta ⟨r, h⟩ := by
  simp [extZeta, h]

theorem extXi_succ (P : Profile n) (j : Fin n) : extXi P (j + 1) = P.xi j.succ := by
  rw [← extXi_fin]; rfl

theorem extZeta_cast (P : Profile n) (j : Fin n) : extZeta P j = P.zeta j.castSucc := by
  rw [← extZeta_fin]; rfl

theorem extXi_last (P : Profile n) : extXi P n = P.xi (Fin.last n) := by
  rw [← extXi_fin]; rfl

theorem extZeta_last (P : Profile n) : extZeta P n = P.zeta (Fin.last n) := by
  rw [← extZeta_fin]; rfl

theorem gap_ext (P : Profile n) (j : Fin n) :
    extXi P (j + 1) - extZeta P j = P.g j := by
  rw [extXi_succ, extZeta_cast, P.xi_succ_sub_zeta_castSucc]

/-- The discrete source board of a profile with gaps in `{0, 1}`, thick, with first and last
positive seams `f ≤ l`. -/
def toSeamBoard (P : Profile n) (hg : ∀ j, P.g j ≤ 1) (hP : Thick P) (f l : Fin n)
    (hfl : f ≤ l) (hf : P.g f = 1) (hl : P.g l = 1) (hbf : ∀ j, j < f → P.g j = 0)
    (hal : ∀ j, l < j → P.g j = 0) : SeamBoard where
  n := n
  x := extXi P
  z := extZeta P
  f := f
  l := l
  row_pos r hr := by
    have := P.xi_sub_zeta ⟨r, by omega⟩
    have := P.r_pos ⟨r, by omega⟩
    rw [extXi_of_lt P (show r < n + 1 by omega), extZeta_of_lt P (show r < n + 1 by omega)]
    omega
  gap k hk := by
    have h := gap_ext P ⟨k, hk⟩
    simp only at h
    rw [h]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg ⟨k, hk⟩) with h' | h' <;> simp [h']
  x_lt k hk := by
    rw [extXi_of_lt P (show k + 1 < n + 1 by omega), extXi_of_lt P (show k < n + 1 by omega)]
    exact P.xi_strictAnti (Fin.mk_lt_mk.mpr (by omega))
  z_lt k hk := by
    rw [extZeta_of_lt P (show k + 1 < n + 1 by omega),
      extZeta_of_lt P (show k < n + 1 by omega)]
    exact P.zeta_strictAnti (Fin.mk_lt_mk.mpr (by omega))
  hess r c hr hrc := by
    have h := lower_neg hP (i := ⟨r - 1, by omega⟩) (j := ⟨c, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega))
    rw [extXi_of_lt P (show r < n + 1 by omega), extZeta_of_lt P (show c < n + 1 by omega)]
    convert h using 3 <;> ext <;> simp only [Fin.val_succ, Fin.val_castSucc]; omega
  f_le_l := hfl
  l_lt := l.isLt
  seam_f := by rw [gap_ext, hf]; rfl
  seam_l := by rw [gap_ext, hl]; rfl
  before_f k hk := by
    have := gap_ext P ⟨k, by omega⟩
    simp only at this
    rw [this, hbf ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr hk)]; rfl
  after_l k hk hkn := by
    have := gap_ext P ⟨k, hkn⟩
    simp only at this
    rw [this, hal ⟨k, hkn⟩ (Fin.mk_lt_mk.mpr hk)]; rfl

theorem leadDet_ext (P : Profile n) :
    leadDet (bd (extXi P) (extZeta P)) (n + 1) = P.schur := by
  rw [← boardDet_profile]
  unfold leadDet boardDet boardMat bd
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [Matrix.of_apply]
  rw [extXi_fin, extZeta_fin]

theorem gc_ext (P : Profile n) (hg : ∀ j, P.g j ≤ 1) :
    gc (extXi P) (extZeta P) 0 n = ∑ j, P.g j := by
  rw [SeamBoard.gc_eq_sum', Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range
    (fun k => if extXi P (k + 1) - extZeta P k = 1 then 1 else 0) n]
  refine sum_congr rfl fun j _ => ?_
  rw [gap_ext]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hg j) with h | h <;> simp [h]

/-- **`lem:high-quotients`, source half.**  Let `P` be a discrete source: a profile with
`n + 1` rows, gaps in `{0, 1}`, thick, with first and last positive seams `f ≤ l` (so
`t = ∑ g_j`), span `x_0 - z_n = N + L`, `N ≥ 3`, `L ≥ 2`, and endpoint sections of area `N` or
at least `N + 2`.  Then `(p V_L + ρ δ_L) s_P = h_1^t R` with `R` weighted homogeneous of weight
`N`, and `[h_N] R = (-1)^n c` where `c` is `N p + (1 - u₀ - v₀) ρ` (no minimal end),
`(N - 1) p + (e - v₀) ρ` (one minimal end, either side, bits renamed), or
`(N - 2) p + (r₀ + s₀ - 1) ρ` (two minimal ends), with all bits in `{0, 1}`.  For `|ρ| < p` the
top is nonzero, so `h_1 ∤ R`. -/
theorem source_high_quotient (P : Profile n) (hg : ∀ j, P.g j ≤ 1) (hP : Thick P)
    (f l : Fin n) (hfl : f ≤ l) (hf : P.g f = 1) (hl : P.g l = 1)
    (hbf : ∀ j, j < f → P.g j = 0) (hal : ∀ j, l < j → P.g j = 0) {N L : ℕ}
    (hS : (toSeamBoard P hg hP f l hfl hf hl hbf hal).Shift N L) (p ρ : ℚ) :
    ∃ R : CompleteRing,
      (p • weightDer L + ρ • hallDer L) P.schur = X 1 ^ (∑ j, P.g j) * R ∧
      IsWeightedHomogeneous lambdaWeight R N ∧
      ∃ c : ℚ, R.coeff (Finsupp.single ⟨N, by have := hS.three; omega⟩ 1) = (-1) ^ n * c ∧
        (∃ u₀ v₀ e r₀ s₀ : ℚ, (u₀ = 0 ∨ u₀ = 1) ∧ (v₀ = 0 ∨ v₀ = 1) ∧ (e = 0 ∨ e = 1) ∧
          (r₀ = 0 ∨ r₀ = 1) ∧ (s₀ = 0 ∨ s₀ = 1) ∧
          (c = N * p + (1 - u₀ - v₀) * ρ ∨ c = (N - 1) * p + (e - v₀) * ρ ∨
            c = (N - 2) * p + (r₀ + s₀ - 1) * ρ)) ∧
        (|ρ| < p → c ≠ 0 ∧ ¬ (X 1 : CompleteRing) ∣ R) := by
  set B := toSeamBoard P hg hP f l hfl hf hl hbf hal with hB
  have h3 := hS.three
  set w : ℕ+ := ⟨N, by omega⟩ with hw
  obtain ⟨R, hR1, hR2, hR3⟩ := SeamBoard.derv_eq (B := B) (p := p) (ρ := ρ) hS (w := w) rfl
  obtain ⟨c, hc, u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, hcases⟩ := B.sum_topC_cases N p ρ
  have hdet : leadDet (bd B.x B.z) (B.n + 1) = P.schur := leadDet_ext P
  have ht : B.t = ∑ j, P.g j := gc_ext P hg
  rw [hdet, ht] at hR1
  have hbits : ∃ u₀ v₀ e r₀ s₀ : ℚ, (u₀ = 0 ∨ u₀ = 1) ∧ (v₀ = 0 ∨ v₀ = 1) ∧
      (e = 0 ∨ e = 1) ∧ (r₀ = 0 ∨ r₀ = 1) ∧ (s₀ = 0 ∨ s₀ = 1) ∧
      (c = N * p + (1 - u₀ - v₀) * ρ ∨ c = (N - 1) * p + (e - v₀) * ρ ∨
        c = (N - 2) * p + (r₀ + s₀ - 1) * ρ) := by
    rcases hcases with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact ⟨u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, Or.inl h⟩
    · exact ⟨u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, Or.inr (Or.inl h)⟩
    · exact ⟨u₀, u₀, e, r₀, s₀, hu, hu, he, hr, hs, Or.inr (Or.inl h)⟩
    · exact ⟨u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, Or.inr (Or.inr h)⟩
  refine ⟨R, hR1, hR2, c, hR3.trans hc, hbits, fun hρ => ?_⟩
  have bit : ∀ x : ℚ, x = 0 ∨ x = 1 → 0 ≤ x ∧ x ≤ 1 := by
    rintro x (rfl | rfl) <;> norm_num
  obtain ⟨a₀, b₀, e', r', s', ha, hb, he', hr', hs', hc'⟩ := hbits
  obtain ⟨ha0, ha1⟩ := bit a₀ ha
  obtain ⟨hb0, hb1⟩ := bit b₀ hb
  obtain ⟨he0, he1⟩ := bit e' he'
  obtain ⟨hr0, hr1⟩ := bit r' hr'
  obtain ⟨hs0, hs1⟩ := bit s' hs'
  have hc0 : c ≠ 0 := by
    rcases hc' with h | h | h <;> rw [h]
    · exact SeamBoard.top_ne_zero h3 hρ (Or.inl rfl) ⟨by linarith, by linarith⟩
    · exact SeamBoard.top_ne_zero h3 hρ (Or.inr (Or.inl rfl)) ⟨by linarith, by linarith⟩
    · exact SeamBoard.top_ne_zero h3 hρ (Or.inr (Or.inr rfl)) ⟨by linarith, by linarith⟩
  refine ⟨hc0, not_X_one_dvd (w := w) ?_ ?_⟩
  · intro h
    have := congrArg PNat.val h
    simp only [hw, PNat.mk_coe, PNat.val_ofNat] at this
    omega
  · rw [hR3, hc]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0

/-- **`lem:high-quotients`, source half, in the paper's parameters.**  A discrete source whose
sections have areas `1 + b k_i` (`b ≥ 2`, `k_i ≥ 1`, `K = ∑ k_i ≥ 2`, every one-row section of
area at least three): the first section `a₀ = 1 + b k₀`, the last `a_t = 1 + b k_t`, and
`N_D = 1 + b K`.  Then `R = h_1^{-t} (p V_{b(K-1)} + ρ δ_{b(K-1)}) s_D` is a polynomial of weight
`b + 1` whose top coefficient is `(-1)^{r_D - 1}` times one of `(b + 1) p + (1 - u₀ - v₀) ρ`,
`b p + (e - v₀) ρ`, `(b - 1) p + (r₀ + s₀ - 1) ρ` with bits in `{0, 1}`; for `|ρ| < p` it is
nonzero and `h_1 ∤ R`. -/
theorem source_high_quotient_spacing (P : Profile n) (hg : ∀ j, P.g j ≤ 1)
    (hS3 : SectionsAtLeastThree P) (f l : Fin n) (hfl : f ≤ l) (hf : P.g f = 1) (hl : P.g l = 1)
    (hbf : ∀ j, j < f → P.g j = 0) (hal : ∀ j, l < j → P.g j = 0) {b k₀ kₜ K : ℕ} (hb : 2 ≤ b)
    (hk₀ : 1 ≤ k₀) (hkₜ : 1 ≤ kₜ) (hK : 2 ≤ K)
    (ha₀ : P.xi 0 - P.xi f.succ = b * k₀) (haₜ : P.zeta l.castSucc - P.zeta (Fin.last n) = b * kₜ)
    (hN : P.xi 0 - P.zeta (Fin.last n) = 1 + b * K) (p ρ : ℚ) :
    ∃ R : CompleteRing,
      (p • weightDer (b * (K - 1)) + ρ • hallDer (b * (K - 1))) P.schur =
        X 1 ^ (∑ j, P.g j) * R ∧
      IsWeightedHomogeneous lambdaWeight R (b + 1) ∧
      ∃ c : ℚ, R.coeff (Finsupp.single ⟨b + 1, by omega⟩ 1) = (-1) ^ n * c ∧
        (∃ u₀ v₀ e r₀ s₀ : ℚ, (u₀ = 0 ∨ u₀ = 1) ∧ (v₀ = 0 ∨ v₀ = 1) ∧ (e = 0 ∨ e = 1) ∧
          (r₀ = 0 ∨ r₀ = 1) ∧ (s₀ = 0 ∨ s₀ = 1) ∧
          (c = (b + 1) * p + (1 - u₀ - v₀) * ρ ∨ c = b * p + (e - v₀) * ρ ∨
            c = (b - 1) * p + (r₀ + s₀ - 1) * ρ)) ∧
        (|ρ| < p → c ≠ 0 ∧ ¬ (X 1 : CompleteRing) ∣ R) := by
  have hP := thick_of_sections P hg hS3
  have hS : (toSeamBoard P hg hP f l hfl hf hl hbf hal).Shift (b + 1) (b * (K - 1)) := by
    have e1 : extXi P (f + 1) = P.xi f.succ := extXi_succ P f
    have e2 : extZeta P l = P.zeta l.castSucc := extZeta_cast P l
    have e3 : extXi P 0 = P.xi 0 := extXi_fin P 0
    have e4 : extZeta P n = P.zeta (Fin.last n) := extZeta_last P
    have hm : ((b * (K - 1) : ℕ) : ℤ) = b * K - b := by
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left b (by omega))]; push_cast; ring
    have hk0 : (b : ℤ) ≤ b * k₀ := le_mul_of_one_le_right (by omega) (by exact_mod_cast hk₀)
    have hkt : (b : ℤ) ≤ b * kₜ := le_mul_of_one_le_right (by omega) (by exact_mod_cast hkₜ)
    have hk0' : k₀ = 1 ∨ 2 * (b : ℤ) ≤ b * k₀ := by
      rcases Nat.lt_or_ge k₀ 2 with h | h
      · left; omega
      · right
        have h2 : (2 : ℤ) ≤ k₀ := by exact_mod_cast h
        have hb0 : (0 : ℤ) ≤ b := by omega
        nlinarith
    have hkt' : kₜ = 1 ∨ 2 * (b : ℤ) ≤ b * kₜ := by
      rcases Nat.lt_or_ge kₜ 2 with h | h
      · left; omega
      · right
        have h2 : (2 : ℤ) ≤ kₜ := by exact_mod_cast h
        have hb0 : (0 : ℤ) ≤ b := by omega
        nlinarith
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · have : 2 * 1 ≤ b * (K - 1) := Nat.mul_le_mul hb (by omega)
      omega
    · simp only [toSeamBoard]
      rw [e3, e4, hN, hm]
      push_cast
      ring
    · simp only [toSeamBoard]
      rw [e3, e1, ha₀]
      rcases hk0' with h | h
      · left; subst h; push_cast; ring
      · right; push_cast; omega
    · simp only [toSeamBoard]
      rw [e2, e4, haₜ]
      rcases hkt' with h | h
      · left; subst h; push_cast; ring
      · right; push_cast; omega
  obtain ⟨R, h1, h2, c, h3, ⟨u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, hc⟩, h4⟩ :=
    source_high_quotient P hg hP f l hfl hf hl hbf hal hS p ρ
  refine ⟨R, h1, h2, c, h3, ⟨u₀, v₀, e, r₀, s₀, hu, hv, he, hr, hs, ?_⟩, h4⟩
  push_cast at hc
  rcases hc with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [h]; ring))
  · exact Or.inr (Or.inr (by rw [h]; ring))

end SkewPeriodComparison.SeamHigh
