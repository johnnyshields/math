/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.PrefixRows
import SkewExistenceAyb.Reach.Conjugation
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The principal square: the second power at long items

Formalizes part of the proof of `lem:principal-prefix` of
`shields-2026-skew-existence-ayb.tex`: under the hypotheses of the lemma, a positive item of width
`l ≥ p` starts at `a = j p`, `j ≥ 2`, and has `U_D / U_F = T ^ j` through `c`, where
`T = (φ⁻¹ / z) ^ p`.

The lemma itself needs `R[p+s] = 0`, which is not derived here; the last theorem restates
`ActiveFirst.prefix_of_signal` in terms of `φ`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

/-! ## Undoing a substitution -/

section Inverse

variable {K : Type*} [Field K] {φ ψ : PowerSeries K}

theorem sum_powC_comp (hψ : PowerSeries.constantCoeff ψ = 0) (hinv : φ.subst ψ = X) (i p : ℕ) :
    ∑ a ∈ Finset.range (i + 1), powC ψ i a * powC φ a p = if i = p then 1 else 0 := by
  have hs : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero' hψ
  have e : PowerSeries.subst ψ (φ ^ p) = X ^ p := by
    rw [PowerSeries.subst_pow hs, hinv]
  have h := PowerSeries.coeff_subst' hs (φ ^ p) i
  rw [e, PowerSeries.coeff_X_pow] at h
  rw [h, finsum_eq_sum_of_support_subset (s := Finset.range (i + 1))]
  · exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, powC, powC, mul_comm]
  · intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra c
    refine hd ?_
    have : powC ψ i d = 0 := powC_of_lt hψ (by omega)
    change coeff d (φ ^ p) • coeff i (ψ ^ d) = 0
    rw [powC] at this
    rw [this, smul_zero]

/-- Substituting by `φ` and then by its compositional inverse changes nothing. -/
theorem substXY_inverse (hφ : PowerSeries.constantCoeff φ = 0)
    (hψ : PowerSeries.constantCoeff ψ = 0) (hinv : φ.subst ψ = X) (M : ℕ → ℕ → K) (i j : ℕ) :
    substXY ψ (substXY φ M) i j = M i j := by
  have ext : ∀ a ≤ i, ∀ b ≤ j, substXY φ M a b
      = ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
          powC φ a p * powC φ b q * M p q := by
    intro a ha b hb
    rw [substXY]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ha))]
    · refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hb)) fun q _ hq => ?_
      rw [Finset.mem_range] at hq
      rw [powC_of_lt hφ (show b < q by omega), mul_zero, zero_mul]
    · intro p _ hp
      rw [Finset.mem_range] at hp
      exact Finset.sum_eq_zero fun q _ => by
        rw [powC_of_lt hφ (show a < p by omega), zero_mul, zero_mul]
  calc substXY ψ (substXY φ M) i j
      = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            (powC ψ i a * powC φ a p) * (powC ψ j b * powC φ b q) * M p q := by
        rw [substXY]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have := Finset.mem_range.mp ha
        have := Finset.mem_range.mp hb
        rw [ext a (by omega) b (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
          (∑ a ∈ Finset.range (i + 1), powC ψ i a * powC φ a p)
            * (∑ b ∈ Finset.range (j + 1), powC ψ j b * powC φ b q) * M p q := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.range (i + 1)) => Finset.sum_comm,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.range (i + 1)) => Finset.sum_comm,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
    _ = M i j := by
        simp only [sum_powC_comp hψ hinv]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
        · intro q _ hq
          rw [ite_eq_right (Ne.symm hq), mul_zero, zero_mul]
        · exact fun c => absurd (Finset.self_mem_range_succ j) c
        · intro p _ hp
          exact Finset.sum_eq_zero fun q _ => by
            rw [ite_eq_right (Ne.symm hp), zero_mul, zero_mul]
        · exact fun c => absurd (Finset.self_mem_range_succ i) c

/-- A series `z + O(z^2)` has a compositional inverse of the same form. -/
theorem exists_subst_inverse (hφ : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1) :
    ∃ V : PowerSeries K, PowerSeries.constantCoeff V = 1 ∧ φ.subst (X * V) = X := by
  have : Invertible (coeff 1 φ) := by rw [h1]; exact invertibleOne
  obtain ⟨V, hV⟩ := PowerSeries.X_dvd_iff.mpr (PowerSeries.constantCoeff_substInv φ)
  refine ⟨V, ?_, hV ▸ PowerSeries.subst_substInv_right φ hφ⟩
  have c := PowerSeries.coeff_one_substInv φ
  rw [hV, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at c
  rw [c]
  exact invOf_eq_right_inv (by rw [h1, mul_one])

end Inverse

/-! ## The setting of `lem:principal-prefix` -/

/-- The hypotheses of `lem:principal-prefix`: the setting of `subsec:active-first`
(`N = M p`, `M ≥ 3`, `[X]` lower triangular, `supp k ⊆ p ℤ`, `k_p ≠ 0`), `c < p`, a change of
variable `φ = z + O(z^2)` whose substituted coefficients vanish at the totals `N + 1, …, N + c` on
exponents at most `N - p`; and `z V = φ⁻¹`. -/
structure PrincipalSquare {N : ℕ} {F G : Diagram} (h : Coequal F G N) (p M c : ℕ)
    (φ V : PowerSeries HField) : Prop extends ActiveFirst h p where
  span_eq : N = M * p
  three_le : 3 ≤ M
  grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i
  lt_lag : c < p
  zero : PowerSeries.constantCoeff φ = 0
  one : coeff 1 φ = 1
  unit : PowerSeries.constantCoeff V = 1
  inverse : φ.subst (X * V) = X
  above : ∀ a b, a ≤ N - p → b ≤ N - p → N < a + b → a + b ≤ N + c →
    substXY φ (fun i j => ent h.xM i j) a b = 0

namespace PrincipalSquare

variable {N p M c : ℕ} {F G : Diagram} {h : Coequal F G N} {φ V : PowerSeries HField}

theorem three_lags (H : PrincipalSquare h p M c φ V) : 3 * p ≤ N := by
  rw [H.span_eq]; exact Nat.mul_le_mul_right p H.three_le

/-- `T = (φ⁻¹ / z) ^ p`. -/
theorem constantCoeff_T (H : PrincipalSquare h p M c φ V) :
    PowerSeries.constantCoeff (V ^ p) = 1 := by
  rw [map_pow, H.unit, one_pow]

/-- **`eq:principal-powers` on a short row**: for `j = u p` and `j ≤ i < j + c + 1` inside the
principal square, `[X]_{ij} = k_{up} T^u [i - j]`. -/
theorem entry_grid (H : PrincipalSquare h p M c φ V) {i u : ℕ} (hu : 1 ≤ u) (hi : u * p ≤ i)
    (hiN : i ≤ N - p) (hc : i - u * p ≤ c) :
    h.rx i (u * p) = h.diagK (u * p) * coeff (i - u * p) ((V ^ p) ^ u) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have hψ : PowerSeries.constantCoeff (X * V) = 0 := by simp
  have below : ∀ a b, a + b < N → substXY φ (fun i j => ent h.xM i j) a b = 0 :=
    fun a b hab => substXY_eq_zero
      (fun i j hij => (Coequal.Lower.vanishesBelow H.lower) i j (by omega) (by omega) hij) hab
  have diag : ∀ a ≤ N, substXY φ (fun i j => ent h.xM i j) a (N - a) = h.diagK a := by
    intro a ha
    exact substXY_diag H.zero H.one
      (fun i j hij => (Coequal.Lower.vanishesBelow H.lower) i j (by omega) (by omega) hij)
      (by omega)
  have hup : p ≤ u * p := Nat.le_mul_of_pos_left p hu
  have key := principal_powers (ψ := X * V) (V := V) rfl (N := N) (M := M) (p := p) (c := c)
    H.span_eq hp (substXY φ (fun i j => ent h.xM i j)) below H.above
    (fun a ha hne => H.grid a ha (by rwa [diag a ha] at hne)) (i := i) (j := u * p) hup hi hiN hc
  rw [substXY_inverse H.zero hψ H.inverse] at key
  have only : (Finset.range (M + 1)).filter (fun v => u * p ≤ v * p ∧ v * p ≤ i) = {u} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩
      have huv : u ≤ v := Nat.le_of_mul_le_mul_right h1 hp
      have : v < u + 1 := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [add_one_mul]; omega)
      omega
    · rintro rfl
      have : v * p ≤ M * p := by rw [← H.span_eq]; omega
      have := Nat.le_of_mul_le_mul_right this hp
      exact ⟨by omega, le_rfl, hi⟩
  rw [only, Finset.sum_singleton, diag _ (by omega), Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow PowerSeries.constantCoeff (V ^ p),
    H.constantCoeff_T, one_pow,
    mul_one] at key
  exact key

/-- The raw rows of `log R` below `2 p`. -/
theorem qdiff_eq_dh (H : PrincipalSquare h p M c φ V) {i : ℕ} (hi0 : 0 < i) (hi : i < 2 * p)
    (ℓ : ℕ+) :
    coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = dh ℓ (coeff i h.ratio) := by
  have hi' : (i : HField) ≠ 0 := Nat.cast_ne_zero.mpr hi0.ne'
  have e := congrArg (dh ℓ) (H.toActiveFirst.coeff_zlog_sub hi)
  have dn : dh ℓ (i : HField) = 0 := by
    have := dh_algebraMap ℓ (i : Lambda)
    simpa using this
  rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, dh_mul, dn, zero_mul, zero_add] at e
  exact mul_left_cancel₀ hi' e

theorem two_lags (H : PrincipalSquare h p M c φ V) : 2 * p + c ≤ N := by
  have := H.three_lags
  have := H.lt_lag
  omega

/-- The coefficients `X' = X(φ u, φ v)` satisfy the hypotheses of `PrefixRows`. -/
theorem substituted (H : PrincipalSquare h p M c φ V) :
    (∀ i ≤ N, ∀ j ≤ N, ent h.xM i j
        = substXY (X * V) (substXY φ (fun a b => ent h.xM a b)) i j) ∧
      ∀ a b, a + b < N → substXY φ (fun a b => ent h.xM a b) a b = 0 := by
  have hψ : PowerSeries.constantCoeff (X * V) = 0 := by simp
  exact ⟨fun i _ j _ => (substXY_inverse H.zero hψ H.inverse _ i j).symm, fun a b hab =>
    substXY_eq_zero
      (fun i j hij => (Coequal.Lower.vanishesBelow H.lower) i j (by omega) (by omega) hij) hab⟩

/-- **`eq:first-derivative`**: for `s ≤ c` and `p ≤ ℓ ≤ N`, `∂_{h_ℓ} R[p+s]` is `k_p T[s]` at
`ℓ = p` and vanishes above. -/
theorem first_derivative (H : PrincipalSquare h p M c φ V) {s : ℕ} (hs : s ≤ c) (ℓ : ℕ+)
    (hℓ : p ≤ (ℓ : ℕ)) (hℓN : (ℓ : ℕ) ≤ N) :
    dh ℓ (coeff (p + s) h.ratio)
      = if (ℓ : ℕ) = p then h.diagK p * coeff s (V ^ p) else 0 :=
  H.toActiveFirst.signal_derivative (H.span_eq ▸ dvd_mul_left p M) H.lt_lag H.two_lags H.unit _
    H.substituted.1 H.substituted.2 H.above H.grid hs ℓ hℓ hℓN

/-! ## The items of width at least `p` -/

variable {D D' : Diagram} {a l : ℕ}

/-- An item of width `l ≥ p` starting on the grid lies strictly between the two scalar
switches, and starts at `a ≥ 2 p`. -/
theorem item_between (H : PrincipalSquare h p M c φ V)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : p ≤ l) (haN : a + l < N)
    (ha : p ∣ a) : 2 * p ≤ a ∧ a + l ≤ N - p := by
  have hp := H.pos
  have h3 := H.three_lags
  have cutp : heightB F p = 1 := H.toActiveFirst.lag.2.2.2.2.2.1.2
  have cutN := (H.toActiveFirst.cuts_top).2
  have ha0 := hpos.one_le
  have hpa : p ≤ a := Nat.le_of_dvd ha0 ha
  have off : ∀ k, heightB F k = 1 → ¬ (a ≤ k ∧ k < a + l) := by
    intro k hk c0
    have := hpos.above k c0.1 c0.2
    unfold heightB at hk
    omega
  have h1 : a ≠ p := fun c0 => off p cutp ⟨c0.le, by omega⟩
  have h2 : 2 * p ≤ a := by
    obtain ⟨u, rfl⟩ := ha
    have : 1 < u := by
      by_contra c0
      have : u = 1 := by
        rcases Nat.lt_or_ge u 1 with d | d
        · interval_cases u; omega
        · omega
      exact h1 (by rw [this, mul_one])
    rw [mul_comm]; exact Nat.mul_le_mul_left p this
  refine ⟨h2, ?_⟩
  by_contra c0
  have h3' : ¬ a ≤ N - p := fun d => off (N - p) cutN ⟨d, by omega⟩
  have : p ∣ N - a := Nat.dvd_sub (H.span_eq ▸ dvd_mul_left p M) ha
  have := Nat.le_of_dvd (by omega) this
  omega

/-- **The second power at width `p`.** -/
theorem nu_eq_pow_of_width_eq (H : PrincipalSquare h p M c φ V)
    (Mt : Matched (D := D) (D' := D') h a p)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + p)) :
    ∃ j, 2 ≤ j ∧ a = j * p ∧ ∀ s ≤ c, coeff s (Mt.left.nu h.left) = coeff s ((V ^ p) ^ j) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have haN := Mt.lt_top
  obtain ⟨-, kne, pa⟩ := H.toActiveFirst.item_width_eq Mt H.grid
  have btw := H.item_between hpos le_rfl haN pa
  obtain ⟨j, hj⟩ := pa
  rw [mul_comm] at hj
  have hj2 : 2 ≤ j := Nat.le_of_mul_le_mul_right (hj ▸ btw.1) hp
  refine ⟨j, hj2, hj, fun s hs => ?_⟩
  -- the intrinsic words are translates
  have uu : uS Mt.right.connected = uS Mt.left.connected := by
    obtain ⟨v, hv⟩ := H.toActiveFirst.item_literal Mt hp le_rfl
    have : uA Mt.right.connected = uA Mt.left.connected := by
      refine uA_congr Mt.right.connected Mt.left.connected
        (Mt.right.span_eq.trans Mt.left.span_eq.symm) fun k hk => ?_
      have hk' : k ≤ span D := by rw [Mt.left.span_eq, ← Mt.right.span_eq]; exact hk
      have := words_of_isTranslate Mt.left.connected ⟨v, hv⟩ hk'
      exact ⟨this.1.symm, this.2.symm⟩
    rw [uS, uS, this]
  have rows : ∀ i ≤ p, ∀ b < p, ent Mt.coequal.xM i b = 0 := by
    intro i hi b hb
    refine row_zero_of_logs Mt.coequal (p := i) (q := p - 1) hi (by omega) (fun t _ _ => ?_) b
      (by omega)
    rw [qS, qS, uu]
  have X0 : ∀ i < p, ∀ b ≤ p, ent Mt.coequal.xM i b = 0 := by
    intro i hi b hb
    rcases hb.lt_or_eq with d | d
    · exact rows i hi.le b d
    · rw [d, Mt.coequal.ent_skew, rows p le_rfl i hi, neg_zero]
  have same : ∀ i < p, ∀ b ≤ p, ent (cM Mt.right.connected Mt.right.span_eq) i b
      = ent (cM Mt.left.connected Mt.left.span_eq) i b := by
    intro i hi b hb
    have := Mt.coequal.ent_xM i b
    rw [X0 i hi b hb] at this
    exact sub_eq_zero.mp this.symm
  have hsp : s < p := by omega
  have diff : h.rx (a + s) a = coeff s (Mt.left.nu h.left) * h.diagK a := by
    have row := Mt.lower_row (le_refl p)
    rw [Nat.add_sub_cancel] at row
    have row' : h.diagK a = _ := row
    rw [Coequal.rx, h.ent_xM, show N - a = N - (a + p - p) by rw [Nat.add_sub_cancel],
      Mt.right.local_block h.right h.span_right hsp.le le_rfl,
      Mt.left.local_block h.left h.span_left hsp.le le_rfl, ← Finset.sum_sub_distrib, row',
      Mt.chi_eq]
    have term : ∀ i ∈ Finset.range (s + 1),
        (∑ q ∈ Finset.range (p + 1), coeff (s - i) (Mt.right.nu h.right)
            * coeff (p - q) (Mt.right.mu h.right)
            * (ent (cM Mt.right.connected Mt.right.span_eq) i q
              - if i = 0 ∧ q = 0 then (chi Mt.left.connected)⁻¹ else 0))
          - (∑ q ∈ Finset.range (p + 1), coeff (s - i) (Mt.left.nu h.left)
            * coeff (p - q) (Mt.left.mu h.left)
            * (ent (cM Mt.left.connected Mt.left.span_eq) i q
              - if i = 0 ∧ q = 0 then (chi Mt.left.connected)⁻¹ else 0))
        = if i = 0 then coeff s (Mt.left.nu h.left)
            * ((coeff p (Mt.left.mu h.left) - coeff p (Mt.right.mu h.right))
              * (chi Mt.left.connected)⁻¹) else 0 := by
      intro i hi
      have := Finset.mem_range.mp hi
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
      · rw [same i (by omega) 0 (by omega), ent_cM_col_zero, Nat.sub_zero,
          ← Mt.lower_nu H.lower (s - i) (by omega)]
        by_cases i0 : i = 0
        · rw [ite_eq_left ⟨i0, rfl⟩, ite_eq_left i0, i0, Nat.sub_zero]; ring
        · rw [ite_eq_right fun d => i0 d.1, ite_eq_right i0]; ring
      · intro q hq hq0
        have := Finset.mem_range.mp hq
        rw [same i (by omega) q (by omega), ← Mt.lower_nu H.lower (s - i) (by omega),
          ← Mt.lower_mu H.lower (p - q) (by omega), sub_self]
      · exact fun d => absurd (Finset.mem_range.mpr (Nat.succ_pos p)) d
    rw [Finset.sum_congr rfl term, Finset.sum_ite_eq' (Finset.range (s + 1)),
      ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s))]
  have powers := H.entry_grid (i := a + s) (u := j) (by omega) (by omega) (by omega) (by omega)
  rw [← hj, Nat.add_sub_cancel_left] at powers
  exact mul_right_cancel₀ kne (diff.symm.trans (powers.trans (mul_comm _ _)))

/-- The rows `p + s`, `s ≤ c`, of the intrinsic comparison of an item of width at least `3 p`
at the columns `≥ p`. -/
theorem intrinsic_row (H : PrincipalSquare h p M c φ V)
    (Mt : Matched (D := D) (D' := D') h a l) (hl : 3 * p ≤ l) {s : ℕ} (hs : s ≤ c) :
    (∀ b < l - p, ent Mt.coequal.xM (p + s) b = 0) ∧
      ent Mt.coequal.xM (p + s) (l - p) = h.diagK p * coeff s (V ^ p) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have h3 := H.three_lags
  have hlN := Mt.lt_top
  have amb : ∀ t : ℕ+, p ≤ (t : ℕ) → (t : ℕ) ≤ l →
      coeff (p + s) (qS Mt.coequal.right t) - coeff (p + s) (qS Mt.coequal.left t)
        = if (t : ℕ) = p then h.diagK p * coeff s (V ^ p) else 0 := by
    intro t ht htl
    have e := Mt.lower_raw H.lower (p := p + s) (by omega) (by omega) t htl
    rw [e, H.qdiff_eq_dh (by omega) (by omega),
      H.first_derivative hs t ht (by omega)]
  have zero : ∀ b < l - p, ent Mt.coequal.xM (p + s) b = 0 := by
    intro b hb
    refine row_zero_of_logs Mt.coequal (p := p + s) (q := l - p - 1) (by omega) (by omega)
      (fun t ht htl => ?_) b (by omega)
    have := amb t (by omega) htl
    rw [ite_eq_right (show (t : ℕ) ≠ p by omega)] at this
    exact sub_eq_zero.mp this
  refine ⟨zero, ?_⟩
  set t : ℕ+ := ⟨p, hp⟩ with ht
  have htv : (t : ℕ) = p := rfl
  have e := amb t le_rfl (by omega)
  rw [ite_eq_left htv, Mt.coequal.log_row t (by omega) (by omega), Finset.sum_eq_single (l - p)]
    at e
  · have w0 : coeff 0 (wS Mt.coequal.left) = 1 := by
      rw [coeff_wS, pairedW]; simp [uA_zero]
    rwa [htv, Nat.sub_self, w0, mul_one] at e
  · intro b hb hne
    have := Finset.mem_range.mp hb
    rw [zero b (by omega), zero_mul]
  · exact fun d => absurd (Finset.mem_range.mpr (by omega)) d

/-- **The second power at width at least `3 p`.** -/
theorem nu_eq_pow_of_width_gt (H : PrincipalSquare h p M c φ V)
    (Mt : Matched (D := D) (D' := D') h a l)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : p < l) :
    ∃ j, 2 ≤ j ∧ a = j * p ∧ ∀ s ≤ c, coeff s (Mt.left.nu h.left) = coeff s ((V ^ p) ^ j) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have haN := Mt.lt_top
  obtain ⟨pa, pl, h2l⟩ := H.toActiveFirst.item_width_gt Mt H.grid hl
  have h3l : 3 * p ≤ l := by
    obtain ⟨u, rfl⟩ := pl
    have : 2 < u := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [mul_comm p 2]; exact h2l)
    rw [mul_comm]; exact Nat.mul_le_mul_left p this
  have btw := H.item_between hpos hl.le haN pa
  obtain ⟨j, hj⟩ := pa
  rw [mul_comm] at hj
  have hj2 : 2 ≤ j := Nat.le_of_mul_le_mul_right (hj ▸ btw.1) hp
  refine ⟨j, hj2, hj, ?_⟩
  have row := fun s (hs : s ≤ c) => H.intrinsic_row Mt h3l hs
  -- the diagonal at `a + p`
  have kap : h.diagK (a + p) = h.diagK p := by
    rw [Mt.lower_diag H.lower hp (by omega), Coequal.diagK]
    have := (row 0 (Nat.zero_le _)).2
    rwa [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
      mul_one] at this
  -- the interior column at relative `p`
  have prod : ∀ s ≤ c, coeff s (Mt.left.nu h.left * V ^ p) = coeff s ((V ^ p) ^ (j + 1)) := by
    intro s hs
    have diff : h.rx (a + (p + s)) (a + p)
        = h.diagK p * coeff s (Mt.left.nu h.left * V ^ p) := by
      have hd := Mt.diff (x := p + s) (y := l - p) (by omega) (Nat.sub_le _ _)
        (fun k hk => Mt.lower_nu H.lower k (by omega))
        (fun k hk => Mt.lower_mu H.lower k (by omega))
      rw [show a + l - (l - p) = a + p by omega] at hd
      rw [Coequal.rx, hd]
      have low : ∀ i < p, ∀ q ≤ l - p, ent Mt.coequal.xM i q = 0 := by
        intro i hi q hq
        have := Mt.lower_intrinsic H.lower i (l - q) (by omega) (Nat.sub_le _ _)
        rwa [show l - (l - q) = q by omega] at this
      have inner : ∀ i ∈ Finset.range (p + s + 1),
          ∑ q ∈ Finset.range (l - p + 1), coeff (p + s - i) (Mt.left.nu h.left)
              * coeff (l - p - q) (Mt.left.mu h.left) * ent Mt.coequal.xM i q
            = if p ≤ i then coeff (p + s - i) (Mt.left.nu h.left)
                * (h.diagK p * coeff (i - p) (V ^ p)) else 0 := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        split_ifs with hpi
        swap
        · exact Finset.sum_eq_zero fun q hq => by
            have := Finset.mem_range.mp hq
            rw [low i (by omega) q (by omega), mul_zero]
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hpi
        rw [Finset.sum_eq_single (l - p), (row s' (by omega)).2, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu Mt.left h.left).2,
          mul_one, Nat.add_sub_cancel_left]
        · intro q hq hne
          have := Finset.mem_range.mp hq
          rw [(row s' (by omega)).1 q (by omega), mul_zero]
        · exact fun d => absurd (Finset.self_mem_range_succ _) d
      rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
      have img : (Finset.range (p + s + 1)).filter (fun i => p ≤ i)
          = (Finset.range (s + 1)).image (p + ·) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨i - p, by omega, by omega⟩
        · rintro ⟨x, hx, rfl⟩; omega
      rw [img, Finset.sum_image fun _ _ _ _ e => Nat.add_left_cancel e,
        mul_comm (Mt.left.nu h.left),
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.add_sub_add_left, Nat.add_sub_cancel_left]
      ring
    have eq1 : a + p = (j + 1) * p := by rw [add_one_mul, ← hj]
    have powers := H.entry_grid (i := a + (p + s)) (u := j + 1) (by omega) (by omega) (by omega)
      (by omega)
    rw [← eq1, kap, show a + (p + s) - (a + p) = s by omega] at powers
    exact mul_left_cancel₀ H.active (diff.symm.trans powers)
  intro s hs
  have ag : Agree c (Mt.left.nu h.left * V ^ p) ((V ^ p) ^ (j + 1)) := fun k hk => prod k hk
  have c0 : PowerSeries.constantCoeff (V ^ p) ≠ 0 := by
    rw [H.constantCoeff_T]; exact one_ne_zero
  have := ag.mul (g := (V ^ p)⁻¹) (g' := (V ^ p)⁻¹) (fun _ _ => rfl) s hs
  rwa [pow_succ, mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ c0, mul_one, mul_one] at this

/-- **The second power at a long item**: a positive item of width `l ≥ p`, matched, starts at
`a = j p` with `j ≥ 2`, and `U_D / U_F = T ^ j` through `c`. -/
theorem nu_eq_pow (H : PrincipalSquare h p M c φ V) (Mt : Matched (D := D) (D' := D') h a l)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : p ≤ l) :
    ∃ j, 2 ≤ j ∧ a = j * p ∧ ∀ s ≤ c, coeff s (Mt.left.nu h.left) = coeff s ((V ^ p) ^ j) := by
  rcases hl.lt_or_eq with d | d
  · exact H.nu_eq_pow_of_width_gt Mt hpos d
  · subst d
    exact H.nu_eq_pow_of_width_eq Mt hpos

/-! ## The closing step -/

/-- **`lem:principal-prefix` from `R[p+s] = 0`** (`ActiveFirst.prefix_of_signal`), with the
conclusion on `φ`: `φ = z + O(z^{c+2})`, and the rows `p + r`, `1 ≤ r ≤ c`, of `X` and `X'`
vanish. -/
theorem conclusion (H : PrincipalSquare h p M c φ V)
    (signal : ∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0) :
    (∀ k ≤ c + 1, coeff k φ = coeff k X) ∧
      ∀ r, 0 < r → r ≤ c → ∀ j ≤ N,
        ent h.xM (p + r) j = 0 ∧ substXY φ (fun a b => ent h.xM a b) (p + r) j = 0 := by
  obtain ⟨hV, rows⟩ := H.toActiveFirst.prefix_of_signal (H.span_eq ▸ dvd_mul_left p M) H.lt_lag
    H.two_lags H.unit _ H.substituted.1 H.substituted.2 H.above H.grid signal
  refine ⟨?_, rows⟩
  have hψ : PowerSeries.constantCoeff (X * V) = 0 := by simp
  have hs : PowerSeries.HasSubst (X * V) := PowerSeries.HasSubst.of_constantCoeff_zero' hψ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H.zero, PowerSeries.coeff_zero_X]
  have pw : ∀ d, 1 ≤ d → powC (X * V) k d = if k = d then 1 else 0 :=
    fun d hd => powC_X_mul_of_dvd hV (by omega)
  have key := sum_powC_comp (φ := φ) (ψ := X * V) hψ H.inverse k 1
  have c0 : powC φ 0 1 = 0 := by
    rw [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.zero]
  rw [Finset.sum_eq_single k] at key
  · rw [pw k hk0, ite_eq_left rfl, one_mul, powC, pow_one] at key
    rw [key, PowerSeries.coeff_X]
  · intro d hd hne
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [c0, mul_zero]
    · rw [pw d hd0, ite_eq_right (Ne.symm hne), zero_mul]
  · exact fun d => absurd (Finset.self_mem_range_succ k) d

end PrincipalSquare

end SkewExistenceAyb
