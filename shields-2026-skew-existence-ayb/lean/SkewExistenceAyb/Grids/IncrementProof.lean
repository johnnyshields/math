/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Windows
import SkewExistenceAyb.Grids.Reset

/-!
# The increment assertion of `lem:primitive-graph`

The two weighted identities of the arrow and of its turn, and the reset of the source at the first
nonperiod on the word and on the turn, whose two monics sum to zero.
-/

open private exists_coord from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {A B C C' : Diagram}

private theorem sig_congr (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C') (h : C = C')
    (l : Label) : sig hC l = sig hC' l := by
  subst h
  rfl

private theorem swap_swap (l : Label) : l.swap.swap = l := by cases l <;> rfl

private theorem sig_zero (hC : IsConnectedSkew C) (l : Label) : sig hC l 0 = 1 := by
  cases l
  exacts [vA_zero hC, uA_zero hC]

private theorem sig_span_eq (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) (co : cellSchur C = cellSchur C') (l : Label) :
    sig hC' l (span C) = sig hC l (span C) := by
  cases l
  · change vA hC' (span C) = vA hC (span C)
    have e1 := vA_span hC
    have e2 := vA_span hC'
    rw [hs] at e2
    have e : lastLetter hC' = lastLetter hC := Subtype.ext hs
    rw [e1, e2]
    simp only [chi, e, co]
  · change uA hC' (span C) = uA hC (span C)
    rw [uA_of_le hC' hs.le, uA_of_le hC le_rfl]

/-- The terms of degree at least `s`. -/
noncomputable def tailFrom (s : ℕ) (γ : PowerSeries HField) : PowerSeries HField :=
  mk fun t => if s ≤ t then coeff t γ else 0

private theorem coeff_tail_mul (s : ℕ) (γ : PowerSeries HField) (y : ℕ → HField) (x : ℕ) :
    coeff x (tailFrom s γ * mk y)
      = ∑ t ∈ range (x + 1), (if s ≤ t then coeff t γ else 0) * y (x - t) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [tailFrom, coeff_mk]

private theorem coeff_tail_below {s : ℕ} (γ : PowerSeries HField) (y : ℕ → HField) {x : ℕ}
    (hx : x < s) : coeff x (tailFrom s γ * mk y) = 0 := by
  rw [coeff_tail_mul]
  refine sum_eq_zero fun t ht => ?_
  rw [mem_range] at ht
  rw [ite_eq_right (by omega), zero_mul]

/-- **The weighted identity.**  If `γ` carries the signals of `C` to those of `C'` and the signals
of the turn of `C'` to those of the turn of `C`, has no term of degree in `(0, q)`, and the
commutator `Cm` of the weight and `γ` on the signal vanishes below `s` with `s + q` past the span,
then `Cm` pairs to zero with the turned signal. -/
private theorem weighted_identity (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) (co : cellSchur C = cellSchur C') (l : Label)
    (γ : PowerSeries HField) (γ0 : constantCoeff γ = 1)
    (h1 : ∀ j ≤ span C, coeff j (γ * mk (sig hC l)) = sig hC' l j)
    (h2 : ∀ j ≤ span C, coeff j (γ * mk (sig (isConnectedSkew_rotate hC') l.swap))
      = sig (isConnectedSkew_rotate hC) l.swap j)
    {s q : ℕ} (low : ∀ t, 0 < t → t < q → coeff t γ = 0) (sq : span C < s + q)
    (f : ℕ → HField) (Cm : PowerSeries HField)
    (hCm : ∀ x ≤ span C, coeff x Cm
      = ∑ t ∈ range (x + 1), coeff t γ * (f x - f (x - t)) * sig hC l (x - t))
    (below : ∀ x < s, x ≤ span C → coeff x Cm = 0) :
    coeff (span C) (mk (sig (isConnectedSkew_rotate hC) l.swap) * Cm) = 0 := by
  set m := span C with hm
  set y := sig hC l with hy
  set y' := sig hC' l with hy'
  set z := sig (isConnectedSkew_rotate hC) l.swap with hz
  set z' := sig (isConnectedSkew_rotate hC') l.swap with hz'
  -- the commutator as a difference of two products
  have e1 : ∀ x ≤ m, coeff x Cm
      = coeff x (mk (fun n => f n * y' n) - γ * mk (fun n => f n * y n)) := by
    intro x hx
    rw [hCm x hx, map_sub, coeff_mk, ← h1 x hx, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [coeff_mk]
    ring
  have rr : ∀ (g : ℕ → HField) (W : PowerSeries HField),
      coeff m (mk g * W) = ∑ j ∈ range (m + 1), coeff j W * g (m - j) := by
    intro g W
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
  have pair : coeff m (mk z' * Cm) = 0 := by
    have X1 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣
        Cm - (mk (fun n => f n * y' n) - γ * mk (fun n => f n * y n)) := by
      refine X_pow_dvd_iff.2 fun x hx => ?_
      rw [map_sub, e1 x (by omega), sub_self]
    have h3 := X_pow_dvd_iff.1 (X1.mul_left (mk z')) m (Nat.lt_succ_self _)
    rw [mul_sub, map_sub, sub_eq_zero] at h3
    rw [h3, mul_sub, map_sub, rr]
    have X2 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ γ * mk z' - mk z := by
      refine X_pow_dvd_iff.2 fun x hx => ?_
      rw [map_sub, h2 x (by omega), coeff_mk, sub_self]
    have h4 := X_pow_dvd_iff.1 (X2.mul_right (mk (fun n => f n * y n))) m (Nat.lt_succ_self _)
    rw [sub_mul, map_sub, sub_eq_zero] at h4
    have e2 : mk z' * (γ * mk (fun n => f n * y n)) = γ * mk z' * mk (fun n => f n * y n) := by
      ring
    rw [e2, h4, rr]
    have d := diagonal_identity hC hC' hs l f
    rw [← hm, ← hy, ← hy', ← hz, ← hz'] at d
    have end1 : z' m = z m := by
      have := sig_span_eq (isConnectedSkew_rotate hC) (isConnectedSkew_rotate hC')
        (by rw [span_rotate, span_rotate, hs])
        (by rw [cellSchur_rotate, cellSchur_rotate, co]) l.swap
      rwa [span_rotate] at this
    have end2 : y' m = y m := sig_span_eq hC hC' hs co l
    rw [end1, end2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at d
    rw [← d]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [coeff_mk]
    · exact sum_congr rfl fun j _ => by rw [coeff_mk]
  -- replace the turned signal of `C'` by that of `C`
  have X3 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ (γ * mk z' - mk z) * Cm := by
    refine Dvd.dvd.mul_right (X_pow_dvd_iff.2 fun x hx => ?_) _
    rw [map_sub, h2 x (by omega), coeff_mk, sub_self]
  have X4 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ (γ - 1) * (mk z' * Cm) := by
    have a : (PowerSeries.X : PowerSeries HField) ^ q ∣ γ - 1 := by
      refine X_pow_dvd_iff.2 fun t ht => ?_
      rw [map_sub, coeff_one]
      rcases Nat.eq_zero_or_pos t with rfl | t0
      · rw [coeff_zero_eq_constantCoeff_apply, γ0, ite_eq_left rfl, sub_self]
      · rw [low t t0 ht, ite_eq_right t0.ne', sub_self]
    have b : (PowerSeries.X : PowerSeries HField) ^ (min s (m + 1)) ∣ mk z' * Cm := by
      refine Dvd.dvd.mul_left (X_pow_dvd_iff.2 fun x hx => ?_) _
      exact below x (by omega) (by omega)
    have := mul_dvd_mul a b
    rw [← pow_add] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  have h5 := X_pow_dvd_iff.1 X3 m (Nat.lt_succ_self _)
  have h6 := X_pow_dvd_iff.1 X4 m (Nat.lt_succ_self _)
  rw [sub_mul, map_sub, sub_eq_zero, mul_assoc] at h5
  rw [sub_mul, one_mul, map_sub, sub_eq_zero] at h6
  rw [← h5, h6, pair]

/-- The data of the two windows: a binary list with zeros on the first `k` positions, ones on the
last `k`, the ends of the two runs, and no run longer than `k`. -/
private structure Windows (w : ℕ → ℤ) (m k : ℕ) : Prop where
  bin : ∀ i < m, w i = 0 ∨ w i = 1
  pos : 0 < k
  lt : k < m
  first : ∀ i < k, w i = 0
  last : ∀ x < m, m - k ≤ x → w x = 1
  atk : w k = 1
  before : w (m - k - 1) = 0
  noZero : ∀ x, ¬∀ d ≤ k, x + d < m ∧ w (x + d) = 0
  noOne : ∀ x, ¬∀ d ≤ k, x + d < m ∧ w (x + d) = 1

/-- **The two weighted identities** for a carrier `γ` whose terms below `s = m - k` are periods of
the list. -/
private theorem identities (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) (co : cellSchur C = cellSchur C') (l : Label)
    (γ : PowerSeries HField) (γ0 : constantCoeff γ = 1)
    (h1 : ∀ j ≤ span C, coeff j (γ * mk (sig hC l)) = sig hC' l j)
    (h2 : ∀ j ≤ span C, coeff j (γ * mk (sig (isConnectedSkew_rotate hC') l.swap))
      = sig (isConnectedSkew_rotate hC) l.swap j)
    {w : ℕ → ℤ} {k q : ℕ} (W : Windows w (span C) k)
    (low : ∀ t, 0 < t → t < q → coeff t γ = 0) (kq : k < q)
    (per : ∀ t, 0 < t → t < span C - k → coeff t γ ≠ 0 →
      ∀ i, i + t < span C → w (i + t) = w i) :
    (∀ x, span C - k < x → x < span C →
        sig (isConnectedSkew_rotate hC) l.swap (span C - x)
          * coeff x (tailFrom (span C - k) γ * mk (sig hC l)) = 0) ∧
      coeff (span C) (tailFrom (span C - k) γ * mk (sig hC l))
        = coeff (span C) (tailFrom (span C - k) γ
            * mk (sig (isConnectedSkew_rotate hC) l.swap)) := by
  classical
  set m := span C with hm
  set s := m - k with hsk
  set y := sig hC l with hy
  set z := sig (isConnectedSkew_rotate hC) l.swap with hz
  have k0 := W.pos
  have km := W.lt
  have s0 : 0 < s := by omega
  -- the run facts at a good step
  have ends : ∀ t, 0 < t → t < s → (∀ i, i + t < m → w (i + t) = w i) →
      w (m - t) = 0 ∧ w (m - t - 1) = 1 := by
    intro t t0 ts p
    constructor
    swap
    · have := p (m - t - 1) (by omega)
      rw [show m - t - 1 + t = m - 1 by omega, W.last (m - 1) (by omega) (by omega)] at this
      exact this.symm
    rcases W.bin (m - t) (by omega) with c | c
    · exact c
    refine absurd (fun d hd => ?_) (W.noOne (s - t))
    refine ⟨by omega, ?_⟩
    rcases hd.lt_or_eq with h | h
    · have := p (s - t + d) (by omega)
      rw [show s - t + d + t = s + d by omega, W.last (s + d) (by omega) (by omega)] at this
      exact this.symm
    · rw [show s - t + d = m - t by omega]
      exact c
  -- the commutator, for a weight invariant under the good steps
  have comm : ∀ f : ℕ → HField, (∀ t x, 0 < t → t < s → t ≤ x → x ≤ m →
        (∀ i, i + t < m → w (i + t) = w i) → f x = f (x - t)) → ∀ x ≤ m,
      ∑ t ∈ range (x + 1), coeff t γ * (f x - f (x - t)) * y (x - t)
        = f x * coeff x (tailFrom s γ * mk y)
          - ∑ t ∈ range (x + 1), (if s ≤ t then coeff t γ else 0) * (f (x - t) * y (x - t)) := by
    intro f inv x hx
    rw [hsk, coeff_tail_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    rw [← hsk]
    split_ifs with h
    · ring
    rcases Nat.eq_zero_or_pos t with t0 | t0
    · rw [t0, Nat.sub_zero, sub_self]
      ring
    by_cases c : coeff t γ = 0
    · rw [c]
      ring
    rw [inv t x t0 (by omega) (by omega) hx (per t t0 (by omega) c), sub_self]
    ring
  have z0 : z 0 = 1 := sig_zero _ _
  have y0 : y 0 = 1 := sig_zero _ _
  have rr : ∀ W' : PowerSeries HField,
      coeff m (mk z * W') = ∑ x ∈ range (m + 1), coeff x W' * z (m - x) := by
    intro W'
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
  constructor
  · intro x0 hx0 x0m
    set j := x0 - s + 1 with hj
    have j2 : 2 ≤ j := by omega
    have jk : j ≤ k := by omega
    set P : ℕ → Prop := fun x => x < m ∧ j ≤ x ∧ w (x - j) = 0 ∧ ∀ i < j, w (x - i) = 1 with hP
    set f : ℕ → HField := fun x => if P x then 1 else 0 with hf
    have inv : ∀ t x, 0 < t → t < s → t ≤ x → x ≤ m →
        (∀ i, i + t < m → w (i + t) = w i) → f x = f (x - t) := by
      intro t x t0 ts tx xm p
      suffices P x ↔ P (x - t) by simp only [hf, this]
      rcases xm.lt_or_eq with xm | xm
      swap
      · constructor
        · intro h
          exact absurd h.1 (by omega)
        · intro h
          have := h.2.2.2 0 (by omega)
          rw [Nat.sub_zero, xm, (ends t t0 ts p).1] at this
          exact absurd this zero_ne_one
      by_cases c : j ≤ x - t
      · have same : ∀ i ≤ j, w (x - i) = w (x - t - i) := by
          intro i hi
          have := p (x - t - i) (by omega)
          rwa [show x - t - i + t = x - i by omega] at this
        simp only [hP]
        constructor
        · rintro ⟨-, -, a, b⟩
          exact ⟨by omega, c, (same j le_rfl) ▸ a, fun i hi => (same i hi.le) ▸ b i hi⟩
        · rintro ⟨-, -, a, b⟩
          exact ⟨xm, by omega, (same j le_rfl).trans a, fun i hi => (same i hi.le).trans (b i hi)⟩
      constructor
      swap
      · intro h
        exact absurd h.2.1 c
      intro h
      have h1 := h.2.2.2 (x - t) (by omega)
      rw [show x - (x - t) = t by omega] at h1
      have h2 := p 0 (by omega)
      rw [zero_add, h1, W.first 0 k0] at h2
      exact absurd h2 one_ne_zero
    have fk : ∀ n ≤ k, f n = 0 := by
      intro n hn
      refine ite_eq_right fun h => ?_
      rcases hn.lt_or_eq with c | c
      · have := h.2.2.2 0 (by omega)
        rw [Nat.sub_zero, W.first n c] at this
        exact zero_ne_one this
      · have := h.2.2.2 1 (by omega)
        rw [c, W.first (k - 1) (by omega)] at this
        exact zero_ne_one this
    have fm : f m = 0 := ite_eq_right fun h => absurd h.1 (lt_irrefl m)
    have fx : ∀ x, s ≤ x → x < m → (P x ↔ x = x0) := by
      intro x sx xm
      have e0 : x0 = s + j - 1 := by omega
      constructor
      · rintro ⟨-, jx, a, b⟩
        have h1 : x - j < s := by
          refine not_le.1 fun c => ?_
          rw [W.last (x - j) (by omega) (by omega)] at a
          exact one_ne_zero a
        by_contra c
        have h2 := b (x - (s - 1)) (by omega)
        rw [show x - (x - (s - 1)) = s - 1 by omega, hsk, W.before] at h2
        exact zero_ne_one h2
      · intro h
        refine ⟨xm, by omega, ?_, fun i hi => W.last (x - i) (by omega) (by omega)⟩
        rw [show x - j = m - k - 1 by omega]
        exact W.before
    set Cm : PowerSeries HField := mk (fun x => f x * coeff x (tailFrom s γ * mk y)) with hCm
    have id := weighted_identity hC hC' hs co l γ γ0 h1 h2 (s := s) (q := q) low
      (by omega) f Cm (fun x hx => by
        rw [hCm, coeff_mk, comm f inv x hx, sum_eq_zero, sub_zero]
        intro t ht
        rw [mem_range] at ht
        split_ifs with h
        · rw [fk (x - t) (by omega), zero_mul, mul_zero]
        · rw [zero_mul])
      (fun x hx _ => by rw [hCm, coeff_mk, coeff_tail_below γ y hx, mul_zero])
    rw [← hm, ← hz, rr, sum_eq_single x0] at id
    · have : f x0 = 1 := ite_eq_left ((fx x0 (by omega) x0m).2 rfl)
      rw [hCm, coeff_mk, this, one_mul] at id
      rw [mul_comm]
      exact id
    · intro x hx ne
      rw [mem_range] at hx
      rw [hCm, coeff_mk]
      rcases lt_or_ge x s with c | c
      · rw [coeff_tail_below γ y c, mul_zero, zero_mul]
      have : f x = 0 := by
        rcases (Nat.lt_succ_iff.1 hx).lt_or_eq with h | h
        · exact ite_eq_right fun h' => ne ((fx x c h).1 h')
        · rw [h, fm]
      rw [this, zero_mul, zero_mul]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  · set P : ℕ → Prop := fun x => x = m ∨ (x < m ∧ w x = 0 ∧ (x = 0 ∨ w (x - 1) = 1)) with hP
    set g : ℕ → HField := fun x => if P x then 1 else 0 with hg
    have inv : ∀ t x, 0 < t → t < s → t ≤ x → x ≤ m →
        (∀ i, i + t < m → w (i + t) = w i) → g x = g (x - t) := by
      intro t x t0 ts tx xm p
      suffices P x ↔ P (x - t) by simp only [hg, this]
      rcases xm.lt_or_eq with xm | xm
      swap
      · have e := ends t t0 ts p
        exact iff_of_true (Or.inl xm) (Or.inr ⟨by omega, xm.symm ▸ e.1,
          Or.inr (xm.symm ▸ e.2)⟩)
      have wx : w x = w (x - t) := by
        have := p (x - t) (by omega)
        rwa [Nat.sub_add_cancel tx] at this
      rcases Nat.eq_zero_or_pos (x - t) with c | c
      · have xt : x = t := by omega
        have wt : w t = 0 := by
          rw [← xt, wx, c]
          exact W.first 0 k0
        refine iff_of_true (Or.inr ⟨xm, xt ▸ wt, Or.inr ?_⟩)
          (Or.inr ⟨by omega, by rw [c]; exact W.first 0 k0, Or.inl c⟩)
        rw [xt]
        rcases W.bin (t - 1) (by omega) with b | b
        swap
        · exact b
        refine absurd (fun d hd => ?_) (W.noZero (t - 1))
        refine ⟨by omega, ?_⟩
        rcases Nat.eq_zero_or_pos d with d0 | d0
        · rw [d0, add_zero]
          exact b
        have := p (d - 1) (by omega)
        rw [show d - 1 + t = t - 1 + d by omega] at this
        rw [this]
        exact W.first _ (by omega)
      have w1 : w (x - 1) = w (x - t - 1) := by
        have := p (x - t - 1) (by omega)
        rwa [show x - t - 1 + t = x - 1 by omega] at this
      simp only [hP]
      rw [wx, w1]
      constructor
      · rintro (h | ⟨-, a, b | b⟩)
        · omega
        · omega
        · exact Or.inr ⟨by omega, a, Or.inr b⟩
      · rintro (h | ⟨-, a, b | b⟩)
        · omega
        · omega
        · exact Or.inr ⟨xm, a, Or.inr b⟩
    have gk : ∀ n ≤ k, g n = if n = 0 then 1 else 0 := by
      intro n hn
      have : P n ↔ n = 0 := by
        simp only [hP]
        constructor
        · rintro (h | ⟨-, a, b | b⟩)
          · omega
          · exact b
          rcases hn.lt_or_eq with c | c
          · by_contra d
            rw [W.first (n - 1) (by omega)] at b
            exact zero_ne_one b
          · rw [c, W.atk] at a
            exact absurd a one_ne_zero
        · intro h
          exact Or.inr ⟨by omega, h ▸ W.first 0 k0, Or.inl h⟩
      simp only [hg, this]
    have gm : g m = 1 := ite_eq_left (Or.inl rfl)
    have gx : ∀ x, s ≤ x → x < m → g x = 0 := by
      intro x sx xm
      refine ite_eq_right fun h => ?_
      rcases h with h | ⟨-, a, -⟩
      · omega
      rw [W.last x xm (by omega)] at a
      exact one_ne_zero a
    set Cm : PowerSeries HField :=
      mk (fun x => g x * coeff x (tailFrom s γ * mk y) - if s ≤ x then coeff x γ else 0) with hCm
    have id := weighted_identity hC hC' hs co l γ γ0 h1 h2 (s := s) (q := q) low
      (by omega) g Cm (fun x hx => by
        rw [hCm, coeff_mk, comm g inv x hx]
        congr 1
        rw [sum_eq_single x]
        · rw [Nat.sub_self, gk 0 (Nat.zero_le _), ite_eq_left rfl, y0, one_mul, mul_one]
        · intro t ht ne
          rw [mem_range] at ht
          split_ifs with h
          · rw [gk (x - t) (by omega), ite_eq_right (by omega : ¬x - t = 0), zero_mul, mul_zero]
          · rw [zero_mul]
        · exact fun h => absurd (mem_range.2 (Nat.lt_succ_self x)) h)
      (fun x hx _ => by
        rw [hCm, coeff_mk, coeff_tail_below γ y hx, mul_zero, ite_eq_right (by omega), sub_zero])
    rw [← hm, ← hz, rr] at id
    have split : ∑ x ∈ range (m + 1), coeff x Cm * z (m - x)
        = coeff m (tailFrom s γ * mk y) - coeff m (tailFrom s γ * mk z) := by
      have term : ∀ x ∈ range (m + 1), coeff x Cm * z (m - x)
          = (if x = m then coeff m (tailFrom s γ * mk y) else 0)
            - (if s ≤ x then coeff x γ else 0) * z (m - x) := by
        intro x hx
        rw [mem_range] at hx
        rw [hCm, coeff_mk, sub_mul]
        congr 1
        split_ifs with c
        · rw [c, gm, Nat.sub_self, z0, one_mul, mul_one]
        rcases lt_or_ge x s with d | d
        · rw [coeff_tail_below γ y d, mul_zero, zero_mul]
        · rw [gx x d (by omega), zero_mul, zero_mul]
      rw [sum_congr rfl term, sum_sub_distrib, sum_ite_eq' (range (m + 1)) m,
        ite_eq_left (mem_range.2 (Nat.lt_succ_self m)), coeff_tail_mul s γ z]
    rw [split, sub_eq_zero] at id
    exact id

/-- **The increment assertion** (`lem:primitive-graph`): the two-window case is impossible.
Under the three cited statements. -/
theorem incrementRemaining (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (N : ℕ) : IncrementRemainingStatement N := by
  intro hN A B hA hB co hne prim hsp w0 bin0 inc0 s sS sm a ha win0 below0 anti0
  classical
  set m := span A with hm
  set k := m - s with hk
  have k0 : 0 < k := by omega
  have s0 : 0 < s := by
    simp only [gridSteps, mem_filter, mem_Icc] at sS
    omega
  have km : k < m := by omega
  have ms : s = m - k := by omega
  -- normalize the windows to zeros first
  set w : ℕ → ℤ := fun i => if a = 0 then w0 i else 1 - w0 i with hw
  have bin : ∀ i < m, w i = 0 ∨ w i = 1 := by
    intro i hi
    have := bin0 i hi
    simp only [hw]
    split_ifs <;> omega
  have win : ∀ i, i + s < m → w i = 0 ∧ w (i + s) = 1 := by
    intro i hi
    have := win0 i hi
    simp only [hw]
    split_ifs <;> omega
  have below : ∀ t ∈ gridSteps hA hB, t < s → ∀ i, i + t < m → w (i + t) = w i := by
    intro t ht ts i hi
    simp only [hw, below0 t ht ts i hi]
  have anti : ∀ i < m, w (m - 1 - i) = 1 - w i := by
    intro i hi
    have := anti0 i hi
    simp only [hw]
    split_ifs <;> omega
  have sB : span B = m := (coequal_invariants hA hB co).1.symm
  have con := (stepConnected hP hfix hfaith hN hA hB co hne prim hsp).1
  obtain ⟨run, atk⟩ := exists_one_within (w := w) (m := m) (s := s) sm bin con win below
  rw [← hk] at run atk
  have noZero : ∀ x, ¬∀ d ≤ k, x + d < m ∧ w (x + d) = 0 := by
    intro x h
    have h0 := h 0 (Nat.zero_le _)
    rw [add_zero] at h0
    obtain ⟨d, -, dk, -, e⟩ := run x h0.1 h0.2
    rw [(h d dk).2] at e
    exact zero_ne_one e
  have last : ∀ x < m, m - k ≤ x → w x = 1 := by
    intro x hx h
    have := (win (x - s) (by omega)).2
    rwa [show x - s + s = x by omega] at this
  have W : Windows w m k :=
    { bin := bin
      pos := k0
      lt := km
      first := fun i hi => (win i (by omega)).1
      last := last
      atk := atk
      before := by
        have := anti k km
        rw [show m - 1 - k = m - k - 1 by omega, atk] at this
        omega
      noZero := noZero
      noOne := fun x h => by
        have hk' := h k le_rfl
        refine noZero (m - 1 - x - k) fun d hd => ?_
        have h1 := h (k - d) (Nat.sub_le _ _)
        refine ⟨by omega, ?_⟩
        rw [show m - 1 - x - k + d = m - 1 - (x + (k - d)) by omega, anti _ h1.1, h1.2,
          sub_self] }
  -- the least step
  set β := ratio hA hB with hβ
  have β0 : constantCoeff β = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_ratio hA hB
  obtain ⟨q, q0, qm, hq, hu, hlt⟩ := exists_first_coeff_ratio hA hB co hne
  rw [← hm] at qm
  have q2 : 2 * q < m := eq_half hA hB co hne q0 (fun i hi => (hlt i hi).symm) hu.symm
  have qS : q ∈ gridSteps hA hB := by
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, qm.le⟩, hq⟩
  have lowβ : ∀ t, 0 < t → t < q → coeff t β = 0 := by
    intro t t0 tq
    have h1 : (PowerSeries.X : PowerSeries HField) ^ q ∣ (β - 1) * mk (uA hA) := by
      refine X_pow_dvd_iff.2 fun i hi => ?_
      rw [sub_mul, hβ, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, hlt i hi, sub_self]
    have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h3 := h1.mul_right (mk (uA hA))⁻¹
    rw [mul_assoc, h2, mul_one] at h3
    have := X_pow_dvd_iff.1 h3 t tq
    rwa [map_sub, coeff_one, ite_eq_right t0.ne', sub_zero] at this
  have stepP : ∀ t, 0 < t → t < s → coeff t β ≠ 0 → ∀ i, i + t < m → w (i + t) = w i := by
    intro t t0 ts c
    refine below t ?_ ts
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, by omega⟩, c⟩
  have perq := stepP q q0
  have qs : q < s := by
    have h1 : q ≤ s := by
      refine not_lt.1 fun c => ?_
      simp only [gridSteps, mem_filter] at sS
      exact sS.2 (lowβ s s0 c)
    refine lt_of_le_of_ne h1 fun c => ?_
    have p := period_of_two_fit bin ?_ q2 0 (by omega)
    swap
    · obtain ⟨d, hd⟩ := inc0 q qS
      refine ⟨if a = 0 then d else -d, fun i hi => ?_⟩
      have := hd i hi
      simp only [hw]
      split_ifs <;> omega
    have a0 := win 0 (by omega)
    rw [zero_add] at p a0
    rw [c, a0.1, a0.2] at p
    exact one_ne_zero p
  have k2 : 2 * k ≤ q := by
    refine two_mul_window_le (w := w) (m := m) (a := 0) (b := 1) zero_ne_one k0 km.le q0
      (perq qs hq) W.first (fun i hi => last _ (by omega) (by omega))
  have kq : k < q := by omega
  -- the inverse carrier
  set γ := β⁻¹ with hγ
  have βγ : β * γ = 1 := PowerSeries.mul_inv_cancel _ (β0 ▸ one_ne_zero)
  have γ0 : constantCoeff γ = 1 := by rw [hγ, constantCoeff_inv, β0, inv_one]
  have γ00 : coeff 0 γ = 1 := by rw [coeff_zero_eq_constantCoeff_apply, γ0]
  have rec_ : ∀ n, 0 < n → coeff n γ
      = -∑ t ∈ Ico 1 (n + 1), coeff t β * coeff (n - t) γ := by
    intro n n0
    have h := congrArg (coeff n) βγ
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
      ite_eq_right n0.ne', Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
      coeff_zero_eq_constantCoeff_apply β, β0, one_mul, Nat.sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have closed : ∀ n, 0 < n → n < s → coeff n γ ≠ 0 →
      q ≤ n ∧ ∀ i, i + n < m → w (i + n) = w i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro n0 ns c
      rw [rec_ n n0, neg_ne_zero] at c
      obtain ⟨t, ht, c'⟩ := exists_ne_zero_of_sum_ne_zero c
      rw [mem_Ico] at ht
      have bt : coeff t β ≠ 0 := left_ne_zero_of_mul c'
      have gt : coeff (n - t) γ ≠ 0 := right_ne_zero_of_mul c'
      have qt : q ≤ t := not_lt.1 fun d => bt (lowβ t (by omega) d)
      refine ⟨by omega, fun i hi => ?_⟩
      have pt := stepP t (by omega) (by omega) bt
      rcases Nat.eq_zero_or_pos (n - t) with d | d
      · rw [show n = t by omega] at hi ⊢
        exact pt i hi
      have pr := (ih (n - t) (by omega) d (by omega) gt).2
      have h1 := pt (i + (n - t)) (by omega)
      rw [show i + (n - t) + t = i + n by omega] at h1
      rw [h1, pr i (by omega)]
  have lowγ : ∀ t, 0 < t → t < q → coeff t γ = 0 := by
    intro t t0 tq
    by_contra c
    have := (closed t t0 (by omega) c).1
    omega
  have tail : ∀ x, s ≤ x → x < m → coeff x γ = -coeff x β := by
    intro x sx xm
    rw [rec_ x (by omega), sum_eq_single x]
    · rw [Nat.sub_self, γ00, mul_one]
    · intro t ht ne
      rw [mem_Ico] at ht
      by_contra c
      have bt : coeff t β ≠ 0 := left_ne_zero_of_mul c
      have gt : coeff (x - t) γ ≠ 0 := right_ne_zero_of_mul c
      have qt : q ≤ t := not_lt.1 fun d => bt (lowβ t (by omega) d)
      rcases lt_or_ge (x - t) s with d | d
      · have pr := (closed (x - t) (by omega) d gt).2
        rcases lt_or_ge t s with e | e
        · have h1 := stepP t (by omega) e bt (x - t) (by omega)
          rw [Nat.sub_add_cancel (by omega : t ≤ x)] at h1
          have h2 := pr 0 (by omega)
          rw [zero_add, ← h1, last x xm (by omega), W.first 0 k0] at h2
          exact one_ne_zero h2
        · exact gt (lowγ (x - t) (by omega) (by omega))
      · exact bt (lowβ t (by omega) (by omega))
    · exact fun h => absurd (mem_Ico.2 ⟨by omega, Nat.lt_succ_self x⟩) h
  -- the signals
  have carry : ∀ lab : Label, ∀ j ≤ m, coeff j (β * mk (sig hA lab)) = sig hB lab j := by
    intro lab j _
    have SD : β * mk (uA hA) = mk (uA hB) := ratio_mul hA hB
    cases lab
    · change coeff j (β * mk (vA hA)) = vA hB j
      rw [mk_vA, mul_left_comm, SD, ← mk_vA, coeff_mk]
    · change coeff j (β * mk (uA hA)) = uA hB j
      rw [SD, coeff_mk]
  have hA' := isConnectedSkew_rotate hA
  have hB' := isConnectedSkew_rotate hB
  have pairU : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣
      β * mk (uA hB') - mk (uA hA') := by
    have h1 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣
        β - mk (uA hA') * (mk (uA hB'))⁻¹ := by
      refine X_pow_dvd_iff.2 fun i hi => ?_
      rw [map_sub, sub_eq_zero]
      exact paired_ratio hA hB co (by omega)
    have h2 : (mk (uA hB'))⁻¹ * mk (uA hB') = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h3 := h1.mul_right (mk (uA hB'))
    rwa [sub_mul, mul_assoc, h2, mul_one] at h3
  have paired : ∀ lab : Label, ∀ j ≤ m,
      coeff j (β * mk (sig hB' lab)) = sig hA' lab j := by
    intro lab j hj
    have key : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣
        β * mk (sig hB' lab) - mk (sig hA' lab) := by
      cases lab
      · change (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ β * mk (vA hB') - mk (vA hA')
        have e : β * mk (vA hB') - mk (vA hA')
            = mk hK * (β * mk (uA hB') - mk (uA hA')) := by
          rw [mk_vA, mk_vA]
          ring
        rw [e]
        exact pairU.mul_left _
      · exact pairU
    have := X_pow_dvd_iff.1 key j (by omega)
    rwa [map_sub, sub_eq_zero, coeff_mk] at this
  have inverse : ∀ (f g : PowerSeries HField), (∀ j ≤ m, coeff j (β * f) = coeff j g) →
      ∀ j ≤ m, coeff j (γ * g) = coeff j f := by
    intro f g h j hj
    have h1 : (PowerSeries.X : PowerSeries HField) ^ (m + 1) ∣ β * f - g :=
      X_pow_dvd_iff.2 fun i hi => by rw [map_sub, h i (by omega), sub_self]
    have h2 := X_pow_dvd_iff.1 (h1.mul_left γ) j (by omega)
    have e : γ * (β * f - g) = f - γ * g := by
      linear_combination f * βγ
    rw [e, map_sub, sub_eq_zero] at h2
    exact h2.symm
  have rotA : rotate (rotate A) = A := SkewGluing.rotate_rotate
  have rotB : rotate (rotate B) = B := SkewGluing.rotate_rotate
  have sigA : ∀ lab, sig (isConnectedSkew_rotate hA') lab = sig hA lab := fun lab =>
    sig_congr _ _ rotA lab
  have sigB : ∀ lab, sig (isConnectedSkew_rotate hB') lab = sig hB lab := fun lab =>
    sig_congr _ _ rotB lab
  have sA' : span (rotate A) = m := span_rotate
  have sB' : span (rotate B) = m := span_rotate.trans sB
  have co' : cellSchur (rotate A) = cellSchur (rotate B) := by
    rw [cellSchur_rotate, cellSchur_rotate, co]
  -- the identities of the arrow and of its turn
  have orig : ∀ l : Label, _ := fun l =>
    identities (w := w) (k := k) (q := q) hA hB sB co l β β0 (carry l) (paired l.swap) W lowβ kq
      (fun t t0 ts c => stepP t t0 (by omega) c)
  have turned : ∀ l : Label, _ := fun l =>
    identities (C := rotate A) (C' := rotate B) (w := w) (k := k) (q := q) hA' hB'
      (sB'.trans sA'.symm) co' l γ γ0
      (fun j hj => by
        have := inverse (mk (sig hB' l)) (mk (sig hA' l))
          (fun i hi => by rw [paired l i hi, coeff_mk]) j (sA' ▸ hj)
        rwa [coeff_mk] at this)
      (fun j hj => by
        rw [sigA, sigB]
        have := inverse (mk (sig hA l.swap)) (mk (sig hB l.swap))
          (fun i hi => by rw [carry l.swap i hi, coeff_mk]) j (sA' ▸ hj)
        rwa [coeff_mk] at this)
      (sA'.symm ▸ W) lowγ kq (fun t t0 ts c => by
        rw [sA'] at ts ⊢
        exact (closed t t0 (by omega) c).2)
  simp only [sA', ← hm, ← ms] at orig turned
  -- the signals at occupied positions
  have nz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (lab : Label) (n : ℕ), 0 < n →
      n < span C → bit C lab n = 1 → sig hC lab n ≠ 0 := by
    intro C hC lab n n0 nm h
    obtain ⟨c, hc, -⟩ := exists_coord hC (l := lab) n0 nm h
    rw [← hc]
    exact (coords_algebraicIndependent hC).ne_zero c
  set d := tailFrom s β with hd
  have negd : ∀ (y : ℕ → HField) x, x < m → coeff x (tailFrom s γ * mk y)
      = -coeff x (d * mk y) := by
    intro y x xm
    rw [hd, coeff_tail_mul, coeff_tail_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    split_ifs with h
    · rw [tail t h (by omega), neg_mul]
    · rw [zero_mul, neg_zero]
  have βs : coeff s β ≠ 0 := by
    simp only [gridSteps, mem_filter] at sS
    exact sS.2
  set d1 : PowerSeries HField := mk (fun j => coeff (s + j) β / coeff s β) with hd1
  have d10 : constantCoeff d1 = 1 := by
    rw [hd1, constantCoeff_mk, add_zero, div_self βs]
  have dd1 : d = PowerSeries.X ^ s * (PowerSeries.C (coeff s β) * d1) := by
    ext n
    rw [coeff_X_pow_mul', hd, tailFrom, coeff_mk]
    split_ifs with h
    · rw [coeff_C_mul, hd1, coeff_mk, Nat.add_sub_cancel' h, mul_div_cancel₀ _ βs]
    · rfl
  have shift : ∀ (f : PowerSeries HField) j,
      coeff (s + j) (d * f) = coeff s β * coeff j (d1 * f) := by
    intro f j
    rw [dd1, mul_assoc, add_comm, coeff_X_pow_mul, mul_assoc, coeff_C_mul]
  -- the two resets
  have bit01 : ∀ (C : Diagram) (hC : IsConnectedSkew C) (lab : Label) (n : ℕ), n ≤ span C →
      bit C lab n = 0 ∨ bit C lab n = 1 := by
    intro C hC lab n hn
    have := (closedWord_wordX_wordY hC).binary_le hn
    cases lab <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
  have supA : ∀ l, ∀ j, 0 < j → s + j < span A → bit A l (s + j) = 0 →
      coeff j (d1 * mk (sig hA l)) = 0 := by
    intro l j j0 jm h
    rw [← hm] at jm
    have h1 := (orig l).1 (s + j) (by omega) jm
    have ne : sig hA' l.swap (m - (s + j)) ≠ 0 := by
      refine nz _ hA' _ _ (by omega) (by omega) ?_
      rw [bit_rotate hA (Nat.sub_le _ _), ← hm, Nat.sub_sub_self jm.le, swap_swap, h, sub_zero]
    have h2 := (mul_eq_zero.1 h1).resolve_left ne
    rw [shift] at h2
    exact (mul_eq_zero.1 h2).resolve_left βs
  have supA' : ∀ l, ∀ j, 0 < j → s + j < span (rotate A) → bit (rotate A) l (s + j) = 0 →
      coeff j (d1 * mk (sig hA' l)) = 0 := by
    intro l j j0 jm h
    rw [sA'] at jm
    have h1 := (turned l).1 (s + j) (by omega) jm
    rw [sigA] at h1
    have ne : sig hA l.swap (m - (s + j)) ≠ 0 := by
      refine nz _ hA _ _ (by omega) (by omega) ?_
      rw [bit_rotate hA jm.le, ← hm] at h
      have := bit01 A hA l.swap (m - (s + j)) (by omega)
      omega
    have h2 := (mul_eq_zero.1 h1).resolve_left ne
    rw [negd _ _ jm, neg_eq_zero, shift] at h2
    exact (mul_eq_zero.1 h2).resolve_left βs
  obtain ⟨R, hR, sR, vR⟩ := exists_reset hA (s := s) sm d1 d10 supA
  obtain ⟨R', hR', sR', vR'⟩ := exists_reset hA' (s := s) (sA'.symm ▸ sm) d1 d10 supA'
  rw [← hm, ← hk] at sR vR
  rw [sA', ← hk] at sR' vR'
  -- the two monics sum to zero
  have second : ∀ l : Label, coeff k (d1 * mk (sig hA l)) = coeff k (d1 * mk (sig hA' l.swap)) := by
    intro l
    have h1 := (orig l).2
    rw [show m = s + k by omega, shift, shift] at h1
    exact mul_left_cancel₀ βs h1
  have sum : vA hR (span R) + vA hR' (span R') = 0 := by
    have h1 := second .X
    have h2 := second .Y
    change coeff k (d1 * mk (vA hA)) = coeff k (d1 * mk (uA hA')) at h1
    change coeff k (d1 * mk (uA hA)) = coeff k (d1 * mk (vA hA')) at h2
    rw [vR, vR', h1, h2]
    ring
  obtain ⟨n, e, hn, he, e0, E⟩ := vA_span_eq_letter_add hR
  obtain ⟨n', e', hn', he', e0', E'⟩ := vA_span_eq_letter_add hR'
  rw [E, E', sR, sR'] at sum
  rw [sR] at hn he
  rw [sR'] at hn' he'
  exact two_letter_add_ne_zero k0 hn he e0 hn' he' e0' sum

/-- **`lem:primitive-graph`, the increment assertion**, under the three cited statements. -/
theorem increment (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (N : ℕ) : IncrementStatement N :=
  increment_of_remaining hP hfix hfaith (incrementRemaining hP hfix hfaith N)

end SkewExistenceAyb.Grids
