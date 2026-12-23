/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsLowerEntry.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.HeadsPolar
import SkewRestorationClock.Operators.Energy
import SkewRestorationClock.Operators.FormallyReal

/-!
# `lem:lower-entry`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:lower-entry`): "Suppose `lem:enter` holds, `r` has last nonzero entry at `d > 0`,
`D e_w` has order `c = w - d`, and `X` has no upper entries at displacements `≥ d`.  Then `X` is
strictly lower triangular."

Readings.  `X i j` with `i ≤ j` is an upper entry at displacement `j - i`; the order of a series is
read off its coefficient vector; `D e_w` has order `c` when `D i w = 0` for `i < c` and
`D c w ≠ 0`; `r` is the first row of `D` (`B^+ - B^-` has first row `f_+ - f_-`).  `lem:enter` is
the pair of hypotheses `hcomm` (`eq:comm`) and `hpolar` (`eq:polar`).  `lower_entry_part1` is the
first half (last column zero, outputs of order above `d`); `diag_vanish` is the sum of squares on
the greatest remaining displacement; `lem_lower_entry` descends through the displacements.

Vectors `Fin (w+1) → K` are coefficient vectors of series, `Vz v k` says `v` vanishes below degree
`k` (order at least `k`).  `Vz_mulMat` and `lead_mulMat` give the order and the leading coefficient
of a product.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] {w : ℕ}

/-- `v` vanishes below degree `k`. -/
def Vz (v : Fin (w + 1) → K) (k : ℕ) : Prop := ∀ i : Fin (w + 1), (i : ℕ) < k → v i = 0

theorem Vz_mulMat {a : K⟦X⟧} {v : Fin (w + 1) → K} {p q : ℕ} (ha : Vz (coeffVec w a) p)
    (hv : Vz v q) : Vz (mulMat w a *ᵥ v) (p + q) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct, mulMat_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hjq : (j : ℕ) < q
  · rw [hv j hjq, mul_zero]
  · split_ifs with hji
    · have : (i : ℕ) - j < p := by omega
      have := ha ⟨(i : ℕ) - j, by omega⟩ this
      simp only [coeffVec_apply] at this
      rw [this, zero_mul]
    · simp

theorem lead_mulMat {a : K⟦X⟧} {v : Fin (w + 1) → K} {p q : ℕ} (ha : Vz (coeffVec w a) p)
    (hv : Vz v q) (hpq : p + q ≤ w) :
    (mulMat w a *ᵥ v) ⟨p + q, by omega⟩ = coeff p a * v ⟨q, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, mulMat_apply]
  rw [Finset.sum_eq_single (⟨q, by omega⟩ : Fin (w + 1))]
  · simp only [show q ≤ p + q by omega, if_true]
    rw [show p + q - q = p by omega]
  · intro j _ hj
    by_cases hjq : (j : ℕ) < q
    · rw [hv j hjq, mul_zero]
    · have hjq' : q < (j : ℕ) := by
        rcases Nat.lt_or_ge q j with h | h
        · exact h
        · exact absurd (Fin.ext (show (j : ℕ) = q by omega)) hj
      split_ifs with hji
      · have : p + q - (j : ℕ) < p := by omega
        have := ha ⟨p + q - (j : ℕ), by omega⟩ this
        simp only [coeffVec_apply] at this
        rw [this, zero_mul]
      · simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Vz_single (k : ℕ) (hk : k < w + 1) : Vz (Pi.single (⟨k, hk⟩ : Fin (w + 1)) (1 : K)) k := by
  intro i hi
  have : i ≠ ⟨k, hk⟩ := fun h => by rw [h] at hi; simp at hi
  simp [Pi.single_apply, this]

theorem Vz_zero (v : Fin (w + 1) → K) : Vz v 0 := fun i hi => absurd hi (Nat.not_lt_zero _)

theorem Vz_mono {v : Fin (w + 1) → K} {k l : ℕ} (h : Vz v l) (hkl : k ≤ l) : Vz v k :=
  fun i hi => h i (by omega)

/-- The coefficient vector of the action of a matrix with zero first row has order at least one. -/
theorem Vz_act_first_row {X : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (hX0 : ∀ j, X 0 j = 0)
    (x : K⟦X⟧) : Vz (coeffVec w (act X x)) 1 := by
  intro i hi
  have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  subst this
  rw [coeffVec_act]
  simp [Matrix.mulVec, dotProduct, hX0]

/-- First half of `lem:lower-entry`: with `[D, M_{Xx}] u = [D, M_{Xu}] x`, `D e_w` of order exactly
`c = w - d`, `X` with zero first row and no entries at displacements `≥ d`, the last column of `X`
vanishes and every output of `X` has order greater than `d`. -/
theorem lower_entry_part1 (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d : ℕ) (hdw : d ≤ w)
    (hD0 : ∀ i : Fin (w + 1), (i : ℕ) < w - d → D i (Fin.last w) = 0)
    (hD1 : D ⟨w - d, by omega⟩ (Fin.last w) ≠ 0)
    (hX0 : ∀ j, X 0 j = 0)
    (hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → X i j = 0)
    (hcomm : ∀ u x : K⟦X⟧,
      (D * mulMat w (act X x) - mulMat w (act X x) * D) *ᵥ coeffVec w u =
        (D * mulMat w (act X u) - mulMat w (act X u) * D) *ᵥ coeffVec w x) :
    (∀ i, X i (Fin.last w) = 0) ∧ ∀ i j : Fin (w + 1), (i : ℕ) ≤ d → X i j = 0 := by
  have hew : coeffVec w (ofVec w (Pi.single (Fin.last w) (1 : K))) = Pi.single (Fin.last w) 1 :=
    coeffVec_ofVec _
  have hVzw : Vz (Pi.single (Fin.last w) (1 : K)) w := Vz_single w (by omega)
  have hDw : Vz (D *ᵥ Pi.single (Fin.last w) (1 : K)) (w - d) := by
    intro i hi
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact hD0 i hi
  have hDwc : (D *ᵥ Pi.single (Fin.last w) (1 : K)) ⟨w - d, by omega⟩ ≠ 0 := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]; exact hD1
  -- the product of an action with `e_w` and with `D e_w`
  have hMe : ∀ x : K⟦X⟧, mulMat w (act X x) *ᵥ Pi.single (Fin.last w) (1 : K) = 0 := by
    intro x
    funext i
    have := Vz_mulMat (Vz_act_first_row hX0 x) hVzw i (by have := i.2; omega)
    simpa using this
  have hcol : ∀ i, X i (Fin.last w) = 0 := by
    by_contra hcon
    push Not at hcon
    classical
    -- the order `o` of the last column `y`
    set y : Fin (w + 1) → K := X *ᵥ Pi.single (Fin.last w) (1 : K) with hy
    have hyi : ∀ i, y i = X i (Fin.last w) := fun i => by
      rw [hy, Matrix.mulVec_single_one, Matrix.col_apply]
    have hex : ∃ n, ∃ h : n < w + 1, y ⟨n, h⟩ ≠ 0 := by
      obtain ⟨i, hi⟩ := hcon
      exact ⟨i, i.2, by rw [hyi]; exact hi⟩
    set o := Nat.find hex with ho
    obtain ⟨hoh, hyo⟩ := Nat.find_spec hex
    have hVzy : Vz y o := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi ⟨i.2, hne⟩
    have hoc : w - d < o := by
      by_contra hle
      push Not at hle
      apply hyo
      rw [hyi]
      exact hXup _ _ (by simp only [Fin.last]; omega)
    have hcy : coeffVec w (act X (ofVec w (Pi.single (Fin.last w) (1 : K)))) = y := by
      rw [coeffVec_act, hew]
    have h1 := hcomm (ofVec w (Pi.single (Fin.last w) (1 : K)))
      (ofVec w (Pi.single (⟨w - o, by omega⟩ : Fin (w + 1)) (1 : K)))
    have hex' : coeffVec w (ofVec w (Pi.single (⟨w - o, by omega⟩ : Fin (w + 1)) (1 : K))) =
        Pi.single ⟨w - o, by omega⟩ 1 := coeffVec_ofVec _
    rw [hex', hew, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMe] at h1
    have h2 := congrFun h1 ⟨w - d, by omega⟩
    set U := ofVec w (Pi.single (Fin.last w) (1 : K)) with hU
    have hVzy' : Vz (coeffVec w (act X U)) o := by rw [hcy]; exact hVzy
    have hMy : mulMat w (act X U) *ᵥ Pi.single (⟨w - o, by omega⟩ : Fin (w + 1)) (1 : K) =
        y ⟨o, hoh⟩ • Pi.single (Fin.last w) (1 : K) := by
      have hV := Vz_mulMat hVzy' (Vz_single (w - o) (by omega))
      have hlead := lead_mulMat hVzy' (Vz_single (w - o) (by omega)) (by omega : o + (w - o) ≤ w)
      funext i
      by_cases hi : (i : ℕ) < w
      · rw [hV i (by omega)]
        have : i ≠ Fin.last w := fun h => by rw [h] at hi; simp at hi
        simp [Pi.single_apply, this]
      · have hil : i = Fin.last w := Fin.ext (by have := i.2; simp only [Fin.last]; omega)
        subst hil
        have e1 : (⟨o + (w - o), by omega⟩ : Fin (w + 1)) = Fin.last w :=
          Fin.ext (by simp only [Fin.last]; omega)
        rw [e1] at hlead
        have hco : coeff o (act X U) = y ⟨o, hoh⟩ := congrFun hcy ⟨o, hoh⟩
        rw [hlead, hco]
        simp
    have hMyD : (mulMat w (act X U) *ᵥ (D *ᵥ Pi.single (⟨w - o, by omega⟩ : Fin (w + 1)) (1 : K)))
        ⟨w - d, by omega⟩ = 0 :=
      Vz_mulMat hVzy' (Vz_zero _) ⟨w - d, by omega⟩ (by show w - d < o + 0; omega)
    have hLD : (mulMat w (act X (ofVec w (Pi.single (⟨w - o, by omega⟩ : Fin (w + 1)) (1 : K)))) *ᵥ
        (D *ᵥ Pi.single (Fin.last w) (1 : K))) ⟨w - d, by omega⟩ = 0 :=
      Vz_mulMat (Vz_act_first_row hX0 _) hDw ⟨w - d, by omega⟩
        (by show w - d < 1 + (w - d); omega)
    rw [hMy, Matrix.mulVec_zero, Matrix.mulVec_smul] at h2
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [hMyD, hLD] at h2
    have h3 : y ⟨o, hoh⟩ * (D *ᵥ Pi.single (Fin.last w) (1 : K)) ⟨w - d, by omega⟩ = 0 := by
      linear_combination -h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hyo h4
    · exact hDwc h4
  refine ⟨hcol, ?_⟩
  have hMy0 : mulMat w (act X (ofVec w (Pi.single (Fin.last w) (1 : K)))) = 0 := by
    ext i j
    simp only [mulMat_apply, Matrix.zero_apply]
    split_ifs with h
    · have : coeff ((i : ℕ) - j) (act X (ofVec w (Pi.single (Fin.last w) (1 : K)))) =
          (X *ᵥ Pi.single (Fin.last w) (1 : K)) ⟨(i : ℕ) - j, by omega⟩ := by
        have := congrFun (coeffVec_act X (ofVec w (Pi.single (Fin.last w) (1 : K))))
          ⟨(i : ℕ) - j, by omega⟩
        rw [hew] at this
        exact this
      rw [this, Matrix.mulVec_single_one, Matrix.col_apply, hcol]
    · rfl
  have hcolv : ∀ x : K⟦X⟧, Vz (coeffVec w (act X x)) (d + 1) := by
    intro x
    by_contra hcon
    classical
    set v := coeffVec w (act X x) with hv
    have hex : ∃ n, ∃ h : n < w + 1, v ⟨n, h⟩ ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hcon fun i _ => hno i i.2
    set q := Nat.find hex with hq
    obtain ⟨hqh, hvq⟩ := Nat.find_spec hex
    have hVzv : Vz v q := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex hi ⟨i.2, hne⟩
    have hqd : q ≤ d := by
      by_contra hle
      push Not at hle
      exact hcon fun i hi => hVzv i (by omega)
    have h1 := hcomm (ofVec w (Pi.single (Fin.last w) (1 : K))) x
    rw [hew, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMe, hMy0] at h1
    simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, sub_zero, zero_sub] at h1
    have h2 := congrFun h1 ⟨q + (w - d), by omega⟩
    have hlead := lead_mulMat (a := act X x) hVzv hDw (by omega : q + (w - d) ≤ w)
    simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at h2
    rw [hlead] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hvq h3
    · exact hDwc h3
  intro i j hi
  have h1 := hcolv (ofVec w (Pi.single j (1 : K))) i (by omega)
  rw [coeffVec_act, coeffVec_ofVec, Matrix.mulVec_single_one, Matrix.col_apply] at h1
  exact h1

theorem coeffVec_X_pow (v : ℕ) (hv : v < w + 1) :
    coeffVec w ((PowerSeries.X : K⟦X⟧) ^ v) = Pi.single ⟨v, hv⟩ 1 := by
  funext i
  simp only [coeffVec_apply, PowerSeries.coeff_X_pow, Pi.single_apply]
  by_cases h : (i : ℕ) = v
  · have : i = ⟨v, hv⟩ := Fin.ext h
    simp [h, this]
  · have : i ≠ ⟨v, hv⟩ := fun h' => h (by rw [h'])
    simp [h, this]

theorem fapp_eq_sum (f : Fin (w + 1) → K) (g : K⟦X⟧) :
    fapp f g = ∑ k : Fin (w + 1), f k * coeff (k : ℕ) g := by
  simp [fapp, dotProduct, coeffVec]

/-- The trace of `M_s X` is the weighted sum of the diagonals of `X`. -/
theorem trace_mulMat_eq (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (s : K⟦X⟧) :
    (mulMat w s * X).trace =
      ∑ a : Fin (w + 1), ∑ b : Fin (w + 1),
        (if (b : ℕ) ≤ a then coeff ((a : ℕ) - b) s * X b a else 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mulMat_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- The sum of the entries of `X` at displacement `v` (`X_{b, b+v}`). -/
def diagSum (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v : ℕ) : K :=
  ∑ a : Fin (w + 1), ∑ b : Fin (w + 1), (if (b : ℕ) + v = a then X b a else 0)

theorem trace_mulMat_diag (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (s : K⟦X⟧) (v : ℕ)
    (hs : ∀ k < v, coeff k s = 0) (hX : ∀ b a : Fin (w + 1), (b : ℕ) + v < a → X b a = 0) :
    (mulMat w s * X).trace = coeff v s * diagSum X v := by
  rw [trace_mulMat_eq, diagSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hba : (b : ℕ) ≤ a
  · rw [if_pos hba]
    rcases lt_trichotomy ((a : ℕ) - b) v with h | h | h
    · rw [hs _ h, zero_mul, if_neg (by omega), mul_zero]
    · rw [h, if_pos (by omega)]
    · rw [hX b a (by omega), mul_zero, if_neg (by omega), mul_zero]
  · rw [if_neg hba, if_neg (by omega), mul_zero]

theorem mulMat_X_pow_mul (k : ℕ) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : Fin (w + 1)) :
    (mulMat w ((PowerSeries.X : K⟦X⟧) ^ k) * Y) a b =
      if h : k ≤ (a : ℕ) then Y ⟨(a : ℕ) - k, by omega⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : k ≤ (a : ℕ)
  · rw [dif_pos h, Finset.sum_eq_single (⟨(a : ℕ) - k, by omega⟩ : Fin (w + 1))]
    · simp only [mulMat_apply, PowerSeries.coeff_X_pow]
      have h1 : (a : ℕ) - k ≤ a := by omega
      have h2 : (a : ℕ) - ((a : ℕ) - k) = k := by omega
      simp [h1, h2]
    · intro j _ hj
      simp only [mulMat_apply, PowerSeries.coeff_X_pow]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by simp only []; omega)) hj
      · simp
      · simp
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [mulMat_apply, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2
    · omega
    · simp
    · simp

theorem trace_quad (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : ℕ) :
    (mulMat w ((PowerSeries.X : K⟦X⟧) ^ a) * X * mulMat w ((PowerSeries.X : K⟦X⟧) ^ b) * X).trace =
      ∑ i : Fin (w + 1), ∑ j : Fin (w + 1),
        (if h : a ≤ (i : ℕ) then X ⟨(i : ℕ) - a, by omega⟩ j else 0) *
          (if h : b ≤ (j : ℕ) then X ⟨(j : ℕ) - b, by omega⟩ i else 0) := by
  have : mulMat w ((PowerSeries.X : K⟦X⟧) ^ a) * X * mulMat w ((PowerSeries.X : K⟦X⟧) ^ b) * X =
      (mulMat w ((PowerSeries.X : K⟦X⟧) ^ a) * X) * (mulMat w ((PowerSeries.X : K⟦X⟧) ^ b) * X) := by
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulMat_X_pow_mul, mulMat_X_pow_mul]

theorem coeff_act (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) (n : ℕ) (hn : n < w + 1) :
    coeff n (act B u) = (B *ᵥ coeffVec w u) ⟨n, hn⟩ := congrFun (coeffVec_act B u) ⟨n, hn⟩

theorem coeff_act_X_pow (B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q n : ℕ) (hq : q < w + 1)
    (hn : n < w + 1) : coeff n (act B ((PowerSeries.X : K⟦X⟧) ^ q)) = B ⟨n, hn⟩ ⟨q, hq⟩ := by
  rw [coeff_act, coeffVec_X_pow q hq, Matrix.mulVec_single_one, Matrix.col_apply]

theorem fapp_zero_of_rows (r : Fin (w + 1) → K) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d p q : ℕ)
    (hq : q < w + 1) (hp : p ≤ d) (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → r k = 0)
    (hrows : ∀ i j : Fin (w + 1), (i : ℕ) ≤ d → X i j = 0) :
    fapp r ((PowerSeries.X : K⟦X⟧) ^ p * act X ((PowerSeries.X : K⟦X⟧) ^ q)) = 0 := by
  rw [fapp_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : d < (k : ℕ)
  · rw [hrz k hk, zero_mul]
  · rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_act_X_pow X q _ hq (by omega), hrows _ _ (by simp only []; omega), mul_zero]
    · rw [mul_zero]

/-- **The disputed diagonal vanishes.** -/
theorem diag_vanish [CharZero K] [IsFormallyReal K] (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (r : Fin (w + 1) → K) (d v : ℕ) (hv : v < d) (hdw : d ≤ w)
    (hDr : ∀ j, D 0 j = r j) (hrd : r ⟨d, by omega⟩ ≠ 0)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → r k = 0)
    (hrows : ∀ i j : Fin (w + 1), (i : ℕ) ≤ d → X i j = 0)
    (hup : ∀ b a : Fin (w + 1), (b : ℕ) + v < a → X b a = 0)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act D u) + mulMat w u * mulMat w (act D x)) * X) -
        fapp r (x * act X u)) :
    ∀ b a : Fin (w + 1), (b : ℕ) + v = a → X b a = 0 := by
  have hdiagd : diagSum X d = 0 := by
    unfold diagSum
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · exact hup b a (by omega)
    · rfl
  have hzeroTr : ∀ s : K⟦X⟧, (∀ k < d, coeff k s = 0) → (mulMat w s * X).trace = 0 := by
    intro s hs
    rw [trace_mulMat_diag X s d hs (fun b a h => hup b a (by omega)), hdiagd, mul_zero]
  have hcoef0 : ∀ q (hq : q < w + 1), coeff 0 (act D ((PowerSeries.X : K⟦X⟧) ^ q)) =
      r ⟨q, hq⟩ := by
    intro q hq
    rw [coeff_act_X_pow D q 0 hq (by omega)]
    exact hDr _
  have hT2 : ∀ q (hq : q < w + 1), (mulMat w ((PowerSeries.X : K⟦X⟧) ^ v *
      act D ((PowerSeries.X : K⟦X⟧) ^ q)) * X).trace = r ⟨q, hq⟩ * diagSum X v := by
    intro q hq
    rw [trace_mulMat_diag X _ v (fun k hk => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)])
      (fun b a h => hup b a h), PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      hcoef0 q hq]
  -- Step 1: the trace of the diagonal at displacement `v` vanishes
  have hdv : diagSum X v = 0 := by
    have e1 := hpolar ((PowerSeries.X : K⟦X⟧) ^ v) ((PowerSeries.X : K⟦X⟧) ^ d)
    rw [Matrix.add_mul, Matrix.trace_add, ← mulMat_mul, ← mulMat_mul,
      hzeroTr _ (fun k hk => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]),
      hT2 d (by omega), fapp_zero_of_rows r X d d v (by omega) le_rfl hrz hrows, trace_quad] at e1
    have hq : ∑ i : Fin (w + 1), ∑ j : Fin (w + 1),
        (if h : v ≤ (i : ℕ) then X ⟨(i : ℕ) - v, by omega⟩ j else 0) *
          (if h : d ≤ (j : ℕ) then X ⟨(j : ℕ) - d, by omega⟩ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : v ≤ (i : ℕ)
      · by_cases h2 : d ≤ (j : ℕ)
        · rw [dif_pos h1, dif_pos h2]
          by_contra hne
          have hn1 : X ⟨(i : ℕ) - v, by omega⟩ j ≠ 0 := fun h => hne (by rw [h, zero_mul])
          have hn2 : X ⟨(j : ℕ) - d, by omega⟩ i ≠ 0 := fun h => hne (by rw [h, mul_zero])
          have a1 : ¬ ((i : ℕ) - v + v < j) := fun h => hn1 (hup _ _ h)
          have a2 : ¬ ((j : ℕ) - d ≤ d) := fun h => hn2 (hrows _ _ h)
          have a3 : ¬ ((j : ℕ) - d + v < i) := fun h => hn2 (hup _ _ h)
          omega
        · rw [dif_neg h2, mul_zero]
      · rw [dif_neg h1, zero_mul]
    rw [hq] at e1
    have : r ⟨d, by omega⟩ * diagSum X v = 0 := by linear_combination -e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hrd
    · exact h
  -- Step 2: the sum of squares on the displacement-`v` diagonal vanishes
  have e2 := hpolar ((PowerSeries.X : K⟦X⟧) ^ v) ((PowerSeries.X : K⟦X⟧) ^ v)
  have hv' : v < w + 1 := by omega
  rw [Matrix.add_mul, Matrix.trace_add, ← mulMat_mul,
    fapp_zero_of_rows r X d v v (by omega) hv.le hrz hrows, trace_quad, hT2 v hv', hdv] at e2
  have hsum : ∑ i : Fin (w + 1), ∑ j : Fin (w + 1),
      (if h : v ≤ (i : ℕ) then X ⟨(i : ℕ) - v, by omega⟩ j else 0) *
        (if h : v ≤ (j : ℕ) then X ⟨(j : ℕ) - v, by omega⟩ i else 0) = 0 := by
    have h2 : (2 : K) * (∑ i : Fin (w + 1), ∑ j : Fin (w + 1),
      (if h : v ≤ (i : ℕ) then X ⟨(i : ℕ) - v, by omega⟩ j else 0) *
        (if h : v ≤ (j : ℕ) then X ⟨(j : ℕ) - v, by omega⟩ i else 0)) = 0 := by
      linear_combination e2
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  set f : Fin (w + 1) → K := fun i => if h : v ≤ (i : ℕ) then X ⟨(i : ℕ) - v, by omega⟩ i else 0
    with hf
  have hdiag : ∑ i : Fin (w + 1), f i * f i = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      by_cases h1 : v ≤ (i : ℕ)
      · by_cases h2 : v ≤ (j : ℕ)
        · rw [dif_pos h1, dif_pos h2]
          by_contra hne
          have hn1 : X ⟨(i : ℕ) - v, by omega⟩ j ≠ 0 := fun h => hne (by rw [h, zero_mul])
          have hn2 : X ⟨(j : ℕ) - v, by omega⟩ i ≠ 0 := fun h => hne (by rw [h, mul_zero])
          have a1 : ¬ ((i : ℕ) - v + v < j) := fun h => hn1 (hup _ _ h)
          have a2 : ¬ ((j : ℕ) - v + v < i) := fun h => hn2 (hup _ _ h)
          exact hji (Fin.ext (by omega))
        · rw [dif_neg h2, mul_zero]
      · rw [dif_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf0 := eq_zero_of_sum_mul_self_eq_zero Finset.univ f hdiag
  intro b a hba
  have := hf0 a (Finset.mem_univ _)
  simp only [hf] at this
  rw [dif_pos (by omega)] at this
  have hb : (⟨(a : ℕ) - v, by omega⟩ : Fin (w + 1)) = b := Fin.ext (by simp only []; omega)
  rwa [hb] at this

/-- **`lem:lower-entry`.**  Suppose `[D, M_{Xx}] u = [D, M_{Xu}] x` (`eq:comm`) and `eq:polar` hold
with `r` the first row of `D`, `r` has last nonzero entry at `d > 0`, `D e_w` has order exactly
`c = w - d`, `X` has zero first row and no upper entries at displacements `≥ d`.  Then `X` is
strictly lower triangular: `X i j = 0` for `i ≤ j`. -/
theorem lem_lower_entry [CharZero K] [IsFormallyReal K]
    (D X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r : Fin (w + 1) → K) (d : ℕ) (hd : 0 < d)
    (hdw : d ≤ w) (hDr : ∀ j, D 0 j = r j) (hrd : r ⟨d, by omega⟩ ≠ 0)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) → r k = 0)
    (hD0 : ∀ i : Fin (w + 1), (i : ℕ) < w - d → D i (Fin.last w) = 0)
    (hD1 : D ⟨w - d, by omega⟩ (Fin.last w) ≠ 0)
    (hX0 : ∀ j, X 0 j = 0)
    (hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → X i j = 0)
    (hcomm : ∀ u x : K⟦X⟧,
      (D * mulMat w (act X x) - mulMat w (act X x) * D) *ᵥ coeffVec w u =
        (D * mulMat w (act X u) - mulMat w (act X u) * D) *ᵥ coeffVec w x)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act D u) + mulMat w u * mulMat w (act D x)) * X) -
        fapp r (x * act X u)) :
    ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → X i j = 0 := by
  obtain ⟨-, hrows⟩ := lower_entry_part1 D X d hdw hD0 hD1 hX0 hXup hcomm
  have key : ∀ m, m ≤ d → ∀ b a : Fin (w + 1), (b : ℕ) + (d - m) ≤ a → X b a = 0 := by
    intro m
    induction m with
    | zero => intro _ b a h; exact hXup b a (by omega)
    | succ m ih =>
      intro hm b a hba
      have hv : d - (m + 1) < d := by omega
      have hup : ∀ b a : Fin (w + 1), (b : ℕ) + (d - (m + 1)) < a → X b a = 0 :=
        fun b a h => ih (by omega) b a (by omega)
      by_cases hlt : (b : ℕ) + (d - (m + 1)) < a
      · exact hup b a hlt
      · exact diag_vanish D X r d (d - (m + 1)) hv hdw hDr hrd hrz hrows hup hpolar b a (by omega)
  intro i j hij
  exact key d le_rfl i j (by omega)

end SkewRestorationClock.Operators
