/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Layered
import SkewExistenceAyb.Boundary.PairedInput
import SkewExistenceAyb.Grids.Doubled

/-!
# Heights by blocks, and the two tests used by the shortenings

* `heightTo_full`, `heightTo_short`: the height increment over one block of a family.
* `false_of_full_one`: the reciprocal test, a full list `1 … 1 0` cannot occur on both words.
* `two_le_sum_indicator`: the full lists have at least two descents in total.
-/

open private sig_eq_zero exists_coord from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {C D E : Diagram}

/-! ### Heights by blocks -/

/-- The height before position `n`. -/
def heightTo (C : Diagram) (n : ℕ) : ℤ := ∑ i ∈ range n, (wordY C i - wordX C i)

theorem heightTo_succ_eq (C : Diagram) (n : ℕ) :
    heightTo C (n + 1) = wordHeight (wordX C) (wordY C) n := rfl

theorem heightTo_pos (hC : IsConnectedSkew C) {n : ℕ} (n0 : 0 < n) (h : n ≤ span C) :
    0 < heightTo C n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  exact (closedWord_wordX_wordY hC).height_pos j (by omega)

theorem heightTo_end (hC : IsConnectedSkew C) : heightTo C (span C + 1) = 0 :=
  (closedWord_wordX_wordY hC).height_span

/-- The height increment of `n` consecutive residues, by slots. -/
theorem heightTo_block (C : Diagram) (p t a n : ℕ) :
    heightTo C (p * t + a + n) = heightTo C (p * t + a)
      + ∑ x ∈ ({.X, .Y} : Finset Label) ×ˢ Ico a (a + n), bit C x.1 (p * t + x.2) - n := by
  unfold heightTo
  rw [sum_range_add, sum_product_right, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    show (n : ℤ) = ∑ _k ∈ range n, (1 : ℤ) by simp, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sum_pair (by decide), ← add_assoc]
  simp only [bit, SkewRestorationClock.Words.support]
  ring

/-- The full slots at pitch `p` and width `w`. -/
def fullSlots (w : ℕ) : Finset (Label × ℕ) := ({.X, .Y} : Finset Label) ×ˢ range (w + 1)

/-- The short slots. -/
def shortSlots (p w : ℕ) : Finset (Label × ℕ) := ({.X, .Y} : Finset Label) ×ˢ Ico (w + 1) p

theorem mem_fullSlots {w : ℕ} {x : Label × ℕ} : x ∈ fullSlots w ↔ x.2 ≤ w := by
  obtain ⟨l, r⟩ := x
  cases l <;> simp [fullSlots]

theorem mem_shortSlots {p w : ℕ} {x : Label × ℕ} : x ∈ shortSlots p w ↔ w < x.2 ∧ x.2 < p := by
  obtain ⟨l, r⟩ := x
  cases l <;> simp [shortSlots]

theorem heightTo_full (C : Diagram) (p w t : ℕ) :
    heightTo C (p * t + (w + 1))
      = heightTo C (p * t) + ∑ x ∈ fullSlots w, bit C x.1 (p * t + x.2) - (w + 1) := by
  have h := heightTo_block C p t 0 (w + 1)
  simp only [add_zero, zero_add, ← range_eq_Ico] at h
  exact_mod_cast h

theorem heightTo_short (C : Diagram) {p w : ℕ} (hw : w < p) (t : ℕ) :
    heightTo C (p * (t + 1))
      = heightTo C (p * t + (w + 1)) + ∑ x ∈ shortSlots p w, bit C x.1 (p * t + x.2)
        - (p - 1 - w) := by
  have h := heightTo_block C p t (w + 1) (p - 1 - w)
  have e : p * t + (w + 1) + (p - 1 - w) = p * (t + 1) := by rw [mul_add, mul_one]; omega
  rw [e, show w + 1 + (p - 1 - w) = p by omega] at h
  rw [h, shortSlots, Nat.cast_sub (by omega : w ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  ring

theorem bit_binary (hC : IsConnectedSkew C) (l : Label) {k : ℕ} (hk : k ≤ span C) :
    bit C l k = 0 ∨ bit C l k = 1 := by
  have := (closedWord_wordX_wordY hC).binary_le hk
  cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega

/-! ### Transport criterion for the reciprocal test -/

/-- A full slot cannot be `1 … 1 0` on both words of a nonliteral gridded pair. -/
theorem false_of_full_one (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (hne : ¬IsTranslate D E) {p : ℕ} (p0 : 0 < p)
    (hgrid : ∀ j ≤ span D, ¬p ∣ j → coeff j (ratio hD hE) = 0) (M0 : 0 < span D / p)
    {Q : Label × ℕ} (hQ : Q.2 ≤ span D % p)
    (oneD : ∀ t < span D / p, bit D Q.1 (p * t + Q.2) = 1)
    (oneE : ∀ t < span D / p, bit E Q.1 (p * t + Q.2) = 1)
    (lastD : bit D Q.1 (p * (span D / p) + Q.2) = 0)
    (lastE : bit E Q.1 (p * (span D / p) + Q.2) = 0) : False := by
  set m := span D with hm
  set M := m / p with hM
  set w := m % p with hw
  have dec : p * M + w = m := Nat.div_add_mod _ _
  have wp : w < p := Nat.mod_lt _ p0
  have sE : span E = m := (coequal_invariants hD hE co).1.symm
  have hD' := isConnectedSkew_rotate hD
  have hE' := isConnectedSkew_rotate hE
  have sD' : span (rotate D) = m := span_rotate
  have sE' : span (rotate E) = m := span_rotate.trans sE
  set r' := w - Q.2 with hr'
  set l' := Q.1.swap with hl'
  have pM : p ≤ p * M := Nat.le_mul_of_pos_right p M0
  -- the turned slot has only its head
  have pos : ∀ t ≤ M, p * t + r' ≤ m ∧ m - (p * t + r') = p * (M - t) + Q.2 := by
    intro t ht
    have h1 : p * (M - t) + p * t = p * M := by rw [← mul_add, Nat.sub_add_cancel ht]
    omega
  have turned : ∀ (F : Diagram) (hF : IsConnectedSkew F), span F = m →
      (∀ t < M, bit F Q.1 (p * t + Q.2) = 1) → bit F Q.1 (p * M + Q.2) = 0 →
      ∀ t ≤ M, bit (rotate F) l' (p * t + r') = if t = 0 then 1 else 0 := by
    intro F hF sF one last t ht
    obtain ⟨le, e⟩ := pos t ht
    rw [bit_rotate hF (sF.symm ▸ le), sF, e, show l'.swap = Q.1 by rw [hl']; cases Q.1 <;> rfl]
    split_ifs with c
    · rw [c, Nat.sub_zero, last, sub_zero]
    · rw [one _ (by omega), sub_self]
  have bD := turned D hD rfl oneD lastD
  have bE := turned E hE sE oneE lastE
  -- the two signals of the turned words
  have transport : ∀ j ≤ m,
      coeff j (ratio hD hE * mk (sig hE' l')) = sig hD' l' j := by
    have U : ∀ j ≤ m, coeff j (ratio hD hE * mk (uA hE')) = uA hD' j := by
      have key : ∀ j ≤ m, coeff j (ratio hD hE) = coeff j (mk (uA hD') * (mk (uA hE'))⁻¹) :=
        fun j hj => paired_ratio hD hE co (hm ▸ hj)
      intro j hj
      have h1 : (mk (uA hE'))⁻¹ * mk (uA hE') = 1 := PowerSeries.inv_mul_cancel _ (by
        rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
      have : coeff j (ratio hD hE * mk (uA hE'))
          = coeff j (mk (uA hD') * (mk (uA hE'))⁻¹ * mk (uA hE')) := by
        rw [coeff_mul, coeff_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        rw [key x.1 (by omega)]
      rw [this, mul_assoc, h1, mul_one, coeff_mk]
    intro j hj
    cases l'
    swap
    · exact U j hj
    change coeff j (ratio hD hE * mk (vA hE')) = vA hD' j
    rw [← coeff_mk j (vA hD'), mk_vA, mk_vA, mul_left_comm, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [U x.2 (by omega)]
    simp only [coeff_mk]
  -- the signals at the positions of the slot
  have low : ∀ (F : Diagram) (hF : IsConnectedSkew F), span F = m → ∀ k < m, bit F l' k = 0 →
      sig hF l' k = 0 := fun F hF sF k hk h => sig_eq_zero hF (sF.symm ▸ hk) h
  have head : sig hE' l' r' ≠ 0 := by
    have b := bE 0 (Nat.zero_le _)
    rw [mul_zero, zero_add, ite_eq_left rfl] at b
    rcases Nat.eq_zero_or_pos r' with h | h
    · rw [h]
      have : sig hE' l' 0 = 1 := by
        cases l'
        exacts [vA_zero hE', uA_zero hE']
      rw [this]
      exact one_ne_zero
    obtain ⟨c, hc, -⟩ := exists_coord hE' (l := l') (k := r') h (by omega) b
    exact hc ▸ (coords_algebraicIndependent hE').ne_zero c
  have zero : ∀ t ≤ M, 0 < t → coeff (p * t) (ratio hD hE) = 0 := by
    intro t tM t0
    obtain ⟨le, -⟩ := pos t tM
    have tp : p ≤ p * t := Nat.le_mul_of_pos_right p t0
    have h := transport (p * t + r') le
    -- the two signals agree at this position
    have agree : sig hD' l' (p * t + r') = sig hE' l' (p * t + r') := by
      rcases le.lt_or_eq with c | c
      · rw [low _ hD' sD' _ c (by rw [bD t tM, ite_eq_right t0.ne']),
          low _ hE' sE' _ c (by rw [bE t tM, ite_eq_right t0.ne'])]
      · have co' : cellSchur (rotate D) = cellSchur (rotate E) := by
          rw [cellSchur_rotate, cellSchur_rotate, co]
        rw [c]
        cases l'
        · change vA hD' m = vA hE' m
          have a := vA_span hD'
          have b := vA_span hE'
          rw [sD'] at a
          rw [sE'] at b
          rw [a, b]
          have hL : lastLetter hE' = lastLetter hD' := Subtype.ext (sE'.trans sD'.symm)
          simp only [chi, hL, co']
        · change uA hD' m = uA hE' m
          rw [uA_of_le hD' (by omega), uA_of_le hE' (by omega)]
    rw [agree, coeff_mul] at h
    have two : ∑ x ∈ antidiagonal (p * t + r'),
        coeff x.1 (ratio hD hE) * coeff x.2 (mk (sig hE' l'))
        = sig hE' l' (p * t + r') + coeff (p * t) (ratio hD hE) * sig hE' l' r' := by
      rw [sum_eq_add (0, p * t + r') (p * t, r')]
      · rw [constantCoeff_ratio, one_mul, coeff_mk, coeff_mk]
      · intro c
        have := (Prod.mk.inj c).1
        omega
      · intro x hx hx'
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        by_cases g : p ∣ x.1
        swap
        · rw [hgrid x.1 (by omega) g, zero_mul]
        obtain ⟨n, hn⟩ := g
        have nt : n ≤ t := by
          by_contra c
          have := Nat.mul_le_mul_left p (show t + 1 ≤ n by omega)
          rw [mul_add, mul_one] at this
          omega
        have n0 : n ≠ 0 := fun c => hx'.1 (Prod.ext (by simp [hn, c])
          (by simp only []; rw [c, mul_zero] at hn; omega))
        have nt' : n ≠ t := fun c => hx'.2 (Prod.ext (by simp [hn, c])
          (by simp only []; rw [c] at hn; omega))
        have sub : p * (t - n) + p * n = p * t := by rw [← mul_add, Nat.sub_add_cancel nt]
        have e : x.2 = p * (t - n) + r' := by omega
        have np : p ≤ p * n := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero n0)
        have b := bE (t - n) (by omega)
        rw [ite_eq_right (by omega : t - n ≠ 0)] at b
        rw [coeff_mk, e, low _ hE' sE' _ (by omega) b, mul_zero]
      · intro c
        exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) c
      · intro c
        exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) c
    rw [two, add_eq_left] at h
    exact (mul_eq_zero.1 h).resolve_right head
  obtain ⟨j, j0, jm, hj, -⟩ := exists_first_coeff_ratio hD hE co hne
  have pj : p ∣ j := by
    by_contra c
    exact hj (hgrid j (by omega) c)
  obtain ⟨n, rfl⟩ := pj
  have nM : n ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le p0, mul_comm]
    omega
  exact hj (zero n nM (Nat.pos_of_mul_pos_left j0))

/-! ### The indicator of the full family -/

/-- The sum over the full slots of the first bit minus the last one. -/
theorem sum_indicator (hC : IsConnectedSkew C) (p : ℕ) :
    ∑ x ∈ fullSlots (span C % p),
        (bit C x.1 x.2 - bit C x.1 (p * (span C / p) + x.2))
      = heightTo C (span C % p + 1) + heightTo C (p * (span C / p)) := by
  have dec : p * (span C / p) + span C % p = span C := Nat.div_add_mod _ _
  have a := heightTo_full C p (span C % p) 0
  have b := heightTo_full C p (span C % p) (span C / p)
  rw [show p * (span C / p) + (span C % p + 1) = span C + 1 by omega, heightTo_end hC] at b
  simp only [mul_zero, zero_add] at a
  rw [sum_sub_distrib, a, show heightTo C 0 = 0 from rfl]
  linarith

theorem two_le_sum_indicator (hC : IsConnectedSkew C) {p : ℕ} (p0 : 0 < p) (M0 : 0 < span C / p) :
    2 ≤ ∑ x ∈ fullSlots (span C % p),
        (bit C x.1 x.2 - bit C x.1 (p * (span C / p) + x.2)) := by
  have dec : p * (span C / p) + span C % p = span C := Nat.div_add_mod _ _
  have pM : p ≤ p * (span C / p) := Nat.le_mul_of_pos_right p M0
  have wp : span C % p < p := Nat.mod_lt _ p0
  rw [sum_indicator hC p]
  have a := heightTo_pos hC (n := span C % p + 1) (by omega) (by omega)
  have b := heightTo_pos hC (n := p * (span C / p)) (by omega) (by omega)
  omega

end SkewExistenceAyb.Grids
