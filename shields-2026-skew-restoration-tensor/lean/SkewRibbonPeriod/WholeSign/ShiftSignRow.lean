-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/WholeSign/ShiftSignRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/WholeSign/ShiftSignRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/WholeSign/ShiftSignRow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.WholeSign.ShiftSign
import Mathlib.Tactic.NormNum

/-!
# The row replacement is a signed weak determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `lem:shift-sign`, the row clause of `eq:shift-sign`).

See `SkewRibbonPeriod.WholeSign.ShiftSign` for the statement.

**Differs from the paper's route.**  See `SkewRibbonPeriod.WholeSign.ShiftSign`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Matrix

variable {k : ℕ}

/-- The data of a row replacement `X_r ↦ w` of a feasible pair of lists. -/
structure RowShift (X Y : Fin k → ℤ) (r : Fin k) (w : ℤ) : Prop where
  anti_X : StrictAnti X
  anti_Y : StrictAnti Y
  feasible : ∀ i, Y i ≤ X i
  below : w < X r
  fresh : ∀ i, X i ≠ w
  height : ∀ u : ℤ, w ≤ u → u < X r →
    (Finset.univ.filter fun j => u < Y j).card + 1 ≤ (Finset.univ.filter fun i => u < X i).card

theorem RowShift.exists_slide {X Y : Fin k → ℤ} {r : Fin k} {w : ℤ} (h : RowShift X Y r w) :
    ∃ m, r.val + m < k ∧ (∀ (n : ℕ) (hn : n < k), r.val < n → n ≤ r.val + m → w < X ⟨n, hn⟩) ∧
      (∀ (n : ℕ) (hn : n < k), r.val + m < n → X ⟨n, hn⟩ < w) := by
  let P : ℕ → Prop := fun t => ∃ ht : r.val + t < k, w < X ⟨r.val + t, ht⟩
  classical
  have P0 : P 0 := ⟨by simpa using r.isLt, by simpa using h.below⟩
  have hspec := Nat.findGreatest_spec (P := P) (Nat.zero_le k) P0
  set m := Nat.findGreatest P k with hm
  obtain ⟨hmk, hmw⟩ := hspec
  refine ⟨m, hmk, fun n hn h1 h2 => ?_, fun n hn h1 => ?_⟩
  · refine lt_of_lt_of_le hmw (h.anti_X.antitone ?_)
    show (⟨n, hn⟩ : Fin k) ≤ ⟨r.val + m, hmk⟩
    simp [Fin.le_def]; omega
  · by_contra hc
    have hc' : w < X ⟨n, hn⟩ := lt_of_le_of_ne (not_lt.mp hc) (fun e => h.fresh _ e.symm)
    have hP : P (n - r.val) := ⟨by omega, by
      have : r.val + (n - r.val) = n := by omega
      simpa [this] using hc'⟩
    have := Nat.findGreatest_is_greatest (P := P) (n := k) (k := n - r.val)
      (by omega) (by omega)
    exact this hP

section Slide

variable {X Y : Fin k → ℤ} {r : Fin k} {w : ℤ} {m : ℕ}

theorem slide_strictAnti (h : RowShift X Y r w) (hmk : r.val + m < k)
    (hmid : ∀ (n : ℕ) (hn : n < k), r.val < n → n ≤ r.val + m → w < X ⟨n, hn⟩)
    (hlow : ∀ (n : ℕ) (hn : n < k), r.val + m < n → X ⟨n, hn⟩ < w) :
    StrictAnti (slideList X r.val m w) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hX := h.anti_X
  have hr := h.below
  unfold slideList
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 <;>
    first
    | omega
    | (exact hX (by rw [Fin.lt_def]; (try dsimp only); omega))
    | (exact lt_trans hr (hX (by rw [Fin.lt_def]; (try dsimp only); omega)))
    | (exact hmid _ _ (by omega) (by omega))
    | (exact hlow _ _ (by omega))
    | (exact lt_trans (hlow _ _ (by omega)) (hmid _ _ (by omega) (by omega)))
    | skip

theorem slide_feasible (h : RowShift X Y r w) (hmk : r.val + m < k)
    (hmid : ∀ (n : ℕ) (hn : n < k), r.val < n → n ≤ r.val + m → w < X ⟨n, hn⟩)
    (hlow : ∀ (n : ℕ) (hn : n < k), r.val + m < n → X ⟨n, hn⟩ < w) :
    ∀ i, Y i ≤ slideList X r.val m w i := by
  intro i
  unfold slideList
  split_ifs with h1 h2 h3
  · exact h.feasible i
  · by_contra hc
    push Not at hc
    have hu := h.height (X ⟨i.val + 1, h3⟩)
      (le_of_lt (hmid _ h3 (by omega) (by omega)))
      (h.anti_X (show r < (⟨i.val + 1, h3⟩ : Fin k) by rw [Fin.lt_def]; (try dsimp only); omega))
    have a := card_gt_ge Y h.anti_Y i (X ⟨i.val + 1, h3⟩) hc
    have b := card_gt_le X (X ⟨i.val + 1, h3⟩) (i.val + 1) (fun j hj =>
      h.anti_X.antitone (show (⟨i.val + 1, h3⟩ : Fin k) ≤ j by rw [Fin.le_def]; (try dsimp only); omega))
    omega
  · omega
  · by_contra hc
    push Not at hc
    have hu := h.height w le_rfl h.below
    have a := card_gt_ge Y h.anti_Y i w hc
    have b := card_gt_le X w (r.val + m + 1) (fun j hj =>
      le_of_lt (hlow j.val j.isLt (by omega)))
    omega

/-- The slid list is a feasible strictly decreasing list. -/
theorem slide_data (h : RowShift X Y r w) (hmk : r.val + m < k)
    (hmid : ∀ (n : ℕ) (hn : n < k), r.val < n → n ≤ r.val + m → w < X ⟨n, hn⟩)
    (hlow : ∀ (n : ℕ) (hn : n < k), r.val + m < n → X ⟨n, hn⟩ < w) :
    StrictAnti (slideList X r.val m w) ∧ ∀ i, Y i ≤ slideList X r.val m w i :=
  ⟨slide_strictAnti h hmk hmid hlow, slide_feasible h hmk hmid hlow⟩

theorem card_lt_split (Y : Fin k → ℤ) {w x : ℤ} (hwx : w < x) :
    (Finset.univ.filter fun j => Y j < x).card
      = (Finset.univ.filter fun j => Y j < w).card
        + (Finset.univ.filter fun j => w ≤ Y j ∧ Y j < x).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : Y j < w
  · have : ¬ (w ≤ Y j ∧ Y j < x) := fun h => absurd h.1 (not_le.mpr h1)
    simp [h1, this, lt_trans h1 hwx]
  · by_cases h2 : Y j < x
    · simp [h1, h2, not_lt.mp h1]
    · simp [h1, h2]

theorem RowShift.core {X Y : Fin k → ℤ} {r : Fin k} {w : ℤ} (h : RowShift X Y r w) :
    ∃ (m : ℕ) (X' : Fin k → ℤ), StrictAnti X' ∧ (∀ i, Y i ≤ X' i) ∧
      (Matrix.updateRow (jtMatrix X Y) r (fun c => hh (w - Y c))).det
        = (-1) ^ m * (jtMatrix X' Y).det ∧
      etaSum X' Y + (Finset.univ.filter fun j => w ≤ Y j ∧ Y j < X r).card = etaSum X Y ∧
      m = (Finset.univ.filter fun i => w < X i ∧ X i < X r).card := by
  obtain ⟨m, hmk, hmid, hlow⟩ := h.exists_slide
  obtain ⟨hA, hF⟩ := slide_data h hmk hmid hlow
  refine ⟨m, slideList X r.val m w, hA, hF, ?_, ?_, ?_⟩
  · have : jtMatrix (slideList X r.val 0 w) Y
        = Matrix.updateRow (jtMatrix X Y) r (fun c => hh (w - Y c)) := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.updateRow_apply]
      by_cases hi : i = r
      · simp [jtMatrix, hi, slideList_zero]
      · simp [jtMatrix, hi, slideList_zero]
    rw [← this, det_jtMatrix_slide X Y r.val m w hmk, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  · have h0 : slideList X r.val 0 w = slideList X r.val 0 w := rfl
    have e1 := etaSum_add_upperPairs (slideList X r.val m w) Y h.anti_Y hF
    have e2 := etaSum_add_upperPairs X Y h.anti_Y h.feasible
    have e3 := pairCount_slide X Y r.val m w hmk
    have e4 := pairCount_replace X Y r w
    have e5 := card_lt_split Y h.below
    omega
  · -- the number of labels strictly between `w` and `X r`
    have hset : (Finset.univ.filter fun i => w < X i ∧ X i < X r).image Fin.val
        = Finset.Ioc r.val (r.val + m) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
      constructor
      · rintro ⟨i, ⟨hw, hx⟩, rfl⟩
        have hri : r.val < i.val := by
          by_contra hc
          have : i ≤ r := by rw [Fin.le_def]; omega
          exact absurd (h.anti_X.antitone this) (not_le.mpr hx)
        refine ⟨hri, ?_⟩
        by_contra hc
        exact absurd (hlow i.val i.isLt (by omega)) (not_lt.mpr hw.le)
      · rintro ⟨h1, h2⟩
        have hn : n < k := by omega
        refine ⟨⟨n, hn⟩, ⟨hmid n hn h1 h2, ?_⟩, rfl⟩
        exact h.anti_X (show r < (⟨n, hn⟩ : Fin k) by rw [Fin.lt_def]; exact h1)
    have := congrArg Finset.card hset
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ioc] at this
    omega

open MvPolynomial in
/-- `lem:shift-sign`, row clause: for any finite family of row replacements one specialization of
the generators to negative reals makes every replaced determinant nonzero with the sign
`(-1)^{η(X,Y) + m + #(Y ∩ [w, X_r))}`, `m = #(X ∩ (w, X_r))`. -/
theorem rowShift_sign_simultaneous {ι : Type*} [Finite ι] (n : ι → ℕ) (X Y : (a : ι) → Fin (n a) → ℤ)
    (r : (a : ι) → Fin (n a)) (w : ι → ℤ) (h : ∀ a, RowShift (X a) (Y a) (r a) (w a)) :
    ∃ g : ℕ+ → ℝ, (∀ j, g j < 0) ∧ ∀ a,
      aeval g (Matrix.updateRow (jtMatrix (X a) (Y a)) (r a) (fun c => hh (w a - Y a c))).det ≠ 0 ∧
      0 < (-1 : ℝ) ^ (etaSum (X a) (Y a)
          + (Finset.univ.filter fun i => w a < X a i ∧ X a i < X a (r a)).card
          + (Finset.univ.filter fun j => w a ≤ Y a j ∧ Y a j < X a (r a)).card) *
        aeval g (Matrix.updateRow (jtMatrix (X a) (Y a)) (r a) (fun c => hh (w a - Y a c))).det := by
  choose m X' hA hF hdet heta hm using fun a => (h a).core
  obtain ⟨g, hg, hs⟩ := weak_sign_simultaneous n X' Y (fun a => hA a) (fun a => (h a).anti_Y)
    (fun a => hF a)
  refine ⟨g, hg, fun a => ?_⟩
  obtain ⟨hne, hpos⟩ := hs a
  have e : aeval g (Matrix.updateRow (jtMatrix (X a) (Y a)) (r a) (fun c => hh (w a - Y a c))).det
      = (-1) ^ m a * aeval g (jtMatrix (X' a) (Y a)).det := by
    rw [hdet a]; simp only [map_mul, map_pow, map_neg, map_one]
  rw [e]
  refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hne, ?_⟩
  have hexp : etaSum (X a) (Y a) + (Finset.univ.filter fun i => w a < X a i ∧ X a i < X a (r a)).card
      + (Finset.univ.filter fun j => w a ≤ Y a j ∧ Y a j < X a (r a)).card
      = etaSum (X' a) (Y a) + m a + 2 * (Finset.univ.filter fun j => w a ≤ Y a j ∧
          Y a j < X a (r a)).card := by
    rw [← hm a]; have := heta a; omega
  rw [hexp, pow_add, pow_add, pow_mul]
  have : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  rw [this, one_pow, mul_one]
  calc (0 : ℝ) < (-1) ^ etaSum (X' a) (Y a) * aeval g (jtMatrix (X' a) (Y a)).det := hpos
    _ = (-1) ^ etaSum (X' a) (Y a) * (-1) ^ m a * ((-1) ^ m a * aeval g (jtMatrix (X' a) (Y a)).det) *
        1 := by
      rw [mul_one]
      have : ((-1 : ℝ) ^ m a) * (-1) ^ m a = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc _ = (-1) ^ etaSum (X' a) (Y a) * (((-1 : ℝ) ^ m a * (-1) ^ m a) *
            aeval g (jtMatrix (X' a) (Y a)).det) := by rw [this, one_mul]
        _ = _ := by ring
    _ = _ := by rw [mul_one]

end Slide

end SkewRibbonPeriod
