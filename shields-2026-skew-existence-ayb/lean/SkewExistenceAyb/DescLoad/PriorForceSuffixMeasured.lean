/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceSuffixSlope
import SkewExistenceAyb.DescLoad.Load

/-! # Measured continued caps on the actual suffix

The retained measured column and its physical ending give the entire continued
line. The first-coefficient last-letter argument then forces a common physical
suffix, without assuming a rational slope or equality of the low strip. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff X)
open SkewExistenceAyb.ClosingColumn SkewExistenceAyb.Coefficient

variable {A P : Diagram} {N G C n M L : ℕ}

/-- A real initial cut gives the same prefix excess when the mask is embedded
in a longer capped window. -/
theorem initial_cut_embedded_excess (hP : IsConnectedSkew P) {r L : ℕ}
    (cut : IsCut P r) (rL : r ≤ L) :
    ((gapS P 0 L).filter fun x => x.val < r + 1).card =
      ((gapP P 0 L).filter fun x => x.val < r + 1).card + 1 := by
  have count (T : Finset ℕ) :
      ((univ.filter fun x : Fin (L + 1) => 0 + x.val ∈ T).filter fun x => x.val < r + 1).card =
        (univ.filter fun x : Fin (r + 1) => 0 + x.val ∈ T).card := by
    refine card_bij (fun x hx => ⟨x.val, by have := (mem_filter.1 hx).2; omega⟩)
      (fun x hx => ?_) (fun a _ b _ e => Fin.ext (by simpa using congrArg Fin.val e))
      (fun y hy => ?_)
    · have h := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h.1).2⟩
    · refine ⟨⟨y.val, by have := y.isLt; omega⟩, ?_, rfl⟩
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, y.isLt⟩
  have total := (initial_window hP cut).2.2
  change ((univ.filter fun x : Fin (L + 1) => 0 + x.val ∈ boundaryY P).filter
      fun x => x.val < r + 1).card =
    ((univ.filter fun x : Fin (L + 1) => 0 + x.val ∈ boundaryX P).filter
      fun x => x.val < r + 1).card + 1
  rw [count, count]
  exact total

/-- Agreement of the two actual initial masks through a common cut is literal
agreement of both binary boundary words through that cut. -/
theorem initial_mask_prefix_gives_words (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    {r L : ℕ} (rL : r ≤ L) (cutA : IsCut A r) (cutP : IsCut P r)
    (labels : ∀ x : Fin (L + 1), x.val < r + 1 →
      (x ∈ gapS P 0 L ↔ x ∈ gapS A 0 L) ∧ (x ∈ gapP P 0 L ↔ x ∈ gapP A 0 L)) :
    ∀ t ≤ r, wordX P t = wordX A t ∧ wordY P t = wordY A t := by
  intro t ht
  have eq := labels ⟨t, by omega⟩ (by change t < r + 1; omega)
  have pspan : t < span P + 1 := by have := cutP.1; omega
  have aspan : t < span A + 1 := by have := cutA.1; omega
  have ex : wordX P t = 1 ↔ wordX A t = 1 := by
    have e := eq.2
    simp only [gapP, mem_filter, mem_univ, true_and, zero_add, boundaryX, mem_range,
      pspan, aspan] at e
    exact e
  have ey : wordY P t = 1 ↔ wordY A t = 1 := by
    have e := eq.1
    simp only [gapS, mem_filter, mem_univ, true_and, zero_add, boundaryY, mem_range,
      pspan, aspan] at e
    exact e
  have bp := (closedWord_wordX_wordY hP).binary_le (show t ≤ span P by omega)
  have ba := (closedWord_wordX_wordY hA).binary_le (show t ≤ span A by omega)
  constructor
  · rcases bp.1 with p | p <;> rcases ba.1 with a | a <;> simp_all
  · rcases bp.2 with p | p <;> rcases ba.2 with a | a <;> simp_all

/-- The first coefficient of a two-term physical cap line is its actual nonzero
measured ratio; no division is made before nonvanishing is checked. -/
theorem measured_two_term_first_discrepancy (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) (col : Fin (C + 1)) {a b d : ℕ}
    (leadA : columnDifference hA hN G C col a ≠ 0)
    (leadB : columnDifference hA hN G C col b ≠ 0)
    (line : X ^ (d + 1) ∣ uS hP - uS hA *
      (1 + PowerSeries.C (columnDifference hA hN G C col a /
        columnDifference hA hN G C col b) * X ^ d)) :
    (∀ t < d, coeff t (uS hP) = coeff t (uS hA)) ∧
    coeff d (uS hP) - coeff d (uS hA) =
      columnDifference hA hN G C col a / columnDifference hA hN G C col b ∧
    coeff d (uS hP) ≠ coeff d (uS hA) := by
  let γ := columnDifference hA hN G C col a / columnDifference hA hN G C col b
  have γ0 : γ ≠ 0 := div_ne_zero leadA leadB
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have shift : uS hA * (1 + PowerSeries.C γ * X ^ d) =
      uS hA + PowerSeries.C γ * (X ^ d * uS hA) := by ring
  have formula : ∀ t ≤ d, coeff t (uS hP) =
      coeff t (uS hA) + γ * if d ≤ t then coeff (t - d) (uS hA) else 0 := by
    intro t ht
    have e := PowerSeries.X_pow_dvd_iff.1 line t (by omega)
    change coeff t (uS hP - uS hA * (1 + PowerSeries.C γ * X ^ d)) = 0 at e
    rw [shift, map_sub, sub_eq_zero, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul'] at e
    exact e
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [formula t (by omega), ite_eq_right (by omega), mul_zero, add_zero]
  · rw [formula d le_rfl, ite_eq_left le_rfl, Nat.sub_self, u0, mul_one, add_sub_cancel_left]
  · intro eq
    have h := formula d le_rfl
    rw [eq, ite_eq_left le_rfl, Nat.sub_self, u0, mul_one] at h
    exact γ0 (add_eq_left.mp h.symm)

/-- A real two-level ending and its capped input produce the first nonliteral
coefficient directly from the actual measured column. -/
theorem two_level_ending_cap_discrepancy (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) (col : Fin (C + 1)) {R : ℕ}
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (capRead : X ^ (R + 1) ∣ uS hP - E.V) :
    (∀ t < R, coeff t (uS hP) = coeff t (uS hA)) ∧
    coeff R (uS hP) - coeff R (uS hA) =
      columnDifference hA hN G C col col.val /
        columnDifference hA hN G C col (col.val - R) ∧
    coeff R (uS hP) ≠ coeff R (uS hA) := by
  let γ := columnDifference hA hN G C col col.val /
    columnDifference hA hN G C col (col.val - R)
  have sums : (∑ h ∈ Icc 0 1, PowerSeries.C
      (columnDifference hA hN G C col (col.val - (if h = 0 then 0 else R)) /
        columnDifference hA hN G C col (col.val - R)) *
          X ^ (R - (if h = 0 then 0 else R))) = 1 + PowerSeries.C γ * X ^ R := by
    rw [sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    simp [γ, lead₁, add_comm]
  have e := E.line
  change X ^ (R + 1) ∣ E.V - uS hA * (∑ h ∈ Icc 0 1, PowerSeries.C
      (columnDifference hA hN G C col (col.val - (if h = 0 then 0 else R)) /
        columnDifference hA hN G C col (col.val - R)) *
          X ^ (R - (if h = 0 then 0 else R))) at e
  rw [sums] at e
  have line : X ^ (R + 1) ∣ uS hP - uS hA * (1 + PowerSeries.C γ * X ^ R) := by
    have z := dvd_add capRead e
    convert z using 1; ring
  exact measured_two_term_first_discrepancy hA hN hP col lead₀ lead₁ line

/-- If the two physical capped words have the same span, the nonzero measured
two-level line produces an actual first-discrepancy cut and primitive coefficient,
not merely a formal nonzero scalar. -/
theorem two_level_ending_produces_first_cut (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) {H : ℕ} (spanA : span A = H) (spanP : span P = H)
    (col : Fin (C + 1)) {R : ℕ}
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (capRead : X ^ (R + 1) ∣ uS hP - E.V) :
    1 ≤ R ∧ R < H ∧ IsCut A (R - 1) ∧
      (∀ t < R, wordX P t = wordX A t ∧ wordY P t = wordY A t) ∧
      GaussUnit (uA hP R - uA hA R) ∧
      uA hP R - uA hA R = columnDifference hA hN G C col col.val /
        columnDifference hA hN G C col (col.val - R) := by
  obtain ⟨low, value, unequal⟩ :=
    two_level_ending_cap_discrepancy hA hN hP col lead₀ lead₁ E capRead
  simp only [uS, PowerSeries.coeff_mk] at low value unequal
  have ntrans : ¬ IsTranslate A P := by
    intro tr
    have w : uA hA = uA hP := uA_congr hA hP (spanA.trans spanP.symm)
      (fun k hk => words_of_isTranslate hA tr hk)
    exact unequal (congrFun w R).symm
  obtain ⟨l, l1, lH, cut, words, before, _, primitive⟩ :=
    first_coefficient hA hP spanA spanP ntrans
  have eq : l = R := by
    rcases lt_trichotomy l R with lt | eq | gt
    · have z : uA hP l - uA hA l = 0 := by rw [low l lt, sub_self]
      exact (primitive.ne_zero z).elim
    · exact eq
    · exact (unequal (before R gt).symm).elim
  subst l
  exact ⟨l1, lH, cut, words, primitive, value⟩

/-- An actual continued measured line and a cap read through the ending cut
identify that cap with the `Ending.V` input through the same cut. -/
theorem continued_cap_read_identifies_ending (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    {j i : ℕ} (rem : ℕ → ℕ) (c : ℕ → HField) (E : Ending (uS hA) c rem j i)
    (v : PowerSeries HField)
    (capRead : X ^ (rem i + 1) ∣ uS hP - v)
    (continued : X ^ (rem i + 1) ∣ v -
      uS hA * ∑ h ∈ Icc j i, PowerSeries.C (c h / c i) * X ^ (rem i - rem h)) :
    X ^ (rem i + 1) ∣ uS hP - E.V := by
  have e := dvd_add capRead (dvd_sub continued E.line)
  convert e using 1; ring

/-- The second fitted cap's measured ending provides the nonzero companion input
needed by the two-term physical column sum. -/
theorem two_level_cap_companion_ne (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) (col : Fin (C + 1)) {R : ℕ}
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (capRead : X ^ (R + 1) ∣ uS hP - E.V) :
    uA hP R - uA hA R ≠ 0 := by
  have ne := (two_level_ending_cap_discrepancy hA hN hP col lead₀ lead₁ E capRead).2.2
  simpa only [uS, PowerSeries.coeff_mk, sub_ne_zero] using ne

/-- A nonliteral two-level ending cannot be identified with a cap whose actual
initial word agrees with the reference through the same real cut. -/
theorem nonliteral_cap_cannot_match_through_cut (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) (col : Fin (C + 1)) {R L : ℕ} (rL : R ≤ L)
    (cutA : IsCut A R) (cutP : IsCut P R)
    (labels : ∀ x : Fin (L + 1), x.val < R + 1 →
      (x ∈ gapS P 0 L ↔ x ∈ gapS A 0 L) ∧ (x ∈ gapP P 0 L ↔ x ∈ gapP A 0 L))
    (lead₀ : columnDifference hA hN G C col col.val ≠ 0)
    (lead₁ : columnDifference hA hN G C col (col.val - R) ≠ 0)
    (E : Ending (uS hA)
      (fun i => columnDifference hA hN G C col (col.val - (if i = 0 then 0 else R)))
      (fun i => if i = 0 then 0 else R) 0 1)
    (capRead : X ^ (R + 1) ∣ uS hP - E.V) : False := by
  have words := initial_mask_prefix_gives_words hA hP rL cutA cutP labels
  have eq := inputs_eq_of_words hA hP cutA cutP words R le_rfl
  have unequal := (two_level_ending_cap_discrepancy hA hN hP col lead₀ lead₁ E capRead).2.2
  apply unequal
  simpa only [uS, PowerSeries.coeff_mk] using eq.symm

/-- The actual admissible column sum with exactly two retained terms yields the
weighted equation between the physical suffix input difference and a separately
read opposite-orientation companion. All other fitted summands are explicitly
accounted for by `quiet`; no low-strip entry is discarded. -/
theorem measured_slope_of_two_term_column_sum {B c e K p q a b : ℕ}
    (Q : ℕ → ZMod B → HField) (weights : ℕ → HField)
    (H : ColumnSumVanishes B c e K Q weights) (h : ℤ)
    (h₁ : 1 ≤ (e : ℤ) + h) (h₂ : (e : ℤ) + h ≤ B)
    (h₃ : 0 < (K : ℤ) + h) (h₄ : (K : ℤ) + h < B + ((c : ℤ) - e))
    (h₅ : ¬(B : ℤ) ∣ (K : ℤ) + h) (h₆ : (e : ℤ) + h ≠ c)
    (p0 : 0 < p) (pK : p ≤ K) (q0 : 0 < q) (qK : q ≤ K) (pq : p ≠ q)
    (quiet : ∀ y ∈ Ioc 0 K, y ≠ p → y ≠ q →
      weights y * (Q (K - y) ((h : ZMod B) + y) - Q (K - y) (h : ZMod B)) = 0)
    (lam : HField) (lam0 : lam ≠ 0) (a0 : 0 < a) (b0 : 0 < b) (unequal : a ≠ b)
    (weightP : weights p = lam * (a : HField)) (weightQ : weights q = lam * (b : HField))
    (y₀ yS : PowerSeries HField) {P Q' : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q')
    {l : ℕ} (companion0 : uA hQ l - uA hP l ≠ 0)
    (readP : Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B) =
      coeff 0 y₀ - coeff 0 yS)
    (readQ : Q (K - q) ((h : ZMod B) + q) - Q (K - q) (h : ZMod B) =
      -(uA hQ l - uA hP l)) :
    uA hQ l - uA hP l =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) ∧
    uA hQ l - uA hP l ≠ 0 ∧ coeff 0 y₀ - coeff 0 yS ≠ 0 ∧
    ((a : ℚ) / b ≠ 1 ∧ (a : ℚ) / b ≠ -1) := by
  let F : ℕ → HField := fun y => weights y *
    (Q (K - y) ((h : ZMod B) + y) - Q (K - y) (h : ZMod B))
  have subset : ({p, q} : Finset ℕ) ⊆ Ioc 0 K := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_Ioc.2 ⟨p0, pK⟩
    · exact mem_Ioc.2 ⟨q0, qK⟩
  have split : closingSum Q weights K (h : ZMod B) = F p + F q := by
    change ∑ y ∈ Ioc 0 K, F y = F p + F q
    rw [← sum_subset subset (fun y hy hn => ?_), sum_insert (by simpa using pq), sum_singleton]
    apply quiet y hy <;> intro eq <;> apply hn <;> simp [eq]
  have sum0 := H h h₁ h₂ h₃ h₄ h₅ h₆
  rw [split] at sum0
  change weights p * (Q (K - p) ((h : ZMod B) + p) - Q (K - p) (h : ZMod B)) +
    weights q * (Q (K - q) ((h : ZMod B) + q) - Q (K - q) (h : ZMod B)) = 0 at sum0
  rw [readP, readQ, weightP, weightQ] at sum0
  have balanced : (a : HField) * (coeff 0 y₀ - coeff 0 yS) -
      (b : HField) * (uA hQ l - uA hP l) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left lam0
    linear_combination sum0
  have bc : (b : HField) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have equation : uA hQ l - uA hP l =
      algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) := by
    have eq' : (a : HField) * (coeff 0 y₀ - coeff 0 yS) =
        (b : HField) * (uA hQ l - uA hP l) := sub_eq_zero.mp balanced
    calc
      uA hQ l - uA hP l = ((a : HField) * (coeff 0 y₀ - coeff 0 yS)) / (b : HField) :=
        (eq_div_iff bc).2 (by simpa only [mul_comm] using eq'.symm)
      _ = algebraMap ℚ HField ((a : ℚ) / b) * (coeff 0 y₀ - coeff 0 yS) := by
        push_cast
        ring
  have denom : coeff 0 y₀ - coeff 0 yS ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at equation
    exact companion0 equation
  have qb : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt b0)
  have qpos : 0 < (a : ℚ) / b := by positivity
  have q1 : (a : ℚ) / b ≠ 1 := by
    intro eq
    have same : (a : ℚ) = b := (div_eq_one_iff_eq qb).1 eq
    exact unequal (by exact_mod_cast same)
  have qneg : (a : ℚ) / b ≠ -1 := by linarith
  exact ⟨equation, companion0, denom, q1, qneg⟩

/-- Under the stated physical cap, continuation and prefix identifications, the
measured column gives a literal suffix match through the selected closing. The
hypotheses are not asserted for a nonliteral two-level cap: in that case the
strong common-cut prefix can conflict with its measured first discrepancy. -/
theorem suffix_row_of_measured_cap (hA : IsConnectedSkew A) (hN : span A = N)
    (hP : IsConnectedSkew P) (head : CutGap A G C) (initial : IsCut A C)
    (col : Fin (C + 1)) {j i dist s : ℕ} (ji : j ≤ i) (rem : ℕ → ℕ)
    (mono : StrictMonoOn rem (Set.Icc j i)) (bound : rem i ≤ col.val)
    (room : col.val + dist ≤ C)
    (lead : columnDifference hA hN G C col (col.val - rem i) ≠ 0)
    (least : ∀ y < col.val - rem i, columnDifference hA hN G C col y = 0)
    (capped : ∀ y, col.val - rem i ≤ y → y ≤ col.val →
      (∀ h ∈ Icc j i, col.val - rem h ≠ y) → columnDifference hA hN G C col y = 0)
    (E : Ending (uS hA) (fun h => columnDifference hA hN G C col (col.val - rem h)) rem j i)
    (pieces : dist = 1 ∨ CommonEndingPiece A G col.val rem j i dist)
    (capP : IsCut P L) (capA : IsCut A L) (cutP : IsCut P (rem i)) (cutA : IsCut A (rem i))
    (gap : CutGap A n M) (slab : CutGap A s M)
    (suffixFit : rem i + 1 ≤ M)
    (cut₀ : IsCut A (n + (rem i + 1) - 1))
    (cutS : IsCut A (s + (rem i + 1) - 1))
    (k : Fin (M - (rem i + 1) + 1))
    (end₀ : IsCut A (n + (rem i + 1) + k.val))
    (capFit : rem i + (k.val + 1) ≤ L) (precision : k.val + 2 ≤ dist)
    (gapBound : ∀ h ∈ Ico j i, rem h + (k.val + 1) ≤ rem i)
    (prefixLabels : ∀ x : Fin (L + 1), x.val < rem i + 1 →
      (x ∈ gapS P 0 L ↔ x ∈ gapS A 0 L) ∧ (x ∈ gapP P 0 L ↔ x ∈ gapP A 0 L))
    (capRead : X ^ (rem i + (k.val + 1) + 1) ∣ uS hP -
      uS hA * PowerSeries.mk (fun t =>
        columnDifference hA hN G C col (col.val - rem i + t) /
          columnDifference hA hN G C col (col.val - rem i)))
    (initialY : ∀ (x : ℕ) (hx : x ≤ k.val), (n + (rem i + 1) + x ∈ boundaryY A ↔
      (⟨rem i + 1 + x, by omega⟩ : Fin (L + 1)) ∈ gapS A 0 L))
    (initialX : ∀ (x : ℕ) (hx : x ≤ k.val), (n + (rem i + 1) + x ∈ boundaryX A ↔
      (⟨rem i + 1 + x, by omega⟩ : Fin (L + 1)) ∈ gapP A 0 L))
    (slabY : ∀ (x : ℕ) (hx : x ≤ k.val), (s + (rem i + 1) + x ∈ boundaryY A ↔
      (⟨rem i + 1 + x, by omega⟩ : Fin (L + 1)) ∈ gapS P 0 L))
    (slabX : ∀ (x : ℕ) (hx : x ≤ k.val), (s + (rem i + 1) + x ∈ boundaryX A ↔
      (⟨rem i + 1 + x, by omega⟩ : Fin (L + 1)) ∈ gapP P 0 L)) :
    postRow (uS hA) ((stripSuffix gap cut₀ suffixFit).mask hA).inverse 0 0 =
      postRow (uS hA) ((stripSuffix slab cutS suffixFit).mask hA).inverse 0 0 := by
  let γ : ℕ → HField := fun h => columnDifference hA hN G C col (col.val - rem h) /
    columnDifference hA hN G C col (col.val - rem i)
  let v : PowerSeries HField := uS hA * PowerSeries.mk (fun t =>
    columnDifference hA hN G C col (col.val - rem i + t) /
      columnDifference hA hN G C col (col.val - rem i))
  have capLe : ∀ h ∈ Icc j i, rem h ≤ rem i := by
    intro h hh
    have hh' := mem_Icc.1 hh
    exact mono.monotoneOn (by simpa using hh) ⟨ji, le_rfl⟩ hh'.2
  have capInj : Set.InjOn rem (Icc j i : Finset ℕ) := by
    intro a ha b hb e
    exact mono.injOn (by simpa using ha) (by simpa using hb) e
  have long := ending_line_to_fresh hA hN head initial col rem E bound capLe capInj room lead least capped pieces
  have shortLine : X ^ (rem i + (k.val + 1) + 1) ∣
      v - uS hA * ∑ h ∈ Icc j i, PowerSeries.C (γ h) * X ^ (rem i - rem h) := by
    have p : (X : PowerSeries HField) ^ (rem i + (k.val + 1) + 1) ∣ X ^ (rem i + dist) :=
      pow_dvd_pow X (by omega)
    exact p.trans long
  have physicalLine : X ^ (rem i + (k.val + 1) + 1) ∣
      uS hP - uS hA * ∑ h ∈ Icc j i, PowerSeries.C (γ h) * X ^ (rem i - rem h) := by
    have e := dvd_add capRead shortLine
    convert e using 1; ring
  have hPwin := initial_window hP capP
  have hAwin := initial_window hA capA
  have lowU : ∀ t ≤ rem i, coeff t (uS hA) ∈ lettersBefore (rem i + 1) :=
    fun t ht => unit_low_of_cut hA cutA t ht
  have lowV : ∀ t ≤ rem i, coeff t (uS hP) ∈ lettersBefore (rem i + 1) :=
    fun t ht => unit_low_of_cut hP cutP t ht
  have γtop : γ i = 1 := by dsimp [γ]; exact div_self lead
  obtain ⟨e, he, labels, -⟩ := gap_common_prefix hPwin.2.2 hAwin.2.2 (uS hP) (uS hA)
    hPwin.2.1 hAwin.2.1 hPwin.1 hAwin.1 γ rem ji γtop mono gapBound capFit physicalLine
    lowU lowV (initial_cut_embedded_excess hP cutP (by omega)) prefixLabels (by omega : 0 < k.val + 1)
  have sy : ∀ x ≤ k.val, (n + (rem i + 1) + x ∈ boundaryY A ↔
      s + (rem i + 1) + x ∈ boundaryY A) := by
    intro x hx
    rw [initialY x hx, slabY x hx]
    exact (labels ⟨rem i + 1 + x, by omega⟩
      (by rw [Fin.le_def]; change rem i + 1 + x ≤ e.val; omega)).1.symm
  have sx : ∀ x ≤ k.val, (n + (rem i + 1) + x ∈ boundaryX A ↔
      s + (rem i + 1) + x ∈ boundaryX A) := by
    intro x hx
    rw [initialX x hx, slabX x hx]
    exact (labels ⟨rem i + 1 + x, by omega⟩
      (by rw [Fin.le_def]; change rem i + 1 + x ≤ e.val; omega)).2.symm
  let W₀ := stripSuffix gap cut₀ suffixFit
  let WS := stripSuffix slab cutS suffixFit
  have stop₀ : (W₀.mask hA).IsStop k :=
    (gapMask_isStop_iff hA W₀.pos W₀.before W₀.after k).2 end₀
  have sameS : ((W₀.mask hA).S.filter (· ≤ k)) = ((WS.mask hA).S.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapS, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hx => sy x.val hx
  have sameP : ((W₀.mask hA).P.filter (· ≤ k)) = ((WS.mask hA).P.filter (· ≤ k)) := by
    ext x
    simp only [CutGap.mask, gapMask, gapP, mem_filter, mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun hx => sx x.val hx
  have stopS : (WS.mask hA).IsStop k := by
    unfold WeakMask.IsStop at stop₀ ⊢
    rwa [← sameS, ← sameP]
  have endS : IsCut A (s + (rem i + 1) + k.val) :=
    (gapMask_isStop_iff hA WS.pos WS.before WS.after k).1 stopS
  exact matching_suffix_first_row hA suffixFit gap slab cut₀ cutS k end₀ endS sy sx

end SkewExistenceAyb.DescLoad
