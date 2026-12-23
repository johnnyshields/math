/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/OrdinaryPinch.lean (dependency closure of the cell admission)
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import SkewRibbonPeriod.BetaHeights
import SkewRibbonPeriod.Response.Producers.Connectedness

/-!
# The ordinary zero pinch and its cap product

The source height is computed from the actual boundary flags of
its connected mark. A zero prefix charge of the literal deletions gives the two square cuts;
block triangular inversion at those cuts bounds the two directed terminal-column supports.
The product comparison is through degree `w` in `z`, with coefficients polynomial in the one
common physical raw `h_w`.

The geometric producer of an internal zero charge from the nonspanning native zero board is
not formalized here. The product transfer takes the affine presentation of the actual cap
coframes and the inclusive comparison as inputs.
It neither supplies the exact nonzero first terms of the two slopes nor compares them separately.
-/

open scoped BigOperators

namespace SkewRestorationClock

open Polynomial SkewGluing
open SkewRibbonPeriod.Response (flagI flagC)

/-- The full source row flags, including the actual terminal row. -/
def ordinaryFullRows (W : Diagram) : Finset ℤ := insert (span W : ℤ) (flagI W)

/-- The full source column flags, including the actual initial column. -/
def ordinaryFullCols (W : Diagram) : Finset ℤ := insert 0 (flagC W)

private theorem window_eq_prefix {S : Finset ℤ} (h : ∀ i ∈ S, 1 ≤ i) (k : ℤ) :
    SkewRibbonPeriod.Response.window S 1 k 0 = S.filter (· ≤ k) := by
  ext i
  simp only [SkewRibbonPeriod.Response.mem_window, zero_add, Finset.mem_filter]
  exact ⟨fun ⟨hi, _, hik⟩ ↦ ⟨hi, hik⟩, fun ⟨hi, hik⟩ ↦ ⟨hi, h i hi, hik⟩⟩

/-- On every internal cut, the complete source flag charge is its actual diagonal height. -/
theorem ordinary_flag_height_eq {W : Diagram} (hW : IsConnectedSkew W) {k : ℤ}
    (hk0 : 0 ≤ k) (hkw : k < span W) :
    SkewRibbonPeriod.height (ordinaryFullRows W) (ordinaryFullCols W) k =
      SkewGluing.height W (minContent W + k) := by
  have hn : (k.toNat : ℤ) = k := by omega
  have hd := SkewRibbonPeriod.Response.card_window_diff hW (lo := 1) le_rfl k.toNat
    (by omega) 0 0
  simp only [sub_self, zero_add, hn] at hd
  rw [window_eq_prefix (fun i hi ↦ (SkewRibbonPeriod.Response.mem_flagC.mp hi).1),
    window_eq_prefix (fun i hi ↦ (SkewRibbonPeriod.Response.mem_flagI.mp hi).1),
    SkewRibbonPeriod.Response.height_zero hW] at hd
  have hz : (0 : ℤ) ∉ (flagC W).filter (· ≤ k) := fun h ↦ by
    have := (SkewRibbonPeriod.Response.mem_flagC.mp (Finset.mem_filter.mp h).1).1
    omega
  simp only [SkewRibbonPeriod.height, ordinaryFullRows, ordinaryFullCols, Finset.filter_insert,
    ite_eq_left hk0, ite_eq_right (not_le_of_gt hkw), Finset.card_insert_of_notMem hz]
  omega

/-- Connectedness makes the actual full source charge positive at every internal cut. -/
theorem ordinary_flag_height_pos {W : Diagram} (hW : IsConnectedSkew W) {k : ℤ}
    (hk0 : 0 ≤ k) (hkw : k < span W) :
    1 ≤ SkewRibbonPeriod.height (ordinaryFullRows W) (ordinaryFullCols W) k := by
  rw [ordinary_flag_height_eq hW hk0 hkw]
  exact SkewRibbonPeriod.Response.height_pos_of_mem hW hk0 hkw

private theorem card_prefix_erase {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) (k : ℤ) :
    (((S.erase a).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card - (if a ≤ k then 1 else 0) := by
  rw [Finset.filter_erase]
  by_cases hak : a ≤ k
  · have hm : a ∈ S.filter (· ≤ k) := Finset.mem_filter.mpr ⟨ha, hak⟩
    simp only [Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hm⟩),
      Nat.cast_one, ite_eq_left hak]
  · have hm : a ∉ S.filter (· ≤ k) := fun h ↦ hak (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hm, ite_eq_right hak, sub_zero]

/-- Deleting the actual row `s` and column `t` changes the charge by their signed indicators. -/
theorem ordinary_deleted_height {rows cols : Finset ℤ} {s t : ℤ}
    (hs : s ∈ rows) (ht : t ∈ cols) (k : ℤ) :
    SkewRibbonPeriod.height (rows.erase s) (cols.erase t) k =
      SkewRibbonPeriod.height rows cols k + (if s ≤ k then 1 else 0) -
        (if t ≤ k then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [card_prefix_erase hs, card_prefix_erase ht]
  omega

/-- A zero of the literal deleted charge on an internal cut forces `t ≤ k < s` and height one. -/
theorem ordinary_zero_cut {W : Diagram} (hW : IsConnectedSkew W) {s t k : ℤ}
    (hs : s ∈ ordinaryFullRows W) (ht : t ∈ ordinaryFullCols W)
    (hk0 : 0 ≤ k) (hkw : k < span W)
    (hz : SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
      ((ordinaryFullCols W).erase t) k = 0) :
    t ≤ k ∧ k < s ∧ SkewRibbonPeriod.height (ordinaryFullRows W) (ordinaryFullCols W) k = 1 := by
  have hp := ordinary_flag_height_pos hW hk0 hkw
  rw [ordinary_deleted_height hs ht] at hz
  split_ifs at hz <;> omega

/-- In the forward coordinates the two cap cuts have zero charge at the pinch. The second cap
uses the forward row and column lists before transposing and reflecting. -/
theorem ordinary_pinch_cap_cuts {W : Diagram} {s t k : ℤ}
    (hs : s ∈ ordinaryFullRows W) (ht : t ∈ ordinaryFullCols W)
    (hk0 : 0 ≤ k) (hkw : k < span W) (htk : t ≤ k) (hks : k < s)
    (hh : SkewRibbonPeriod.height (ordinaryFullRows W) (ordinaryFullCols W) k = 1) :
    SkewRibbonPeriod.height ((ordinaryFullRows W).erase s) ((ordinaryFullCols W).erase 0) k = 0 ∧
    SkewRibbonPeriod.height ((ordinaryFullRows W).erase (span W : ℤ))
      ((ordinaryFullCols W).erase t) k = 0 := by
  have h0 : (0 : ℤ) ∈ ordinaryFullCols W := Finset.mem_insert_self _ _
  have hw : (span W : ℤ) ∈ ordinaryFullRows W := Finset.mem_insert_self _ _
  rw [ordinary_deleted_height hs h0, ordinary_deleted_height hw ht, hh,
    ite_eq_right (not_le_of_gt hks), ite_eq_right (not_le_of_gt hkw), ite_eq_left hk0,
    ite_eq_left htk]
  norm_num

private theorem ordinary_full_flags_square {W : Diagram} (hW : IsConnectedSkew W)
    (hw : 0 < span W) : (ordinaryFullRows W).card = (ordinaryFullCols W).card := by
  let k : ℤ := (span W : ℤ) - 1
  have hrow : (ordinaryFullRows W).filter (· ≤ k) = flagI W := by
    rw [ordinaryFullRows, Finset.filter_insert, ite_eq_right (by dsimp [k]; omega)]
    exact Finset.filter_eq_self.mpr fun i hi ↦ by
      have := (SkewRibbonPeriod.Response.mem_flagI.mp hi).2.1
      dsimp [k]
      omega
  have hcol : (ordinaryFullCols W).filter (· ≤ k) = ordinaryFullCols W := by
    refine Finset.filter_eq_self.mpr fun i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · dsimp [k]
      omega
    · have := (SkewRibbonPeriod.Response.mem_flagC.mp hi).2.1
      dsimp [k]
      omega
  have hh := ordinary_flag_height_eq hW (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega)
  rw [SkewRibbonPeriod.height, hrow, hcol] at hh
  change _ = SkewGluing.height W (minContent W + ((span W : ℤ) - 1)) at hh
  rw [SkewRibbonPeriod.Response.height_top hW] at hh
  have hlast : (span W : ℤ) ∉ flagI W := fun hm ↦
    (lt_irrefl _) (SkewRibbonPeriod.Response.mem_flagI.mp hm).2.1
  rw [ordinaryFullRows, Finset.card_insert_of_notMem hlast]
  omega

local notation "lowerRows[" W "," s "]" => Finset.erase (ordinaryFullRows W) s
local notation "lowerCols[" W "]" => Finset.erase (ordinaryFullCols W) 0
local notation "upperRows[" W "]" => Finset.erase (ordinaryFullRows W) (span W : ℤ)
local notation "upperCols[" W "," t "]" => Finset.erase (ordinaryFullCols W) t

section PhysicalSupport
variable {K : Type*} [Field K]

private def flagCut (S : Finset ℤ) (k : ℤ) (i : S) : Bool := decide ((i : ℤ) ≤ k)

private def cutFiberEquiv (S : Finset ℤ) (k : ℤ) (b : Bool) :
    {i : S // flagCut S k i = b} ≃ ↥(S.filter (fun i ↦ decide (i ≤ k) = b)) where
  toFun i := ⟨i.1.1, Finset.mem_filter.mpr ⟨i.1.2, i.2⟩⟩
  invFun i := ⟨⟨i.1, (Finset.mem_filter.mp i.2).1⟩, (Finset.mem_filter.mp i.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem exists_cut_equiv {rows cols : Finset ℤ} {k : ℤ}
    (hsq : rows.card = cols.card)
    (hcut : SkewRibbonPeriod.height rows cols k = 0) :
    ∃ e : rows ≃ cols, ∀ i, flagCut cols k (e i) = flagCut rows k i := by
  have hp : (rows.filter (· ≤ k)).card = (cols.filter (· ≤ k)).card := by
    unfold SkewRibbonPeriod.height at hcut
    omega
  have hq : (rows.filter (fun i ↦ ¬ i ≤ k)).card = (cols.filter (fun i ↦ ¬ i ≤ k)).card := by
    have hr := Finset.card_filter_add_card_filter_not (s := rows) (· ≤ k)
    have hc := Finset.card_filter_add_card_filter_not (s := cols) (· ≤ k)
    omega
  have hf (b : Bool) : Fintype.card {i : rows // flagCut rows k i = b} =
      Fintype.card {j : cols // flagCut cols k j = b} := by
    rw [Fintype.card_congr (cutFiberEquiv rows k b), Fintype.card_congr (cutFiberEquiv cols k b),
      Fintype.card_coe, Fintype.card_coe]
    cases b
    · simpa only [decide_eq_false_iff_not] using hq
    · simpa only [decide_eq_true_eq] using hp
  let fibers (b : Bool) : {i : rows // flagCut rows k i = b} ≃ {j : cols // flagCut cols k j = b} :=
    Fintype.equivOfCardEq (hf b)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

/-- The actual cap matrix is restricted to its retained row and column flags. -/
def ordinaryCapMatrix (raw : ℤ → K) (rows cols : Finset ℤ) : Matrix rows cols K :=
  Matrix.of fun i j ↦ raw ((i : ℤ) - (j : ℤ))

/-- Across a square prefix cut the complete inverse has no output on the left from any input
on the right. Only the negative-index zeros of the physical raw entries are used. -/
theorem ordinary_cap_inverse_cross_zero {rows cols : Finset ℤ} {k : ℤ}
    (hsq : rows.card = cols.card) (hcut : SkewRibbonPeriod.height rows cols k = 0)
    (raw : ℤ → K) (hneg : ∀ d < 0, raw d = 0)
    (B : Matrix cols rows K) (hB : B * ordinaryCapMatrix raw rows cols = 1)
    (j : cols) (i : rows) (hj : (j : ℤ) ≤ k) (hi : k < (i : ℤ)) : B j i = 0 := by
  obtain ⟨e, he⟩ := exists_cut_equiv hsq hcut
  let A' := (ordinaryCapMatrix raw rows cols).submatrix id e
  let B' := B.submatrix e id
  have hleft : B' * A' = 1 := by
    dsimp only [A', B']
    rw [← Matrix.submatrix_mul B _ e id e Function.bijective_id, hB, Matrix.submatrix_one_equiv]
  let _ : Invertible A' := invertibleOfLeftInverse _ _ hleft
  have hbt : A'.BlockTriangular (flagCut rows k) := by
    intro a b hab
    change decide ((b : ℤ) ≤ k) < decide ((a : ℤ) ≤ k) at hab
    have ha : (a : ℤ) ≤ k := by
      by_contra h
      rw [decide_eq_false h] at hab
      revert hab
      cases decide ((b : ℤ) ≤ k) <;> decide
    have hb : ¬ (b : ℤ) ≤ k := by
      intro h
      rw [decide_eq_true h] at hab
      revert hab
      cases decide ((a : ℤ) ≤ k) <;> decide
    have hb' : ¬ (e b : ℤ) ≤ k := by
      intro h
      simpa [flagCut, h, hb] using he b
    change raw ((a : ℤ) - (e b : ℤ)) = 0
    exact hneg _ (by omega)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hbt
  rw [Matrix.inv_eq_left_inv hleft] at hinv
  have hj' : (e.symm j : ℤ) ≤ k := by
    have htag := he (e.symm j)
    rw [e.apply_symm_apply] at htag
    simpa [flagCut, hj] using htag.symm
  have hlt : flagCut rows k i < flagCut rows k (e.symm j) := by
    change decide ((i : ℤ) ≤ k) < decide ((e.symm j : ℤ) ≤ k)
    rw [decide_eq_false (not_le_of_gt hi), decide_eq_true hj']
    decide
  simpa [B'] using hinv hlt

/-- The negative inverse column at the terminal row as a polynomial in the output coordinate. -/
noncomputable def ordinaryTerminalSlope {rows cols : Finset ℤ} (B : Matrix cols rows K)
    (w : ℕ) : Polynomial K :=
  if hw : (w : ℤ) ∈ rows then
    ∑ j : cols, monomial (j : ℤ).toNat (-B j ⟨w, hw⟩)
  else 0

/-- The reflected terminal column is the forward inverse row at column zero, with outputs at
reflected row coordinates. Transposing and reflecting the physical matrix preserves `i - j`. -/
noncomputable def ordinaryReflectedSlope {rows cols : Finset ℤ} (B : Matrix cols rows K)
    (w : ℕ) : Polynomial K :=
  if h0 : (0 : ℤ) ∈ cols then
    ∑ i : rows, monomial ((w : ℤ) - (i : ℤ)).toNat (-B ⟨0, h0⟩ i)
  else 0

/-- The two source square cuts force the terminal supports to start at `k + 1` and `w - k` or
higher. The cap inverse matrices are indexed by the literal deleted lists. -/
theorem ordinary_source_slope_support {W : Diagram} (hW : IsConnectedSkew W) {s t k : ℤ}
    (hs : s ∈ ordinaryFullRows W) (ht : t ∈ ordinaryFullCols W)
    (hk0 : 0 ≤ k) (hkw : k < span W)
    (hz : SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
      ((ordinaryFullCols W).erase t) k = 0)
    (raw : ℤ → K) (hneg : ∀ d < 0, raw d = 0)
    (lo : Matrix lowerCols[W] lowerRows[W,s] K)
    (hi : Matrix upperCols[W,t] upperRows[W] K)
    (hlo : lo * ordinaryCapMatrix raw lowerRows[W,s] lowerCols[W] = 1)
    (hhi : hi * ordinaryCapMatrix raw upperRows[W] upperCols[W,t] = 1) :
    (∀ n : ℕ, (n : ℤ) ≤ k → (ordinaryTerminalSlope lo (span W)).coeff n = 0) ∧
    (∀ n : ℕ, (n : ℤ) < (span W : ℤ) - k → (ordinaryReflectedSlope hi (span W)).coeff n = 0) := by
  obtain ⟨htk, hks, hh⟩ := ordinary_zero_cut hW hs ht hk0 hkw hz
  obtain ⟨hcutLo, hcutHi⟩ := ordinary_pinch_cap_cuts hs ht hk0 hkw htk hks hh
  have h0 : (0 : ℤ) ∈ ordinaryFullCols W := Finset.mem_insert_self _ _
  have hw : (span W : ℤ) ∈ ordinaryFullRows W := Finset.mem_insert_self _ _
  have hsq := ordinary_full_flags_square hW (by omega)
  have hsqLo : (lowerRows[W,s]).card = (lowerCols[W]).card := by
    rw [Finset.card_erase_of_mem hs, Finset.card_erase_of_mem h0, hsq]
  have hsqHi : (upperRows[W]).card = (upperCols[W,t]).card := by
    rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem ht, hsq]
  constructor
  · intro n hn
    unfold ordinaryTerminalSlope
    split_ifs with hw'
    · rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      have hj := Finset.mem_of_mem_erase j.2
      have hnonneg : 0 ≤ (j : ℤ) := by
        rcases Finset.mem_insert.mp hj with h | h
        · omega
        · have := (SkewRibbonPeriod.Response.mem_flagC.mp h).1
          omega
      rw [Polynomial.coeff_monomial]
      split_ifs with hjn
      · rw [ordinary_cap_inverse_cross_zero hsqLo hcutLo raw hneg lo hlo j ⟨span W, hw'⟩
          (by omega) hkw, neg_zero]
      · rfl
    · exact Polynomial.coeff_zero n
  · intro n hn
    unfold ordinaryReflectedSlope
    split_ifs with h0'
    · rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      have himem := Finset.mem_of_mem_erase i.2
      have hib : (i : ℤ) ≤ (span W : ℤ) := by
        rcases Finset.mem_insert.mp himem with h | h
        · omega
        · exact (SkewRibbonPeriod.Response.mem_flagI.mp h).2.1.le
      rw [Polynomial.coeff_monomial]
      split_ifs with hin
      · rw [ordinary_cap_inverse_cross_zero hsqHi hcutHi raw hneg hi hhi ⟨0, h0'⟩ i hk0
          (by omega), neg_zero]
      · rfl
    · exact Polynomial.coeff_zero n

end PhysicalSupport

section Coefficients

variable {K : Type*} [CommRing K]

/-- If the supports start at `k + 1` and `w - k`, no antidiagonal through degree `w`
can meet both. Integer bounds avoid any artifact of natural subtraction. -/
theorem ordinary_pinch_product_coeff_zero {dl dh : Polynomial K} {w : ℕ} {k : ℤ}
    (hl : ∀ i : ℕ, (i : ℤ) ≤ k → dl.coeff i = 0)
    (hh : ∀ j : ℕ, (j : ℤ) < (w : ℤ) - k → dh.coeff j = 0) :
    ∀ n ≤ w, (dl * dh).coeff n = 0 := by
  intro n hn
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h : (x.1 : ℤ) ≤ k
  · rw [hl x.1 h, zero_mul]
  · rw [hh x.2 (by omega), mul_zero]

/-- The coframe `R + (h_w - α) d`. The outer variable is `z`; its coefficients are
polynomials in the one physical raw `h_w`, over the ring of fixed lower raws. -/
noncomputable def ordinaryRawCoframe (α : K) (R d : Polynomial K) : Polynomial (Polynomial K) :=
  (R - C α * d).map C + C X * d.map C

private theorem ordinary_raw_coframe_coeff (α : K) (R d : Polynomial K) (n : ℕ) :
    (ordinaryRawCoframe α R d).coeff n =
      monomial 0 ((R - C α * d).coeff n) + monomial 1 (d.coeff n) := by
  rw [ordinaryRawCoframe, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    Polynomial.coeff_map]
  simp only [← Polynomial.monomial_zero_left, ← Polynomial.monomial_one_one_eq_X,
    Polynomial.monomial_mul_monomial, add_zero, one_mul]

/-- The whole `h_w²` coefficient of an affine cap product is the product of the slopes.
It is also the `χ_W²` coefficient because the shift `χ_W = h_w - α` is monic and the
product is quadratic in that raw. -/
theorem ordinary_raw_product_quadratic (α : K) (Rl dl Rh dh : Polynomial K) (n : ℕ) :
    ((ordinaryRawCoframe α Rl dl * ordinaryRawCoframe α Rh dh).coeff n).coeff 2 =
      (dl * dh).coeff n := by
  rw [Polynomial.coeff_mul (ordinaryRawCoframe α Rl dl) (ordinaryRawCoframe α Rh dh),
    Polynomial.finsetSum_coeff, Polynomial.coeff_mul dl dh]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ordinary_raw_coframe_coeff, ordinary_raw_coframe_coeff]
  simp only [add_mul, mul_add, Polynomial.monomial_mul_monomial, Polynomial.coeff_add,
    Polynomial.coeff_monomial]
  norm_num

/-- The inclusive product comparison at the same raw transfers every quadratic coefficient
through degree `w`. It does not identify either of the two affine slopes separately. -/
theorem ordinary_pinch_quadratic_transfer (α : K) {w : ℕ} {k : ℤ}
    {Rl dl Rh dh Sl el Sh eh : Polynomial K}
    (hl : ∀ i : ℕ, (i : ℤ) ≤ k → dl.coeff i = 0)
    (hh : ∀ j : ℕ, (j : ℤ) < (w : ℤ) - k → dh.coeff j = 0)
    (hprod : ∀ n ≤ w,
      (ordinaryRawCoframe α Rl dl * ordinaryRawCoframe α Rh dh).coeff n =
        (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n) :
    ∀ n ≤ w, (dl * dh).coeff n = 0 ∧ (el * eh).coeff n = 0 := by
  intro n hn
  have hs := ordinary_pinch_product_coeff_zero hl hh n hn
  have h : (dl * dh).coeff n = (el * eh).coeff n := by
    simpa only [ordinary_raw_product_quadratic] using
      congrArg (fun p : Polynomial K ↦ p.coeff 2) (hprod n hn)
  exact ⟨hs, h.symm.trans hs⟩

end Coefficients

/-- The physical source cut and the inclusive affine product receipt give the quadratic
vanishing, without any live observation. -/
theorem ordinary_zero_pinch_quadratic {K : Type*} [Field K] {W : Diagram}
    (hW : IsConnectedSkew W) {s t k : ℤ}
    (hs : s ∈ ordinaryFullRows W) (ht : t ∈ ordinaryFullCols W)
    (hk0 : 0 ≤ k) (hkw : k < span W)
    (hz : SkewRibbonPeriod.height ((ordinaryFullRows W).erase s)
      ((ordinaryFullCols W).erase t) k = 0)
    (raw : ℤ → K) (hneg : ∀ d < 0, raw d = 0)
    (lo : Matrix lowerCols[W] lowerRows[W,s] K)
    (hi : Matrix upperCols[W,t] upperRows[W] K)
    (hlo : lo * ordinaryCapMatrix raw lowerRows[W,s] lowerCols[W] = 1)
    (hhi : hi * ordinaryCapMatrix raw upperRows[W] upperCols[W,t] = 1)
    (α : K) {Rl Rh Sl el Sh eh : Polynomial K}
    (hprod : ∀ n ≤ span W,
      (ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W)) *
        ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).coeff n =
      (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n) :
    ∀ n ≤ span W,
      ((ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W)) *
        ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).coeff n).coeff 2 = 0 ∧
      ((ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n).coeff 2 = 0 := by
  obtain ⟨hl, hh⟩ := ordinary_source_slope_support hW hs ht hk0 hkw hz raw hneg lo hi hlo hhi
  intro n hn
  rw [ordinary_raw_product_quadratic, ordinary_raw_product_quadratic]
  exact ordinary_pinch_quadratic_transfer α hl hh hprod n hn

end SkewRestorationClock
