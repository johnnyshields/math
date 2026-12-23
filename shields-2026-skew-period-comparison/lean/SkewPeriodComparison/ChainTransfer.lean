/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.SquareCapNestedChain
import SkewPeriodComparison.OutsideDeterminant
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Finite chains at full corner precision

`thm:chain-transfer`: normalization inverts only the original connected inner.
The common-core determinants retain the full corner, including multiplicities.
-/

namespace SkewPeriodComparison.ChainTransfer

open Finset CornerGluing
open SquareCapRoot
open OutsideDeterminant (ribList stripSchur innerCuts xiSet zetaSet)

section Congruence

variable {R : Type*} [CommRing R]

private theorem quotient_eq_iff_dvd (K x y : R) :
    Ideal.Quotient.mk (Ideal.span ({K} : Set R)) x =
      Ideal.Quotient.mk (Ideal.span ({K} : Set R)) y ↔ K ∣ x - y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

private theorem mul_inv_sq (f : Rˣ) : (f : R) ^ 2 * (↑f⁻¹ : R) ^ 2 = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

private theorem transfer_cleared (K : R) (f : Rˣ) (S P : R) (n m : ℕ)
    (h : K ∣ S * (f : R) ^ (2 * n) - (f : R) ^ m * P) :
    K ∣ S - (f : R) ^ m * (P * ((↑f⁻¹ : R) ^ 2) ^ n) := by
  have hh := dvd_mul_of_dvd_left h (((↑f⁻¹ : R) ^ 2) ^ n)
  rw [sub_mul, pow_mul (f : R) 2, mul_assoc S, ← mul_pow, mul_inv_sq,
    one_pow, mul_one, mul_assoc] at hh
  exact hh

/-- The finite common-core recurrence modulo the entire corner. `A j` is the
unnormalized Schur value of the actual edge adjoining the next copy. -/
theorem chain_transfer (K : R) (f : Rˣ) (S A : ℕ → R) (n : ℕ)
    (hStart : S 0 = f)
    (hCross : ∀ j < n, K ∣ (f : R) * S (j + 1) - S j * A j) :
    K ∣ S n - (f : R) ^ (n + 1) * ∏ j ∈ range n, (A j * (↑f⁻¹ : R) ^ 2) := by
  have h := transfer_cleared K f (S n) (∏ j ∈ range n, A j) n (n + 1)
    (chain_cleared_from_cross_identities K f S A n hStart hCross)
  simpa only [prod_mul_distrib, prod_const, card_range] using h

/-- An actual finite chain with its full opposite-end determinant frames has the
normalized product congruence in any target ring in which the inner is a unit. -/
theorem chain_transfer_of_frames {n : ℕ} (U : Profile (n + 1))
    (P E : ℕ → Σ k : ℕ, Profile k) (k : ℕ)
    (hStart : (P 0).2.schur = U.schur)
    (hFrames : ∀ j < k, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2)
    (φ : Lambda →+* R) (f : Rˣ) (hf : (f : R) = φ U.schur) :
    φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      φ (P k).2.schur - (f : R) ^ (k + 1) *
        ∏ j ∈ range k, (φ (E j).2.schur * (↑f⁻¹ : R) ^ 2) := by
  have hc := map_dvd φ (actual_chain_cleared_of_frames U P E k hStart hFrames)
  simp only [map_sub, map_mul, map_pow, ← hf, map_prod] at hc
  have hp := transfer_cleared _ f _ _ k (k + 1) hc
  simpa only [prod_mul_distrib, prod_const, card_range] using hp

private theorem normalized_complement (f : Rˣ) (H : R) :
    ((f : R) ^ 2 - H) * (↑f⁻¹ : R) ^ 2 = 1 - H * (↑f⁻¹ : R) ^ 2 := by
  rw [sub_mul, mul_inv_sq]

/-- Full precision with the counted horizontal, vertical, and overlap edges.
The vertical factor is the actual complementary closure, not an additional
rational normalization hypothesis. -/
theorem counted_chain_transfer_of_frames {n a h₀ : ℕ}
    (U : Profile (n + 1)) (A : Profile a) (H : Profile h₀)
    (step x y : ℤ × ℤ) (hA : U.cells ∪ translate step U.cells = translate x A.cells)
    (hH : SkewCornerDescent.Matrix.originalHorizontalClosure U = translate y H.cells)
    (P E : ℕ → Σ k : ℕ, Profile k) (edge : ℕ → EdgeKind) (b h z : ℕ)
    (hStart : (P 0).2.schur = U.schur)
    (hFrames : ∀ j < h + z + b, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2)
    (hEdge : ∀ j < h + z + b, ∃ a : ℤ × ℤ,
      (match edge j with
      | .horizontal => SkewCornerDescent.Matrix.originalHorizontalClosure U
      | .vertical => SkewCornerDescent.originalVerticalClosure U
      | .overlap => U.cells ∪ translate step U.cells) = translate a (E j).2.cells)
    (hh : #((range (h + z + b)).filter fun j => edge j = .horizontal) = h)
    (hz : #((range (h + z + b)).filter fun j => edge j = .vertical) = z)
    (hb : #((range (h + z + b)).filter fun j => edge j = .overlap) = b)
    (φ : Lambda →+* R) (f : Rˣ) (hf : (f : R) = φ U.schur) :
    let u := φ H.schur * (↑f⁻¹ : R) ^ 2
    let e := φ A.schur * (↑f⁻¹ : R) ^ 2
    φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      φ (P (h + z + b)).2.schur - (f : R) ^ (h + z + b + 1) * (u ^ h * (1 - u) ^ z * e ^ b) := by
  dsimp only
  have he := congrArg φ (actual_edge_products U A H step x y hA hH E edge b h z hEdge hh hz hb)
  simp only [map_prod, map_mul, map_pow, map_sub, ← hf] at he
  have hp := chain_transfer_of_frames U P E (h + z + b) hStart hFrames φ f hf
  rw [prod_mul_distrib, prod_const, card_range, he,
    pow_add ((↑f⁻¹ : R) ^ 2), pow_add ((↑f⁻¹ : R) ^ 2)] at hp
  have hv := normalized_complement f (φ H.schur)
  rw [← hv]
  simp only [mul_pow]
  convert hp using 1
  ring

open CornerGluing.MarkedInner in
private theorem actual_empty_rows (φ : Lambda →+* R) {n t : ℕ} (U : Profile n) (H : Profile t)
    (y : ℤ × ℤ) (hH : SkewCornerDescent.Matrix.originalHorizontalClosure U = translate y H.cells)
    (f : Rˣ) (hf : (f : R) = φ U.schur) (j : ℕ+) :
    φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
      φ ((emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) j) -
        (f : R) ^ (j : ℕ) * (φ H.schur * (↑f⁻¹ : R) ^ 2) ^ ((j : ℕ) - 1) := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hs : η.rowSchur hη 2 = H.schur :=
    cellSchur_eq_profile (SkewCornerDescent.Matrix.originalHorizontalClosure_connected U) H y hH
  have h := empty_row_generator_congruence (η := η) ⟨hη, rfl⟩ j
  change cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ∣
    η.rowSchur hη j * (cellSchur U.cells U.isSkew_cells) ^ (2 * ((j : ℕ) - 1)) -
      (cellSchur U.cells U.isSkew_cells) ^ (j : ℕ) * (η.rowSchur hη 2) ^ ((j : ℕ) - 1) at h
  rw [cellSchur_cells, hs] at h
  have h' := map_dvd φ h
  simp only [map_sub, map_mul, map_pow, ← hf] at h'
  simpa only [mul_pow] using
    transfer_cleared _ f _ _ ((j : ℕ) - 1) (j : ℕ) h'
end Congruence

section Hooks

/-- The straight hook `(J-l,1^l)` in its southwest-normalized coordinates. -/
def hookProfile (J l : ℕ) (hl : l < J) : Profile l where
  r i := if i = 0 then J - l else 1
  g _ := 0
  r_pos i := by split_ifs <;> omega
  g_lt_castSucc i := by split_ifs <;> omega
  g_lt_succ i := by split_ifs <;> omega

private theorem hook_zeta {J l : ℕ} (hl : l < J) (i : Fin (l + 1)) :
    (hookProfile J l hl).zeta i = (l : ℤ) - (i : ℕ) := by
  induction i using Fin.reverseInduction with
  | last => simp [Profile.zeta_last]
  | cast j ih =>
    have hj : j.succ ≠ (0 : Fin (l + 1)) := by simp
    rw [Profile.zeta_castSucc, ih]
    simp only [hookProfile, hj, ite_false, Nat.cast_one, Nat.cast_zero, sub_zero,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add]
    ring

private theorem hook_beta_sets {J l : ℕ} (hl : l < J) :
    xiSet (hookProfile J l hl) = insert (J : ℤ) (Ioo 0 ((l : ℤ) + 1)) ∧
      zetaSet (hookProfile J l hl) = insert 0 (Ioo 0 ((l : ℤ) + 1)) := by
  have hxi (i : Fin (l + 1)) :
      (hookProfile J l hl).xi i = if i = 0 then (J : ℤ) else (l : ℤ) - (i : ℕ) + 1 := by
    rw [Profile.xi, hook_zeta]
    by_cases hi : i = 0
    · subst i
      simp only [hookProfile, ite_true, Fin.val_zero, Nat.cast_zero, sub_zero]
      rw [Nat.cast_sub hl.le]
      ring
    · simp [hookProfile, hi]
  constructor
  · ext x
    simp only [xiSet, mem_image, mem_univ, true_and, hxi, mem_insert, mem_Ioo]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 0
      · simp [hi]
      · have hi₀ : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
        have hi₁ := i.isLt
        exact Or.inr (by rw [ite_eq_right hi]; omega)
    · rintro (rfl | hx)
      · exact ⟨0, ite_eq_left rfl⟩
      · have hn : 0 < (l : ℤ) + 1 - x := by omega
        let i : Fin (l + 1) := ⟨((l : ℤ) + 1 - x).toNat, by omega⟩
        have hi : (↑(i : ℕ) : ℤ) = (l : ℤ) + 1 - x := Int.toNat_of_nonneg hn.le
        have hi₀ : i ≠ 0 := by intro e; rw [e] at hi; simp at hi; omega
        refine ⟨i, ?_⟩
        rw [ite_eq_right hi₀, hi]
        ring
  · ext x
    simp only [zetaSet, mem_image, mem_univ, true_and, hook_zeta, mem_insert, mem_Ioo]
    constructor
    · rintro ⟨i, rfl⟩
      have := i.isLt
      omega
    · intro hx
      have hn : 0 ≤ (l : ℤ) - x := by omega
      let i : Fin (l + 1) := ⟨((l : ℤ) - x).toNat, by omega⟩
      have hi : (↑(i : ℕ) : ℤ) = (l : ℤ) - x := Int.toNat_of_nonneg hn
      exact ⟨i, by rw [hi]; ring⟩

private theorem hook_schur_strip {J l : ℕ} (hl : l < J) :
    (hookProfile J l hl).schur = stripSchur hh (Ioo 0 ((l : ℤ) + 1)) 0 (J : ℤ) := by
  have hcuts : innerCuts (Ioo 0 ((l : ℤ) + 1)) 0 (J : ℤ) = Ioo 0 ((l : ℤ) + 1) := by
    apply filter_true_of_mem
    intro i hi
    have hi' := mem_Ioo.mp hi
    omega
  obtain ⟨hξ, hζ⟩ := hook_beta_sets hl
  rw [OutsideDeterminant.schur_eq_setDet, hξ, hζ, OutsideDeterminant.stripSchur_eq_setDet
    hh hh_zero (fun k hk => hh_of_neg hk) _ (show (0 : ℤ) < J by omega), hcuts]

private theorem cut_length_le (L : List ℤ) {a b : ℤ} (hab : a < b)
    (hs : L.Pairwise (· > ·)) (hL : ∀ x ∈ L, a < x ∧ x < b) :
    L.length + 1 ≤ (b - a).toNat := by
  induction L generalizing b with
  | nil => simp only [List.length_nil, zero_add]; omega
  | cons k L ih =>
    have hk := hL k (List.mem_cons_self ..)
    obtain ⟨hkl, hsort⟩ := List.pairwise_cons.mp hs
    have hshort := ih hk.1 hsort fun x hx => ⟨(hL x (List.mem_cons_of_mem _ hx)).1, hkl _ hx⟩
    simp only [List.length_cons]
    omega

private theorem map_ribList {R : Type*} [CommRing R] (φ : Lambda →+* R)
    (a b : ℤ) (L : List ℤ) :
    φ (ribList hh a b L) = ribList (fun n => φ (hh n)) a b L := by
  induction L generalizing b with
  | nil => rfl
  | cons k L ih => simp only [ribList, map_sub, map_mul, ih]

private theorem geometric_ribList {R : Type*} [CommRing R] (g : ℤ → R) (f u : R)
    (hg : ∀ n : ℤ, 0 < n → g n = f ^ n.toNat * u ^ (n.toNat - 1))
    (L : List ℤ) {a b : ℤ} (hab : a < b)
    (hs : L.Pairwise (· > ·)) (hL : ∀ x ∈ L, a < x ∧ x < b) :
    ribList g a b L = f ^ (b - a).toNat * u ^ ((b - a).toNat - 1 - L.length) *
      (1 - u) ^ L.length := by
  induction L generalizing b with
  | nil =>
    simp only [ribList, List.length_nil, Nat.sub_zero, pow_zero, mul_one]
    exact hg _ (by omega)
  | cons k L ih =>
    have hk := hL k (List.mem_cons_self ..)
    obtain ⟨hkl, hsort⟩ := List.pairwise_cons.mp hs
    have hkb (x : ℤ) (hx : x ∈ L) : a < x ∧ x < k :=
      ⟨(hL x (List.mem_cons_of_mem _ hx)).1, hkl _ hx⟩
    have hbb (x : ℤ) (hx : x ∈ L) : a < x ∧ x < b :=
      hL x (List.mem_cons_of_mem _ hx)
    have hn := cut_length_le L hk.1 hsort hkb
    have he₁ : (k - a).toNat + (b - k).toNat = (b - a).toNat := by omega
    have he₂ : ((k - a).toNat - 1 - L.length) + ((b - k).toNat - 1) =
        (b - a).toNat - 1 - (L.length + 1) := by omega
    have he₃ : (b - a).toNat - 1 - L.length =
        ((b - a).toNat - 1 - (L.length + 1)) + 1 := by omega
    rw [ribList, ih hk.1 hsort hkb, hg (b - k) (by omega), ih hab hsort hbb, List.length_cons]
    rw [he₃, pow_succ u, pow_succ (1 - u)]
    calc
      _ = f ^ ((k - a).toNat + (b - k).toNat) *
          u ^ (((k - a).toNat - 1 - L.length) + ((b - k).toNat - 1)) * (1 - u) ^ L.length -
          f ^ (b - a).toNat * (u ^ ((b - a).toNat - 1 - (L.length + 1)) * u) *
            (1 - u) ^ L.length := by
        rw [pow_add f, pow_add u]
        ring
      _ = _ := by rw [he₁, he₂]; ring

/-- A genuine hook's Schur function at the geometric complete-generator
specialization \(h_i=f^i u^{i-1}\). This derives the Bernstein factor from
Jacobi–Trudi, rather than assuming the hook image. -/
theorem hook_specialization {R : Type*} [CommRing R] (φ : Lambda →+* R) (f u : R)
    (hg : ∀ j : ℕ+, φ (MvPolynomial.X j) = f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
    {J l : ℕ} (hl : l < J) :
    φ (hookProfile J l hl).schur = f ^ J * u ^ (J - 1 - l) * (1 - u) ^ l := by
  let K : Finset ℤ := Ioo 0 ((l : ℤ) + 1)
  have hK : innerCuts K 0 (J : ℤ) = K := by
    apply filter_true_of_mem
    intro i hi
    have hi' := mem_Ioo.mp hi
    omega
  have hlen : (K.sort (· ≥ ·)).length = l := by
    rw [Finset.length_sort]
    change (Ioo (0 : ℤ) ((l : ℤ) + 1)).card = l
    rw [Int.card_Ioo]
    omega
  have hG (i : ℤ) (hi : 0 < i) : φ (hh i) = f ^ i.toNat * u ^ (i.toNat - 1) := by
    let n : ℕ+ := ⟨i.toNat, by omega⟩
    have hn : ((n : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi.le
    rw [← hn, hh_pnat]
    change φ (MvPolynomial.X n) = f ^ (((n : ℕ) : ℤ).toNat) *
      u ^ ((((n : ℕ) : ℤ).toNat) - 1)
    simpa only [Int.toNat_natCast] using hg n
  rw [hook_schur_strip, stripSchur, hK, map_ribList]
  have hs := geometric_ribList (fun n => φ (hh n)) f u hG (K.sort (· ≥ ·))
    (show (0 : ℤ) < J by omega) (List.sortedGT_iff_pairwise.mp (sortedGT_sort K))
    (fun x hx => by
      have hx' : x ∈ K := by simpa only [Finset.mem_sort] using hx
      change x ∈ Ioo (0 : ℤ) ((l : ℤ) + 1) at hx'
      obtain ⟨h₀, h₁⟩ := mem_Ioo.mp hx'
      omega)
  simpa only [hlen, sub_zero, Int.toNat_natCast] using hs

/-- The finite hook combination, with each actual hook selected by its admitted leg. -/
noncomputable def hookTemplate (J z : ℕ) (L : Finset ℤ) (c : ℤ → ℚ)
    (hRange : ∀ l ∈ L, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J) : Lambda :=
  ∑ l ∈ L.attach, MvPolynomial.C (c l) *
    (hookProfile J ((z : ℤ) + (l : ℤ)).toNat (by
      obtain ⟨ha, hb⟩ := hRange l l.property
      omega)).schur

private theorem hook_congruence {R : Type*} [CommRing R] (K : R) (φ : Lambda →+* R)
    (f u : R) (hRows : ∀ j : ℕ+, K ∣ φ (MvPolynomial.X j) - f ^ (j : ℕ) * u ^ ((j : ℕ) - 1))
    {J l : ℕ} (hl : l < J) :
    K ∣ φ (hookProfile J l hl).schur - f ^ J * u ^ (J - 1 - l) * (1 - u) ^ l := by
  let π := Ideal.Quotient.mk (Ideal.span ({K} : Set R))
  have h (j : ℕ+) : (π.comp φ) (MvPolynomial.X j) =
      π f ^ (j : ℕ) * π u ^ ((j : ℕ) - 1) := by
    simpa only [RingHom.comp_apply, map_mul, map_pow] using
      (quotient_eq_iff_dvd K _ _).mpr (hRows j)
  apply (quotient_eq_iff_dvd K _ _).mp
  have hS := hook_specialization (π.comp φ) (π f) (π u) h hl
  simpa only [RingHom.comp_apply, map_mul, map_pow, map_sub, map_one] using hS

end Hooks

section Parent

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The finite admitted Laurent expression for the residue function. Signed exponents
are evaluated in the unit group, not with a convention for division by zero. -/
def templateValue (L : Finset ℤ) (c : ℤ → ℚ) (d : ℕ) (u v : Rˣ) : R :=
  ∑ l ∈ L, algebraMap ℚ R (c l) * (↑(u ^ ((d : ℤ) - l)) : R) * (↑(v ^ l) : R)

omit [Algebra ℚ R] in
private theorem power_split (u : Rˣ) (x t : ℕ) (y : ℤ)
    (h : (t : ℤ) = (x : ℤ) + y) :
    (u : R) ^ t = (u : R) ^ x * (↑(u ^ y) : R) := by
  have he : u ^ (t : ℤ) = u ^ (x : ℤ) * u ^ y := by rw [h, zpow_add]
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul] using
    congrArg (fun a : Rˣ => (a : R)) he

/-- The finite hook subtraction at the full parent precision. The individual
hook normalization follows from Jacobi–Trudi and the empty-row generator congruence.
The allowed leg interval is checked separately from the Laurent template. -/
theorem hook_parent_transfer (K : R) (Φ : Lambda →ₐ[ℚ] R) (f u w : Rˣ) (e S : R)
    (h z d J b v : ℕ) (L : Finset ℤ) (c : ℤ → ℚ)
    (hJ : h + z + d + 1 = J)
    (hRange : ∀ l ∈ L, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (hw : (w : R) = 1 - (u : R))
    (hRows : ∀ j : ℕ+, K ∣ Φ (MvPolynomial.X j) -
      (f : R) ^ (j : ℕ) * (u : R) ^ ((j : ℕ) - 1))
    (hChain : K ∣ S - (f : R) ^ (J + v) * ((u : R) ^ h * (w : R) ^ z * e ^ b)) :
    let H := hookTemplate J z L c hRange
    K ∣ (S - Φ H) - ((f : R) ^ J * (u : R) ^ h * (w : R) ^ z) *
      ((f : R) ^ v * e ^ b - templateValue L c d u w) := by
  let π := Ideal.Quotient.mk (Ideal.span ({K} : Set R))
  have hHook (l : ℕ) (hl : l < J) :
      K ∣ Φ (hookProfile J l hl).schur - (f : R) ^ J * (u : R) ^ (J - 1 - l) * (w : R) ^ l := by
    rw [hw]
    exact hook_congruence K Φ.toRingHom f u hRows hl
  have hTerm (l : {l // l ∈ L}) :
      π (Φ (MvPolynomial.C (c l) *
        (hookProfile J ((z : ℤ) + (l : ℤ)).toNat (by
          obtain ⟨ha, hb⟩ := hRange l l.property
          omega)).schur)) =
      π (((f : R) ^ J * (u : R) ^ h * (w : R) ^ z) *
        (algebraMap ℚ R (c l) * (↑(u ^ ((d : ℤ) - (l : ℤ))) : R) * (↑(w ^ (l : ℤ)) : R))) := by
    obtain ⟨hlo, hhi⟩ := hRange l l.property
    have h₁ : (↑(((z : ℤ) + (l : ℤ)).toNat) : ℤ) = (z : ℤ) + (l : ℤ) :=
      Int.toNat_of_nonneg hlo
    have h₂ : (↑(J - 1 - ((z : ℤ) + (l : ℤ)).toNat) : ℤ) = (h : ℤ) + ((d : ℤ) - (l : ℤ)) := by
      omega
    have he := (quotient_eq_iff_dvd K _ _).mpr (hHook ((z : ℤ) + (l : ℤ)).toNat (by omega))
    change π _ = π _ at he
    rw [map_mul Φ, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      map_mul π, he, power_split u h _ _ h₂, power_split w z _ _ h₁]
    rw [← map_mul π]
    congr 1
    ring
  have hH : π (Φ (hookTemplate J z L c hRange)) =
      π (((f : R) ^ J * (u : R) ^ h * (w : R) ^ z) * templateValue L c d u w) := by
    unfold hookTemplate templateValue
    rw [← Finset.sum_attach L, map_sum Φ, map_sum π, Finset.mul_sum, map_sum π]
    exact Finset.sum_congr rfl (fun l _ => hTerm l)
  have hS := (quotient_eq_iff_dvd K _ _).mpr hChain
  change π _ = π _ at hS
  dsimp only
  apply (quotient_eq_iff_dvd K _ _).mp
  change π _ = π _
  rw [map_sub π, hS, hH, mul_sub, ← map_sub π, pow_add]
  congr 1
  ring

/-- A regular rational template must use the displayed finite expression at
the actual argument when applying the full-precision subtraction. -/
theorem hook_parent_transfer_of_template (K : R) (Φ : Lambda →ₐ[ℚ] R)
    (f u w : Rˣ) (e S ρ : R) (h z d J b v : ℕ) (L : Finset ℤ)
    (c : ℤ → ℚ) (hJ : h + z + d + 1 = J)
    (hRange : ∀ l ∈ L, 0 ≤ (z : ℤ) + l ∧ (z : ℤ) + l < J)
    (hw : (w : R) = 1 - (u : R))
    (hRows : ∀ j : ℕ+, K ∣ Φ (MvPolynomial.X j) -
      (f : R) ^ (j : ℕ) * (u : R) ^ ((j : ℕ) - 1))
    (hChain : K ∣ S - (f : R) ^ (J + v) * ((u : R) ^ h * (w : R) ^ z * e ^ b))
    (hρ : ρ = templateValue L c d u w) :
    let H := hookTemplate J z L c hRange
    K ∣ (S - Φ H) - ((f : R) ^ J * (u : R) ^ h * (w : R) ^ z) *
      ((f : R) ^ v * e ^ b - ρ) := by
  subst ρ
  exact hook_parent_transfer K Φ f u w e S h z d J b v L c hJ hRange hw hRows hChain

end Parent

section Actual

open CornerGluing.MarkedInner SkewCornerDescent SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SquareCapNestedChain
  (nested_source_frames outerEdge nestedEdge outer_edge_counts_add overlapStep)

variable {D : Diagram} {hD : IsConnectedSkew D} (p : SelectedCoordinate D hD)

noncomputable local instance : Algebra ℚ p.RegularRing := OreLocalization.instAlgebra

private theorem regular_schur_unit {B : Diagram} (hB : IsConnectedSkew B)
    (hSpan : span D < span B) :
    IsUnit (algebraMap Lambda p.RegularRing (cellSchur B hB.1)) := by
  apply IsLocalization.map_units p.RegularRing
    (⟨cellSchur B hB.1, ?_⟩ : p.selectedIdeal.primeCompl)
  change cellSchur B hB.1 ∉ p.selectedIdeal
  rw [p.mem_selectedIdeal]
  apply not_dvd_distinct_component hD hB
  intro he
  have hh := congrArg polynomialSpan he
  rw [polynomialSpan_cellSchur hD, polynomialSpan_cellSchur hB] at hh
  exact (ne_of_lt hSpan) hh

include p in
private theorem corner_prime_span_lt {n : ℕ} (U : Profile n)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) :
    span D < span U.cells := by
  rw [← p.span_eq, U.span_cells_eq_topVar]
  change p.top < U.topVar
  by_contra! h
  rw [← U.minorDet_eq_interiorSchur] at hPrime
  apply p.not_dvd_lower U.minor_ne_zero _ hPrime
  rw [U.minorDet_eq_interiorSchur, ← map_integralCellSchur]
  apply MvPolynomial.mem_supported.mpr
  intro j hj
  exact ((MvPolynomial.mem_supported.mp U.integralInterior_mem_below)
    (MvPolynomial.vars_map _ _ hj)).trans_le h

private theorem empty_map_X {n : ℕ} (U : Profile n) (j : ℕ+) :
    (emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
      (MvPolynomial.X j) =
      (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells) j := by
  rw [modifiedCompositionMap, MvPolynomial.bind₁_X_right, modifiedGenerator]
  change (if hW : (∅ : Diagram).Nonempty then _ else 1) ^ ((j : ℕ) - 1) * _ = _
  rw [dite_eq_right Finset.not_nonempty_empty, one_pow, one_mul]

/-- The genuine localization at the selected corner prime, with its denominator
certified by the span of the connected inner. -/
theorem localized_chain_transfer {n : ℕ} (U : Profile (n + 1))
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    (P E : ℕ → Σ k : ℕ, Profile k) (k : ℕ)
    (hStart : (P 0).2.schur = U.schur)
    (hFrames : ∀ j < k, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2) :
    let φ := algebraMap Lambda p.RegularRing
    ∃ f : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        φ (P k).2.schur - (f : p.RegularRing) ^ (k + 1) *
          ∏ j ∈ range k, (φ (E j).2.schur * (↑f⁻¹ : p.RegularRing) ^ 2) := by
  have h := regular_schur_unit p U.isConnectedSkew_cells (corner_prime_span_lt p U hPrime)
  rw [cellSchur_cells] at h
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, chain_transfer_of_frames U P E k hStart hFrames _ f hf⟩

private theorem empty_two_span {n : ℕ} (U : Profile n) {B : Diagram}
    (hB : IsConnectedSkew B) (h₂ : span B = 2) :
    span ((emptyMarkH U.cells).compose B) = 2 * span U.cells := by
  have hη : (emptyMarkH U.cells).IsLegalEmpty :=
    ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have h := span_compose hB hη.1
  have hz : ((emptyMarkH U.cells).width : ℤ) = 0 := hη.width_zero
  rw [h₂, ← hη.span_eq, hz, add_zero] at h
  exact_mod_cast h

/-- The actual parent hook subtraction in the original corner localization.
`nested_source_frames` supplies the full normal determinant frames and the
three edge counts. Only admission of the finite template is a template hypothesis. -/
theorem localized_parent_transfer {n a t : ℕ} (U : Profile (n + 1)) (A : Profile a) (B : Profile t)
    {V : Diagram} {ω : MarkedInner} (hω : ω.IsLegal) (hV : IsConnectedSkew V)
    (hcard : V.card = span V) (hm : 2 ≤ span V) (t₀ x y : ℤ × ℤ)
    (hE : ω.E = translate t₀ ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun q => minContent ω.E ≤ content q ∧
      content q < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun q => minContent ω.E + ω.period ≤ content q ∧
      content q < minContent ω.E + ω.period + ω.width) = ω.upper)
    (hA : U.cells ∪ translate (overlapStep U V ω) U.cells = translate x A.cells)
    (hB : originalHorizontalClosure U = translate y B.cells)
    (hPrime : cellSchur D hD.1 ∣ cellSchur (diagramInterior U.cells) U.isSkew_cells.interior)
    {b v : ℕ} (hvb : v ≤ b) (L : Finset ℤ) (c : ℤ → ℚ)
    (hRange : ∀ l ∈ L,
      0 ≤ (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l ∧
      (↑((b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}) : ℤ) + l <
        (↑((b + 1) * span V - v) : ℤ)) :
    let φ := algebraMap Lambda p.RegularRing
    let Φ := φ.toRatAlgHom.comp
      ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
    let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
    let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
    let J := (b + 1) * span V - v
    let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
    let H := hookTemplate J z L c hRange
    ∃ f u w : p.RegularRingˣ, (f : p.RegularRing) = φ U.schur ∧
      (u : p.RegularRing) = φ B.schur * (↑f⁻¹ : p.RegularRing) ^ 2 ∧
      (w : p.RegularRing) = 1 - (u : p.RegularRing) ∧
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        (S - Φ H) - ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) *
          ((f : p.RegularRing) ^ v * (φ A.schur * (↑f⁻¹ : p.RegularRing) ^ 2) ^ b -
            templateValue L c (b - v) u w) := by
  let φ := algebraMap Lambda p.RegularRing
  let Φ := φ.toRatAlgHom.comp
    ((emptyMarkH U.cells).modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells))
  let h := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := (b + 1) * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let J := (b + 1) * span V - v
  let S := φ (ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩)
  have hSpan := corner_prime_span_lt p U hPrime
  have hlen : h + z + b + 1 = (b + 1) * span V := by
    dsimp only [h, z]
    rw [← Nat.mul_add, outer_edge_counts_add, Nat.mul_sub, Nat.mul_one]
    have he : b + 1 ≤ (b + 1) * span V := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hj : h + z + (b - v) + 1 = J := by dsimp only [J]; omega
  have hlen' : h + z + b + 1 = J + v := by dsimp only [J]; omega
  obtain ⟨_, _, P, E, h₀, hEnd, hFrames, hEdges, hh, hz, hb⟩ :=
    nested_source_frames U hω hV hcard hm t₀ hE hw hLo hHi b
  obtain ⟨a₀, ha₀⟩ := hEnd
  have hEndSchur : ω.rowSchur hω ⟨b + 1, Nat.succ_pos b⟩ = (P (h + z + b)).2.schur :=
    cellSchur_eq_profile (hω.isConnectedSkew_compose_horizontalRow_all (Nat.succ_pos b)) _ a₀ ha₀
  have hfUnit := regular_schur_unit p U.isConnectedSkew_cells hSpan
  rw [cellSchur_cells] at hfUnit
  obtain ⟨f, hf⟩ := hfUnit
  have hHSpan : span D < span (originalHorizontalClosure U) := by
    change span D < span ((emptyMarkH U.cells).compose (horizontalRow 2))
    rw [empty_two_span U (isConnectedSkew_horizontalRow (by decide)) (span_horizontalRow 2)]
    omega
  have hVSpan : span D < span (originalVerticalClosure U) := by
    change span D < span ((emptyMarkH U.cells).compose (antitranspose (horizontalRow 2)))
    rw [empty_two_span U (isConnectedSkew_antitranspose (isConnectedSkew_horizontalRow (by decide)))
      (by rw [span_antitranspose, span_horizontalRow])]
    omega
  have hHSchur := cellSchur_eq_profile (originalHorizontalClosure_connected U) B y hB
  have hVC : cellSchur (originalVerticalClosure U) (originalVerticalClosure_connected U).1 =
      U.schur ^ 2 - B.schur := by
    have he := empty_closure_schur_complement U
    rw [hHSchur] at he
    linear_combination he
  have huUnit := (regular_schur_unit p (originalHorizontalClosure_connected U) hHSpan).mul
    ((f⁻¹).isUnit.pow 2)
  rw [hHSchur] at huUnit
  obtain ⟨u, hu⟩ := huUnit
  have hwUnit := (regular_schur_unit p (originalVerticalClosure_connected U) hVSpan).mul
    ((f⁻¹).isUnit.pow 2)
  rw [hVC, map_sub, map_pow, ← hf, normalized_complement] at hwUnit
  obtain ⟨w, hw'⟩ := hwUnit
  rw [← hu] at hw'
  have hChain := counted_chain_transfer_of_frames U A B (overlapStep U V ω) x y hA hB
    P E (nestedEdge V) b h z h₀ hFrames hEdges hh hz hb φ f hf
  dsimp only at hChain
  rw [← hEndSchur, hlen', ← hu, ← hw'] at hChain
  have hRows (j : ℕ+) :
      φ (cellSchur (diagramInterior U.cells) U.isSkew_cells.interior) ∣
        Φ (MvPolynomial.X j) - (f : p.RegularRing) ^ (j : ℕ) *
          (u : p.RegularRing) ^ ((j : ℕ) - 1) := by
    dsimp only [Φ]
    rw [AlgHom.comp_apply, empty_map_X, RingHom.toRatAlgHom_apply, hu]
    exact actual_empty_rows φ U B y hB f hf j
  exact ⟨f, u, w, hf, hu, hw', hook_parent_transfer _ Φ f u w _ S h z (b - v) J b v L c
    hj hRange hw' hRows hChain⟩

end Actual

section TemplateUniqueness

variable {F : Type*} [Field F] [Algebra ℚ F]

private theorem template_ratio_transcendental (u w : Fˣ) (hw : (w : F) = 1 - (u : F))
    (hu : Transcendental ℚ (u : F)) : Transcendental ℚ ((w * u⁻¹ : Fˣ) : F) := by
  have ht : ((w * u⁻¹ : Fˣ) : F) = (u : F)⁻¹ - 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hw, sub_mul, one_mul, mul_inv_cancel₀ u.ne_zero]
  rw [ht]
  intro ha
  have he := ha.isIntegral.add (isIntegral_one : IsIntegral ℚ (1 : F))
  rw [sub_add_cancel] at he
  exact hu (IsAlgebraic.inv_iff.mp he.isAlgebraic)

private theorem template_zero (L : Finset ℤ) (c : ℤ → ℚ) (d : ℕ)
    (u w : Fˣ) (hw : (w : F) = 1 - (u : F)) (hu : Transcendental ℚ (u : F))
    (h : templateValue L c d u w = 0) : ∀ l ∈ L, c l = 0 := by
  intro l hl
  let a : ℤ := L.min' ⟨l, hl⟩
  let t : Fˣ := w * u⁻¹
  let U : Fˣ := u ^ (d : ℤ) * t ^ a
  let P : Polynomial ℚ := ∑ j ∈ L, Polynomial.monomial (j - a).toNat (c j)
  have ha (j : ℤ) (hj : j ∈ L) : a ≤ j := Finset.min'_le L _ hj
  have hpow (j : ℤ) (hj : j ∈ L) :
      (↑(u ^ ((d : ℤ) - j)) : F) * (↑(w ^ j) : F) =
        (U : F) * (t : F) ^ (j - a).toNat := by
    have hp : t ^ (j - a) = t ^ (j - a).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (ha j hj))]
    have he : u ^ ((d : ℤ) - j) * w ^ j = U * t ^ (j - a).toNat := by
      rw [← hp]
      dsimp only [U]
      rw [mul_assoc, ← zpow_add, show a + (j - a) = j by omega]
      dsimp only [t]
      rw [mul_zpow, zpow_sub, inv_zpow]
      rw [mul_assoc, mul_comm ((u ^ j)⁻¹) (w ^ j)]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg (fun x : Fˣ => (x : F)) he
  have hEval : templateValue L c d u w = (U : F) * Polynomial.aeval (t : F) P := by
    rw [templateValue, show P = ∑ j ∈ L, Polynomial.monomial (j - a).toNat (c j) from rfl,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.aeval_monomial, mul_assoc, hpow j hj]
    ring
  have hP₀ : Polynomial.aeval (t : F) P = 0 := by
    rw [hEval] at h
    exact (mul_eq_zero.mp h).resolve_left U.ne_zero
  have hP : P = 0 :=
    (transcendental_iff_injective.mp (template_ratio_transcendental u w hw hu))
      (hP₀.trans (map_zero (Polynomial.aeval (t : F))).symm)
  have he : P.coeff (l - a).toNat = c l := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j hj hne
      have hja := ha j hj
      have hla := ha l hl
      exact Polynomial.coeff_monomial_of_ne (c j) (by omega)
    · exact fun hn => (hn hl).elim
  rw [hP, Polynomial.coeff_zero] at he
  exact he.symm

/-- Admission of a Laurent hook template is separate from uniqueness. At a
transcendental argument, two admitted templates on a common finite support
have equal coefficients. Supports may be extended by zero before comparison. -/
theorem template_coefficients_unique (L : Finset ℤ) (c c' : ℤ → ℚ) (d : ℕ)
    (u w : Fˣ) (hw : (w : F) = 1 - (u : F)) (hu : Transcendental ℚ (u : F))
    (he : templateValue L c d u w = templateValue L c' d u w) :
    ∀ l ∈ L, c l = c' l := by
  have h : templateValue L (fun j => c j - c' j) d u w = 0 := by
    have hs := sub_eq_zero.mpr he
    simpa only [templateValue, map_sub, sub_mul, Finset.sum_sub_distrib] using hs
  intro l hl
  exact sub_eq_zero.mp (template_zero L _ d u w hw hu h l hl)

end TemplateUniqueness

section Precision

variable {F : Type*} [Field F]

/-- Multiplying by the three prefactors changes neither divisibility by the
normal power nor the strict threshold. The overlap precision is not substituted. -/
theorem strict_defect_precision {r b v h z J : ℕ} (hr : 0 < r) (hv : 0 < v) (hb : v ≤ b)
    (f u w : (PowerSeries F)ˣ) (Θ : PowerSeries F)
    (hΘ : (PowerSeries.X : PowerSeries F) ^ (r * b) ∣
      ((f : PowerSeries F) ^ J * (u : PowerSeries F) ^ h * (w : PowerSeries F) ^ z) * Θ) :
    ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order Θ := by
  let U := f ^ J * u ^ h * w ^ z
  have h : (PowerSeries.X : PowerSeries F) ^ (r * b) ∣ (↑U : PowerSeries F) * Θ := by
    simpa [U] using hΘ
  have hh := dvd_mul_of_dvd_left h (↑U⁻¹ : PowerSeries F)
  rw [mul_comm (↑U : PowerSeries F) Θ, mul_assoc, Units.mul_inv, mul_one] at hh
  exact defect_order_exceeds hr hv hb Θ hh

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate in
/-- The actual normal chart preserves full corner divisibility. If the hook
defect itself vanishes modulo the corner, the corresponding local determinant
defect exceeds the lower-order alternative. -/
theorem localized_hook_defect_exceeds {D : Diagram} {hD : IsConnectedSkew D}
    (p : SelectedCoordinate D hD) {r b v h z J : ℕ}
    (hr : 0 < r) (hv : 0 < v) (hb : v ≤ b) (K : Lambda)
    (hK : (cellSchur D hD.1) ^ (r * b) ∣ K)
    (f u w : p.RegularRingˣ) (Δ Θ : p.RegularRing)
    (hΔ : algebraMap Lambda p.RegularRing K ∣ Δ)
    (hTransfer : algebraMap Lambda p.RegularRing K ∣ Δ -
      ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) * Θ) :
    ((r * (b - v) : ℕ) : ℕ∞) < PowerSeries.order (p.normalSeries Θ) := by
  let φ := algebraMap Lambda p.RegularRing
  let P := ((f : p.RegularRing) ^ J * (u : p.RegularRing) ^ h * (w : p.RegularRing) ^ z) * Θ
  have hP : φ K ∣ P := by simpa only [sub_sub_cancel] using dvd_sub hΔ hTransfer
  have hNormal := map_dvd p.normalSeries ((map_dvd φ hK).trans hP)
  have hPrime : p.normalSeries (φ (cellSchur D hD.1)) = PowerSeries.X := p.normalSeries_prime
  rw [map_pow φ, map_pow p.normalSeries, hPrime] at hNormal
  refine strict_defect_precision (h := h) (z := z) (J := J) hr hv hb
    (Units.map p.normalSeries.toMonoidHom f) (Units.map p.normalSeries.toMonoidHom u)
    (Units.map p.normalSeries.toMonoidHom w) (p.normalSeries Θ) ?_
  change _ ∣ p.normalSeries (f : p.RegularRing) ^ J * p.normalSeries (u : p.RegularRing) ^ h *
    p.normalSeries (w : p.RegularRing) ^ z * p.normalSeries Θ
  simpa only [P, map_mul, map_pow] using hNormal

/-- The shorter overlap congruence alone cannot entail full parent precision.
The normal monomial at its exact order witnesses the difference. -/
theorem shorter_precision_strict {r b v : ℕ} (hr : 0 < r) (hvb : v < b) :
    ¬ (PowerSeries.X : PowerSeries F) ^ (r * b) ∣ (PowerSeries.X : PowerSeries F) ^ (r * v) := by
  intro h
  have he := PowerSeries.X_pow_dvd_iff.mp h (r * v) (Nat.mul_lt_mul_of_pos_left hvb hr)
  simp [PowerSeries.coeff_X_pow] at he

end Precision

end SkewPeriodComparison.ChainTransfer
