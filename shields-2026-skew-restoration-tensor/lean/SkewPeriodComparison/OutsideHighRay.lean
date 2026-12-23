-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OutsideHighRay.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OutsideHighRay.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OutsideHighRay.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OutsideDeterminant
import SkewPeriodComparison.SeamHighBoard
import SkewPeriodComparison.RibbonWindow
import Mathlib.Algebra.MvPolynomial.Rename
import SkewRibbonPeriod.CellCut.Saturation.Coarsening
import SkewRibbonPeriod.CellCut.DetDerivation
import SkewRibbonPeriod.Response.ShiftedGradient

/-!
# High derivatives of outside determinants

The band presentation and long-block support in `lem:oo-window-construction`.
-/

namespace SkewPeriodComparison.OutsideHighRay

open Finset CornerGluing SkewRibbonPeriod

/-- Content positions of a uniform band presentation. The `t + 1` increments are used between
successive sources and before the terminal sink. -/
structure BandLattice where
  t : ℕ
  a : ℕ
  m : ℕ
  k : ℕ → ℕ
  t_pos : 0 < t
  m_pos : 0 < m
  spacing : m < a
  k_pos : ∀ i, 0 < k i

namespace BandLattice

variable (B : BandLattice)

/-- First content of the band indexed by `i`, with source `0` included. -/
def source (i : ℕ) : ℕ := B.a * ∑ r ∈ range i, B.k r

/-- One past the final content of the band indexed by `j+1`, including the terminal sink. -/
def sink (j : ℕ) : ℕ := B.m + B.source (j + 1)

/-- The shift leaves a window of length `a+m` in the full merged strip. -/
def shift : ℕ := B.source (B.t + 1) - B.a

@[simp] theorem source_zero : B.source 0 = 0 := by simp [source]

theorem source_succ (i : ℕ) : B.source (i + 1) = B.source i + B.a * B.k i := by
  simp [source, sum_range_succ, Nat.mul_add]

private theorem a_pos : 0 < B.a := B.m_pos.trans B.spacing

private theorem source_step_le (i : ℕ) : B.source i + B.a ≤ B.source (i + 1) := by
  have h := Nat.mul_le_mul_left B.a (show 1 ≤ B.k i from B.k_pos i)
  rw [Nat.mul_one] at h
  rw [B.source_succ]
  exact Nat.add_le_add_left h _

private theorem source_strictMono : StrictMono B.source :=
  strictMono_nat_of_lt_succ fun i =>
    (Nat.lt_add_of_pos_right B.a_pos).trans_le (B.source_step_le i)

private theorem source_two_step_le (i : ℕ) : B.source i + B.a + B.a ≤ B.source (i + 2) := by
  have h₁ := B.source_step_le i
  have h₂ : B.source (i + 1) + B.a ≤ B.source (i + 2) := B.source_step_le (i + 1)
  omega

private theorem source_step_ge_two (i : ℕ) (hi : 2 ≤ B.k i) :
    B.source i + B.a + B.a ≤ B.source (i + 1) := by
  have hc := Nat.mul_le_mul_left B.a hi
  rw [Nat.mul_two] at hc
  rw [B.source_succ]
  omega

private theorem shift_add : B.shift + B.a = B.source (B.t + 1) := by
  unfold shift
  apply Nat.sub_add_cancel
  have h := B.source_step_le B.t
  omega

/-- The shift is above the span of a component, even when `t = 1`. -/
theorem component_lt_shift : B.m < B.shift := by
  have h₁ := B.source_step_le 0
  have h₂ := B.source_step_le B.t
  have h₃ := B.source_strictMono.monotone (show 1 ≤ B.t from B.t_pos)
  have h₄ := B.shift_add
  simp only [B.source_zero, zero_add] at h₁
  have hma := B.spacing
  omega

/-- The only outside sections that can survive the shift: the full strip, and a strip omitting
exactly one endpoint increment of value one. When both ends are minimal both alternatives remain. -/
theorem long_block_iff {i j : ℕ} (hj : j ≤ B.t) :
    B.shift + B.source i ≤ B.sink j ↔
      (i = 0 ∧ j = B.t) ∨ (i = 1 ∧ j = B.t ∧ B.k 0 = 1) ∨
      (i = 0 ∧ j + 1 = B.t ∧ B.k B.t = 1) := by
  have hd := B.shift_add
  have hma := B.spacing
  have hz := B.source_zero
  have h1 : B.source 0 + B.a ≤ B.source 1 := B.source_step_le 0
  have hw := B.source_strictMono.monotone (show j + 1 ≤ B.t + 1 by omega)
  change B.shift + B.source i ≤ B.m + B.source (j + 1) ↔ _
  constructor
  · intro h
    have hi : i ≤ 1 := by
      by_contra hi
      have h₂ : B.source 0 + B.a + B.a ≤ B.source 2 := B.source_two_step_le 0
      have h₂i := B.source_strictMono.monotone (show 2 ≤ i by omega)
      omega
    have hj' : B.t ≤ j + 1 := by
      by_contra hj'
      have h₂ := B.source_two_step_le (j + 1)
      have h₂t := B.source_strictMono.monotone (show j + 1 + 2 ≤ B.t + 1 by omega)
      omega
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · by_cases he : j = B.t
      · exact Or.inl ⟨rfl, he⟩
      have ht : j + 1 = B.t := by omega
      have hk : B.k B.t = 1 := by
        by_contra hk
        have h₂ := B.source_step_ge_two B.t (by have := B.k_pos B.t; omega)
        rw [ht] at h
        omega
      exact Or.inr (Or.inr ⟨rfl, ht, hk⟩)
    · have ht : j = B.t := by
        by_contra ht
        have hEq : j + 1 = B.t := by omega
        have h₂ := B.source_step_le B.t
        rw [hEq] at h
        omega
      have hk : B.k 0 = 1 := by
        by_contra hk
        have h₂ : B.source 0 + B.a + B.a ≤ B.source 1 :=
          B.source_step_ge_two 0 (by have := B.k_pos 0; omega)
        omega
      exact Or.inr (Or.inl ⟨rfl, ht, hk⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, hk⟩ | ⟨rfl, ht, hk⟩)
    · omega
    · have h₁ := B.source_succ 0
      simp only [Nat.zero_add, hz, hk, Nat.mul_one, zero_add] at h₁
      omega
    · have h₁ := B.source_succ B.t
      rw [hk, Nat.mul_one] at h₁
      rw [ht]
      omega

/-- Outside determinant entry with row indexed by the source and column by the sink. -/
noncomputable def entry (S : Finset ℤ) (i j : ℕ) : Lambda :=
  OutsideDeterminant.stripSchur CornerGluing.hh S (B.source i) (B.sink j)

/-- Two or more steps below the diagonal there is no strip section. -/
theorem entry_hessenberg (S : Finset ℤ) {i j : ℕ} (hij : j + 1 < i) : B.entry S i j = 0 := by
  have hle := B.source_strictMono.monotone (show j + 2 ≤ i by omega)
  have hstep : B.source (j + 1) + B.a ≤ B.source (j + 2) := B.source_step_le (j + 1)
  have hm := B.spacing
  have hlt : B.sink j < B.source i := by unfold sink; omega
  exact OutsideDeterminant.stripSchur_of_lt CornerGluing.hh (fun _ hk => CornerGluing.hh_of_neg hk)
    S (by exact_mod_cast hlt)

/-- Consecutive-block expansion of the outside board before differentiating. -/
theorem leadDet_eq_blocks (S : Finset ℤ) :
    leadDet (B.entry S) (B.t + 1) =
      ∑ K ∈ (Ioo 0 (B.t + 1)).powerset,
        (-1 : Lambda) ^ (B.t + 1 - 1 - K.card) * cutProd (B.entry S) (cutList K (B.t + 1)) :=
  leadDet_eq_sum_partitions _ (fun _ _ h => B.entry_hessenberg S h) _ (by omega)

/-- Both lists of band endpoints are already in the increasing order used by `setDet`. -/
theorem setDet_eq_leadDet (S : Finset ℤ) :
    OutsideDeterminant.setDet (fun w u => OutsideDeterminant.stripSchur CornerGluing.hh S u w)
      (univ.image fun j : Fin (B.t + 1) => (B.sink j : ℤ))
      (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) =
    leadDet (B.entry S) (B.t + 1) := by
  let u (i : Fin (B.t + 1)) : ℤ := B.source i
  let w (j : Fin (B.t + 1)) : ℤ := B.sink j
  have hu : StrictMono u := by
    intro i j hij
    change (B.source i : ℤ) < (B.source j : ℤ)
    exact_mod_cast B.source_strictMono (show (i : ℕ) < j from hij)
  have hw : StrictMono w := by
    intro i j hij
    have h : (i : ℕ) < j := hij
    have h' := B.source_strictMono (show (i : ℕ) + 1 < j + 1 by omega)
    change (B.sink i : ℤ) < (B.sink j : ℤ)
    exact_mod_cast (Nat.add_lt_add_left h' B.m)
  have hcu : (univ.image u).card = B.t + 1 := by
    rw [card_image_of_injective _ hu.injective]
    simp
  have hcw : (univ.image w).card = B.t + 1 := by
    rw [card_image_of_injective _ hw.injective]
    simp
  have eu : ⇑((univ.image u).orderEmbOfFin hcu) = u :=
    (orderEmbOfFin_unique hcu (fun k => mem_image_of_mem _ (mem_univ k)) hu).symm
  have ew : ⇑((univ.image w).orderEmbOfFin hcw) = w :=
    (orderEmbOfFin_unique hcw (fun k => mem_image_of_mem _ (mem_univ k)) hw).symm
  change OutsideDeterminant.setDet
    (fun w u => OutsideDeterminant.stripSchur CornerGluing.hh S u w)
    (univ.image w) (univ.image u) = _
  rw [OutsideDeterminant.setDet_eq _ hcw hcu, eu, ew, ← Matrix.det_transpose, leadDet] <;> rfl

/-- The actual profile Schur polynomial is the outside board determinant when the listed
source and sink positions describe its band entrances and exits. -/
theorem schur_eq_leadDet {n : ℕ} (P : Profile n) (hh : OutsideDeterminant.HeightTwo P)
    (hU : ∀ x, x ∈ (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) ↔
      x = 0 ∨ (OutsideDeterminant.InteriorContent P x ∧
        ¬ OutsideDeterminant.InteriorContent P (x - 1)))
    (hW : ∀ x, x ∈ (univ.image fun j : Fin (B.t + 1) => (B.sink j : ℤ)) ↔
      x = P.xi 0 ∨ (OutsideDeterminant.InteriorContent P (x - 1) ∧
        ¬ OutsideDeterminant.InteriorContent P x)) :
    P.schur = leadDet
      (B.entry (OutsideDeterminant.xiSet P ∩ OutsideDeterminant.zetaSet P)) (B.t + 1) := by
  rw [OutsideDeterminant.schur_eq_outside_bands hh hU hW, B.setDet_eq_leadDet]

end BandLattice

/-- The shift pencil `Q V_L + θ δ_L`, on the same polynomial ring as the outside determinant. -/
noncomputable def pencil (L : ℕ) (Q θ : ℚ) : Derivation ℚ Lambda Lambda :=
  Q • Response.weightDer L + θ • Response.hallDer L

private theorem pencil_hh_zero_of_lt {L : ℕ} (hL : 0 < L) (Q θ : ℚ) {r : ℤ}
    (hr : r < L) : pencil L Q θ (CornerGluing.hh r) = 0 := by
  change pencil L Q θ (SkewGluing.hh r) = 0
  simp [pencil, Derivation.add_apply, Derivation.smul_apply, Response.weightDer_hh hL,
    Response.hallDer_hh hL, SkewGluing.hh_of_neg (show r - L < 0 by omega)]

private theorem pencil_ribList_zero {L : ℕ} (hL : 0 < L) (Q θ : ℚ) {c w : ℤ}
    (hw : w - c < L) (K : List ℤ) (hK : ∀ x ∈ K, c ≤ x ∧ x ≤ w)
    {r : ℤ} (hr : r ≤ w) :
    pencil L Q θ (OutsideDeterminant.ribList CornerGluing.hh c r K) = 0 := by
  induction K generalizing r with
  | nil =>
    exact pencil_hh_zero_of_lt hL Q θ (by omega : r - c < L)
  | cons k K ih =>
    have hk := hK k List.mem_cons_self
    have hKt : ∀ x ∈ K, c ≤ x ∧ x ≤ w := fun x hx => hK x (List.mem_cons_of_mem _ hx)
    rw [OutsideDeterminant.ribList, map_sub, Derivation.leibniz, ih hKt hk.2, ih hKt hr,
      pencil_hh_zero_of_lt hL Q θ (by omega : r - k < L)]
    simp

/-- A strip whose length is below the shift does not contribute to the derivative. -/
theorem pencil_stripSchur_zero_of_lt {L : ℕ} (hL : 0 < L) (Q θ : ℚ)
    (S : Finset ℤ) {c r : ℤ} (hr : r - c < L) :
    pencil L Q θ (OutsideDeterminant.stripSchur CornerGluing.hh S c r) = 0 := by
  unfold OutsideDeterminant.stripSchur
  refine pencil_ribList_zero hL Q θ hr _ (fun x hx => ?_) le_rfl
  have hm : x ∈ OutsideDeterminant.innerCuts S c r := by simpa only [mem_sort] using hx
  have hx' := (mem_filter.mp hm).2
  exact ⟨hx'.1.le, hx'.2.le⟩

namespace BandLattice

variable (B : BandLattice)

private theorem shift_pos : 0 < B.shift := B.m_pos.trans B.component_lt_shift

/-- If neither the full strip nor an allowed endpoint omission is present, the corresponding
entry is killed by the pencil. -/
theorem pencil_entry_zero_of_short (Q θ : ℚ) (S : Finset ℤ) {i j : ℕ}
    (h : B.sink j < B.shift + B.source i) :
    pencil B.shift Q θ (B.entry S i j) = 0 := by
  apply pencil_stripSchur_zero_of_lt B.shift_pos
  have hz : (B.sink j : ℤ) < (B.shift : ℤ) + (B.source i : ℤ) := by exact_mod_cast h
  omega

private theorem leadDet_one_entry (a : ℕ → ℕ → Lambda) : leadDet a 1 = a 0 0 := by
  simp [leadDet, Matrix.det_unique, Matrix.of_apply]

/-- Marking the surviving entries gives the full strip and both possible minimal-end
corrections. The displayed `g` is the actual common subdiagonal section, not its monic part. -/
theorem pencil_leadDet_eq_three (Q θ : ℚ) (S : Finset ℤ) (g : Lambda)
    (hg : ∀ q < B.t, B.entry S (q + 1) q = g) :
    pencil B.shift Q θ (leadDet (B.entry S) (B.t + 1)) =
      (-1 : Lambda) ^ B.t * g ^ B.t * pencil B.shift Q θ (B.entry S 0 B.t) +
      (if B.k 0 = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
        B.entry S 0 0 * pencil B.shift Q θ (B.entry S 1 B.t) else 0) +
      (if B.k B.t = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
        B.entry S B.t B.t * pencil B.shift Q θ (B.entry S 0 (B.t - 1)) else 0) := by
  have ht := B.t_pos
  let M : Matrix (Fin (B.t + 1)) (Fin (B.t + 1)) Lambda :=
    Matrix.of fun i j => B.entry S i j
  let D := pencil B.shift Q θ
  let term (p : Fin (B.t + 1) × Fin (B.t + 1)) : Lambda :=
    D (B.entry S p.1 p.2) * cof M p.1 p.2
  let p0 : Fin (B.t + 1) × Fin (B.t + 1) := (⟨0, by omega⟩, ⟨B.t, by omega⟩)
  let p1 : Fin (B.t + 1) × Fin (B.t + 1) := (⟨1, by omega⟩, ⟨B.t, by omega⟩)
  let p2 : Fin (B.t + 1) × Fin (B.t + 1) := (⟨0, by omega⟩, ⟨B.t - 1, by omega⟩)
  have h01 : p0 ≠ p1 := by
    intro h
    have he := congrArg (fun p : Fin (B.t + 1) × Fin (B.t + 1) => (p.1 : ℕ)) h
    exact Nat.zero_ne_one he
  have h02 : p0 ≠ p2 := by
    intro h
    have he := congrArg (fun p : Fin (B.t + 1) × Fin (B.t + 1) => (p.2 : ℕ)) h
    change B.t = B.t - 1 at he
    omega
  have h12 : p1 ≠ p2 := by
    intro h
    have he := congrArg (fun p : Fin (B.t + 1) × Fin (B.t + 1) => (p.1 : ℕ)) h
    exact Nat.zero_ne_one he.symm
  have hshort {i j : ℕ} (hj : j ≤ B.t)
      (hnot : ¬ ((i = 0 ∧ j = B.t) ∨ (i = 1 ∧ j = B.t ∧ B.k 0 = 1) ∨
        (i = 0 ∧ j + 1 = B.t ∧ B.k B.t = 1))) : D (B.entry S i j) = 0 := by
    exact B.pencil_entry_zero_of_short Q θ S (lt_of_not_ge fun h => hnot ((B.long_block_iff hj).mp h))
  have hsum : (∑ p, term p) = term p0 + term p1 + term p2 := by
    let P : Finset (Fin (B.t + 1) × Fin (B.t + 1)) := {p0, p1, p2}
    have he : (∑ p ∈ P, term p) = ∑ p, term p := by
      refine sum_subset (subset_univ _) fun p _ hp => ?_
      have hj : (p.2 : ℕ) ≤ B.t := by have := p.2.isLt; omega
      have hz : D (B.entry S p.1 p.2) = 0 := by
        apply hshort hj
        rintro (⟨hi, hj'⟩ | ⟨hi, hj', _⟩ | ⟨hi, hj', _⟩)
        · have ep : p = p0 := Prod.ext (Fin.ext hi) (Fin.ext hj')
          exact hp (by simp [P, ep])
        · have ep : p = p1 := Prod.ext (Fin.ext hi) (Fin.ext hj')
          exact hp (by simp [P, ep])
        · have ep : p = p2 := Prod.ext (Fin.ext hi) (Fin.ext (by change (p.2 : ℕ) = B.t - 1; omega))
          exact hp (by simp [P, ep])
      simp [term, hz]
    rw [← he]
    simp [P, sum_insert, h01, h02, h12, add_assoc]
  have hterm (i j : ℕ) (hij : i ≤ j) (hj : j < B.t + 1) :
      term (⟨i, by omega⟩, ⟨j, hj⟩) =
        (-1 : Lambda) ^ (i + j) * D (B.entry S i j) *
          (leadDet (B.entry S) i * g ^ (j - i) *
            leadDet (fun r c => B.entry S (j + 1 + r) (j + 1 + c)) (B.t - j)) := by
    change D (B.entry S i j) * cof M ⟨i, by omega⟩ ⟨j, hj⟩ = _
    rw [show M = Matrix.of (fun r c : Fin (B.t + 1) => B.entry S r c) from rfl,
      SeamHigh.cof_hessenberg _ (fun r c _ h => B.entry_hessenberg S h) hij hj]
    have hp : (∏ q ∈ Ico i j, B.entry S (q + 1) q) = g ^ (j - i) := by
      rw [show (∏ q ∈ Ico i j, B.entry S (q + 1) q) = ∏ _q ∈ Ico i j, g by
        exact prod_congr rfl (fun _ hq => hg _ (by have := (mem_Ico.mp hq).2; omega)),
        prod_const, Nat.card_Ico]
    rw [hp]
    ring
  have h0 : term p0 = (-1 : Lambda) ^ B.t * g ^ B.t * D (B.entry S 0 B.t) := by
    have hx := hterm 0 B.t (by omega) (by omega)
    change term p0 = _ at hx
    rw [hx]
    simp [leadDet_zero] <;> ring
  have h1 : term p1 = if B.k 0 = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
      B.entry S 0 0 * D (B.entry S 1 B.t) else 0 := by
    by_cases hk : B.k 0 = 1
    · have hx := hterm 1 B.t (by omega) (by omega)
      change term p1 = _ at hx
      have hs : (-1 : Lambda) ^ (1 + B.t) = (-1 : Lambda) ^ (B.t - 1) := by
        rw [show 1 + B.t = (B.t - 1) + 2 by omega, pow_add]
        norm_num
      simp [hk, hx, hs, leadDet_zero, leadDet_one_entry] <;> ring
    · have hz := hshort (i := 1) (j := B.t) le_rfl (by simp [hk])
      simp [p1, term, hk, hz]
  have h2 : term p2 = if B.k B.t = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
      B.entry S B.t B.t * D (B.entry S 0 (B.t - 1)) else 0 := by
    by_cases hk : B.k B.t = 1
    · have hx := hterm 0 (B.t - 1) (by omega) (by omega)
      change term p2 = _ at hx
      have hta : B.t - (B.t - 1) = 1 := by omega
      have htb : B.t - 1 + 1 = B.t := by omega
      simp [hk, hx, hta, htb, leadDet_zero, leadDet_one_entry] <;> ring
    · have hz := hshort (i := 0) (j := B.t - 1) (by omega) (by
        have hne : B.t - 1 ≠ B.t := by omega
        simp [hk, hne])
      simp [p2, term, hk, hz]
  change D M.det = _
  rw [derivation_det, ← sum_product', univ_product_univ]
  change (∑ p, term p) = _
  rw [hsum, h0, h1, h2]

end BandLattice

section RibbonPolynomial

open MvPolynomial

private abbrev NatPolynomial := MvPolynomial ℕ ℚ

/-- Embedding of the actual Schur ring in the indexing used by `RibbonWindow`. -/
noncomputable def windowRename : Lambda →ₐ[ℚ] NatPolynomial :=
  MvPolynomial.rename fun i : ℕ+ => (i : ℕ)

@[simp] private theorem windowRename_hh (j : ℤ) :
    windowRename (CornerGluing.hh j) = SkewPeriodComparison.hh j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · simp [CornerGluing.hh_of_neg hj, SkewPeriodComparison.hh, hj]
  · simp
  · let k : ℕ+ := ⟨j.toNat, by omega⟩
    have hk : ((k : ℕ) : ℤ) = j := by dsimp [k]; omega
    rw [← hk, CornerGluing.hh_pnat, windowRename, rename_X]
    have hp : (0 : ℤ) < (k : ℕ) := by exact_mod_cast k.pos
    simp [SkewPeriodComparison.hh, hp.not_gt, hp.ne']

private theorem ribbonPoly_insert_top {R : Type*} [CommRing R] {N b : ℕ} {T : Finset ℕ}
    (hb0 : 0 < b) (hbN : b < N) (hT : T ⊆ Ioo 0 b) :
    ribbonPoly (R := R) N (insert b T) =
      ribbonPoly N T - ribbonPoly b T * SkewPeriodComparison.hh ((N : ℤ) - b) := by
  have hnot : b ∉ T := fun h => (lt_irrefl b) (mem_Ioo.mp (hT h)).2
  rw [ribbonPoly, sum_powerset_insert hnot, ribbonPoly, ribbonPoly, sum_mul, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have hUb : ∀ x ∈ U, x < b := fun _ hx => (mem_Ioo.mp (hT (mem_powerset.mp hU hx))).2
  have hbU : b ∉ U := fun h => (lt_irrefl b) (hUb b h)
  let K := insert 0 (insert b U)
  have hK : ∀ x ∈ K, x ≤ b := by
    intro x hx
    simp only [K, mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Nat.zero_le _
    · exact le_rfl
    · exact (hUb x hx).le
  have hNn : (b, N) ∉ consecPairs K := by
    intro hp
    have h := hK _ (mem_product.mp (mem_filter.mp hp).1).2
    omega
  rw [card_insert_of_notMem hbU, pow_succ]
  change _ * chainProd (insert 0 (insert N (insert b U))) =
    -((-1 : MvPolynomial ℕ R) ^ #U * chainProd K * _)
  rw [show insert 0 (insert N (insert b U)) = insert N K by
    ext x; simp only [K, mem_insert]; tauto, chainProd,
    consecPairs_insert_top (show b ∈ K by simp [K]) hK hbN, prod_insert hNn]
  change _ * (SkewPeriodComparison.hh ((N : ℤ) - b) * chainProd K) = _
  ring

private theorem stripSchur_insert_top {R : Type*} [CommRing R] (h : ℤ → R)
    {r b : ℤ} {T : Finset ℤ} (hb0 : 0 < b) (hbr : b < r)
    (hT : ∀ x ∈ T, 0 < x ∧ x < b) :
    OutsideDeterminant.stripSchur h (insert b T) 0 r =
      OutsideDeterminant.stripSchur h T 0 b * h (r - b) -
      OutsideDeterminant.stripSchur h T 0 r := by
  have hnot : b ∉ T := fun hb => (lt_irrefl b) (hT b hb).2
  have hinnerT : OutsideDeterminant.innerCuts T 0 b = T := filter_true_of_mem hT
  have hinnerTr : OutsideDeterminant.innerCuts T 0 r = T :=
    filter_true_of_mem fun x hx => ⟨(hT x hx).1, (hT x hx).2.trans hbr⟩
  have hinnerBr : OutsideDeterminant.innerCuts (insert b T) 0 r = insert b T := by
    apply filter_true_of_mem
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hb0, hbr⟩
    · exact ⟨(hT x hx).1, (hT x hx).2.trans hbr⟩
  simp only [OutsideDeterminant.stripSchur, hinnerT, hinnerTr, hinnerBr]
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun x hx => (hT x hx).2.le) hnot] <;> rfl

private def intCuts (S : Finset ℕ) : Finset ℤ := S.image (fun i : ℕ => (i : ℤ))

/-- The cut polynomial removes exactly the top sign of the actual strip section. -/
theorem ribbonPoly_eq_normalized_strip {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 N) :
    ribbonPoly (R := ℚ) N S =
      (-1 : NatPolynomial) ^ #S *
        windowRename (OutsideDeterminant.stripSchur CornerGluing.hh
          (S.image (fun i : ℕ => (i : ℤ))) 0 N) := by
  change ribbonPoly (R := ℚ) N S = (-1 : NatPolynomial) ^ #S *
    windowRename (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) 0 N)
  induction S using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [ribbonPoly, powerset_empty, sum_singleton, card_empty, pow_zero, one_mul,
      insert_empty, intCuts, image_empty, OutsideDeterminant.stripSchur_empty, sub_zero,
      windowRename_hh]
    simpa using (chainProd_pair (R := ℚ) (Nat.zero_le N))
  | insert b T hb ih =>
    have hbb := mem_Ioo.mp (hS (mem_insert_self b T))
    have hTb : T ⊆ Ioo 0 b := fun x hx =>
      mem_Ioo.mpr ⟨(mem_Ioo.mp (hS (mem_insert_of_mem hx))).1, hb x hx⟩
    have hTN : T ⊆ Ioo 0 N := fun _ hx => hS (mem_insert_of_mem hx)
    have hbT : b ∉ T := fun h => (lt_irrefl b) (hb b h)
    have hTz : ∀ x ∈ intCuts T, 0 < x ∧ x < (b : ℤ) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy0, hyb⟩ := mem_Ioo.mp (hTb hy)
      exact ⟨by exact_mod_cast hy0, by exact_mod_cast hyb⟩
    rw [ribbonPoly_insert_top hbb.1 hbb.2 hTb, ih hN hTN, ih hbb.1 hTb,
      show intCuts (insert b T) = insert (b : ℤ) (intCuts T) from image_insert _ _ _,
      stripSchur_insert_top CornerGluing.hh (by exact_mod_cast hbb.1)
        (by exact_mod_cast hbb.2) hTz,
      card_insert_of_notMem hbT, pow_succ, map_sub, map_mul, windowRename_hh]
    ring

end RibbonPolynomial

section Marking

open MvPolynomial

private theorem chain_mark (D : Derivation ℚ NatPolynomial NatPolynomial) (K : Finset ℕ) :
    D (chainProd K) =
      ∑ p ∈ consecPairs K, D (SkewPeriodComparison.hh ((p.2 : ℤ) - p.1)) *
        chainProd (K.filter (· ≤ p.1)) * chainProd (K.filter (p.2 ≤ ·)) := by
  rw [chainProd, derivation_prod]
  refine sum_congr rfl fun p hp => ?_
  have he : (consecPairs K).erase p =
      consecPairs (K.filter (· ≤ p.1)) ∪ consecPairs (K.filter (p.2 ≤ ·)) := by
    ext ⟨u, v⟩
    simp only [consecPairs, mem_filter, mem_product] at hp
    simp only [mem_erase, mem_union, consecPairs, mem_filter, mem_product]
    grind
  have hd : Disjoint (consecPairs (K.filter (· ≤ p.1)))
      (consecPairs (K.filter (p.2 ≤ ·))) := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ h₁ h₂
    simp only [consecPairs, mem_filter, mem_product] at hp h₁ h₂
    omega
  rw [he, prod_union hd]
  change (chainProd _ * chainProd _) * _ = _
  ring

private theorem marked_chain_endpoints {N : ℕ} (hN : 0 < N) {S B : Finset ℕ}
    (hS : S ⊆ Ioo 0 N) (hB : B ⊆ S) :
    consecPairs (insert 0 (insert N B)) =
      ((insert 0 S) ×ˢ (insert N S)).filter fun p =>
        p.1 < p.2 ∧ Adm N S S p.1 p.2 B := by
  have hSI : ∀ x ∈ S, 0 < x ∧ x < N := fun _ hx => mem_Ioo.mp (hS hx)
  have hBI : ∀ x ∈ B, 0 < x ∧ x < N := fun x hx => hSI x (hB hx)
  ext ⟨l, z⟩
  simp only [consecPairs, Adm, mem_filter, mem_product, mem_insert]
  grind

private theorem signed_marked_block
    (d : NatPolynomial) {N l z : ℕ} {T₁ T₂ : Finset ℕ} (hlz : l < z) (hzN : z ≤ N)
    (hT₁ : T₁ ⊆ Ioo 0 l) (hT₂ : T₂ ⊆ Ioo z N) :
    let B := T₁ ∪ T₂ ∪ midSet N l z
    let K := insert 0 (insert N B)
    (-1) ^ #B * d * chainProd (K.filter (· ≤ l)) * chainProd (K.filter (z ≤ ·)) =
      (-1) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) * d *
        ((-1) ^ #T₁ * chainProd (insert 0 (insert l T₁))) *
        ((-1) ^ #T₂ * chainProd (insert z (insert N T₂))) := by
  simp only [subset_iff, mem_Ioo] at hT₁ hT₂
  dsimp only
  let K := insert 0 (insert N (T₁ ∪ T₂ ∪ midSet N l z))
  have h₁ : K.filter (· ≤ l) = insert 0 (insert l T₁) := by
    ext x
    simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]
    grind
  have h₂ : K.filter (z ≤ ·) = insert z (insert N T₂) := by
    ext x
    simp only [K, midSet, mem_filter, mem_insert, mem_union, mem_singleton]
    grind
  have hd₁ : Disjoint T₁ T₂ := by
    rw [disjoint_left]
    intro x hx hy
    have := hT₁ hx
    have := hT₂ hy
    omega
  have hd₂ : Disjoint (T₁ ∪ T₂) (midSet N l z) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [midSet, mem_filter, mem_insert, mem_singleton] at hy
    rcases mem_union.mp hx with hx | hx
    · have := hT₁ hx; omega
    · have := hT₂ hx; omega
  have hmid : #(midSet N l z) = (if 0 < l then 1 else 0) + (if z < N then 1 else 0) := by
    have hset : midSet N l z =
        (if 0 < l then {l} else ∅) ∪ (if z < N then {z} else ∅) := by
      ext x
      simp only [midSet, mem_filter, mem_insert, mem_union, mem_singleton]
      split_ifs <;> simp <;> omega
    rw [hset]
    split_ifs <;> simp [hlz.ne]
  rw [h₁, h₂, card_union_of_disjoint hd₂, card_union_of_disjoint hd₁, hmid, pow_add, pow_add]
  ring

/-- Differentiate one block of the ribbon coarsening. The factors on its two sides are exactly
the independent prefix and suffix cut sums, including when one side is empty. -/
theorem derivation_ribbonPoly_eq_marked (D : Derivation ℚ NatPolynomial NatPolynomial)
    {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Ioo 0 N) :
    D (ribbonPoly N S) =
      ∑ l ∈ insert 0 S, ∑ z ∈ insert N S,
        if l < z then
          (-1) ^ ((if 0 < l then 1 else 0) + (if z < N then 1 else 0)) *
            D (SkewPeriodComparison.hh ((z : ℤ) - l)) *
            ribbonPoly l (S ∩ Ioo 0 l) * ribbonPoly (N - z) ((S ∩ Ioo z N).image (· - z))
        else 0 := by
  let K (B : Finset ℕ) := insert 0 (insert N B)
  let f (l z : ℕ) (B : Finset ℕ) := (-1 : NatPolynomial) ^ #B *
    D (SkewPeriodComparison.hh ((z : ℤ) - l)) *
    chainProd ((K B).filter (· ≤ l)) * chainProd ((K B).filter (z ≤ ·))
  have hterm (B : Finset ℕ) (hB : B ∈ S.powerset) :
      D ((-1 : NatPolynomial) ^ #B * chainProd (K B)) =
        ∑ l ∈ insert 0 S, ∑ z ∈ insert N S,
          if l < z ∧ Adm N S S l z B then f l z B else 0 := by
    have hconst : D ((-1 : NatPolynomial) ^ #B) = 0 := by
      rw [show (-1 : NatPolynomial) ^ #B = algebraMap ℚ NatPolynomial ((-1 : ℚ) ^ #B)
        by simp, Derivation.map_algebraMap]
    rw [Derivation.leibniz, hconst]
    simp only [smul_eq_mul, mul_zero, add_zero, chain_mark, mul_sum]
    rw [← sum_product', ← sum_filter, ← marked_chain_endpoints hN hS (mem_powerset.mp hB)]
    refine sum_congr rfl fun p _ => ?_
    simp only [f]
    ring
  rw [ribbonPoly, map_sum, sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  by_cases hlz : l < z
  · have hlS : 0 < l → l < N → l ∈ S := fun h _ => (mem_insert.mp hl).resolve_left h.ne'
    have hzS : 0 < z → z < N → z ∈ S := fun _ h => (mem_insert.mp hz).resolve_left h.ne
    have hzN : z ≤ N := (mem_insert.mp hz).elim Eq.le (fun h => (mem_Ioo.mp (hS h)).2.le)
    simp only [hlz, true_and, ite_true]
    rw [← sum_filter, show S.powerset = (S ∪ S).powerset by rw [union_self],
      ← sum_reindex hS hS hlz.le hlS hzS, ribbonPoly, ribbonPoly_shift hzN,
      mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun T₁ hT₁ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun T₂ hT₂ => ?_
    dsimp only [f, K]
    rw [signed_marked_block _ hlz hzN ((mem_powerset.mp hT₁).trans inter_subset_right)
      ((mem_powerset.mp hT₂).trans inter_subset_right)]
    ring
  · simp [hlz]

end Marking

section Window

open MvPolynomial

private noncomputable def polynomialPencil (L : ℕ) (Q θ : ℚ) :
    Derivation ℚ NatPolynomial NatPolynomial :=
  mkDerivation ℚ fun j => C (Q * (((j : ℤ) - L : ℤ) : ℚ) + θ) *
    SkewPeriodComparison.hh ((j : ℤ) - L)

private theorem polynomialPencil_hh {L : ℕ} (hL : 0 < L) (Q θ : ℚ) (j : ℤ) :
    polynomialPencil L Q θ (SkewPeriodComparison.hh j) =
      C (Q * ((j - L : ℤ) : ℚ) + θ) * SkewPeriodComparison.hh (j - L) := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hs : j - L < 0 := by omega
    simp only [SkewPeriodComparison.hh, ite_eq_left hj, map_zero, ite_eq_left hs, mul_zero]
  · have hs : (0 : ℤ) - L < 0 := by omega
    simp only [SkewPeriodComparison.hh_zero, Derivation.map_one_eq_zero,
      show SkewPeriodComparison.hh (R := ℚ) ((0 : ℤ) - L) = 0 by
        rw [SkewPeriodComparison.hh, ite_eq_left hs], mul_zero]
  · have hj' : (j.toNat : ℤ) = j := by omega
    have he : (SkewPeriodComparison.hh j : NatPolynomial) = X j.toNat := by
      simp [SkewPeriodComparison.hh, hj.not_gt, hj.ne']
    rw [he, polynomialPencil, mkDerivation_X, hj']

private theorem pencil_hh {L : ℕ} (hL : 0 < L) (Q θ : ℚ) (j : ℤ) :
    pencil L Q θ (CornerGluing.hh j) =
      C (Q * ((j - L : ℤ) : ℚ) + θ) * CornerGluing.hh (j - L) := by
  change pencil L Q θ (SkewGluing.hh j) =
    C (Q * ((j - L : ℤ) : ℚ) + θ) * SkewGluing.hh (j - L)
  rw [pencil, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply,
    Response.weightDer_hh hL, Response.hallDer_hh hL]
  simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, map_intCast]
  ring

private theorem windowRename_pencil_hh {L : ℕ} (hL : 0 < L) (Q θ : ℚ) (j : ℤ) :
    windowRename (pencil L Q θ (CornerGluing.hh j)) =
      polynomialPencil L Q θ (windowRename (CornerGluing.hh j)) := by
  rw [pencil_hh hL, map_mul, windowRename_hh, windowRename_hh, polynomialPencil_hh hL]
  exact congrArg (fun c => c * SkewPeriodComparison.hh (j - L)) (windowRename.commutes _)

private theorem windowRename_pencil_strip {L : ℕ} (hL : 0 < L) (Q θ : ℚ)
    (S : Finset ℤ) (c r : ℤ) :
    windowRename (pencil L Q θ (OutsideDeterminant.stripSchur CornerGluing.hh S c r)) =
      polynomialPencil L Q θ (windowRename (OutsideDeterminant.stripSchur CornerGluing.hh S c r)) := by
  unfold OutsideDeterminant.stripSchur
  generalize (OutsideDeterminant.innerCuts S c r).sort (· ≥ ·) = K
  induction K generalizing r with
  | nil => exact windowRename_pencil_hh hL Q θ _
  | cons k K ih =>
    simp only [OutsideDeterminant.ribList, map_sub, map_add, map_mul, Derivation.leibniz,
      smul_eq_mul, ih, windowRename_pencil_hh hL]

/-- The actual first window of the merged strip. -/
def firstCuts (S : Finset ℕ) (N : ℕ) : Finset ℕ := S ∩ Ioo 0 N

/-- The last window, translated back by its shift. -/
def lastCuts (S : Finset ℕ) (L N : ℕ) : Finset ℕ := (S ∩ Ioo L (L + N)).image (· - L)

private theorem mem_first_window {S : Finset ℕ} {l N : ℕ} (hN : 0 < N) :
    l ∈ leftSet N (firstCuts S N) (decide (N ∈ S)) ↔ l ∈ insert 0 S ∧ l ≤ N := by
  simp only [mem_leftSet, firstCuts, mem_insert, mem_inter, mem_Ioo, decide_eq_true_eq]
  grind

private theorem mem_last_window {S : Finset ℕ} {z L N : ℕ} :
    z ∈ rightSet N (lastCuts S L N) (decide (L ∈ S)) ↔
      L + z ∈ insert (L + N) S ∧ z ≤ N := by
  have hm : z ∈ lastCuts S L N ↔ (L + z ∈ S ∧ 0 < z ∧ z < N) := by
    simp only [lastCuts, mem_image, mem_inter, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx, hl, hn⟩, he⟩
      have he' : L + z = x := by omega
      exact ⟨by simpa only [he'] using hx, by omega, by omega⟩
    · rintro ⟨hx, hl, hn⟩
      exact ⟨L + z, ⟨hx, by omega, by omega⟩, by omega⟩
  simp only [mem_rightSet, hm, decide_eq_true_eq, mem_insert]
  grind

private theorem prefix_window_cuts {l N : ℕ} (hl : l ≤ N) (S : Finset ℕ) :
    firstCuts S N ∩ Ioo 0 l = S ∩ Ioo 0 l := by
  ext x
  simp only [firstCuts, mem_inter, mem_Ioo]
  grind

private theorem suffix_window_cuts (S : Finset ℕ) (z L N : ℕ) :
    ((lastCuts S L N ∩ Ioo z N).image (· - z)) =
      ((S ∩ Ioo (L + z) (L + N)).image (· - (L + z))) := by
  ext y
  simp only [lastCuts, mem_image, mem_inter, mem_Ioo]
  constructor
  · rintro ⟨w, ⟨⟨x, ⟨hx, hLx, hxN⟩, hxw⟩, hzw, hwN⟩, hwy⟩
    exact ⟨x, ⟨hx, by omega, hxN⟩, by omega⟩
  · rintro ⟨x, ⟨hx, hz, hxN⟩, hxy⟩
    exact ⟨x - L, ⟨⟨x, ⟨hx, by omega, hxN⟩, rfl⟩, by omega, by omega⟩, by omega⟩

private theorem polynomialPencil_ribbonPoly_eq_windowSum {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (Q θ : ℚ) {S : Finset ℕ} (hS : S ⊆ Ioo 0 (L + N)) :
    polynomialPencil L Q θ (ribbonPoly (L + N) S) =
      windowSum Q θ N (firstCuts S N) (lastCuts S L N) (decide (N ∈ S)) (decide (L ∈ S)) := by
  let M := L + N
  let lset := leftSet N (firstCuts S N) (decide (N ∈ S))
  let rset := rightSet N (lastCuts S L N) (decide (L ∈ S))
  let big := ((insert 0 S) ×ˢ (insert M S)).filter fun p => p.1 + L ≤ p.2
  let small := (lset ×ˢ rset).filter fun p => p.1 ≤ p.2
  let f (p : ℕ × ℕ) : NatPolynomial :=
    (-1) ^ ((if 0 < p.1 then 1 else 0) + (if p.2 < M then 1 else 0)) *
      polynomialPencil L Q θ (SkewPeriodComparison.hh ((p.2 : ℤ) - p.1)) *
      ribbonPoly p.1 (S ∩ Ioo 0 p.1) *
      ribbonPoly (M - p.2) ((S ∩ Ioo p.2 M).image (· - p.2))
  let g (p : ℕ × ℕ) : NatPolynomial :=
    (-1) ^ ((if 0 < p.1 then 1 else 0) + (if p.2 < N then 1 else 0)) *
      C (Q * ((p.2 - p.1 : ℕ) : ℚ) + θ) * SkewPeriodComparison.hh ((p.2 : ℤ) - p.1) *
      ribbonPoly p.1 (firstCuts S N ∩ Ioo 0 p.1) *
      ribbonPoly (N - p.2) ((lastCuts S L N ∩ Ioo p.2 N).image (· - p.2))
  have hfull : polynomialPencil L Q θ (ribbonPoly (L + N) S) = ∑ p ∈ big, f p := by
    rw [derivation_ribbonPoly_eq_marked _ (by omega) hS, ← sum_product']
    unfold big
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 + L ≤ p.2
    · simp [hp, show p.1 < p.2 by omega, f, M]
    · have hp' : (p.2 : ℤ) - p.1 - L < 0 := by omega
      by_cases hlt : p.1 < p.2
      · simp [hp, hlt, f, M, polynomialPencil_hh hL,
          show SkewPeriodComparison.hh (R := ℚ) ((p.2 : ℤ) - p.1 - L) = 0 by
            simp [SkewPeriodComparison.hh, hp']]
      · simp [hp, hlt]
  have hsmall : windowSum Q θ N (firstCuts S N) (lastCuts S L N)
      (decide (N ∈ S)) (decide (L ∈ S)) = ∑ p ∈ small, g p := by
    rw [windowSum, ← sum_product']
    unfold small
    rw [sum_filter] <;> rfl
  rw [hfull, hsmall]
  symm
  refine sum_nbij' (fun p => (p.1, L + p.2)) (fun p => (p.1, p.2 - L)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, z⟩ hp
    simp only [small, mem_filter, mem_product, lset, rset, mem_first_window hN, mem_last_window]
      at hp
    simp only [big, mem_filter, mem_product, M]
    exact ⟨⟨hp.1.1.1, hp.1.2.1⟩, by omega⟩
  · rintro ⟨l, r⟩ hp
    simp only [big, mem_filter, mem_product, M] at hp
    have hrM : r ≤ L + N := (mem_insert.mp hp.1.2).elim Eq.le
      (fun h => (mem_Ioo.mp (hS h)).2.le)
    have hrL : L + (r - L) = r := by omega
    simp only [small, mem_filter, mem_product, lset, rset, mem_first_window hN, mem_last_window]
    exact ⟨⟨⟨hp.1.1, by omega⟩, ⟨by simpa only [hrL] using hp.1.2, by omega⟩⟩, by omega⟩
  · rintro ⟨l, z⟩ _
    simp
  · rintro ⟨l, r⟩ hp
    simp only [big, mem_filter, mem_product] at hp
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨l, z⟩ hp
    simp only [small, mem_filter, mem_product, lset, rset, mem_first_window hN, mem_last_window]
      at hp
    dsimp [f, g, M]
    rw [prefix_window_cuts hp.1.1.2, suffix_window_cuts]
    have hd : (L : ℤ) + z - l - L = (z : ℤ) - l := by omega
    have hc : ((z : ℤ) - l) = ((z - l : ℕ) : ℤ) := by omega
    have hq : (((z : ℤ) - l : ℤ) : ℚ) = ((z - l : ℕ) : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ℚ)) hc
    have hcoef : (((L : ℤ) + z - l - L : ℤ) : ℚ) = ((z - l : ℕ) : ℚ) :=
      (congrArg (fun k : ℤ => (k : ℚ)) hd).trans hq
    have hshifted : polynomialPencil L Q θ
        (SkewPeriodComparison.hh ((L : ℤ) + z - l)) =
        C (Q * ((z - l : ℕ) : ℚ) + θ) * SkewPeriodComparison.hh ((z : ℤ) - l) := by
      calc
        _ = C (Q * (((L : ℤ) + z - l - L : ℤ) : ℚ) + θ) *
            SkewPeriodComparison.hh ((L : ℤ) + z - l - L) :=
          polynomialPencil_hh hL Q θ _
        _ = _ := by rw [hcoef, hd]
    rw [hshifted]
    simp only [show (L + z < L + N) ↔ z < N by omega,
      show L + N - (L + z) = N - z by omega]
    ring

/-- The shift of the full actual strip, with its top sign removed, is the complete window sum.
The flagged terms with shifted length zero are included in the reindexing. -/
theorem pencil_normalized_strip_eq_windowSum {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (Q θ : ℚ) {S : Finset ℕ} (hS : S ⊆ Ioo 0 (L + N)) :
    (-1 : NatPolynomial) ^ #S *
        windowRename (pencil L Q θ (OutsideDeterminant.stripSchur CornerGluing.hh
          (S.image (fun s : ℕ => (s : ℤ))) 0 ((L + N : ℕ) : ℤ))) =
      windowSum Q θ N (firstCuts S N) (lastCuts S L N) (decide (N ∈ S)) (decide (L ∈ S)) := by
  rw [← polynomialPencil_ribbonPoly_eq_windowSum hL hN Q θ hS,
    ribbonPoly_eq_normalized_strip (by omega) hS, windowRename_pencil_strip hL,
    Derivation.leibniz]
  have hsign : polynomialPencil L Q θ ((-1 : NatPolynomial) ^ #S) = 0 := by
    rw [show (-1 : NatPolynomial) ^ #S = algebraMap ℚ NatPolynomial ((-1 : ℚ) ^ #S)
      by simp, Derivation.map_algebraMap]
  simp [hsign, smul_eq_mul]

end Window

section Normalization

open MvPolynomial

/-- The cut set of a section beginning at `c`, in section coordinates. -/
def sectionCuts (S : Finset ℕ) (c r : ℕ) : Finset ℕ :=
  (S ∩ Ioo c r).image (· - c)

theorem sectionCuts_interior (S : Finset ℕ) (c r : ℕ) :
    sectionCuts S c r ⊆ Ioo 0 (r - c) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  obtain ⟨hyc, hyr⟩ := mem_Ioo.mp (mem_inter.mp hy).2
  exact mem_Ioo.mpr ⟨by omega, by omega⟩

private theorem sectionCuts_card (S : Finset ℕ) (c r : ℕ) :
    #(sectionCuts S c r) = #(S ∩ Ioo c r) := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hxc := (mem_Ioo.mp (mem_inter.mp (mem_coe.mp hx)).2).1
  have hyc := (mem_Ioo.mp (mem_inter.mp (mem_coe.mp hy)).2).1
  change x - c = y - c at he
  omega

private theorem sectionCuts_zero (S : Finset ℕ) (r : ℕ) :
    sectionCuts S 0 r = firstCuts S r := by simp [sectionCuts, firstCuts]

private theorem stripSchur_eq_section (S : Finset ℕ) {c r : ℕ} (hcr : c ≤ r) :
    OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r =
      OutsideDeterminant.stripSchur CornerGluing.hh (intCuts (sectionCuts S c r)) 0 (r - c : ℕ) := by
  have hinner : OutsideDeterminant.innerCuts (intCuts S) (c : ℤ) r =
      intCuts (S ∩ Ioo c r) := by
    ext y
    simp only [OutsideDeterminant.innerCuts, intCuts, mem_filter, mem_image, mem_inter, mem_Ioo]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxc, hxr⟩
      exact ⟨x, ⟨hx, by exact_mod_cast hxc, by exact_mod_cast hxr⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxc, hxr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by exact_mod_cast hxc, by exact_mod_cast hxr⟩
  have himage : (intCuts (S ∩ Ioo c r)).image (· - (c : ℤ)) =
      intCuts (sectionCuts S c r) := by
    simp only [intCuts, sectionCuts, image_image]
    refine image_congr fun x hx => ?_
    have h := (mem_Ioo.mp (mem_inter.mp (mem_coe.mp hx)).2).1
    simp only [Function.comp_apply, Nat.cast_sub h.le]
  have h := OutsideDeterminant.stripSchur_sub CornerGluing.hh
    (OutsideDeterminant.innerCuts (intCuts S) (c : ℤ) r) c c r
  rw [sub_self, hinner, himage, ← Nat.cast_sub hcr, ← hinner,
    OutsideDeterminant.stripSchur_innerCuts] at h
  exact h.symm

private theorem sign_sq (n : ℕ) :
    (-1 : NatPolynomial) ^ n * (-1 : NatPolynomial) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem without_sign {n : ℕ} {P T : NatPolynomial}
    (h : P = (-1 : NatPolynomial) ^ n * T) : T = (-1 : NatPolynomial) ^ n * P := by
  rw [h, ← mul_assoc, sign_sq, one_mul]

/-- The unnormalized section differs from its cut polynomial by the actual row sign. -/
theorem windowRename_strip_eq_ribbonPoly (S : Finset ℕ) {c r : ℕ} (hcr : c < r) :
    windowRename (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r) =
      (-1 : NatPolynomial) ^ #(sectionCuts S c r) * ribbonPoly (r - c) (sectionCuts S c r) := by
  rw [stripSchur_eq_section S hcr.le]
  exact without_sign (ribbonPoly_eq_normalized_strip (Nat.sub_pos_of_lt hcr)
    (sectionCuts_interior S c r))

private theorem card_cut_overlap {S : Finset ℕ} {b n M : ℕ}
    (hS : S ⊆ Ioo 0 M) (hbn : b < n) (hnM : n < M) :
    #(sectionCuts S 0 n) + #(sectionCuts S b M) = #S + #(sectionCuts S b n) := by
  simp only [sectionCuts_card]
  have hUnion : (S ∩ Ioo 0 n) ∪ (S ∩ Ioo b M) = S := by
    have h : ∀ x ∈ S, 0 < x ∧ x < M := fun _ hx => mem_Ioo.mp (hS hx)
    ext x
    simp only [mem_union, mem_inter, mem_Ioo]
    grind
  have hInter : (S ∩ Ioo 0 n) ∩ (S ∩ Ioo b M) = S ∩ Ioo b n := by
    ext x
    simp only [mem_inter, mem_Ioo]
    grind
  simpa only [hUnion, hInter] using
    (card_union_add_card_inter (S ∩ Ioo 0 n) (S ∩ Ioo b M)).symm

private theorem correction_sign {t s p q b : ℕ} (ht : 0 < t) (hc : p + q = s + b) :
    (-1 : NatPolynomial) ^ (s + t) * (-1 : NatPolynomial) ^ (t - 1) *
      (-1 : NatPolynomial) ^ p * (-1 : NatPolynomial) ^ q = -((-1 : NatPolynomial) ^ b) := by
  have hpow : (s + t) + (t - 1) + p + q = 2 * (s + (t - 1)) + b + 1 := by omega
  rw [← pow_add, ← pow_add, ← pow_add, hpow, pow_succ, pow_add, pow_mul]
  norm_num

/-- Algebraic cancellation at one minimal end; the overlap is the actual common component. -/
private theorem normalize_correction {t s p q b : ℕ} (ht : 0 < t) (hc : p + q = s + b)
    {g A G X Y : NatPolynomial} {μ : ℚ}
    (hg : g = (-1 : NatPolynomial) ^ b * G)
    (hX : X = (-1 : NatPolynomial) ^ p * A)
    (hY : Y = (-1 : NatPolynomial) ^ q * (μ • G)) :
    (-1 : NatPolynomial) ^ (s + t) *
        ((-1 : NatPolynomial) ^ (t - 1) * g ^ (t - 1) * X * Y) =
      -(g ^ t * (μ • A)) := by
  rw [hX, hY]
  simp only [MvPolynomial.smul_eq_C_mul]
  calc
    _ = ((-1 : NatPolynomial) ^ (s + t) * (-1 : NatPolynomial) ^ (t - 1) *
          (-1 : NatPolynomial) ^ p * (-1 : NatPolynomial) ^ q) *
          g ^ (t - 1) * C μ * A * G := by ring
    _ = -(g ^ (t - 1) * (((-1 : NatPolynomial) ^ b) * G) * (C μ * A)) := by
      rw [correction_sign ht hc]
      ring
    _ = _ := by rw [← hg, ← pow_succ, show t - 1 + 1 = t by omega]

namespace BandLattice

variable (B : BandLattice)

/-- The total length of the full merged strip. -/
def span : ℕ := B.sink B.t

theorem span_eq : B.span = B.shift + (B.a + B.m) := by
  have h := B.shift_add
  unfold span sink
  omega

theorem first_minimal_positions (hk : B.k 0 = 1) :
    B.source 1 = B.a ∧ B.sink 0 = B.a + B.m := by
  have h := B.source_succ 0
  simp only [Nat.zero_add, B.source_zero, hk, Nat.mul_one, zero_add] at h
  exact ⟨h, by simp [sink, h, add_comm]⟩

theorem last_minimal_positions (hk : B.k B.t = 1) :
    B.source B.t = B.shift ∧ B.sink (B.t - 1) = B.shift + B.m := by
  have h := B.source_succ B.t
  have hd := B.shift_add
  rw [hk, Nat.mul_one] at h
  have hs : B.source B.t = B.shift := by omega
  exact ⟨hs, by simp [sink, show B.t - 1 + 1 = B.t by have := B.t_pos; omega, hs, add_comm]⟩

/-- Scalar of the complementary pencil at a first minimal end. -/
def firstCorrection (S : Finset ℕ) (Q θ : ℚ) : ℚ :=
  B.m * Q + (1 - ((decide (B.a ∈ lastCuts S B.shift (B.a + B.m)) : Bool).toNat : ℚ)) * θ

/-- Scalar of the complementary pencil at a last minimal end. -/
def lastCorrection (S : Finset ℕ) (Q θ : ℚ) : ℚ :=
  B.m * Q + (1 - ((decide (B.m ∈ firstCuts S (B.a + B.m)) : Bool).toNat : ℚ)) * θ

/-- The corrected polynomial, including the optional seam in each actual minimal-end correction. -/
noncomputable def correctedWindow (S : Finset ℕ) (Q θ : ℚ) : NatPolynomial :=
  let N := B.a + B.m
  let A := firstCuts S N
  let C := lastCuts S B.shift N
  windowSum Q θ N A C (decide (N ∈ S)) (decide (B.shift ∈ S)) -
    (if B.k 0 = 1 then B.firstCorrection S Q θ • ribbonPoly N A else 0) -
    (if B.k B.t = 1 then B.lastCorrection S Q θ • ribbonPoly N C else 0)

/-- The normalized complementary response of the long section on the right at a first end. -/
def FirstComplement (S : Finset ℕ) (Q θ : ℚ) : Prop :=
  B.k 0 = 1 →
    let T := sectionCuts S B.a B.span
    windowSum Q θ B.m (firstCuts T B.m) (lastCuts T B.shift B.m)
        (decide (B.m ∈ T)) (decide (B.shift ∈ T)) =
      B.firstCorrection S Q θ • ribbonPoly B.m (sectionCuts S B.a (B.a + B.m))

/-- The normalized complementary response of the long section on the left at a last end. -/
def LastComplement (S : Finset ℕ) (Q θ : ℚ) : Prop :=
  B.k B.t = 1 →
    let T := sectionCuts S 0 (B.shift + B.m)
    windowSum Q θ B.m (firstCuts T B.m) (lastCuts T B.shift B.m)
        (decide (B.m ∈ T)) (decide (B.shift ∈ T)) =
      B.lastCorrection S Q θ • ribbonPoly B.m (sectionCuts S B.shift (B.shift + B.m))

theorem pencil_normalized_section {c r L N : ℕ} (hc : c < r) (he : r - c = L + N)
    (hL : 0 < L) (hN : 0 < N) (Q θ : ℚ) (S : Finset ℕ) :
    let T := sectionCuts S c r
    (-1 : NatPolynomial) ^ #T *
        windowRename (pencil L Q θ (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) c r)) =
      windowSum Q θ N (firstCuts T N) (lastCuts T L N) (decide (N ∈ T)) (decide (L ∈ T)) := by
  dsimp only
  rw [stripSchur_eq_section S hc.le, he]
  exact pencil_normalized_strip_eq_windowSum hL hN Q θ
    (he ▸ sectionCuts_interior S c r)

/-- The signed derivative of the outside board factors as the actual component power times
the complete corrected window polynomial. No quotient or nonvanishing assumption is needed for
this cross-multiplied identity. -/
theorem pencil_leadDet_eq_correctedWindow (Q θ : ℚ) {S : Finset ℕ}
    (hS : S ⊆ Ioo 0 B.span) (g : Lambda)
    (hg : ∀ q < B.t, B.entry (intCuts S) (q + 1) q = g)
    (hFirst : B.FirstComplement S Q θ) (hLast : B.LastComplement S Q θ) :
    (-1 : NatPolynomial) ^ (#S + B.t) *
        windowRename (pencil B.shift Q θ (leadDet (B.entry (intCuts S)) (B.t + 1))) =
      (windowRename g) ^ B.t * B.correctedWindow S Q θ := by
  let N := B.a + B.m
  let A := firstCuts S N
  let Cw := lastCuts S B.shift N
  let D := pencil B.shift Q θ
  let W := windowSum Q θ N A Cw (decide (N ∈ S)) (decide (B.shift ∈ S))
  let s := (-1 : NatPolynomial) ^ (#S + B.t)
  let g' := windowRename g
  have ht := B.t_pos
  have ha := B.a_pos
  have hL := B.shift_pos
  have hm := B.m_pos
  have hN : 0 < N := by omega
  have hM : B.span = B.shift + N := B.span_eq
  have hfull : (-1 : NatPolynomial) ^ #S *
      windowRename (D (B.entry (intCuts S) 0 B.t)) = W := by
    unfold D BandLattice.entry
    rw [B.source_zero]
    change (-1 : NatPolynomial) ^ #S * windowRename
      (pencil B.shift Q θ (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) 0 B.span)) = W
    rw [hM]
    exact pencil_normalized_strip_eq_windowSum hL hN Q θ (hM ▸ hS)
  have hfullTerm : s * windowRename ((-1 : Lambda) ^ B.t * g ^ B.t *
      D (B.entry (intCuts S) 0 B.t)) = g' ^ B.t * W := by
    simp only [s, pow_add, map_mul, map_pow, map_neg, map_one]
    calc
      _ = g' ^ B.t * ((-1 : NatPolynomial) ^ B.t * (-1 : NatPolynomial) ^ B.t) *
          ((-1 : NatPolynomial) ^ #S * windowRename (D (B.entry (intCuts S) 0 B.t))) := by ring
      _ = _ := by rw [sign_sq, mul_one, hfull]
  have hfirstTerm (hk : B.k 0 = 1) : s * windowRename
      ((-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) * B.entry (intCuts S) 0 0 *
        D (B.entry (intCuts S) 1 B.t)) =
        -(g' ^ B.t * (B.firstCorrection S Q θ • ribbonPoly N A)) := by
    obtain ⟨hu, hw⟩ := B.first_minimal_positions hk
    let T := sectionCuts S B.a B.span
    let Gc := sectionCuts S B.a N
    have hTN : B.span - B.a = B.shift + B.m := by omega
    have hG : g' = (-1 : NatPolynomial) ^ #Gc * ribbonPoly B.m Gc := by
      unfold g'
      rw [← hg 0 ht, entry, hu, hw]
      simpa [Gc, N] using windowRename_strip_eq_ribbonPoly S
        (show B.a < B.a + B.m by omega)
    have hX : windowRename (B.entry (intCuts S) 0 0) =
        (-1 : NatPolynomial) ^ #A * ribbonPoly N A := by
      rw [entry, B.source_zero, hw]
      simpa [A, N, sectionCuts_zero] using
        windowRename_strip_eq_ribbonPoly S (show 0 < B.a + B.m by omega)
    have hY : windowRename (D (B.entry (intCuts S) 1 B.t)) =
        (-1 : NatPolynomial) ^ #T * (B.firstCorrection S Q θ • ribbonPoly B.m Gc) := by
      apply without_sign
      rw [entry, hu]
      change B.firstCorrection S Q θ • ribbonPoly B.m Gc =
        (-1 : NatPolynomial) ^ #T * windowRename (pencil B.shift Q θ
          (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S) B.a B.span))
      rw [pencil_normalized_section (by omega : B.a < B.span) hTN hL hm Q θ S]
      exact (hFirst hk).symm
    have hcard : #A + #T = #S + #Gc := by
      simpa [A, T, Gc, sectionCuts_zero] using
        card_cut_overlap hS (show B.a < N by omega) (show N < B.span by omega)
    simpa only [s, g', map_mul, map_pow, map_neg, map_one] using
      normalize_correction ht hcard hG hX hY
  have hlastTerm (hk : B.k B.t = 1) : s * windowRename
      ((-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) * B.entry (intCuts S) B.t B.t *
        D (B.entry (intCuts S) 0 (B.t - 1))) =
        -(g' ^ B.t * (B.lastCorrection S Q θ • ribbonPoly N Cw)) := by
    obtain ⟨hu, hw⟩ := B.last_minimal_positions hk
    let T := sectionCuts S 0 (B.shift + B.m)
    let Gc := sectionCuts S B.shift (B.shift + B.m)
    have hCeq : sectionCuts S B.shift B.span = Cw := by
      unfold Cw lastCuts sectionCuts
      rw [hM]
    have hG : g' = (-1 : NatPolynomial) ^ #Gc * ribbonPoly B.m Gc := by
      unfold g'
      rw [← hg (B.t - 1) (by omega), show B.t - 1 + 1 = B.t by omega, entry, hu, hw]
      simpa [Gc] using windowRename_strip_eq_ribbonPoly S
        (show B.shift < B.shift + B.m by omega)
    have hX : windowRename (B.entry (intCuts S) B.t B.t) =
        (-1 : NatPolynomial) ^ #Cw * ribbonPoly N Cw := by
      rw [entry, hu]
      change windowRename (OutsideDeterminant.stripSchur CornerGluing.hh
        (intCuts S) B.shift B.span) = _
      rw [windowRename_strip_eq_ribbonPoly S (show B.shift < B.span by omega), hCeq,
        show B.span - B.shift = N by omega]
    have hY : windowRename (D (B.entry (intCuts S) 0 (B.t - 1))) =
        (-1 : NatPolynomial) ^ #T * (B.lastCorrection S Q θ • ribbonPoly B.m Gc) := by
      apply without_sign
      rw [entry, B.source_zero, hw]
      change B.lastCorrection S Q θ • ribbonPoly B.m Gc =
        (-1 : NatPolynomial) ^ #T * windowRename (pencil B.shift Q θ
          (OutsideDeterminant.stripSchur CornerGluing.hh (intCuts S)
            0 ((B.shift + B.m : ℕ) : ℤ)))
      have hsection := pencil_normalized_section (by omega : 0 < B.shift + B.m)
        (Nat.sub_zero (B.shift + B.m)) hL hm Q θ S
      exact (hLast hk).symm.trans hsection.symm
    have hcard : #Cw + #T = #S + #Gc := by
      rw [add_comm, ← hCeq]
      exact card_cut_overlap hS (show B.shift < B.shift + B.m by omega)
        (show B.shift + B.m < B.span by omega)
    simpa only [s, g', map_mul, map_pow, map_neg, map_one] using
      normalize_correction ht hcard hG hX hY
  have hfTerm : s * windowRename
      (if B.k 0 = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
        B.entry (intCuts S) 0 0 * D (B.entry (intCuts S) 1 B.t) else 0) =
      -(g' ^ B.t * (if B.k 0 = 1 then B.firstCorrection S Q θ • ribbonPoly N A else 0)) := by
    split_ifs with hk
    · exact hfirstTerm hk
    · simp
  have hlTerm : s * windowRename
      (if B.k B.t = 1 then (-1 : Lambda) ^ (B.t - 1) * g ^ (B.t - 1) *
        B.entry (intCuts S) B.t B.t * D (B.entry (intCuts S) 0 (B.t - 1)) else 0) =
      -(g' ^ B.t * (if B.k B.t = 1 then B.lastCorrection S Q θ • ribbonPoly N Cw else 0)) := by
    split_ifs with hk
    · exact hlastTerm hk
    · simp
  change s * windowRename (D (leadDet (B.entry (intCuts S)) (B.t + 1))) = _
  unfold D
  rw [B.pencil_leadDet_eq_three Q θ (intCuts S) g hg]
  simp only [map_add, mul_add]
  rw [hfullTerm, hfTerm, hlTerm]
  change _ = g' ^ B.t * (W -
    (if B.k 0 = 1 then B.firstCorrection S Q θ • ribbonPoly N A else 0) -
    (if B.k B.t = 1 then B.lastCorrection S Q θ • ribbonPoly N Cw else 0))
  ring

private theorem mem_sectionCuts {S : Finset ℕ} {c r z : ℕ} :
    z ∈ sectionCuts S c r ↔ c + z ∈ S ∧ 0 < z ∧ c + z < r := by
  simp only [sectionCuts, mem_image, mem_inter, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨hy, hyc, hyr⟩, he⟩
    have hh : c + z = y := by omega
    exact ⟨by simpa only [hh] using hy, by omega, by omega⟩
  · rintro ⟨hy, hz, hr⟩
    exact ⟨c + z, ⟨hy, by omega, hr⟩, by omega⟩

/-- Literal agreement of the component words computes the first complementary pencil.
Only the cut at the first-window exit is required absent; its translated seam is optional. -/
theorem firstComplement_of_literal (S : Finset ℕ) (Q θ : ℚ)
    (hExit : B.a + B.m ∉ S)
    (hWord : lastCuts (sectionCuts S B.a B.span) B.shift B.m =
      sectionCuts S B.a (B.a + B.m)) :
    B.FirstComplement S Q θ := by
  intro _
  let T := sectionCuts S B.a B.span
  let G := sectionCuts S B.a (B.a + B.m)
  have hM := B.span_eq
  have hm := B.m_pos
  have hL := B.shift_pos
  have ha := B.a_pos
  have hFirst : firstCuts T B.m = G := by
    ext z
    simp only [T, G, firstCuts, mem_inter, mem_Ioo, mem_sectionCuts]
    grind
  have htM : B.m ∉ T := fun hx => hExit (mem_sectionCuts.mp hx).1
  have htL : (B.shift ∈ T) ↔ B.a ∈ lastCuts S B.shift (B.a + B.m) := by
    change (B.shift ∈ T) ↔ B.a ∈ sectionCuts S B.shift (B.shift + (B.a + B.m))
    simp only [T, mem_sectionCuts]
    grind
  have hb : decide (B.shift ∈ T) = decide (B.a ∈ lastCuts S B.shift (B.a + B.m)) :=
    decide_eq_decide.mpr htL
  have hG : G ⊆ Ioo 0 B.m := by
    simpa [G] using (sectionCuts_interior S B.a (B.a + B.m))
  change windowSum Q θ B.m (firstCuts T B.m) (lastCuts T B.shift B.m)
      (decide (B.m ∈ T)) (decide (B.shift ∈ T)) = B.firstCorrection S Q θ • ribbonPoly B.m G
  rw [hFirst, show lastCuts T B.shift B.m = G from hWord, hb, windowSum_self Q θ hm hG]
  simp [htM, firstCorrection]

/-- Literal agreement of the component words computes the last complementary pencil.
The cut at the last-window entrance is absent; the first-window seam is optional. -/
theorem lastComplement_of_literal (S : Finset ℕ) (Q θ : ℚ)
    (hEntrance : B.shift ∉ S)
    (hWord : firstCuts (sectionCuts S 0 (B.shift + B.m)) B.m =
      sectionCuts S B.shift (B.shift + B.m)) :
    B.LastComplement S Q θ := by
  intro _
  let T := sectionCuts S 0 (B.shift + B.m)
  let G := sectionCuts S B.shift (B.shift + B.m)
  have hm := B.m_pos
  have hL := B.shift_pos
  have ha := B.a_pos
  have hLast : lastCuts T B.shift B.m = G := by
    change sectionCuts T B.shift (B.shift + B.m) = G
    ext z
    simp only [G, T, mem_sectionCuts, zero_add]
    grind
  have htL : B.shift ∉ T := fun hx => hEntrance (by simpa using (mem_sectionCuts.mp hx).1)
  have htM : (B.m ∈ T) ↔ B.m ∈ firstCuts S (B.a + B.m) := by
    simp only [T, firstCuts, mem_inter, mem_Ioo, mem_sectionCuts, zero_add]
    grind
  have hb : decide (B.m ∈ T) = decide (B.m ∈ firstCuts S (B.a + B.m)) :=
    decide_eq_decide.mpr htM
  have hG : G ⊆ Ioo 0 B.m := by
    simpa [G] using (sectionCuts_interior S B.shift (B.shift + B.m))
  change windowSum Q θ B.m (firstCuts T B.m) (lastCuts T B.shift B.m)
      (decide (B.m ∈ T)) (decide (B.shift ∈ T)) = B.lastCorrection S Q θ • ribbonPoly B.m G
  rw [show firstCuts T B.m = G from hWord, hLast, hb, windowSum_self Q θ hm hG]
  simp [htL, lastCorrection]

/-- Applicability in `lem:oo-window-construction` in cross-multiplied polynomial form. The
geometric hypotheses identify the two ordered endpoint lists with the actual height-two band
entrances and exits and `S` with the actual cutting strip. The complementary identities are
required only at minimal ends. -/
theorem pencil_schur_eq_correctedWindow {n : ℕ} (P : Profile n)
    (hH : OutsideDeterminant.HeightTwo P)
    (hU : ∀ x, x ∈ (univ.image fun i : Fin (B.t + 1) => (B.source i : ℤ)) ↔
      x = 0 ∨ (OutsideDeterminant.InteriorContent P x ∧
        ¬ OutsideDeterminant.InteriorContent P (x - 1)))
    (hW : ∀ x, x ∈ (univ.image fun j : Fin (B.t + 1) => (B.sink j : ℤ)) ↔
      x = P.xi 0 ∨ (OutsideDeterminant.InteriorContent P (x - 1) ∧
        ¬ OutsideDeterminant.InteriorContent P x))
    {S : Finset ℕ} (hS : S ⊆ Ioo 0 B.span)
    (hCuts : S.image (fun i : ℕ => (i : ℤ)) =
      OutsideDeterminant.xiSet P ∩ OutsideDeterminant.zetaSet P)
    (g : Lambda) (hg : ∀ q < B.t, B.entry (S.image (fun i : ℕ => (i : ℤ))) (q + 1) q = g)
    (Q θ : ℚ) (hFirst : B.FirstComplement S Q θ) (hLast : B.LastComplement S Q θ) :
    (-1 : NatPolynomial) ^ n * windowRename (pencil B.shift Q θ P.schur) =
      (windowRename g) ^ B.t * B.correctedWindow S Q θ := by
  let X := OutsideDeterminant.xiSet P
  let Z := OutsideDeterminant.zetaSet P
  let w (j : Fin (B.t + 1)) : ℤ := B.sink j
  have hw : StrictMono w := by
    intro i j hij
    have h : (i : ℕ) < j := hij
    have h' := B.source_strictMono (show (i : ℕ) + 1 < j + 1 by omega)
    change (B.sink i : ℤ) < (B.sink j : ℤ)
    exact_mod_cast (Nat.add_lt_add_left h' B.m)
  have hX : X.card = n + 1 := by
    unfold X OutsideDeterminant.xiSet
    rw [card_image_of_injective _ P.xi_strictAnti.injective]
    simp
  have hsink : X \ Z = univ.image w := by
    ext x
    exact (OutsideDeterminant.mem_sinks hH x).trans (hW x).symm
  have hBlock : #(X \ Z) = B.t + 1 := by
    rw [hsink, card_image_of_injective _ hw.injective]
    simp
  have hOverlap : #(X ∩ Z) = #S := by
    change #(OutsideDeterminant.xiSet P ∩ OutsideDeterminant.zetaSet P) = #S
    rw [← hCuts, card_image_of_injective _ (show Function.Injective (fun i : ℕ => (i : ℤ)) by
      intro x y h
      change (x : ℤ) = (y : ℤ) at h
      exact_mod_cast h)]
  have htS : #S + B.t = n := by
    have h := card_sdiff_add_card_inter X Z
    omega
  rw [B.schur_eq_leadDet P hH hU hW, ← hCuts, ← htS]
  exact B.pencil_leadDet_eq_correctedWindow Q θ hS g hg hFirst hLast

end BandLattice

end Normalization

end SkewPeriodComparison.OutsideHighRay
