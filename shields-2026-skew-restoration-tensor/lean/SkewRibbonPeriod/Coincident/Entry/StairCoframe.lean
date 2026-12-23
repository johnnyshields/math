-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/StairCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/StairCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/StairCoframe.lean (dependency closure of the cell admission)
import Mathlib.Tactic.LinearCombination
import SkewRibbonPeriod.Coincident.Entry.StairResidue

/-!
# The highest pole of the clock trace on the residue coframes

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Each actual internal block has one simple `φ` pole,
whose residue is its endpoint rank-one adjugate with the same signed proper coefficient ... The
phases of all paths agree, since they have the same number of actual equal-row-count inverse
blocks."

Over `F` and `ε` transcendental over `F`, take the rank-one band matrix with adjacent couplings
`x_1 = y ∈ F` and `x_d = 0` for `d ≥ 2`.  Let every interior block `0 < a < L` have a simple pole
with the common port residue `ρ`, whose port row and port column have residues `ρ V_a` and `ρ U_a`,
`U_a(k₀) = V_a(j₀) = 1` (`SimpleRankOne`), and let the two cap blocks be regular.
`SimpleRankOne.of_det` supplies this for a block of determinant `ε` with regular entries and
nonzero port residue: `ε M⁻¹` is the adjugate, `ρ` its port entry at `ε = 0`, and `U_a`, `V_a` the
normalized port column and row of the adjugate at `ε = 0`.  Write `ℓ_a`, `ϱ_a` for the residue
coframes: `V_a`, `U_a` on the interior, and on the caps the residues of `r M_L⁻¹` and `M_0⁻¹ c`
divided by their port entries `κ_R`, `κ_L`.

* `endV_residue`, `startV_residue`: the residue of `ε^{w(a, L)}` times the end vector of band `a`
  is `(-y ρ)^{L - a} κ_R ℓ_a`, and that of `ε^{w(0, b)}` times the start vector of band `b` is
  `(-y ρ)^b κ_L r_b`.
* `stairBorder_clock_coframes`: if the clock trace vanishes for a shifted matrix of the supports
  of `stairBorder_clock_top` at the order `R = L - B ≥ 1`, then
  `κ_R κ_L ∑_{i ≤ R} ℓ_{i+B} E_{i+B,i} ϱ_i - κ_L e_r ϱ_R - κ_R ℓ_B e_c = 0` on the residues,
  times `(-y ρ)^R`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An interior block with a simple pole at `ε = 0` whose port row and port column have residues
`Res (ε M⁻¹)_{k₀ j} = ρ V(j)` and `Res (ε M⁻¹)_{i j₀} = ρ U(i)`, normalized at the ports
`U(k₀) = V(j₀) = 1`. -/
structure SimpleRankOne (ε : K) (M : Matrix n n K) (j0 k0 : n) (ρ : F) (U V : n → F) : Prop where
  reg : ∀ i j, IsRegAt (F := F) ε (ε * M⁻¹ i j)
  res_row : ∀ j, resAt (F := F) ε (ε * M⁻¹ k0 j) = ρ * V j
  res_col : ∀ i, resAt (F := F) ε (ε * M⁻¹ i j0) = ρ * U i
  port_U : U k0 = 1
  port_V : V j0 = 1

theorem isRegAt_det {ε : K} {A : Matrix n n K} (h : ∀ i j, IsRegAt (F := F) ε (A i j)) :
    IsRegAt (F := F) ε A.det := by
  rw [Matrix.det_apply]
  refine isRegAt_sum _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have e : ((Equiv.Perm.sign σ : ℤ) : K) = algebraMap F K ((Equiv.Perm.sign σ : ℤ) : F) := by
    simp
  rw [e]
  exact (isRegAt_algebraMap _).mul (isRegAt_prod _ fun i _ => h _ _)

/-- **A block of determinant `ε`** with regular entries and nonzero port residue
`ρ = Res (adj M)_{k₀ j₀}` has a simple pole with the normalized port row and column of the
adjugate at `ε = 0` as residues. -/
theorem SimpleRankOne.of_det (hε : Transcendental F ε) {M : Matrix n n K} {j0 k0 : n}
    (hdet : M.det = ε) (hM : ∀ i j, IsRegAt (F := F) ε (M i j))
    (hρ : resAt (F := F) ε (ε * M⁻¹ k0 j0) ≠ 0) :
    SimpleRankOne ε M j0 k0 (resAt (F := F) ε (ε * M⁻¹ k0 j0))
      (fun i => resAt (F := F) ε (ε * M⁻¹ i j0) / resAt ε (ε * M⁻¹ k0 j0))
      (fun j => resAt (F := F) ε (ε * M⁻¹ k0 j) / resAt ε (ε * M⁻¹ k0 j0)) where
  reg := fun i j => by
    have hadj : ε * M⁻¹ i j = M.adjugate i j := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hdet, Ring.inverse_eq_inv',
        ← mul_assoc, mul_inv_cancel₀ hε.ne_zero, one_mul]
    rw [hadj, Matrix.adjugate_apply]
    exact isRegAt_det fun a b => by
      simp only [Matrix.updateRow_apply]
      split_ifs
      · simp only [Pi.single_apply]; split_ifs
        · exact isRegAt_one
        · exact isRegAt_zero
      · exact hM a b
  res_row := fun j => by field_simp
  res_col := fun i => by field_simp
  port_U := by field_simp
  port_V := by field_simp

variable {L : ℕ} {M : ℕ → Matrix n n K} {j0 k0 : n} {y ρ : F} {U V : ℕ → n → F}

/-- The adjacent couplings `x_1 = y`. -/
def adjX (y : K) (d : ℕ) : K := if d = 1 then y else 0

theorem stairSigma_adjacent (y : K) {a L : ℕ} (ha : a < L) :
    stairSigma M (adjX y) j0 k0 a L =
      (-y) ^ (L - a) * ∏ c ∈ Ioc a (L - 1), (M c)⁻¹ k0 j0 := by
  unfold stairSigma
  rw [Finset.sum_eq_single (L - 1)]
  · have h1 : L - (L - 1) = 1 := by omega
    have h2 := portTV_adjacent M (adjX y) j0 k0 y (fun d => rfl) a (L - 1 - a)
    rw [show a + (L - 1 - a) = L - 1 by omega] at h2
    rw [h1, h2, show L - a = (L - 1 - a) + 1 by omega, pow_succ]
    simp only [adjX, if_true]
    ring
  · intro c hc hne
    have := Finset.mem_Ico.mp hc
    simp only [adjX, if_neg (show L - c ≠ 1 by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h

variable (hε : Transcendental F ε)
include hε

theorem prod_port_residue (hI : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a))
    {a b : ℕ} (ha : 0 < a) (hb : b < L) :
    IsRegAt (F := F) ε (ε ^ (b + 1 - a) * ∏ c ∈ Icc a b, (M c)⁻¹ k0 j0) ∧
      resAt (F := F) ε (ε ^ (b + 1 - a) * ∏ c ∈ Icc a b, (M c)⁻¹ k0 j0) = ρ ^ (b + 1 - a) := by
  have e : ε ^ (b + 1 - a) * ∏ c ∈ Icc a b, (M c)⁻¹ k0 j0 =
      ∏ c ∈ Icc a b, (ε * (M c)⁻¹ k0 j0) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  rw [e]
  have hr : ∀ c ∈ Icc a b, IsRegAt (F := F) ε (ε * (M c)⁻¹ k0 j0) := fun c hc => by
    have := mem_Icc.mp hc; exact (hI c (by omega) (by omega)).reg k0 j0
  refine ⟨isRegAt_prod _ hr, ?_⟩
  rw [resAt_prod hε _ hr]
  rw [Finset.prod_congr rfl fun c hc => by
    have := mem_Icc.mp hc
    have h := hI c (by omega) (by omega)
    rw [h.res_row, h.port_V, mul_one]]
  rw [Finset.prod_const, Nat.card_Icc]

/-- **The residue of an interior end vector**: `(-y ρ)^{L - a} κ_R V_a`. -/
theorem endV_residue (hI : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a))
    {r : n → K} (hcap : IsRegAt (F := F) ε (∑ p, r p * (M L)⁻¹ p j0)) {a : ℕ} (ha0 : 0 < a)
    (ha : a < L) (i : n) :
    IsRegAt (F := F) ε (ε ^ (L - a) *
        endV (L := L) M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) r a i) ∧
      resAt (F := F) ε (ε ^ (L - a) *
        endV (L := L) M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) r a i) =
        (-y * ρ) ^ (L - a) * resAt ε (∑ p, r p * (M L)⁻¹ p j0) * V a i := by
  have hv : endV (L := L) M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) r a i =
      stairSigma M (adjX (algebraMap F K y)) j0 k0 a L * (∑ p, r p * (M L)⁻¹ p j0) *
        (M a)⁻¹ k0 i :=
    endVec_lt M (adjX (algebraMap F K y)) j0 k0 ha r i
  rw [hv, stairSigma_adjacent _ ha]
  obtain ⟨hP1, hP2⟩ := prod_port_residue hε hI (a := a + 1) (b := L - 1) (by omega) (by omega)
  have hIoc : Ioc a (L - 1) = Icc (a + 1) (L - 1) := by ext c; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc]
  have hA := (hI a ha0 ha).reg k0 i
  have e : ε ^ (L - a) * (((-algebraMap F K y) ^ (L - a) *
        ∏ c ∈ Icc (a + 1) (L - 1), (M c)⁻¹ k0 j0) * (∑ p, r p * (M L)⁻¹ p j0) * (M a)⁻¹ k0 i) =
      algebraMap F K ((-y) ^ (L - a)) *
        ((ε ^ (L - 1 + 1 - (a + 1)) * ∏ c ∈ Icc (a + 1) (L - 1), (M c)⁻¹ k0 j0) *
          (∑ p, r p * (M L)⁻¹ p j0) * (ε * (M a)⁻¹ k0 i)) := by
    rw [map_pow, map_neg]
    have : L - a = (L - 1 + 1 - (a + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [e]
  have hreg := (hP1.mul hcap).mul hA
  refine ⟨(isRegAt_algebraMap _).mul hreg, ?_⟩
  rw [resAt_mul hε (isRegAt_algebraMap _) hreg, resAt_algebraMap hε, resAt_mul hε (hP1.mul hcap) hA,
    resAt_mul hε hP1 hcap, hP2, (hI a ha0 ha).res_row,
    show L - 1 + 1 - (a + 1) = L - a - 1 by omega]
  obtain ⟨k, hk⟩ : ∃ k, L - a = k + 1 := ⟨L - a - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, mul_pow, pow_succ, pow_succ]
  ring

/-- **The residue of an interior start vector**: `(-y ρ)^b κ_L U_b`. -/
theorem startV_residue (hI : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a))
    {c : n → K} (hcap : IsRegAt (F := F) ε (∑ q, (M 0)⁻¹ k0 q * c q)) {b : ℕ} (hb0 : 0 < b)
    (hb : b < L) (j : n) :
    IsRegAt (F := F) ε (ε ^ b *
        startV M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) c b j) ∧
      resAt (F := F) ε (ε ^ b *
        startV M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) c b j) =
        (-y * ρ) ^ b * resAt ε (∑ q, (M 0)⁻¹ k0 q * c q) * U b j := by
  have hv : startV M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))) c b j =
      stairSigma M (adjX (algebraMap F K y)) j0 k0 0 b * (M b)⁻¹ j j0 *
        ∑ q, (M 0)⁻¹ k0 q * c q :=
    startVec_pos M (adjX (algebraMap F K y)) j0 k0 hb0 c j
  rw [hv, stairSigma_adjacent _ hb0]
  have hb' : b - 1 < L := by omega
  have hA := (hI b hb0 hb).reg j j0
  by_cases hb1 : b = 1
  · subst hb1
    have hIoc : Ioc 0 (1 - 1) = ∅ := by decide
    rw [hIoc, prod_empty]
    have e : ε ^ 1 * ((-algebraMap F K y) ^ (1 - 0) * 1 * (M 1)⁻¹ j j0 *
          (∑ q, (M 0)⁻¹ k0 q * c q)) =
        algebraMap F K (-y) * ((ε * (M 1)⁻¹ j j0) * ∑ q, (M 0)⁻¹ k0 q * c q) := by
      rw [map_neg]; ring
    rw [e]
    have hreg := hA.mul hcap
    refine ⟨(isRegAt_algebraMap _).mul hreg, ?_⟩
    rw [resAt_mul hε (isRegAt_algebraMap _) hreg, resAt_algebraMap hε, resAt_mul hε hA hcap,
      (hI 1 hb0 hb).res_col]
    ring
  obtain ⟨hP1, hP2⟩ := prod_port_residue hε hI (a := 1) (b := b - 1) Nat.one_pos hb'
  have hIoc : Ioc 0 (b - 1) = Icc 1 (b - 1) := by ext c; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc]
  have e : ε ^ b * (((-algebraMap F K y) ^ (b - 0) * ∏ c ∈ Icc 1 (b - 1), (M c)⁻¹ k0 j0) *
        (M b)⁻¹ j j0 * (∑ q, (M 0)⁻¹ k0 q * c q)) =
      algebraMap F K ((-y) ^ b) *
        ((ε ^ (b - 1 + 1 - 1) * ∏ c ∈ Icc 1 (b - 1), (M c)⁻¹ k0 j0) *
          (ε * (M b)⁻¹ j j0) * ∑ q, (M 0)⁻¹ k0 q * c q) := by
    rw [map_pow, map_neg, Nat.sub_zero]
    have : b = (b - 1 + 1 - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ, ← this]
    ring
  rw [e]
  have hreg := (hP1.mul hA).mul hcap
  refine ⟨(isRegAt_algebraMap _).mul hreg, ?_⟩
  rw [resAt_mul hε (isRegAt_algebraMap _) hreg, resAt_algebraMap hε, resAt_mul hε (hP1.mul hA) hcap,
    resAt_mul hε hP1 hA, hP2, (hI b hb0 hb).res_col,
    show b - 1 + 1 - 1 = b - 1 by omega]
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_pow, pow_succ, pow_succ]
  ring

omit hε in
theorem endV_last (C : ℕ → ℕ → Matrix n n K) (r : n → K) (i : n) :
    endV (L := L) M C r L i = ∑ p, r p * (M L)⁻¹ p i := by
  unfold endV; simp only [stairInvBlock_self]

omit hε in
theorem startV_zero (C : ℕ → ℕ → Matrix n n K) (c : n → K) (j : n) :
    startV M C c 0 j = ∑ q, (M 0)⁻¹ j q * c q := by
  unfold startV; simp only [stairInvBlock_self]

/-- **The highest pole of the clock trace on the residue coframes.**  Interior blocks
`0 < a < L` of simple pole with rank-one residue of port residue `ρ`, regular unit caps, adjacent
couplings `y`, and a shifted matrix whose interior is supported on band pairs `a ≥ b + B`, whose
end row lies on bands `b ≤ R` and end column on bands `a ≥ B`, with `R = L - B ≥ 1`.  The end and
start coframes `ℓ`, `ϱ` are `V`, `U` on the interior and the normalized cap residues on the caps.
If the clock trace vanishes, then
`(-y ρ)^R (κ_R κ_L ∑_{a = b + B} ℓ_a E_{a,b} ϱ_b - κ_L e_r ϱ_R - κ_R ℓ_B e_c) = 0` on residues. -/
theorem stairBorder_clock_coframes {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hMu : ∀ a ≤ L, IsUnit (M a).det)
    (hI : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a))
    (h0 : ∀ i j, IsRegAt (F := F) ε ((M 0)⁻¹ i j)) (hL : ∀ i j, IsRegAt (F := F) ε ((M L)⁻¹ i j))
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (ℓ ϱ : ℕ → n → F) (hℓ : ∀ a, 0 < a → a < L → ℓ a = V a) (hϱ : ∀ b, 0 < b → b < L → ϱ b = U b)
    (hℓL : ∀ i, resAt (F := F) ε (∑ p, r p * (M L)⁻¹ p i) =
      resAt ε (∑ p, r p * (M L)⁻¹ p j0) * ℓ L i)
    (hϱ0 : ∀ j, resAt (F := F) ε (∑ q, (M 0)⁻¹ j q * c q) =
      resAt ε (∑ q, (M 0)⁻¹ k0 q * c q) * ϱ 0 j)
    (hden : (stairEndRow L r *
      (stairMat L M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L M (adjX (algebraMap F K y)) j0 k0 c r)⁻¹ q p = 0) :
    (-y * ρ) ^ R *
      (resAt (F := F) ε (∑ p, r p * (M L)⁻¹ p j0) * resAt ε (∑ q, (M 0)⁻¹ k0 q * c q) *
          (∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
            if (a : ℕ) = b + B then ℓ a i * resAt ε (E (a, i) (b, j)) * ϱ b j else 0) -
        resAt (F := F) ε (∑ q, (M 0)⁻¹ k0 q * c q) *
          (∑ b : Fin (L + 1), ∑ j : n,
            if (b : ℕ) = R then resAt ε (er () (b, j)) * ϱ b j else 0) -
        resAt (F := F) ε (∑ p, r p * (M L)⁻¹ p j0) *
          (∑ a : Fin (L + 1), ∑ i : n,
            if (a : ℕ) = B then ℓ a i * resAt ε (ec (a, i) ()) else 0)) = 0 := by
  set κR := resAt (F := F) ε (∑ p, r p * (M L)⁻¹ p j0)
  set κL := resAt (F := F) ε (∑ q, (M 0)⁻¹ k0 q * c q)
  set C : ℕ → ℕ → Matrix n n K :=
    fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b)) with hCdef
  set d := interiorWt L
  have hM : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (ε ^ d a * (M a)⁻¹ i j) := fun a ha i j => by
    by_cases hi : 0 < a ∧ a < L
    · simp only [d, interiorWt, if_pos hi, pow_one]; exact (hI a hi.1 hi.2).reg i j
    · simp only [d, interiorWt, if_neg hi, pow_zero, one_mul]
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; exact h0 i j
      · have : a = L := by omega
        subst this; exact hL i j
  have hx : ∀ e, IsRegAt (F := F) ε (adjX (algebraMap F K y) e) := fun e => by
    unfold adjX; split_ifs
    · exact isRegAt_algebraMap _
    · exact isRegAt_zero
  have hcap0 : IsRegAt (F := F) ε (∑ q, (M 0)⁻¹ k0 q * c q) :=
    isRegAt_sum _ fun q _ => (h0 k0 q).mul (hc q)
  have hcapL : IsRegAt (F := F) ε (∑ p, r p * (M L)⁻¹ p j0) :=
    isRegAt_sum _ fun p _ => (hr p).mul (hL p j0)
  have hEo : ∀ p q, R < bandWt d p.1 L + bandWt d 0 q.1 → E p q = 0 := fun p q h => by
    by_contra hne
    have hab : (q.1 : ℕ) + B ≤ p.1 := by by_contra h'; exact hne (hE p q (by omega))
    rw [interiorWt_pair (by omega) (Nat.lt_succ_iff.mp p.1.2)] at h
    omega
  have hec' : ∀ p, R < bandWt d p.1 L → ec p () = 0 := fun p h => by
    by_contra hne
    have : B ≤ (p.1 : ℕ) := by by_contra h'; exact hne (hec p (by omega))
    rw [bandWt_interior_end (by omega)] at h
    omega
  have her' : ∀ q, R < bandWt d 0 q.1 → er () q = 0 := fun q h => by
    by_contra hne
    have : (q.1 : ℕ) ≤ R := by by_contra h'; exact hne (her q (by omega))
    rw [bandWt_interior_start (by omega)] at h
    omega
  have top := stairBorder_clock_top M (adjX (algebraMap F K y)) j0 k0 d hε hMu hM hx R E
    (fun p q h => hE p q (by omega)) hEo hEr hc hr ec er e00 hec' her' hecr herr he00 hden htr
  rw [← hCdef] at top
  -- the residues of the end and start vectors
  have hEndR : ∀ (a : ℕ), 0 < a → a ≤ L → ∀ i,
      resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) =
        (-y * ρ) ^ (L - a) * κR * ℓ a i := fun a ha0 ha i => by
    rw [bandWt_interior_end ha0]
    rcases ha.lt_or_eq with hlt | heq
    · rw [(endV_residue hε hI hcapL ha0 hlt i).2, hℓ a ha0 hlt]
    · subst heq
      rw [Nat.sub_self, pow_zero, one_mul, endV_last, hℓL, pow_zero, one_mul]
  have hStR : ∀ (b : ℕ), b < L → ∀ j,
      resAt (F := F) ε (ε ^ bandWt d 0 b * startV M C c b j) = (-y * ρ) ^ b * κL * ϱ b j :=
    fun b hb j => by
      rw [bandWt_interior_start hb]
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h
        rw [pow_zero, one_mul, startV_zero, hϱ0, pow_zero, one_mul]
      · rw [(startV_residue hε hI hcap0 h hb j).2, hϱ b h hb]
  have hRL' : R < L := by omega
  -- match the three sums term by term
  have s1 : ∀ (b a : Fin (L + 1)) (i j : n),
      (if bandWt d a L + bandWt d 0 b = R then
        resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) *
          resAt ε (E (a, i) (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j) else 0) =
      (-y * ρ) ^ R * (κR * κL * (if (a : ℕ) = b + B then
        ℓ a i * resAt ε (E (a, i) (b, j)) * ϱ b j else 0)) := fun b a i j => by
    by_cases hab : (a : ℕ) < b + B
    · rw [hE (a, i) (b, j) hab, resAt_zero hε]
      simp only [mul_zero, zero_mul, ite_self]
    · have ha := Nat.lt_succ_iff.mp a.2
      rw [interiorWt_pair (by omega) ha]
      by_cases he : (a : ℕ) = b + B
      · rw [if_pos (by omega), if_pos he, hEndR a (by omega) ha, hStR b (by omega)]
        have : R = (L - a) + b := by omega
        rw [this, pow_add]; ring
      · rw [if_neg (by omega), if_neg he]; ring
  have s2 : ∀ (b : Fin (L + 1)) (j : n),
      (if bandWt d 0 b = R then
        resAt (F := F) ε (er () (b, j)) * resAt ε (ε ^ bandWt d 0 b * startV M C c b j) else 0) =
      (-y * ρ) ^ R * (κL * (if (b : ℕ) = R then resAt ε (er () (b, j)) * ϱ b j else 0)) :=
    fun b j => by
      by_cases hb : (b : ℕ) ≤ R
      · have hw : bandWt d 0 b = b := bandWt_interior_start (by omega)
        by_cases he : (b : ℕ) = R
        · rw [if_pos (by rw [hw]; exact he), if_pos he, hStR b (by omega), he]; ring
        · rw [if_neg (by rw [hw]; exact he), if_neg he]; ring
      · rw [her (b, j) (show R < (b : ℕ) by omega), resAt_zero hε]
        simp only [zero_mul, mul_zero, ite_self]
  have s3 : ∀ (a : Fin (L + 1)) (i : n),
      (if bandWt d a L = R then
        resAt (F := F) ε (ε ^ bandWt d a L * endV (L := L) M C r a i) *
          resAt ε (ec (a, i) ()) else 0) =
      (-y * ρ) ^ R * (κR * (if (a : ℕ) = B then ℓ a i * resAt ε (ec (a, i) ()) else 0)) :=
    fun a i => by
      by_cases ha : B ≤ (a : ℕ)
      · have haL := Nat.lt_succ_iff.mp a.2
        have hw : bandWt d a L = L - a := bandWt_interior_end (by omega)
        by_cases he : (a : ℕ) = B
        · rw [if_pos (by rw [hw]; omega), if_pos he, hEndR a (by omega) haL,
            show L - a = R by omega]; ring
        · rw [if_neg (by rw [hw]; omega), if_neg he]; ring
      · rw [hec (a, i) (show (a : ℕ) < B by omega), resAt_zero hε]
        simp only [mul_zero, ite_self]
  simp only [s1, s2, s3, if_neg (show R ≠ 0 by omega), add_zero, ← Finset.mul_sum] at top
  linear_combination top

end SkewRibbonPeriod.PoleOrder
