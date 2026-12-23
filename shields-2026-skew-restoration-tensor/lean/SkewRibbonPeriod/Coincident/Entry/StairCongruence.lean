-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/StairCongruence.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/StairCongruence.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/StairCongruence.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.StairCaps
import SkewRibbonPeriod.Coincident.Entry.EdgeResidue

/-!
# The residue congruences of the band-path sum

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Each actual internal block has one simple `φ` pole,
whose residue is its endpoint rank-one adjugate ... Taking the whole coefficient `φ^{-r} y_u^r`
consequently gives ... `∑_{i=0}^r J_u^{rg-u}(B_i, B_{i+B}) = 0`, ... `∑_{i=0}^r (K_u(B_i, B_{i+B})
- f_{B_i}) = 0`."

* `adjugate_rankOne`: over a field, a singular matrix has an adjugate of rank at most one; at a
  nonzero entry `adj_{k₀ j₀}`, `adj_{p i} adj_{k₀ j₀} = adj_{p j₀} adj_{k₀ i}`.
* `resAt_det`, `resAt_adjugate`: the residue of the determinant and of the adjugate of a matrix of
  regular entries is the determinant and the adjugate of the matrix of residues.
* `SimpleRankOne.res_rankOne`: for a block of determinant `ε`, the residue of `ε M⁻¹` is the
  rank-one matrix `ρ U Vᵗ` of the normalized port column and row; this is the endpoint rank-one
  adjugate of the paper, and it makes the cap coframes the endpoint coframes of the cap block.
* `stair_clock_congruence`, `stair_hall_congruence`: every band block `0 ≤ a ≤ L` of the bordered
  band matrix is `(h (J_a(j) - K_a(k)))` with determinant `ε` and the common port residue `ρ ≠ 0`;
  the shifted interior on the band pairs `a = b + B` is the clock edge
  `(x - y - λ) h_{x - y}`, respectively the Hall edge `h_{x - y}`.  If the clock trace vanishes,
  `y ≠ 0` and the two cap minors are nonzero, the residues of the edge currents
  `J(B_b, B_{b+B}) + (λ - u) K(B_b, B_{b+B})`, respectively `K(B_b, B_{b+B})`, sum to zero over
  `0 ≤ b ≤ R = L - B`.

The combination is `stairBorder_clock_caps` with `edge_clock_residue`, `edge_hall_residue`.

Sorry-free.
-/

namespace SkewRibbonPeriod.PoleOrder

open Matrix Finset Contacts

/-- **The adjugate of a singular matrix has rank at most one.** -/
theorem adjugate_rankOne {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n F} (hA : A.det = 0) {k0 j0 : n} (hρ : A.adjugate k0 j0 ≠ 0) (p i : n) :
    A.adjugate p i * A.adjugate k0 j0 = A.adjugate p j0 * A.adjugate k0 i := by
  set N := A.adjugate with hN
  set D : Matrix n n F := Matrix.of fun p i => N p i * N k0 j0 - N p j0 * N k0 i
  set A' := A.updateRow j0 (Pi.single k0 1)
  have hA' : IsUnit A'.det := by
    rw [isUnit_iff_ne_zero]; rwa [hN, Matrix.adjugate_apply] at hρ
  have hAN : A * N = 0 := by rw [Matrix.mul_adjugate, hA, zero_smul]
  have hAN' : ∀ r s, ∑ t, A r t * N t s = 0 := fun r s => by
    have := congrFun (congrFun hAN r) s; simpa [Matrix.mul_apply] using this
  have hD : A' * D = 0 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.zero_apply, A', D, Matrix.of_apply]
    by_cases hr : r = j0
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · simp only [Matrix.updateRow_ne hr, mul_sub, Finset.sum_sub_distrib]
      simp only [← mul_assoc, ← Finset.sum_mul, hAN', zero_mul, sub_self]
  have hD0 : D = 0 := by
    have := congrArg (fun X => A'⁻¹ * X) hD
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA'] using this
  have := congrFun (congrFun hD0 p) i
  simp only [D, Matrix.of_apply, Matrix.zero_apply] at this
  exact sub_eq_zero.mp this

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of residues. -/
noncomputable def resMat (ε : K) (A : Matrix n n K) : Matrix n n F :=
  Matrix.of fun i j => resAt (F := F) ε (A i j)

variable (hε : Transcendental F ε)
include hε

/-- The residue of a determinant of regular entries is the determinant of the residues. -/
theorem resAt_det {A : Matrix n n K} (h : ∀ i j, IsRegAt (F := F) ε (A i j)) :
    resAt (F := F) ε A.det = (resMat (F := F) ε A).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have hσ : ∀ σ : Equiv.Perm n, IsRegAt (F := F) ε (∏ i, A (σ i) i) :=
    fun σ => isRegAt_prod _ fun i _ => h _ _
  have e : ∀ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, A (σ i) i =
      algebraMap F K ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, A (σ i) i := fun σ => by
    rw [Units.smul_def, zsmul_eq_mul]; simp
  simp only [e]
  rw [resAt_sum hε _ fun σ _ => (isRegAt_algebraMap _).mul (hσ σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [resAt_mul hε (isRegAt_algebraMap _) (hσ σ), resAt_algebraMap hε,
    resAt_prod hε _ fun i _ => h _ _, Units.smul_def, zsmul_eq_mul]
  simp [resMat]

/-- The residue of an adjugate entry of a matrix of regular entries. -/
theorem resAt_adjugate {A : Matrix n n K} (h : ∀ i j, IsRegAt (F := F) ε (A i j)) (p i : n) :
    IsRegAt (F := F) ε (A.adjugate p i) ∧
      resAt (F := F) ε (A.adjugate p i) = (resMat (F := F) ε A).adjugate p i := by
  have hu : ∀ a b, IsRegAt (F := F) ε ((A.updateRow i (Pi.single p 1)) a b) := fun a b => by
    simp only [Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]; split_ifs
      · exact isRegAt_one
      · exact isRegAt_zero
    · exact h a b
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine ⟨isRegAt_det hu, ?_⟩
  rw [resAt_det hε hu]
  congr 1
  ext a b
  simp only [resMat, Matrix.of_apply, Matrix.updateRow_apply]
  split_ifs
  · simp only [Pi.single_apply]; split_ifs
    · exact resAt_one hε
    · exact resAt_zero hε
  · rfl

/-- **The residue of `ε M⁻¹` is rank one.**  For a block of determinant `ε` with regular entries
and nonzero port residue, `Res (ε M⁻¹)_{p i} = ρ U(p) V(i)` with the normalized port column `U`
and row `V` of `SimpleRankOne.of_det`. -/
theorem SimpleRankOne.res_rankOne {M : Matrix n n K} {j0 k0 : n} (hdet : M.det = ε)
    (hM : ∀ i j, IsRegAt (F := F) ε (M i j))
    (hρ : resAt (F := F) ε (ε * M⁻¹ k0 j0) ≠ 0) (p i : n) :
    resAt (F := F) ε (ε * M⁻¹ p i) =
      resAt (F := F) ε (ε * M⁻¹ k0 j0) *
        (resAt (F := F) ε (ε * M⁻¹ p j0) / resAt ε (ε * M⁻¹ k0 j0)) *
        (resAt (F := F) ε (ε * M⁻¹ k0 i) / resAt ε (ε * M⁻¹ k0 j0)) := by
  have hadj : ∀ a b, ε * M⁻¹ a b = M.adjugate a b := fun a b => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hdet, Ring.inverse_eq_inv',
      ← mul_assoc, mul_inv_cancel₀ hε.ne_zero, one_mul]
  simp only [hadj] at hρ ⊢
  simp only [(resAt_adjugate hε hM _ _).2] at hρ ⊢
  have hd : (resMat (F := F) ε M).det = 0 := by
    rw [← resAt_det hε hM, hdet, resAt_self hε]
  have := adjugate_rankOne hd hρ p i
  field_simp
  linear_combination this

omit hε in
theorem blockMat_det_ne {h : ℤ → K} {Jv Kv : n → ℤ} (hε : Transcendental F ε)
    (hd : (blockMat h Jv Kv).det = ε) : IsUnit (blockMat h Jv Kv).det := by
  rw [hd]; exact isUnit_iff_ne_zero.mpr hε.ne_zero

section Congruence

variable {h : ℤ → K} {Jv Kv : ℕ → n → ℤ} {j0 k0 : n} {L B R : ℕ} {y ρ : F}

/-- The hypotheses shared by the two congruences: every band block `0 ≤ a ≤ L` has determinant
`ε`, regular entries and the common port residue `ρ ≠ 0`. -/
theorem simpleRankOne_bands
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j))
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (a : ℕ) (ha : a ≤ L) :
    SimpleRankOne ε (blockMat h (Jv a) (Kv a)) j0 k0 ρ
      (fun i => resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ i j0) / ρ)
      (fun j => resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j) / ρ) := by
  have := SimpleRankOne.of_det hε (hdet a ha) (hreg a ha) (by rw [hρa a ha]; exact hρ)
  rwa [hρa a ha] at this

/-- The core of the two congruences: the sum over the edges of the residue contraction
`∑ V_{b+B}(i) Res E_{(b+B, i), (b, j)} U_b(j)` vanishes. -/
theorem stair_edge_sum (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j))
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (hy : y ≠ 0)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (blockMat h (Jv L) (Kv L))⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (blockMat h (Jv 0) (Kv 0))⁻¹ k0 q * c q) ≠ 0)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L (fun a => blockMat h (Jv a) (Kv a))
        (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L (fun a => blockMat h (Jv a) (Kv a)) (adjX (algebraMap F K y)) j0 k0 c r)⁻¹
          q p = 0) :
    ∑ b : Fin (L + 1), ∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
      (if (a : ℕ) = b + B then
        resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 i) / ρ * resAt ε (E (a, i) (b, j)) *
          (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) else 0) = 0 := by
  set M : ℕ → Matrix n n K := fun a => blockMat h (Jv a) (Kv a)
  have hI := simpleRankOne_bands hε hdet hreg hρa hρ
  have hMu : ∀ a ≤ L, IsUnit (M a).det := fun a ha => blockMat_det_ne hε (hdet a ha)
  have hrk : ∀ a ≤ L, ∀ p i, resAt (F := F) ε (ε * (M a)⁻¹ p i) =
      ρ * (resAt (F := F) ε (ε * (M a)⁻¹ p j0) / ρ) *
        (resAt (F := F) ε (ε * (M a)⁻¹ k0 i) / ρ) := fun a ha p i => by
    have := SimpleRankOne.res_rankOne hε (hdet a ha) (hreg a ha)
      (by rw [hρa a ha]; exact hρ) p i
    rwa [hρa a ha] at this
  have key := stairBorder_clock_caps hε (M := M) (j0 := j0) (k0 := k0) (y := y) (ρ := ρ)
    (U := fun a i => resAt (F := F) ε (ε * (M a)⁻¹ i j0) / ρ)
    (V := fun a j => resAt (F := F) ε (ε * (M a)⁻¹ k0 j) / ρ)
    hB hR hRL hMu hI (hrk 0 (Nat.zero_le _)) (hrk L le_rfl) E hE hEr hc hr ec er e00 hec her
    hecr herr he00 hden htr
  have hne : (-y * ρ) ^ R * (resAt (F := F) ε (ε * ∑ p, r p * (M L)⁻¹ p j0) *
      resAt ε (ε * ∑ q, (M 0)⁻¹ k0 q * c q)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hy) hρ)) (mul_ne_zero hκR hκL)
  rw [← mul_assoc] at key
  exact (mul_eq_zero.mp key).resolve_left hne

/-- **The clock congruence.**  On the band pairs `a = b + B` the shifted interior is the clock edge
`(x - y - λ) h_{x - y}` of the row labels of band `a` and the column labels of band `b`.  If the
clock trace vanishes, the residues of `J(B_b, B_{b+B}) + (λ - u) K(B_b, B_{b+B})` sum to zero over
`0 ≤ b ≤ R`. -/
theorem stair_clock_congruence (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hJ : ∀ a, Function.Injective (Jv a)) (hK : ∀ a, Function.Injective (Kv a))
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j))
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (hy : y ≠ 0) (lam : F) (u : ℤ)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    (hEe : ∀ (a b : Fin (L + 1)) i j, (a : ℕ) = b + B →
      E (a, i) (b, j) = (((Jv a i - Kv b j : ℤ) : K) - algebraMap F K lam) * h (Jv a i - Kv b j))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (blockMat h (Jv L) (Kv L))⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (blockMat h (Jv 0) (Kv 0))⁻¹ k0 q * c q) ≠ 0)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L (fun a => blockMat h (Jv a) (Kv a))
        (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L (fun a => blockMat h (Jv a) (Kv a)) (adjX (algebraMap F K y)) j0 k0 c r)⁻¹
          q p = 0) :
    ∑ b ∈ range (R + 1), resAt (F := F) ε
        (balanced h (univ.image (Jv (b + B))) (univ.image (Kv b)) u 0
            (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0) +
          (algebraMap F K lam - u) * pairing h (univ.image (Jv (b + B))) (univ.image (Kv b))
            (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0)) = 0 := by
  have hsum := stair_edge_sum hε hB hR hRL hdet hreg hρa hρ hy E hE hEr hc hr hκR hκL ec er e00
    hec her hecr herr he00 hden htr
  -- the contraction of the clock edge from band `b` to band `b + B`
  let G : ℕ → F := fun b =>
    ∑ i, ∑ j, resAt (F := F) ε (ε * (blockMat h (Jv (b + B)) (Kv (b + B)))⁻¹ k0 i) / ρ *
      resAt ε ((((Jv (b + B) i - Kv b j : ℤ) : K) - algebraMap F K lam) *
        h (Jv (b + B) i - Kv b j)) *
      (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ)
  have hedge : ∀ b, b ≤ R → resAt (F := F) ε
      (balanced h (univ.image (Jv (b + B))) (univ.image (Kv b)) u 0
          (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0) +
        (algebraMap F K lam - u) * pairing h (univ.image (Jv (b + B))) (univ.image (Kv b))
          (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0)) =
      -G b := fun b hb => by
    have hw : ∀ i j, IsRegAt (F := F) ε
        ((((Jv (b + B) i - Kv b j : ℤ) : K) - algebraMap F K lam) * h (Jv (b + B) i - Kv b j)) :=
      fun i j => by
        have := hEr ((⟨b + B, by omega⟩ : Fin (L + 1)), i) ((⟨b, by omega⟩ : Fin (L + 1)), j)
        rwa [hEe _ _ i j rfl] at this
    have := (edge_clock_residue hε (JE := Jv b) (KE := Kv b) (JF := Jv (b + B))
      (KF := Kv (b + B)) (j0 := j0) (k0 := k0) (hJ _) (hK _) (hdet b (by omega))
      (hdet (b + B) (by omega)) (hreg b (by omega)) (hreg (b + B) (by omega))
      (by rw [hρa b (by omega)]; exact hρ) (by rw [hρa (b + B) (by omega)]; exact hρ) lam u hw).2
    rw [this, hρa b (by omega), hρa (b + B) (by omega)]
  have hb : ∀ b : Fin (L + 1), (∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
      (if (a : ℕ) = b + B then
        resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 i) / ρ * resAt ε (E (a, i) (b, j)) *
          (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) else 0)) =
      if (b : ℕ) ≤ R then G b else 0 := fun b => by
    by_cases hbR : (b : ℕ) ≤ R
    · rw [if_pos hbR]
      set a0 : Fin (L + 1) := ⟨b + B, by omega⟩
      have e1 : ∀ j : n, (∑ a : Fin (L + 1), ∑ i' : n,
          (if (a : ℕ) = b + B then
            resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 i') / ρ *
              resAt ε (E (a, i') (b, j)) *
              (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) else 0)) =
          ∑ i' : n, resAt (F := F) ε (ε * (blockMat h (Jv (b + B)) (Kv (b + B)))⁻¹ k0 i') / ρ *
              resAt ε ((((Jv (b + B) i' - Kv b j : ℤ) : K) - algebraMap F K lam) *
                h (Jv (b + B) i' - Kv b j)) *
              (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) := fun j => by
        rw [Finset.sum_eq_single a0]
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [if_pos rfl, hEe a0 b i' j rfl]
        · intro a _ ha
          refine Finset.sum_eq_zero fun i' _ => if_neg fun h' => ha (Fin.ext h')
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    · rw [if_neg hbR]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun i _ => if_neg fun h' => ?_
      have := a.2; omega
  rw [Finset.sum_congr rfl fun b hb' => hedge b (Nat.lt_succ_iff.mp (mem_range.mp hb')),
    Finset.sum_neg_distrib, neg_eq_zero]
  refine Eq.trans ?_ hsum
  rw [Finset.sum_congr rfl fun b _ => hb b,
    Fin.sum_univ_eq_sum_range (fun b => if b ≤ R then G b else 0) (L + 1), ← Finset.sum_filter]
  congr 1
  ext b; simp only [mem_range, mem_filter]; omega

/-- **The Hall congruence.**  On the band pairs `a = b + B` the shifted interior is the Hall edge
`h_{x - y}`.  If the clock trace vanishes, the residues of `K(B_b, B_{b+B})` sum to zero over
`0 ≤ b ≤ R`. -/
theorem stair_hall_congruence (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (hJ : ∀ a, Function.Injective (Jv a)) (hK : ∀ a, Function.Injective (Kv a))
    (hdet : ∀ a ≤ L, (blockMat h (Jv a) (Kv a)).det = ε)
    (hreg : ∀ a ≤ L, ∀ i j, IsRegAt (F := F) ε (blockMat h (Jv a) (Kv a) i j))
    (hρa : ∀ a ≤ L, resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 j0) = ρ)
    (hρ : ρ ≠ 0) (hy : y ≠ 0)
    (E : Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K)
    (hE : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0) (hEr : ∀ p q, IsRegAt (F := F) ε (E p q))
    (hEe : ∀ (a b : Fin (L + 1)) i j, (a : ℕ) = b + B →
      E (a, i) (b, j) = h (Jv a i - Kv b j))
    {c r : n → K} (hc : ∀ q, IsRegAt (F := F) ε (c q)) (hr : ∀ p, IsRegAt (F := F) ε (r p))
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (blockMat h (Jv L) (Kv L))⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (blockMat h (Jv 0) (Kv 0))⁻¹ k0 q * c q) ≠ 0)
    (ec : Matrix (Fin (L + 1) × n) Unit K) (er : Matrix Unit (Fin (L + 1) × n) K) (e00 : K)
    (hec : ∀ p, (p.1 : ℕ) < B → ec p () = 0) (her : ∀ q, R < (q.1 : ℕ) → er () q = 0)
    (hecr : ∀ p, IsRegAt (F := F) ε (ec p ())) (herr : ∀ q, IsRegAt (F := F) ε (er () q))
    (he00 : IsRegAt (F := F) ε e00)
    (hden : (stairEndRow L r *
      (stairMat L (fun a => blockMat h (Jv a) (Kv a))
        (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0)
    (htr : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
        (stairBorder L (fun a => blockMat h (Jv a) (Kv a)) (adjX (algebraMap F K y)) j0 k0 c r)⁻¹
          q p = 0) :
    ∑ b ∈ range (R + 1), resAt (F := F) ε
        (pairing h (univ.image (Jv (b + B))) (univ.image (Kv b))
          (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0)) = 0 := by
  have hsum := stair_edge_sum hε hB hR hRL hdet hreg hρa hρ hy E hE hEr hc hr hκR hκL ec er e00
    hec her hecr herr he00 hden htr
  -- the contraction of the clock edge from band `b` to band `b + B`
  let G : ℕ → F := fun b =>
    ∑ i, ∑ j, resAt (F := F) ε (ε * (blockMat h (Jv (b + B)) (Kv (b + B)))⁻¹ k0 i) / ρ *
      resAt ε (h (Jv (b + B) i - Kv b j)) *
      (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ)
  have hedge : ∀ b, b ≤ R → resAt (F := F) ε
      (pairing h (univ.image (Jv (b + B))) (univ.image (Kv b))
        (leftCof h (Jv (b + B)) (Kv (b + B)) j0 k0) (rightCof h (Jv b) (Kv b) j0 k0)) =
      G b := fun b hb => by
    have hw : ∀ i j, IsRegAt (F := F) ε
        (h (Jv (b + B) i - Kv b j)) :=
      fun i j => by
        have := hEr ((⟨b + B, by omega⟩ : Fin (L + 1)), i) ((⟨b, by omega⟩ : Fin (L + 1)), j)
        rwa [hEe _ _ i j rfl] at this
    have := (edge_hall_residue hε (JE := Jv b) (KE := Kv b) (JF := Jv (b + B))
      (KF := Kv (b + B)) (j0 := j0) (k0 := k0) (hJ _) (hK _) (hdet b (by omega))
      (hdet (b + B) (by omega)) (hreg b (by omega)) (hreg (b + B) (by omega))
      (by rw [hρa b (by omega)]; exact hρ) (by rw [hρa (b + B) (by omega)]; exact hρ) hw).2
    rw [this, hρa b (by omega), hρa (b + B) (by omega)]
  have hb : ∀ b : Fin (L + 1), (∑ j : n, ∑ a : Fin (L + 1), ∑ i : n,
      (if (a : ℕ) = b + B then
        resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 i) / ρ * resAt ε (E (a, i) (b, j)) *
          (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) else 0)) =
      if (b : ℕ) ≤ R then G b else 0 := fun b => by
    by_cases hbR : (b : ℕ) ≤ R
    · rw [if_pos hbR]
      set a0 : Fin (L + 1) := ⟨b + B, by omega⟩
      have e1 : ∀ j : n, (∑ a : Fin (L + 1), ∑ i' : n,
          (if (a : ℕ) = b + B then
            resAt (F := F) ε (ε * (blockMat h (Jv a) (Kv a))⁻¹ k0 i') / ρ *
              resAt ε (E (a, i') (b, j)) *
              (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) else 0)) =
          ∑ i' : n, resAt (F := F) ε (ε * (blockMat h (Jv (b + B)) (Kv (b + B)))⁻¹ k0 i') / ρ *
              resAt ε (h (Jv (b + B) i' - Kv b j)) *
              (resAt (F := F) ε (ε * (blockMat h (Jv b) (Kv b))⁻¹ j j0) / ρ) := fun j => by
        rw [Finset.sum_eq_single a0]
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [if_pos rfl, hEe a0 b i' j rfl]
        · intro a _ ha
          refine Finset.sum_eq_zero fun i' _ => if_neg fun h' => ha (Fin.ext h')
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_comm]
    · rw [if_neg hbR]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun i _ => if_neg fun h' => ?_
      have := a.2; omega
  rw [Finset.sum_congr rfl fun b hb' => hedge b (Nat.lt_succ_iff.mp (mem_range.mp hb')),
]
  refine Eq.trans ?_ hsum
  rw [Finset.sum_congr rfl fun b _ => hb b,
    Fin.sum_univ_eq_sum_range (fun b => if b ≤ R then G b else 0) (L + 1), ← Finset.sum_filter]
  congr 1
  ext b; simp only [mem_range, mem_filter]; omega

end Congruence

end SkewRibbonPeriod.PoleOrder
