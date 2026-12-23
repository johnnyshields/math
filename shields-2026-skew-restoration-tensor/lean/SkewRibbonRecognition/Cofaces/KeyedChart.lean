-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/KeyedChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/KeyedChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/KeyedChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.SchurCurrent
import SkewRibbonRecognition.Comparison.KeyedWaves
import SkewRibbonRecognition.Comparison.BaseWaves
import SkewRibbonRecognition.Endpoints.FirstGrade

/-!
# The keyed effective current on a chart of the whole source field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:current`, `ph:effective-current`, `ph:source-chart`).

Over a field `K`, a power series `H` with `H₀ ≠ 0` is a point of `Λ` by `h_n ↦ H_n / H₀`
(`chartHom`).  Equal raised currents `T_Q(E) = T_Q(U)` of two sources of equal whole function, read
on that point and rescaled by the common unit `H₀`, give equal normalized traces
`tr ((h_{x - y})⁻¹ (h_{Q + x - y}))` over any listing of the flags (`chart_trace_eq`).  When the
two sources share their fixed rows and columns, the trace splits as the coarse current against the
Schur complement plus a common fixed trace (`chart_coarse_trace_eq`).

On a source of a quotient `H = P / G` whose coarse Schur complement is the image of the coherent
Jacobi--Trudi matrix of the first factor under a ring map `ψ`, the coarse traces are keyed sums of
the absolute adjugates (`trace_inv_coherent_keyed`), and equal ones give
`∑_{j,k} ψ(𝒜_V - 𝒜_{V'})(x_j, y_k) (W K_Q U)_{j k} = 0` over any candidate lists covering the flags
of both factors (`keyed_chart_current`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix SkewGluing PowerSeries

section MapInv

variable {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]

/-- A ring map commutes with the inverse of a matrix of unit determinant. -/
theorem map_nonsing_inv_of_isUnit (f : R →+* S) (A : Matrix n n R) (h : IsUnit A.det) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  refine inv_eq_right_inv ?_
  rw [← Matrix.map_mul, mul_nonsing_inv A h, Matrix.map_one _ f.map_zero f.map_one]

variable {k' : ℕ}

theorem compress_map {m n : Type*} [Fintype n] (f : R →+* S) (B : Matrix m n R)
    (C : Matrix n m R) (D' : Matrix n n R) (K11 : Matrix m m R) (K12 : Matrix m n R)
    (K21 : Matrix n m R) (K22 : Matrix n n R) :
    compress (B.map f) (C.map f) (D'.map f) (K11.map f) (K12.map f) (K21.map f) (K22.map f)
      = (compress B C D' K11 K12 K21 K22).map f := by
  ext i j
  simp [compress, Matrix.mul_apply, map_sum]

/-- **The compression commutes with a ring map**, when the fixed block is invertible. -/
theorem actualCompress_map [Algebra ℚ R] [Algebra ℚ S] {m : Type*} [Fintype m] [DecidableEq m]
    (f : R →+* S) (H : R⟦X⟧) (M r v s t : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (jx ky : m → ℕ) (Q : ℕ)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (j k : m) :
    actualCompress (PowerSeries.map f H) M r v s t B₀ C₀ jx ky Q j k
      = f (actualCompress H M r v s t B₀ C₀ jx ky Q j k) := by
  unfold actualCompress
  rw [actualFixed_map, map_nonsing_inv_of_isUnit f _ hD]
  simp only [hEntry_map]
  rw [show (Matrix.of fun j (q : FixIdx M v B₀) => f (hEntry H (jx j * r + s)
      (q.1.1.val * r + C₀ q.1.2))) = (Matrix.of fun j (q : FixIdx M v B₀) =>
        hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)).map f from rfl,
    show (Matrix.of fun (p : FixIdx M v B₀) k => f (hEntry H (p.1.1.val * r + B₀ p.1.2)
      (ky k * r + t))) = (Matrix.of fun (p : FixIdx M v B₀) k =>
        hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t)).map f from rfl,
    show (Matrix.of fun j k => f (hEntry H (Q + (jx j * r + s)) (ky k * r + t))) =
      (Matrix.of fun j k => hEntry H (Q + (jx j * r + s)) (ky k * r + t)).map f from rfl,
    show (Matrix.of fun j (q : FixIdx M v B₀) => f (hEntry H (Q + (jx j * r + s))
      (q.1.1.val * r + C₀ q.1.2))) = (Matrix.of fun j (q : FixIdx M v B₀) =>
        hEntry H (Q + (jx j * r + s)) (q.1.1.val * r + C₀ q.1.2)).map f from rfl,
    show (Matrix.of fun (p : FixIdx M v B₀) k => f (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2))
      (ky k * r + t))) = (Matrix.of fun (p : FixIdx M v B₀) k =>
        hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t)).map f from rfl,
    show (Matrix.of fun (p q : FixIdx M v B₀) => f (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2))
      (q.1.1.val * r + C₀ q.1.2))) = (Matrix.of fun (p q : FixIdx M v B₀) =>
        hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)).map f from rfl,
    compress_map]
  rfl

/-- An entry of the compression depends on its row and column only through their values. -/
theorem actualCompress_apply_unit [Algebra ℚ R] {m : Type*} [Fintype m] [DecidableEq m]
    (H : R⟦X⟧) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (jx ky : m → ℕ) (Q : ℕ) (j k : m) :
    actualCompress H M r v s t B₀ C₀ jx ky Q j k
      = actualCompress H M r v s t B₀ C₀ (fun _ : Unit => jx j) (fun _ : Unit => ky k) Q () () := by
  simp only [actualCompress, compress, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.of_apply]

end MapInv

section ChartHom

variable {K : Type*} [Field K] [CharZero K]

/-- The point `h_n ↦ H_n / H_0` of `Λ`. -/
noncomputable def chartHom (H : K⟦X⟧) : Lambda →+* K :=
  MvPolynomial.eval₂Hom (Rat.castHom K) fun n : ℕ+ => coeff (n : ℕ) H / coeff 0 H

theorem chartHom_hh (H : K⟦X⟧) (h0 : coeff 0 H ≠ 0) (m : ℤ) :
    chartHom H (hh m) = (coeff 0 H)⁻¹ * alphabet H m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [hh_of_neg hm, alphabet_neg H hm, map_zero, mul_zero]
  · rw [hh_zero, map_one, alphabet, ite_eq_left le_rfl, Int.toNat_zero, inv_mul_cancel₀ h0]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, m = (k : ℤ) := ⟨⟨m.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, chartHom, MvPolynomial.eval₂Hom_X', alphabet, ite_eq_left (by positivity)]
    simp only [Int.toNat_natCast]
    rw [div_eq_inv_mul]

/-- The raised Jacobi--Trudi matrix at the point `H` is `H₀⁻¹` times the matrix of letters. -/
theorem jtMatrix_map_chartHom {n : ℕ} (H : K⟦X⟧) (h0 : coeff 0 H ≠ 0) (P : Profile n)
    (Q : ℤ) : (jtMatrix P Q).map (chartHom H) =
      (coeff 0 H)⁻¹ • Matrix.of fun i j => alphabet H (Q + P.xi i - P.zeta j) := by
  ext i j
  simp [jtMatrix, chartHom_hh H h0]

/-- **`ph:current` on a chart.**  Equal raised currents of two sources of equal whole function
give equal normalized traces of their letter matrices at any point `H` with `H₀ ≠ 0`. -/
theorem letter_trace_eq {n n' : ℕ} (H : K⟦X⟧) (h0 : coeff 0 H ≠ 0) (P : Profile n)
    (P' : Profile n') (Q : ℤ) (hT : raisedTrace P Q = raisedTrace P' Q) (hs : P.schur = P'.schur) :
    trace ((Matrix.of fun i j => alphabet H (0 + P.xi i - P.zeta j))⁻¹ *
        Matrix.of fun i j => alphabet H (Q + P.xi i - P.zeta j))
      = trace ((Matrix.of fun i j => alphabet H (0 + P'.xi i - P'.zeta j))⁻¹ *
        Matrix.of fun i j => alphabet H (Q + P'.xi i - P'.zeta j)) := by
  have h := trace_inv_map_eq (chartHom H) P P' Q hT hs
  rw [jtMatrix_map_chartHom H h0, jtMatrix_map_chartHom H h0, jtMatrix_map_chartHom H h0,
    jtMatrix_map_chartHom H h0, trace_inv_smul _ (inv_ne_zero h0),
    trace_inv_smul _ (inv_ne_zero h0)] at h
  exact h

/-- The letter matrix of a profile, listed by any rows and columns with the profile's values. -/
theorem letter_trace_reindex {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (H : K⟦X⟧)
    (P : Profile n) (Q : ℕ) (rv cv : ι → ℕ) (eR eC : Fin (n + 1) ≃ ι)
    (hr : ∀ i, (rv (eR i) : ℤ) = P.xi i) (hc : ∀ j, (cv (eC j) : ℤ) = P.zeta j) :
    trace ((Matrix.of fun i j => alphabet H (0 + P.xi i - P.zeta j))⁻¹ *
        Matrix.of fun i j => alphabet H ((Q : ℤ) + P.xi i - P.zeta j))
      = trace ((Matrix.of fun a b => hEntry H (0 + rv a) (cv b))⁻¹ *
        Matrix.of fun a b => hEntry H (Q + rv a) (cv b)) := by
  rw [← trace_inv_submatrix _ _ eR eC]
  congr 3
  · ext i j
    simp [hEntry_eq_alphabet, hr, hc]
  · ext i j
    simp only [of_apply, hEntry_eq_alphabet, ← hr, ← hc]
    push_cast; ring_nf

/-- **`ph:current` on a chart, at listed flags.** -/
theorem chart_trace_eq {n n' : ℕ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (H : K⟦X⟧) (h0 : coeff 0 H ≠ 0) (P : Profile n) (P' : Profile n') (Q : ℕ)
    (hT : raisedTrace P Q = raisedTrace P' Q) (hs : P.schur = P'.schur)
    (rv cv : ι → ℕ) (eR eC : Fin (n + 1) ≃ ι)
    (hr : ∀ i, (rv (eR i) : ℤ) = P.xi i) (hc : ∀ j, (cv (eC j) : ℤ) = P.zeta j)
    (rv' cv' : ι' → ℕ) (eR' eC' : Fin (n' + 1) ≃ ι')
    (hr' : ∀ i, (rv' (eR' i) : ℤ) = P'.xi i) (hc' : ∀ j, (cv' (eC' j) : ℤ) = P'.zeta j) :
    trace ((Matrix.of fun a b => hEntry H (0 + rv a) (cv b))⁻¹ *
        Matrix.of fun a b => hEntry H (Q + rv a) (cv b))
      = trace ((Matrix.of fun a b => hEntry H (0 + rv' a) (cv' b))⁻¹ *
        Matrix.of fun a b => hEntry H (Q + rv' a) (cv' b)) := by
  rw [← letter_trace_reindex H P Q rv cv eR eC hr hc,
    ← letter_trace_reindex H P' Q rv' cv' eR' eC' hr' hc']
  exact letter_trace_eq H h0 P P' Q hT hs

end ChartHom

section Field

variable {K : Type*} [Field K] [CharZero K] {k' : ℕ}

open Endpoints

/-- The source matrix of an actual ordinary source, listed by coarse and fixed flags, is the block
matrix of its coarse and fixed blocks. -/
theorem source_fromBlocks {m : Type*} (H : K⟦X⟧) (M r v Q : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (xc yc : m → ℕ) :
    (Matrix.of fun a b => hEntry H (Q + Sum.elim xc (fun p : FixIdx M v B₀ =>
        p.1.1.val * r + B₀ p.1.2) a) (Sum.elim yc (fun q : FixIdx M v B₀ =>
          q.1.1.val * r + C₀ q.1.2) b))
      = fromBlocks (Matrix.of fun j k => hEntry H (Q + xc j) (yc k))
          (Matrix.of fun j (q : FixIdx M v B₀) => hEntry H (Q + xc j) (q.1.1.val * r + C₀ q.1.2))
          (Matrix.of fun (p : FixIdx M v B₀) k => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (yc k))
          (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> rfl

/-- **The normalized coarse current of one source, keyed.**  On a source of `H = P / G` whose
coarse Schur complement is the image `ψ(A_V)` of the coherent matrix of the first factor, with an
invertible fixed block, the normalized trace of the source is
`det(ψ A_V)⁻¹ ∑_{l, i} ψ(adj A_V)_{l i} (W K_Q U)_{i l} + tr (D⁻¹ K₂₂)`. -/
theorem source_trace {n : ℕ} (H G P : K⟦X⟧) (hP : G * H = P) (ψ : GradedRing →+* K)
    (V : Profile n) (M r v s t Q : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    (hxM : ∀ i, xN i ≤ M) (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det)
    (hS : ψ (coherentMatrix V).det ≠ 0) :
    trace ((Matrix.of fun a b => hEntry H (0 + Sum.elim (fun i => xN i * r + s)
        (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2) a) (Sum.elim (fun l => yN l * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) b))⁻¹ *
      Matrix.of fun a b => hEntry H (Q + Sum.elim (fun i => xN i * r + s)
        (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2) a) (Sum.elim (fun l => yN l * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) b))
      = (ψ (coherentMatrix V).det)⁻¹ * ∑ i, ∑ l, ψ (adjugate (coherentMatrix V) l i) *
          actualCompress H M r v s t B₀ C₀ xN yN Q i l
        + trace ((actualFixed H M r v B₀ C₀)⁻¹ * Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)) := by
  set D := actualFixed H M r v B₀ C₀
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  -- the Schur complement is the image of the coherent matrix
  have hSψ : (Matrix.of fun i l => hEntry H (xN i * r + s) (yN l * r + t)) -
      (Matrix.of fun i (q : FixIdx M v B₀) => hEntry H (xN i * r + s) (q.1.1.val * r + C₀ q.1.2))
        * D⁻¹ * (Matrix.of fun (p : FixIdx M v B₀) l =>
          hEntry H (p.1.1.val * r + B₀ p.1.2) (yN l * r + t)) = (coherentMatrix V).map ψ := by
    ext i l
    rw [schur_record G H P hP (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
        q.1.1.val * r + C₀ q.1.2) hinj (fun l => yN l * r) hcoarse hY hfix D⁻¹ hDD i l]
    simp only [map_apply, coherentMatrix, of_apply]
    by_cases hyx : yN l ≤ xN i
    · rw [ite_eq_left (by nlinarith), show xN i * r + s - yN l * r = (xN i - yN l) * r + s by
        rw [Nat.sub_mul]; have : yN l * r ≤ xN i * r := Nat.mul_le_mul_right r hyx; omega,
        hlet _ _ hyx (hxM i), ← hxN, ← hyN]
    · rw [ite_eq_right_iff.mpr fun h => absurd (by
          by_contra hh
          have : (xN i + 1) * r ≤ yN l * r := Nat.mul_le_mul_right r (by omega)
          rw [add_mul] at this; omega) hyx]
      rw [← hxN, ← hyN, coherentLetter, dite_eq_left (by omega), map_zero]
  have hSu : IsUnit ((coherentMatrix V).map ψ).det := by
    rw [show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm]; exact hS.isUnit
  rw [← hSψ] at hSu
  rw [source_fromBlocks, source_fromBlocks]
  simp only [zero_add]
  rw [show (Matrix.of fun (p q : FixIdx M v B₀) => hEntry H (p.1.1.val * r + B₀ p.1.2)
      (q.1.1.val * r + C₀ q.1.2)) = D from rfl, trace_inv_fromBlocks _ _ _ D D⁻¹ hDD hSu]
  congr 1
  rw [hSψ, inv_def, show ((coherentMatrix V).map ψ).det = ψ (coherentMatrix V).det from
      (RingHom.map_det ψ _).symm, show adjugate ((coherentMatrix V).map ψ) =
        (adjugate (coherentMatrix V)).map ψ from (RingHom.map_adjugate ψ _).symm,
    Ring.inverse_eq_inv',
    smul_mul_assoc, trace_smul, smul_eq_mul]
  congr 1
  simp only [trace, diag, mul_apply, map_apply]
  rw [Finset.sum_comm]
  rfl

/-- A sum over an injective listing is a sum over any injective candidate listing containing it,
for a summand vanishing at the extra candidates. -/
theorem sum_listing_eq {ι m α R : Type*} [Fintype ι] [Fintype m] [DecidableEq α]
    [AddCommMonoid R] (f : ι → α) (w : m → α) (hf : Function.Injective f)
    (hw : Function.Injective w) (hfw : ∀ i, ∃ j, w j = f i) (g : α → R)
    (hg : ∀ j, (∀ i, f i ≠ w j) → g (w j) = 0) : ∑ i, g (f i) = ∑ j, g (w j) := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := f) (fun a _ b _ h => hf h),
    ← Finset.sum_image (f := g) (s := Finset.univ) (g := w) (fun a _ b _ h => hw h)]
  refine Finset.sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := hfw i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact hg j fun i hi => hx' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)

/-- **The keyed coarse current of one source.** -/
theorem coarse_sum_keyed {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (ψ : GradedRing →+* R)
    (V : Profile n) (H : R⟦X⟧) (M r v s t Q : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (xN yN : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i) (hyN : ∀ l, (yN l : ℤ) = V.zeta l)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) :
    ∑ i, ∑ l, ψ (adjugate (coherentMatrix V) l i) * actualCompress H M r v s t B₀ C₀ xN yN Q i l
      = ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k)) * actualCompress H M r v s t B₀ C₀ jx ky Q j k := by
  classical
  have hxi : Function.Injective xN := fun a b h => V.xi_strictAnti.injective (by
    rw [← hxN, ← hxN, h])
  have hyi : Function.Injective yN := fun a b h => V.zeta_strictAnti.injective (by
    rw [← hyN, ← hyN, h])
  let F : ℕ → ℕ → R := fun x y => ψ (absAdj V x y) *
    actualCompress H M r v s t B₀ C₀ (fun _ : Unit => x) (fun _ : Unit => y) Q () ()
  have hl : ∀ i l, ψ (adjugate (coherentMatrix V) l i) *
      actualCompress H M r v s t B₀ C₀ xN yN Q i l = F (xN i) (yN l) := fun i l => by
    simp only [F, hxN, hyN, absAdj_flags]
    rw [actualCompress_apply_unit]
  have hr : ∀ j k, ψ (absAdj V (jx j) (ky k)) * actualCompress H M r v s t B₀ C₀ jx ky Q j k
      = F (jx j) (ky k) := fun j k => by
    simp only [F]; rw [actualCompress_apply_unit]
  simp only [hl, hr]
  rw [sum_listing_eq xN jx hxi hjx hjxV (fun x => ∑ l, F x (yN l)) fun j hj => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine sum_listing_eq yN ky hyi hky hkyV (F (jx j)) fun k hk => ?_
    simp only [F]
    unfold absAdj
    split_ifs with h1 h2
    · exfalso
      obtain ⟨l, hl⟩ := h2
      exact hk l (by exact_mod_cast (hyN l).trans hl)
    all_goals simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : ¬ ∃ i, V.xi i = (jx j : ℤ) := fun ⟨i, hi⟩ =>
      hj i (by exact_mod_cast (hxN i).trans hi)
    simp only [F, absAdj, dite_eq_right_iff.mpr (fun h => absurd h h1), map_zero, zero_mul]

/-- **The keyed effective current on a chart.**  Two sources `E`, `U` of equal whole function and
equal raised currents, read at a point `H = P / G` of a field, whose flags are the coarse flags of
`V`, `V'` at `x r + s`, `y r + t` together with common fixed flags, and whose coarse Schur
complements are the images `ψ(A_V)`, `ψ(A_{V'})` of the coherent matrices, give
`∑_{j,k} ψ(𝒜_V - 𝒜_{V'})(x_j, y_k) (W K_Q U)_{j k} = 0` over any injective candidate lists
covering the flags of both. -/
theorem keyed_field_current {n nE nU : ℕ} (H G P : K⟦X⟧) (hP : G * H = P)
    (h0 : coeff 0 H ≠ 0) (ψ : GradedRing →+* K) (V V' : Profile n) (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN xN' yN' : Fin (n + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i)
    (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l) (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER : ∀ i, ((Sum.elim (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR i) : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER' : ∀ i, ((Sum.elim (fun i => xN' i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR' i) : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)) *
      actualCompress H M r v s t B₀ C₀ jx ky Q j k = 0 := by
  have hdet : ψ (coherentMatrix V).det = ψ (coherentMatrix V').det := by
    rw [det_coherent_eq hs]
  have hS' : ψ (coherentMatrix V').det ≠ 0 := hdet ▸ hS
  have h := letter_trace_eq H h0 PE PU Q hT hsEU
  rw [letter_trace_reindex H PE Q _ _ eR eC hER hEC,
    letter_trace_reindex H PU Q _ _ eR' eC' hER' hEC',
    source_trace H G P hP ψ V M r v s t Q B₀ C₀ hst xN yN hxN hyN hxM hinj hcoarse hY hfix hlet hD
      hS,
    source_trace H G P hP ψ V' M r v s t Q B₀ C₀ hst xN' yN' hxN' hyN' hxM' hinj' hcoarse' hY' hfix'
      hlet hD hS', ← hdet] at h
  have h2 := mul_left_cancel₀ (inv_ne_zero hS) (add_right_cancel h)
  rw [coarse_sum_keyed ψ V H M r v s t Q B₀ C₀ xN yN hxN hyN jx ky hjx hky hjxV hkyV,
    coarse_sum_keyed ψ V' H M r v s t Q B₀ C₀ xN' yN' hxN' hyN' jx ky hjx hky hjxV' hkyV'] at h2
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h2, sub_self]

end Field

section Grade

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F] {k' : ℕ}

open Endpoints

/-- The graded evaluation `GradedRing → (WaveRing F)⟦ε⟧`: the grading variable to `ε`, the
coordinates `ρ, x_1, x_2, …` through `ev`. -/
noncomputable def gradedEval (ev : CoordRing →+* F) : GradedRing →+* (WaveRing F)⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (waveC.comp ev))

theorem coeff_gradedEval (ev : CoordRing →+* F) (p : GradedRing) (n : ℕ) :
    coeff n (gradedEval ev p) = waveC (ev (p.coeff n)) := by
  simp [gradedEval, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

theorem shiftCoeff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : R⟦X⟧)
    (c y : ℕ) : shiftCoeff (PowerSeries.map f G) c y = f (shiftCoeff G c y) := by
  unfold shiftCoeff
  split_ifs <;> simp

/-- **The hcur producer, abstract form.**  A point `H_ε = P_ε / G` over `(WaveRing F)⟦ε⟧` of two
sources of equal whole function and equal raised currents, whose coarse Schur complements are the
graded evaluations of the coherent matrices of `V`, `V'`, and whose grade-zero part is `H_w`: at the
first grade `μ` of the keyed difference of absolute adjugates,
`∑_{j,k} ev(ΔA^{[μ]})(x_j, y_k) (W K_Q U)_{j k}(H_w) = 0`. -/
theorem grade_keyed_current {n n' nE nU : ℕ} (ev : CoordRing →+* F) (Hw : (WaveRing F)⟦X⟧)
    (H G P : ((WaveRing F)⟦X⟧)⟦X⟧) (hP : G * H = P) (h0 : coeff 0 H ≠ 0)
    (hHw : PowerSeries.map PowerSeries.constantCoeff H = Hw)
    (V : Profile n) (V' : Profile n') (hs : V.schur = V'.schur)
    (PE : Profile nE) (PU : Profile nU) (Q : ℕ) (hT : raisedTrace PE Q = raisedTrace PU Q)
    (hsEU : PE.schur = PU.schur) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (xN' yN' : Fin (n' + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i)
    (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l) (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER : ∀ i, ((Sum.elim (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR i) : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n' + 1) ⊕ FixIdx M v B₀)
    (hER' : ∀ i, ((Sum.elim (fun i => xN' i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR' i) : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      coeff ((x - y) * r + s) P = gradedEval ev (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det)
    (hS : gradedEval ev (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] [DecidableEq m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) (μ : ℕ)
    (hlow : ∀ g < μ, ∀ j k, gradeDiff g V V' (jx j) (ky k) = 0) :
    ∑ j, ∑ k, waveC (ev (gradeDiff μ V V' (jx j) (ky k))) *
      actualCompress Hw M r v s t B₀ C₀ jx ky Q j k = 0 := by
  obtain rfl := rows_eq_of_schur_eq hs
  haveI : IsDomain (WaveRing F) := NoZeroDivisors.to_isDomain _
  set ι := algebraMap ((WaveRing F)⟦X⟧) (FractionRing ((WaveRing F)⟦X⟧))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  haveI : CharZero (FractionRing ((WaveRing F)⟦X⟧)) :=
    charZero_of_injective_ringHom (f := ι.comp (PowerSeries.C.comp waveC)) (RingHom.injective _)
  have hDK : IsUnit (actualFixed (PowerSeries.map ι H) M r v B₀ C₀).det := by
    rw [actualFixed_map, show ((actualFixed H M r v B₀ C₀).map ι).det =
      ι (actualFixed H M r v B₀ C₀).det from (RingHom.map_det ι _).symm]; exact hD.map ι
  have hK := keyed_field_current (PowerSeries.map ι H) (PowerSeries.map ι G)
    (PowerSeries.map ι P) (by rw [← map_mul, hP])
    (by rw [coeff_map]; exact (map_ne_zero_iff ι hι).mpr h0) (ι.comp (gradedEval ev)) V V' hs PE PU Q
    hT hsEU M r v s t
    B₀ C₀ hst xN yN xN' yN' hxN hyN hxN' hyN' hxM hxM' eR eC hER hEC eR' eC' hER' hEC' hinj hinj'
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse]; split_ifs <;> simp)
    (fun k₀ k => by rw [shiftCoeff_map, hcoarse']; split_ifs <;> simp)
    (fun k₀ m' h => hY k₀ m' fun h' => h (by rw [coeff_map, h', map_zero]))
    (fun k₀ m' h => hY' k₀ m' fun h' => h (by rw [coeff_map, h', map_zero]))
    (fun k₀ p hp => by rw [coeff_map, hfix k₀ p hp, map_zero])
    (fun k₀ p hp => by rw [coeff_map, hfix' k₀ p hp, map_zero])
    (fun x y hxy hxM => by rw [coeff_map, hlet x y hxy hxM]; rfl) hDK
    ((map_ne_zero_iff ι hι).mpr hS) jx ky hjx hky hjxV hkyV hjxV' hkyV'
  simp only [actualCompress_map ι H M r v s t B₀ C₀ jx ky Q hD, RingHom.comp_apply, ← map_mul,
    ← map_sum] at hK
  have hT0 := (map_eq_zero_iff ι hι).mp hK
  have hg := grade_current_series Finset.univ Finset.univ
    (fun j k => gradedEval ev (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)))
    (fun j k => actualCompress H M r v s t B₀ C₀ jx ky Q j k) μ hT0 (fun j k g hg => by
      rw [coeff_gradedEval, Polynomial.coeff_sub]
      have := hlow g hg j k
      unfold gradeDiff gradeAdj at this
      rw [this, map_zero, map_zero])
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_gradedEval, Polynomial.coeff_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← actualCompress_map _ H M r v s t B₀ C₀ jx ky Q hD, hHw]
  rfl

theorem gradedEval_C (ev : CoordRing →+* F) (c : CoordRing) :
    gradedEval ev (Polynomial.C c) = PowerSeries.C (waveC (ev c)) := by
  ext n
  rw [coeff_gradedEval, PowerSeries.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem gradedEval_X (ev : CoordRing →+* F) :
    gradedEval ev Polynomial.X = PowerSeries.X := by
  ext n
  rw [coeff_gradedEval, PowerSeries.coeff_X, Polynomial.coeff_X]
  split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | simp

theorem waveC_injective : Function.Injective (waveC : F →+* WaveRing F) := fun a b h => by
  have := congrArg waveEv h
  rwa [waveEv_C, waveEv_C] at this

/-- The graded evaluation of the coherent determinant is nonzero when `ev` is injective. -/
theorem gradedEval_det_ne_zero (ev : CoordRing →+* F) (hev : Function.Injective ev) {n : ℕ}
    (V : Profile n) : gradedEval ev (coherentMatrix V).det ≠ 0 := by
  intro h
  have := congrArg (coeff (qC V)) h
  rw [coeff_gradedEval, map_zero, ← map_zero waveC] at this
  exact coeff_det_coherent_q_ne_zero V (hev ((waveC_injective this).trans (map_zero ev).symm))

end Grade

end SkewRibbonRecognition.Comparison
