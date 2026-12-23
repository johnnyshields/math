-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTSchur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionRecords
import SkewRibbonRecognition.Completion.SourceReductionJTSigns

/-!
# The Schur complement of a marked source is `η 𝖱 T 𝖲`

Formalizes `Z = H - P N⁻¹ Q₀ = η 𝖱 T 𝖲` of `shields-2026-skew-ribbon-recognition.tex`,
`rt:principal-star` ("The actual source blocks and endpoint records"), in the ascending
convention: the native matrix `N = (h(b - c))` over the sorted native lists `I_M`, `C_M`, the
border `Q₀ = (h(b - r y - t))`, `P = (h(r x + s - c))`, `H = (h(r x + s - r y - t))`, with
`η = (-1)^{α_s + α_t} A / B`, `𝖱 = diag ((-1)^{x n₀} (B C)^{-x})`, `𝖲 = diag ((-1)^{y n₀}(B C)^y)`
and `T = (f_{x - y})`, `f_j = G_j / A`, `f_j = 0` for `j < 0`.  Here `α_s = #{b ∈ B₊ : b < s}`
(so `(-1)^{α_s + α_t}` is the paper's `ε`), `A = G_0` is the sorted determinant of
`B₊ ∪ {s}`, `C₊ ∪ {t}`, and `G_j` is `insG`.  The ports `x`, `y` range over an arbitrary index
type with coarse positions `X`, `Y ≤ M`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

/-- The coefficient `f_j = G_j / A` (`0` for `j < 0`). -/
noncomputable def insF (h : ℤ → K) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (j : ℤ) : K :=
  if j < 0 then 0 else insG h r Bp Bm Cp Cm s t j.toNat / insG h r Bp Bm Cp Cm s t 0

section nativeScalars

variable {Bp Bm Cp Cm : Finset ℤ}

/-- The scalar `η = (-1)^{α_s + α_t} A / B`. -/
noncomputable def nativeEta (h : ℤ → K) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) : K :=
  (-1) ^ ((Bp.filter (· < s)).card + (Cp.filter (· < t)).card) *
    (insG h r Bp Bm Cp Cm s t 0 / jtDet h Bp Cp)

/-- The diagonal factor `ρ_x = (-1)^{x n₀} (B C)^{-x}` of `𝖱`. -/
noncomputable def nativeRho (h : ℤ → K) (Bp Bm : Finset ℤ) (Cp Cm : Finset ℤ) (x : ℕ) : K :=
  (-1) ^ (x * (Bp.card + Bm.card)) * ((jtDet h Bp Cp * jtDet h Bm Cm)⁻¹) ^ x

/-- The diagonal factor `σ_y = (-1)^{y n₀} (B C)^y` of `𝖲`. -/
noncomputable def nativeSigma (h : ℤ → K) (Bp Bm : Finset ℤ) (Cp Cm : Finset ℤ) (y : ℕ) : K :=
  (-1) ^ (y * (Cp.card + Cm.card)) * (jtDet h Bp Cp * jtDet h Bm Cm) ^ y

theorem nativeRho_ne_zero (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (x : ℕ) :
    nativeRho h Bp Bm Cp Cm x ≠ 0 := by
  unfold nativeRho
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (inv_ne_zero (mul_ne_zero hB hC')))

theorem nativeSigma_ne_zero (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0)
    (y : ℕ) : nativeSigma h Bp Bm Cp Cm y ≠ 0 := by
  unfold nativeSigma
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (mul_ne_zero hB hC'))

end nativeScalars

section schur

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- The bordered determinant of the native matrix, with its sorted-insertion sign. -/
theorem native_bordered_det {R : Type*} [CommRing R] (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0)
    {x y M : ℕ} (hxM : x ≤ M) (hyM : y ≤ M) {k : ℕ}
    (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k) :
    (jtBorder h (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC (r * x + s) (r * y + t)).det =
      (-1) ^ ((Bp.filter (· < s)).card + x * (Bp.card + Bm.card) +
          ((Cp.filter (· < t)).card + y * (Cp.card + Cm.card))) *
        insDet h r Bp Bm Cp Cm s t x y M := by
  have hc := card_ins d hs0 hs hsp ht0 ht htp x y (2 * M + 1)
  have hn1 : r * (x : ℤ) + s ∉ chainUnion (nativeBlock r Bp Bm) (2 * M + 1) := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp d.hm hs0 hs hsp x a ha
  have hn2 : r * (y : ℤ) + t ∉ chainUnion (nativeBlock r Cp Cm) (2 * M + 1) := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp' d.hm' ht0 ht htp y a ha
  have hs1 : (insert (r * (x : ℤ) + s) (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))).card =
      k + 1 := by rw [Finset.card_insert_of_notMem hn1, hI]
  have hs2 : (insert (r * (y : ℤ) + t) (chainUnion (nativeBlock r Cp Cm) (2 * M + 1))).card =
      k + 1 := by rw [Finset.card_insert_of_notMem hn2, hC]
  obtain ⟨p, q, hp1, hq1, -, -, hdet⟩ := det_jtBorder h hI hC hs1 hs2
  have hp : (p : ℕ) = (Bp.filter (· < s)).card + x * (Bp.card + Bm.card) := by
    rw [pos_eq_card_lt hI hs1 p hp1,
      card_filter_lt_native d.hv d.hv0 d.hp d.hm hs0 hs hxM]
  have hq : (q : ℕ) = (Cp.filter (· < t)).card + y * (Cp.card + Cm.card) := by
    rw [pos_eq_card_lt hC hs2 q hq1,
      card_filter_lt_native d.hv d.hv0 d.hp' d.hm' ht0 ht hyM]
  rw [hdet, hp, hq, ← jtDet_eq h hs1 hs2]
  rfl

/-- **`Z = η 𝖱 T 𝖲`, entrywise** (`rt:principal-star`): the Schur complement of the bordered
native Jacobi--Trudi matrix has entries `η ρ_x f_{x-y} σ_y`.  The native matrix is indexed by
`Fin k`, `k` the common size of the native lists, in ascending order. -/
theorem schurZ_native_entry (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ)
    {n : Type*} [Fintype n] [DecidableEq n] (xs ys : n → ℕ) (hx : ∀ a, xs a ≤ M)
    (hy : ∀ b, ys b ≤ M) {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0)
    (a b : n) :
    schurZ
        (Matrix.of fun i j : Fin k => h ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin
          hI i - (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j))
        (Matrix.of fun (i : Fin k) (y : n) => h ((chainUnion (nativeBlock r Bp Bm)
          (2 * M + 1)).orderEmbOfFin hI i - (r * (ys y : ℤ) + t)))
        (Matrix.of fun (x : n) (j : Fin k) => h (r * (xs x : ℤ) + s -
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j))
        (Matrix.of fun (x y : n) => h (r * (xs x : ℤ) + s - (r * (ys y : ℤ) + t))) a b =
      ((-1) ^ ((Bp.filter (· < s)).card + (Cp.filter (· < t)).card) *
          (insG h r Bp Bm Cp Cm s t 0 / jtDet h Bp Cp)) *
        ((-1) ^ (xs a * (Bp.card + Bm.card)) * ((jtDet h Bp Cp * jtDet h Bm Cm)⁻¹) ^ xs a) *
        insF h r Bp Bm Cp Cm s t ((xs a : ℤ) - ys b) *
        ((-1) ^ (ys b * (Cp.card + Cm.card)) * (jtDet h Bp Cp * jtDet h Bm Cm) ^ ys b) := by
  set B := jtDet h Bp Cp with hBdef
  set C' := jtDet h Bm Cm with hC'def
  set A := insG h r Bp Bm Cp Cm s t 0 with hAdef
  have hdetN : (Matrix.of fun i j : Fin k => h ((chainUnion (nativeBlock r Bp Bm)
      (2 * M + 1)).orderEmbOfFin hI i - (chainUnion (nativeBlock r Cp Cm)
      (2 * M + 1)).orderEmbOfFin hC j)).det = B ^ (M + 1) * C' ^ M := by
    have := det_native h hneg d.hv d.hv0 d.hp d.hm d.hp' d.hm' d.hcp d.hcm M
    rw [jtDet_eq h hI hC] at this
    exact this
  have hne : B ^ (M + 1) * C' ^ M ≠ 0 := mul_ne_zero (pow_ne_zero _ hB) (pow_ne_zero _ hC')
  have hNu : IsUnit (Matrix.of fun i j : Fin k => h ((chainUnion (nativeBlock r Bp Bm)
      (2 * M + 1)).orderEmbOfFin hI i - (chainUnion (nativeBlock r Cp Cm)
      (2 * M + 1)).orderEmbOfFin hC j)).det := by
    rw [hdetN]; exact isUnit_iff_ne_zero.2 hne
  have hZ := schurZ_entry_mul_det
    (Matrix.of fun i j : Fin k => h ((chainUnion (nativeBlock r Bp Bm)
      (2 * M + 1)).orderEmbOfFin hI i - (chainUnion (nativeBlock r Cp Cm)
      (2 * M + 1)).orderEmbOfFin hC j))
    (Matrix.of fun (i : Fin k) (y : n) => h ((chainUnion (nativeBlock r Bp Bm)
      (2 * M + 1)).orderEmbOfFin hI i - (r * (ys y : ℤ) + t)))
    (Matrix.of fun (x : n) (j : Fin k) => h (r * (xs x : ℤ) + s -
      (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j))
    (Matrix.of fun (x y : n) => h (r * (xs x : ℤ) + s - (r * (ys y : ℤ) + t))) hNu a b
  have hbd := native_bordered_det d hs0 hs hsp ht0 ht htp h hneg (hx a) (hy b) hI hC
  rw [hdetN] at hZ
  have hZ' : schurZ _ _ _ _ a b * (B ^ (M + 1) * C' ^ M) = _ := hZ.trans hbd
  apply mul_right_cancel₀ hne
  rw [hZ', ← d.hcp, ← d.hcm]
  rcases le_or_gt (ys b) (xs a) with hyx | hxy
  · obtain ⟨e, he⟩ : ∃ e, M = xs a + e := ⟨M - xs a, by have := hx a; omega⟩
    rw [insDet_formula d hs0 hs hsp ht0 ht htp h hneg hyx (hx a)]
    have hnn : ¬ ((xs a : ℤ) - ys b < 0) := by omega
    have htn : ((xs a : ℤ) - ys b).toNat = xs a - ys b := by omega
    simp only [insF, if_neg hnn, htn]
    have hex : M - xs a + ys b = e + ys b := by omega
    rw [hex, he]
    have hu : B * C' ≠ 0 := mul_ne_zero hB hC'
    have hBC : B ^ (xs a + e + 1) * C' ^ (xs a + e) = B * (B * C') ^ (xs a + e) := by
      rw [mul_pow]; ring
    rw [hBC]
    simp only [← hAdef, ← hBdef, ← hC'def]
    generalize insG h r Bp Bm Cp Cm s t (xs a - ys b) = G
    simp only [pow_add, inv_pow]
    field_simp
  · rw [insDet_neg d hs0 hs hsp ht0 ht htp h hneg hxy (hy b)]
    have hn : ((xs a : ℤ) - ys b < 0) := by omega
    simp only [insF, if_pos hn]
    ring

/-- **`Z = η 𝖱 T 𝖲`** as a matrix identity, with `T = (f_{x-y})` the Jacobi--Trudi matrix of
the coefficients `f`. -/
theorem schurZ_native_factor (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) (M : ℕ)
    {n : Type*} [Fintype n] [DecidableEq n] (xs ys : n → ℕ) (hx : ∀ a, xs a ≤ M)
    (hy : ∀ b, ys b ≤ M) {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (hA : insG h r Bp Bm Cp Cm s t 0 ≠ 0) :
    schurZ
        (Matrix.of fun i j : Fin k => h ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin
          hI i - (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j))
        (Matrix.of fun (i : Fin k) (y : n) => h ((chainUnion (nativeBlock r Bp Bm)
          (2 * M + 1)).orderEmbOfFin hI i - (r * (ys y : ℤ) + t)))
        (Matrix.of fun (x : n) (j : Fin k) => h (r * (xs x : ℤ) + s -
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC j))
        (Matrix.of fun (x y : n) => h (r * (xs x : ℤ) + s - (r * (ys y : ℤ) + t))) =
      nativeEta h r Bp Bm Cp Cm s t •
        (diagonal (fun a => nativeRho h Bp Bm Cp Cm (xs a)) *
          Matrix.of (fun a b => insF h r Bp Bm Cp Cm s t ((xs a : ℤ) - ys b)) *
          diagonal (fun b => nativeSigma h Bp Bm Cp Cm (ys b))) :=
  schurZ_eq_of_entries _ _ _ _ _ _ _ _
    (fun a b => schurZ_native_entry d hs0 hs hsp ht0 ht htp h hneg M xs ys hx hy hI hC hB hC' hA a b)

end schur

end SkewRibbonRecognition
