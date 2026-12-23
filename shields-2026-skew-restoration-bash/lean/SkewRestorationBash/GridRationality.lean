/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewRestorationBash.ProbeQuotient
import SkewRestorationBash.ProfileSolution

/-!
# Rationality of the grid unknowns of an actual coframe

The grid series `U` of a coframe over the grid series of a probe is determined by the contact
conditions of its flags: the coefficient at an absent column, and the product with the raw series
at a present row.  These are linear in `U`, with coefficients the same functionals of the probe.
Because the profile is invertible, the homogeneous system has no nonzero solution, so `U` lies in
any subfield containing the probe's functionals and the constant term of the coframe.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

variable {F K m n : Type*} [Field F] [Field K] [Algebra F K] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- A solution in `K` of an `F`-rational linear system with a trivial `K`-kernel is `F`-rational,
for any number of equations. -/
theorem solution_mem_subfield_of_injective (A : Matrix m n F) (b : m → F) (u : n → K)
    (hu : (A.map (algebraMap F K)) *ᵥ u = fun i => algebraMap F K (b i))
    (hinj : ∀ v : n → K, (A.map (algebraMap F K)) *ᵥ v = 0 → v = 0) :
    ∃ w : n → F, u = fun i => algebraMap F K (w i) := by
  have hmap : ∀ (M : Matrix m n F) (v : n → F),
      (M.map (algebraMap F K)) *ᵥ (fun i => algebraMap F K (v i)) =
        fun i => algebraMap F K ((M *ᵥ v) i) := by
    intro M v; funext i; simp [Matrix.mulVec, dotProduct, map_sum]
  have hf : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : A *ᵥ v = 0 := by simpa using hv
    have h2 := hinj (fun i => algebraMap F K (v i)) (by
      rw [hmap, h1]; funext i; simp)
    funext i
    exact (algebraMap F K).injective (by simpa using congrFun h2 i)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot.mpr hf)
  have hL : LinearMap.toMatrix' g * A = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  set L := LinearMap.toMatrix' g with hLdef
  refine ⟨L *ᵥ b, ?_⟩
  have hLK : (L.map (algebraMap F K)) * (A.map (algebraMap F K)) = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  have h1 : u = (L.map (algebraMap F K)) *ᵥ ((A.map (algebraMap F K)) *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hLK, Matrix.one_mulVec]
  rw [h1, hu]
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]


section Helpers

variable {K : Type*} [Field K]

/-- A sum over `Fin M` of a term cut off at `j` is a sum over `range (j + 1)`. -/
theorem sum_fin_le {M j : ℕ} (hj : j < M) (f : ℕ → K) :
    ∑ k : Fin M, (if (k : ℕ) ≤ j then f k else 0) = ∑ k ∈ range (j + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j then f k else 0) M, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [mem_filter, mem_range]; omega

/-- Extension of a vector on `Fin M` by zero. -/
def ext {M : ℕ} (v : Fin M → K) (k : ℕ) : K := if h : k < M then v ⟨k, h⟩ else 0

theorem sum_fin_ext_le {M j : ℕ} (hj : j < M) (c : ℕ → K) (v : Fin M → K) :
    ∑ k : Fin M, (if (k : ℕ) ≤ j then c k else 0) * v k = ∑ k ∈ range (j + 1), c k * ext v k := by
  have := sum_fin_le hj (fun k => c k * ext v k)
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) ≤ j
  · simp [h, ext]
  · simp [h]

end Helpers


section Profile

open PeriodicModule

variable {K : Type*} [Field K] {d : ℕ} {I' C' : Type*} [Fintype I'] [Fintype C']
  [DecidableEq I'] [DecidableEq C']

open Classical in
/-- Positions `j p + r` of the first `M` periods, other than zero, at a grid or fixed residue,
where the profile retains no column. -/
noncomputable def absentColumns (p M : ℕ) (C : Finset ℕ) (cols : C' ↪ Fin (d + 1)) :
    Finset (ℕ × ℕ) :=
  ((range M) ×ˢ (range p)).filter fun z =>
    z.1 * p + z.2 ≠ 0 ∧ ¬ (∃ c, (cols c).val = z.1 * p + z.2) ∧ (z.2 = 0 ∨ z.2 ∈ C)

open Classical in
/-- Positions `j p + r` of the first `M` periods, at a residue outside `I`, where the profile
retains a row. -/
noncomputable def extraRows (p M : ℕ) (I : Finset ℕ) (rows : I' ↪ Fin (d + 1)) :
    Finset (ℕ × ℕ) :=
  ((range M) ×ˢ (range p)).filter fun z =>
    (∃ r, (rows r).val = z.1 * p + z.2) ∧ z.2 ∉ I

/-- Away from zero, the creation column vanishes at positions without a retained column. -/
theorem creation_zero_off_columns (raw : ℕ → K) (cols : C' ↪ Fin (d + 1))
    (rows : I' ↪ Fin (d + 1)) (B : Matrix C' I' K) {n : ℕ} (hn : n < d + 1) (hn0 : n ≠ 0)
    (hnc : ¬ ∃ c, (cols c).val = n) :
    columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) n = 0 := by
  simp only [columnCoefficients, hn, dif_pos]
  have hmem : (⟨n, hn⟩ : Fin (d + 1)) ∉ Set.range cols := fun ⟨c, hc⟩ =>
    hnc ⟨c, by rw [hc]⟩
  rw [creationColumn, Pi.add_apply,
    Contact.embedded_apply_eq_zero rows cols B _ hmem, add_zero]
  simp [Pi.single_apply, Fin.ext_iff, hn0]

/-- At a retained row the product of the creation column with the raw series vanishes. -/
theorem creation_product_zero_on_rows (raw : ℕ → K) (cols : C' ↪ Fin (d + 1))
    (rows : I' ↪ Fin (d + 1)) (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1) {n : ℕ}
    (hn : n ≤ d) (hnr : ∃ r, (rows r).val = n) :
    rawProdCoeff raw (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))) n = 0 := by
  obtain ⟨r, hr⟩ := hnr
  rw [← toeplitz_mulVec_eq_rawProdCoeff raw _ hn]
  have h := creation_column_on_retained_rows rows cols (Shields.toeplitzLower raw (d + 1)) B
    (Pi.single 0 1) hAB
  have := congrFun h r
  simp only [Function.comp_apply, Pi.zero_apply] at this
  have hidx : (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (d + 1)) = rows r := Fin.ext hr.symm
  rw [hidx]; exact this


/-- The product with the raw series of a combination of shifts, at a contact. -/
theorem lincomb_rawProd_at {p M j r : ℕ} (raw : ℕ → K) (V f : ℕ → K) (hj : j < M) (hr : r < p) :
    rawProdCoeff raw (fun n => ∑ k ∈ range M, V k * shiftSeq (k * p) f n) (j * p + r) =
      ∑ k ∈ range (j + 1), V k * rawProdCoeff raw f ((j - k) * p + r) := by
  rw [rawProdCoeff_lincomb]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : j + 1 ≤ M))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := by simp only [mem_range] at hk; omega
    have : j * p + r = k * p + ((j - k) * p + r) := by
      rw [Nat.sub_mul]; have : k * p ≤ j * p := Nat.mul_le_mul_right p hkj
      omega
    rw [this, rawProdCoeff_shift]
  · intro k _ hk
    have hkj : j < k := by simp only [mem_range] at hk; omega
    have : j * p + r < k * p := by
      have : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p hkj
      nlinarith
    rw [rawProdCoeff_shift_lt raw f _ _ this, mul_zero]

/-- A combination of shifts of the probe that satisfies every contact equation of the profile and
has zero constant term vanishes: the profile's own inverse leaves no room for a nonzero
combination. -/
theorem probe_combination_zero (raw : ℕ → K) (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1))
    (B : Matrix C' I' K)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (V : ℕ → K) (hV0 : V 0 = 0)
    (hcolEq : ∀ z ∈ absentColumns p M C cols,
      ∑ k ∈ range (z.1 + 1), V k * g₀ ((z.1 - k) * p + z.2) = 0)
    (hrowEq : ∀ z ∈ extraRows p M I rows,
      ∑ k ∈ range (z.1 + 1), V k * rawProdCoeff raw g₀ ((z.1 - k) * p + z.2) = 0) :
    ∀ k, k < M → V k = 0 := by
  set H := Shields.toeplitzLower raw (d + 1) with hH
  set g' : ℕ → K := fun n => ∑ k ∈ range M, V k * shiftSeq (k * p) g₀ n with hg'
  have hsol : IsSolution p I C raw M g' := lincomb_isSolution hI hg₀ V
  have hdec : ∀ n, n < M * p → n / p < M ∧ n / p * p + n % p = n ∧ n % p < p := fun n hn =>
    ⟨(Nat.div_lt_iff_lt_mul hp).mpr hn, Nat.div_add_mod' n p,
      Nat.mod_lt _ hp⟩
  have hg'at : ∀ n, n < M * p →
      g' n = ∑ k ∈ range (n / p + 1), V k * g₀ ((n / p - k) * p + n % p) := by
    intro n hn
    obtain ⟨hj, hdecomp, hr⟩ := hdec n hn
    have := conv_at V g₀ (p := p) hj hr
    rw [hdecomp] at this
    exact this
  have hzero : g' 0 = V 0 := by
    have := hg'at 0 (by rw [← hdM]; omega)
    simpa [h0] using this
  set w : Fin (d + 1) → K := fun i => g' i.val with hw
  have hwcol : ∀ n, n ≤ d → columnCoefficients w n = g' n := fun n hn => by
    simp [columnCoefficients, Nat.lt_succ_of_le hn, hw]
  have hsupp : ∀ i : Fin (d + 1), i ∉ Set.range cols → w i = 0 := by
    intro i hi
    have hn : i.val < M * p := by rw [← hdM]; exact i.isLt
    obtain ⟨hj, hdecomp, hr⟩ := hdec i.val hn
    by_cases hi0 : i.val = 0
    · simp only [hw, hi0, hzero, hV0]
    · by_cases hres : i.val % p = 0 ∨ i.val % p ∈ C
      · have hmem : (i.val / p, i.val % p) ∈ absentColumns p M C cols := by
          simp only [absentColumns, mem_filter, mem_product, mem_range]
          refine ⟨⟨hj, hr⟩, by rw [hdecomp]; exact hi0, ?_, hres⟩
          rw [hdecomp]
          rintro ⟨c, hc⟩
          exact hi ⟨c, Fin.ext hc⟩
        have h1 := hcolEq _ hmem
        simp only at h1
        simp only [hw]
        rw [hg'at i.val hn]
        exact h1
      · have hd1 : ¬ p ∣ i.val := fun h => hres (Or.inl (Nat.mod_eq_zero_of_dvd h))
        exact hsol.1 i.val hn hd1 (fun h => hres (Or.inr h))
  -- the retained rows
  have hrows : ∀ r' : I', (H *ᵥ w) (rows r') = 0 := by
    intro r'
    have hnd : (rows r').val ≤ d := Nat.lt_succ_iff.mp (rows r').isLt
    have hn : (rows r').val < M * p := by rw [← hdM]; exact (rows r').isLt
    have hidx : (rows r') = (⟨(rows r').val, Nat.lt_succ_of_le hnd⟩ : Fin (d + 1)) :=
      Fin.ext rfl
    rw [hidx, hH, toeplitz_mulVec_eq_rawProdCoeff raw w hnd]
    have hcg : rawProdCoeff raw (columnCoefficients w) (rows r').val =
        rawProdCoeff raw g' (rows r').val :=
      rawProdCoeff_congr raw _ _ _ fun k hk => hwcol k (by omega)
    rw [hcg]
    obtain ⟨hj, hdecomp, hr⟩ := hdec (rows r').val hn
    by_cases hI' : (rows r').val % p ∈ I
    · have := hsol.2 ((rows r').val / p) hj _ hI'
      rwa [hdecomp] at this
    · have hmem : ((rows r').val / p, (rows r').val % p) ∈ extraRows p M I rows := by
        simp only [extraRows, mem_filter, mem_product, mem_range]
        exact ⟨⟨hj, hr⟩, ⟨r', by rw [hdecomp]⟩, hI'⟩
      have h1 := hrowEq _ hmem
      simp only at h1
      have h2 := lincomb_rawProd_at raw V g₀ (p := p) (M := M) hj hr
      rw [hdecomp] at h2
      rw [h2]; exact h1
  -- the profile's inverse kills `w`
  have hwzero : w = 0 := by
    have hrestr : (H.submatrix rows cols) *ᵥ (w ∘ cols) = 0 := by
      funext r'
      have h := hrows r'
      rw [Matrix.mulVec, dotProduct] at h
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h]
      refine Fintype.sum_of_injective cols cols.injective
        (fun c => H.submatrix rows cols r' c * (w ∘ cols) c) (fun i => H (rows r') i * w i) ?_ ?_
      · intro i hi; rw [hsupp i hi, mul_zero]
      · intro c; rfl
    have hwc : w ∘ cols = 0 := by
      have := congrArg (fun x => B *ᵥ x) hrestr
      simpa [Matrix.mulVec_mulVec, hBA] using this
    funext i
    by_cases hi : i ∈ Set.range cols
    · obtain ⟨c, rfl⟩ := hi
      exact congrFun hwc c
    · exact hsupp i hi
  have hgz : ∀ n, n < M * p → g' n = 0 := fun n hn => by
    have := congrFun hwzero ⟨n, by rw [hdM]; exact hn⟩
    simpa [hw] using this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := hg'at (k * p) (by nlinarith)
    have hkp : k * p / p = k := Nat.mul_div_cancel k hp
    have hkr : k * p % p = 0 := Nat.mul_mod_left k p
    rw [hgz _ (by nlinarith), hkp, hkr] at h1
    rw [Finset.sum_range_succ, Finset.sum_eq_zero] at h1
    · simpa [h0] using h1.symm
    · intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega), zero_mul]


variable {F : Type*} [Field F] [Algebra F K]

/-- **The grid unknowns of an actual coframe are rational.**  The coframe `g` of an invertible
profile with exactly `M` complete periods, shaped as the periodic module requires, is `g₀ · U(z^p)`
for a probe `g₀`; if the functionals of the probe that enter the contact equations of the profile
(its coefficients and its products with the raw series at the contact positions) and the constant
term of `g` lie in a subfield `F`, then every `U_k`, `k < M`, lies in `F`. -/
theorem grid_unknowns_rational_contact (raw : ℕ → K) (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1))
    (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i)
    {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (cF dF : ℕ → ℕ → F)
    (hcF : ∀ j r, (j, r) ∈ absentColumns p M C cols → ∀ m, m ≤ j →
      g₀ (m * p + r) = algebraMap F K (cF m r))
    (hdF : ∀ j r, (j, r) ∈ extraRows p M I rows → ∀ m, m ≤ j →
      rawProdCoeff raw g₀ (m * p + r) = algebraMap F K (dF m r))
    (g0F : F)
    (hg0F : columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 = algebraMap F K g0F) :
    ∃ U : ℕ → K, U 0 = columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) ∧
      ∀ k, k < M → ∃ f : F, U k = algebraMap F K f := by
  set g := columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
    (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) with hgdef
  have hMp : M * p ≤ d + 1 := hdM ▸ le_rfl
  have hg : IsSolution p I C raw M g :=
    profile_isSolution raw rows cols B hAB hMp hI hcol hrow
  obtain ⟨U, hU0, hUeq⟩ := solution_eq_probe_conv hp hI hC hA hM hg hg₀ h0
  have hcolU : ∀ j r, j < M → r < p →
      g (j * p + r) = ∑ k ∈ range (j + 1), U k * g₀ ((j - k) * p + r) := by
    intro j r hj hr
    have hlt : j * p + r < M * p := by nlinarith
    rw [hUeq _ hlt, conv_at U g₀ hj hr]
  have hrowU : ∀ j r, j < M → r < p →
      rawProdCoeff raw g (j * p + r) =
        ∑ k ∈ range (j + 1), U k * rawProdCoeff raw g₀ ((j - k) * p + r) := by
    intro j r hj hr
    have hlt : j * p + r < M * p := by nlinarith
    have hcongr : rawProdCoeff raw g (j * p + r) = rawProdCoeff raw
        (fun n => ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) (j * p + r) :=
      rawProdCoeff_congr raw _ _ _ fun n hn => hUeq n (by omega)
    rw [hcongr, lincomb_rawProd_at raw U g₀ hj hr]
  refine ⟨U, hU0, hUeq, ?_⟩
  -- the F-rational system
  let A : Matrix (↥(absentColumns p M C cols) ⊕ ↥(extraRows p M I rows) ⊕ Unit) (Fin M) F :=
    Matrix.of fun a k => match a with
      | Sum.inl z => if (k : ℕ) ≤ z.1.1 then cF (z.1.1 - k) z.1.2 else 0
      | Sum.inr (Sum.inl z) => if (k : ℕ) ≤ z.1.1 then dF (z.1.1 - k) z.1.2 else 0
      | Sum.inr (Sum.inr _) => if (k : ℕ) = 0 then 1 else 0
  let b : (↥(absentColumns p M C cols) ⊕ ↥(extraRows p M I rows) ⊕ Unit) → F := fun a =>
    match a with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => g0F
  have hz : ∀ z ∈ absentColumns p M C cols, z.1 < M ∧ z.2 < p := fun z hz => by
    simp only [absentColumns, mem_filter, mem_product, mem_range] at hz
    exact hz.1
  have hz' : ∀ z ∈ extraRows p M I rows, z.1 < M ∧ z.2 < p := fun z hz => by
    simp only [extraRows, mem_filter, mem_product, mem_range] at hz
    exact hz.1
  -- evaluation of the system on any vector
  have evalCol : ∀ (u : Fin M → K) (z : ↥(absentColumns p M C cols)),
      ((A.map (algebraMap F K)) *ᵥ u) (Sum.inl z) =
        ∑ k ∈ range (z.1.1 + 1), g₀ ((z.1.1 - k) * p + z.1.2) * ext u k := by
    intro u z
    obtain ⟨hj, hr⟩ := hz z.1 z.2
    rw [← sum_fin_ext_le hj (fun k => g₀ ((z.1.1 - k) * p + z.1.2)) u]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) ≤ z.1.1
    · simp only [hk, if_true]
      rw [hcF z.1.1 z.1.2 z.2 _ (by omega)]
    · simp [hk]
  have evalRow : ∀ (u : Fin M → K) (z : ↥(extraRows p M I rows)),
      ((A.map (algebraMap F K)) *ᵥ u) (Sum.inr (Sum.inl z)) =
        ∑ k ∈ range (z.1.1 + 1), rawProdCoeff raw g₀ ((z.1.1 - k) * p + z.1.2) * ext u k := by
    intro u z
    obtain ⟨hj, hr⟩ := hz' z.1 z.2
    rw [← sum_fin_ext_le hj (fun k => rawProdCoeff raw g₀ ((z.1.1 - k) * p + z.1.2)) u]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) ≤ z.1.1
    · simp only [hk, if_true]
      rw [hdF z.1.1 z.1.2 z.2 _ (by omega)]
    · simp [hk]
  have evalNorm : ∀ (u : Fin M → K),
      ((A.map (algebraMap F K)) *ᵥ u) (Sum.inr (Sum.inr ())) = u ⟨0, hM⟩ := by
    intro u
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · simp
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  have hext : ∀ k, k < M → ext (fun k : Fin M => U k) k = U k := fun k hk => by simp [ext, hk]
  have hu : (A.map (algebraMap F K)) *ᵥ (fun k : Fin M => U k) =
      fun a => algebraMap F K (b a) := by
    funext a
    rcases a with z | z | ⟨⟩
    · rw [evalCol]
      obtain ⟨hj, hr⟩ := hz z.1 z.2
      have hn0 : z.1.1 * z.1.1 * 0 + z.1.1 * p + z.1.2 ≠ 0 := by
        have := z.2; simp only [absentColumns, mem_filter] at this; simpa using this.2.1
      have hnc : ¬ ∃ c, (cols c).val = z.1.1 * p + z.1.2 := by
        have := z.2; simp only [absentColumns, mem_filter] at this; exact this.2.2.1
      have hlt : z.1.1 * p + z.1.2 < d + 1 := by rw [hdM]; nlinarith
      have hg0 : g (z.1.1 * p + z.1.2) = 0 :=
        creation_zero_off_columns raw cols rows B hlt (by simpa using hn0) hnc
      have hs : ∑ k ∈ range (z.1.1 + 1), g₀ ((z.1.1 - k) * p + z.1.2) *
          ext (fun k : Fin M => U k) k = g (z.1.1 * p + z.1.2) := by
        rw [hcolU _ _ hj hr]
        refine Finset.sum_congr rfl fun k hk => ?_
        have : k < M := by have := mem_range.mp hk; omega
        rw [hext k this, mul_comm]
      rw [hs, hg0]; simp [b]
    · rw [evalRow]
      obtain ⟨hj, hr⟩ := hz' z.1 z.2
      have hnr : ∃ r, (rows r).val = z.1.1 * p + z.1.2 := by
        have := z.2; simp only [extraRows, mem_filter] at this; exact this.2.1
      have hle : z.1.1 * p + z.1.2 ≤ d := by
        have : z.1.1 * p + z.1.2 < M * p := by nlinarith
        omega
      have hg0 : rawProdCoeff raw g (z.1.1 * p + z.1.2) = 0 :=
        creation_product_zero_on_rows raw cols rows B hAB hle hnr
      have hs : ∑ k ∈ range (z.1.1 + 1), rawProdCoeff raw g₀ ((z.1.1 - k) * p + z.1.2) *
          ext (fun k : Fin M => U k) k = rawProdCoeff raw g (z.1.1 * p + z.1.2) := by
        rw [hrowU _ _ hj hr]
        refine Finset.sum_congr rfl fun k hk => ?_
        have : k < M := by have := mem_range.mp hk; omega
        rw [hext k this, mul_comm]
      rw [hs, hg0]; simp [b]
    · rw [evalNorm]; simp [b, hext _ hM, hU0, hg0F]
  have hinj : ∀ v : Fin M → K, (A.map (algebraMap F K)) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hV0 : ext v 0 = 0 := by
      have := congrFun hv (Sum.inr (Sum.inr ()))
      rw [evalNorm] at this
      simpa [ext, hM] using this
    have hz0 := probe_combination_zero raw rows cols B hBA hp hM hdM hI hg₀ h0 (ext v) hV0
      (fun z hz => by
        have := congrFun hv (Sum.inl ⟨z, hz⟩)
        rw [evalCol] at this
        simp only [Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
      (fun z hz => by
        have := congrFun hv (Sum.inr (Sum.inl ⟨z, hz⟩))
        rw [evalRow] at this
        simp only [Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
    funext k
    have := hz0 k k.2
    simpa [ext] using this
  obtain ⟨w, hw⟩ := solution_mem_subfield_of_injective A b (fun k : Fin M => U k) hu hinj
  exact fun k hk => ⟨w ⟨k, hk⟩, congrFun hw ⟨k, hk⟩⟩

/-- The same, with the coarse-only values of the probe functionals required at every position
`m p + r`, `m < M`, `r < p`. -/
theorem grid_unknowns_rational (raw : ℕ → K) (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1))
    (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i)
    {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (cF dF : ℕ → ℕ → F)
    (hcF : ∀ m r, m < M → r < p → g₀ (m * p + r) = algebraMap F K (cF m r))
    (hdF : ∀ m r, m < M → r < p → rawProdCoeff raw g₀ (m * p + r) = algebraMap F K (dF m r))
    (g0F : F)
    (hg0F : columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 = algebraMap F K g0F) :
    ∃ U : ℕ → K, U 0 = columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) ∧
      ∀ k, k < M → ∃ f : F, U k = algebraMap F K f := by
  refine grid_unknowns_rational_contact raw rows cols B hAB hBA hp hM hdM hI hC hA hcol hrow hg₀ h0
    cF dF ?_ ?_ g0F hg0F
  · intro j r hjr m hm
    have h := hjr
    simp only [absentColumns, mem_filter, mem_product, mem_range] at h
    exact hcF m r (by omega) h.1.2
  · intro j r hjr m hm
    have h := hjr
    simp only [extraRows, mem_filter, mem_product, mem_range] at h
    exact hdF m r (by omega) h.1.2

end Profile

end Rational

end SkewRestorationBash
