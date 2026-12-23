/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.PFRoot
import EdreiClass.SineSigns
import Shields.LinearAlgebra.Matrix.TotallyNonneg.VariationDiminishing

/-!
# The band matrix of a finite Pólya-frequency symbol

The finite Aissen--Schoenberg--Whitney necessity is proved by feeding the band matrix of the symbol
a geometric sine sequence built from a putative zero.  This file constructs that matrix, records
that it is totally nonnegative, and proves the two facts the sector argument consumes: the sequence
lies in its kernel, and the matrix has a triangular square block, hence full row rank.

## Main results

* `EdreiClass.bandMat` -- rows `m, \dots, R+m-1` of the lower-triangular Toeplitz matrix of the
  symbol, over all `R+m` columns
* `EdreiClass.rectMinorsNonneg_bandMat` -- it is totally nonnegative
* `EdreiClass.bandMat_mulVec_eq_zero` -- the sequence `j \mapsto \operatorname{Im}(w\beta^{j})`
  built from a zero `\beta^{-1}` of the symbol lies in its kernel
* `EdreiClass.det_bandBlock` -- the square block on the first `R` columns is triangular with
  determinant `d_m^{R}`

## Tags

Polya frequency, band matrix, total positivity, Toeplitz
-/

open Finset Matrix Complex

namespace EdreiClass

variable {d : ℕ → ℝ} {m R : ℕ}

/-! ### The band matrix -/

/-- Rows `m, \dots, R+m-1` of the lower-triangular Toeplitz matrix of `d`, over all `R+m`
columns.  Every row of the full Toeplitz window that is supported inside the column range is
kept, and no other. -/
noncomputable def bandMat (d : ℕ → ℝ) (m R : ℕ) : Matrix (Fin R) (Fin (R + m)) ℝ :=
  (Shields.toeplitzLower d (R + m)).submatrix
    (fun a : Fin R => ⟨(a : ℕ) + m, by have := a.isLt; omega⟩) id

theorem bandMat_apply (d : ℕ → ℝ) (m R : ℕ) (a : Fin R) (j : Fin (R + m)) :
    bandMat d m R a j = if (j : ℕ) ≤ (a : ℕ) + m then d ((a : ℕ) + m - (j : ℕ)) else 0 := rfl

theorem rectMinorsNonneg_bandMat (hd : IsPF d) (m R : ℕ) :
    Shields.RectMinorsNonneg (bandMat d m R) := by
  have hbase : Shields.RectMinorsNonneg (Shields.toeplitzLower d (R + m)) := by
    intro k f g hf hg
    exact hd k (R + m) f g (Shields.mem_increasingSelections.mpr hf)
      (Shields.mem_increasingSelections.mpr hg)
  refine hbase.submatrixRows (fun a b hab => ?_)
  rw [Fin.lt_def]
  have : (a : ℕ) < (b : ℕ) := hab
  simpa using this

/-! ### The kernel vector -/

/-- The row sum of the band against a geometric sequence in `\beta` telescopes to the symbol
evaluated at `\beta^{-1}`. -/
theorem band_row_sum {β : ℂ} (hβ : β ≠ 0) (hvan : ∀ k, m < k → d k = 0) {i : ℕ} (him : m ≤ i)
    (w : ℂ) :
    ∑ j ∈ Finset.range (i + 1), (d (i - j) : ℂ) * (w * β ^ j)
      = w * β ^ i * ∑ k ∈ Finset.range (m + 1), (d k : ℂ) * (β⁻¹) ^ k := by
  have hrefl := Finset.sum_range_reflect
    (fun j => (d (i - j) : ℂ) * (w * β ^ j)) (i + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [← hrefl]
  have hterm : ∀ k ∈ Finset.range (i + 1),
      (d (i - (i - k)) : ℂ) * (w * β ^ (i - k)) = w * β ^ i * ((d k : ℂ) * (β⁻¹) ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hki : k ≤ i := by omega
    rw [show i - (i - k) = k from by omega]
    have hpow : β ^ i * (β⁻¹) ^ k = β ^ (i - k) := by
      have h1 : β ^ (i - k) * β ^ k = β ^ i := by
        rw [← pow_add, show (i - k) + k = i from by omega]
      rw [inv_pow, ← h1, mul_inv_cancel_right₀ (pow_ne_zero k hβ)]
    rw [← hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  refine (Finset.sum_subset (by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega) ?_).symm
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [hvan k (by omega)]
  simp

/-- The kernel vector: the imaginary part of a geometric sequence. -/
noncomputable def geomIm (w β : ℂ) (j : ℕ) : ℝ := (w * β ^ j).im

/-- **The geometric sequence built from a zero lies in the kernel of the band matrix.**  Every row
of the band is a full period of the convolution, so it evaluates the symbol at `\beta^{-1}`. -/
theorem bandMat_mulVec_eq_zero {β : ℂ} (hβ : β ≠ 0) (hvan : ∀ k, m < k → d k = 0)
    (hzero : ∑ k ∈ Finset.range (m + 1), (d k : ℂ) * (β⁻¹) ^ k = 0) (w : ℂ) :
    bandMat d m R *ᵥ (fun j : Fin (R + m) => geomIm w β (j : ℕ)) = 0 := by
  funext a
  set i : ℕ := (a : ℕ) + m with hi
  have hib : i + 1 ≤ R + m := by have := a.isLt; omega
  change (∑ j : Fin (R + m), bandMat d m R a j * geomIm w β (j : ℕ)) = (0 : Fin R → ℝ) a
  have hconv : ∀ j : Fin (R + m), bandMat d m R a j * geomIm w β (j : ℕ)
      = (fun t : ℕ => (if t ≤ i then d (i - t) else 0) * geomIm w β t) (j : ℕ) := by
    intro j; rw [bandMat_apply]
  have hstep : (∑ j : Fin (R + m), bandMat d m R a j * geomIm w β (j : ℕ))
      = ∑ t ∈ Finset.range (R + m), (if t ≤ i then d (i - t) else 0) * geomIm w β t := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun t => (if t ≤ i then d (i - t) else 0) * geomIm w β t) (R + m)]
    exact Finset.sum_congr rfl fun j _ => hconv j
  rw [hstep]
  have hsubset : Finset.range (i + 1) ⊆ Finset.range (R + m) := fun t ht =>
    Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega)
  rw [← Finset.sum_subset hsubset ?_]
  · have hin : ∀ t ∈ Finset.range (i + 1),
        (if t ≤ i then d (i - t) else 0) * geomIm w β t = d (i - t) * (w * β ^ t).im := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [ite_eq_left (by omega), geomIm]
    rw [Finset.sum_congr rfl hin]
    have hmove : ∑ t ∈ Finset.range (i + 1), d (i - t) * (w * β ^ t).im
        = (∑ t ∈ Finset.range (i + 1), (d (i - t) : ℂ) * (w * β ^ t)).im := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun t _ => (Complex.im_ofReal_mul _ _).symm
    rw [hmove, band_row_sum hβ hvan (by omega) w, hzero, mul_zero]
    simp
  · intro t _ ht
    rw [Finset.mem_range] at ht
    rw [ite_eq_right (by omega), zero_mul]

/-! ### The triangular block -/

/-- The square block of the band matrix on its first `R` columns. -/
noncomputable def bandBlock (d : ℕ → ℝ) (m R : ℕ) : Matrix (Fin R) (Fin R) ℝ :=
  (bandMat d m R).submatrix id (Fin.castLE (by omega))

theorem bandBlock_apply (d : ℕ → ℝ) (m R : ℕ) (a b : Fin R) :
    bandBlock d m R a b = if (b : ℕ) ≤ (a : ℕ) + m then d ((a : ℕ) + m - (b : ℕ)) else 0 := rfl

/-- **The block is triangular with the leading coefficient on the diagonal.** -/
theorem det_bandBlock (hvan : ∀ k, m < k → d k = 0) :
    (bandBlock d m R).det = d m ^ R := by
  have htri : (bandBlock d m R).BlockTriangular id := by
    intro a b hab
    rw [bandBlock_apply]
    split
    · exact hvan _ (by have : (b : ℕ) < (a : ℕ) := hab; omega)
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ a : Fin R, bandBlock d m R a a = d m := by
    intro a
    rw [bandBlock_apply, ite_eq_left (by omega), show (a : ℕ) + m - (a : ℕ) = m from by omega]
  rw [Finset.prod_congr rfl fun a _ => hdiag a, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### Full row rank -/

/-- The inclusion of the first `R` columns. -/
noncomputable def inclMat (m R : ℕ) : Matrix (Fin (R + m)) (Fin R) ℝ :=
  Matrix.of fun j b => if (j : ℕ) = (b : ℕ) then 1 else 0

theorem bandMat_mul_inclMat (d : ℕ → ℝ) (m R : ℕ) :
    bandMat d m R * inclMat m R = bandBlock d m R := by
  ext a b
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨(b : ℕ), by have := b.isLt; omega⟩ : Fin (R + m))]
  · rw [inclMat]
    simp [bandBlock_apply, bandMat_apply]
  · intro j _ hj
    rw [inclMat]
    simp only [Matrix.of_apply]
    rw [ite_eq_right (fun hc => hj (Fin.ext hc)), mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- **The band matrix has full row rank.**  Its triangular block is invertible, so every target is
attained. -/
theorem exists_bandMat_preimage (hdm : d m ≠ 0) (hvan : ∀ k, m < k → d k = 0) (u : Fin R → ℝ) :
    ∃ y : Fin (R + m) → ℝ, bandMat d m R *ᵥ y = u := by
  have hdet : IsUnit (bandBlock d m R).det := by
    rw [det_bandBlock hvan]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero R hdm)
  refine ⟨inclMat m R *ᵥ ((bandBlock d m R)⁻¹ *ᵥ u), ?_⟩
  rw [Matrix.mulVec_mulVec, bandMat_mul_inclMat, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### The sector argument -/

/-- The kernel vector is a geometric sine sequence in the modulus and argument of `\beta`. -/
theorem geomIm_exp_eq_sineSeq (β : ℂ) (φ : ℝ) (j : ℕ) :
    geomIm (Complex.exp ((φ : ℂ) * Complex.I)) β j = sineSeq ‖β‖ β.arg φ j := by
  have hpolar : ((‖β‖ : ℝ) : ℂ) * Complex.exp ((β.arg : ℂ) * Complex.I) = β :=
    Complex.norm_mul_exp_arg_mul_I β
  have hbj : β ^ j
      = ((‖β‖ ^ j : ℝ) : ℂ) * Complex.exp (((((j : ℝ) * β.arg) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hpolar]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hcomb : Complex.exp ((φ : ℂ) * Complex.I) *
        (((‖β‖ ^ j : ℝ) : ℂ) * Complex.exp (((((j : ℝ) * β.arg) : ℝ) : ℂ) * Complex.I))
      = ((‖β‖ ^ j : ℝ) : ℂ) *
        Complex.exp ((((((j : ℝ) * β.arg + φ) : ℝ)) : ℂ) * Complex.I) := by
    rw [mul_comm (Complex.exp ((φ : ℂ) * Complex.I)) _, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [geomIm, hbj, hcomb, sineSeq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **The sector bound at one size.**  The band matrix annihilates a nonvanishing geometric sine
sequence; perturbing that sequence by a preimage of an alternating vector produces an image with
`R'` sign changes, and variation diminution pushes those back onto the sequence, where the count
is governed by the argument. -/
theorem sector_bound (hd : IsPF d) (hdm : 0 < d m) (hvan : ∀ k, m < k → d k = 0)
    {β : ℂ} (hβ : β ≠ 0) (hψ0 : 0 ≤ β.arg)
    (hzero : ∑ k ∈ Finset.range (m + 1), (d k : ℂ) * (β⁻¹) ^ k = 0) (R' : ℕ) :
    (R' : ℝ) ≤ (((R' : ℝ) + m) * β.arg + Real.pi) / Real.pi := by
  have hπ := Real.pi_pos
  have hr : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  obtain ⟨φ, hφ0, hφπ, hφne⟩ := exists_phase β.arg (R' + m)
  set xv : Fin (R' + 1 + m) → ℝ := fun j => sineSeq ‖β‖ β.arg φ (j : ℕ) with hxv
  have hxne : ∀ j : Fin (R' + 1 + m), xv j ≠ 0 := by
    intro j
    have hj : (j : ℕ) ≤ R' + m := by have := j.isLt; omega
    exact mul_ne_zero (ne_of_gt (pow_pos hr _)) (hφne _ hj)
  have hAx : bandMat d m (R' + 1) *ᵥ xv = 0 := by
    have h0 := bandMat_mulVec_eq_zero (R := R' + 1) hβ hvan hzero
      (Complex.exp ((φ : ℂ) * Complex.I))
    have heq : (fun j : Fin (R' + 1 + m) =>
        geomIm (Complex.exp ((φ : ℂ) * Complex.I)) β (j : ℕ)) = xv := by
      funext j
      rw [hxv]
      exact geomIm_exp_eq_sineSeq β φ (j : ℕ)
    rwa [heq] at h0
  obtain ⟨y, hy⟩ := exists_bandMat_preimage (R := R' + 1) (ne_of_gt hdm) hvan
    (fun a : Fin (R' + 1) => (-1 : ℝ) ^ (a : ℕ))
  -- a perturbation small enough to preserve every sign
  obtain ⟨ε, hε0, hεsign⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, 0 < xv j * (xv j + ε * y j) := by
    have hne : (Finset.univ : Finset (Fin (R' + 1 + m))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => |xv j|) hne
    obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|) hne
    have hc0 : 0 < |xv j₀| := abs_pos.mpr (hxne j₀)
    have hD0 : 0 ≤ |y j₁| := abs_nonneg _
    refine ⟨|xv j₀| / (2 * (|y j₁| + 1)), by positivity, fun j => ?_⟩
    have hcj : |xv j₀| ≤ |xv j| := hj₀ j (Finset.mem_univ _)
    have hDj : |y j| ≤ |y j₁| := hj₁ j (Finset.mem_univ _)
    have hsmall : |(|xv j₀| / (2 * (|y j₁| + 1))) * y j| < |xv j| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < |xv j₀| / (2 * (|y j₁| + 1)) by positivity)]
      calc |xv j₀| / (2 * (|y j₁| + 1)) * |y j|
          ≤ |xv j₀| / (2 * (|y j₁| + 1)) * |y j₁| :=
            mul_le_mul_of_nonneg_left hDj (by positivity)
        _ < |xv j₀| := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
        _ ≤ |xv j| := hcj
    have hbound := abs_lt.mp hsmall
    rcases abs_cases (xv j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [hbound.1, hbound.2]
  have hxtne : ∀ j, xv j + ε * y j ≠ 0 := by
    intro j hcon
    have h := hεsign j
    rw [hcon, mul_zero] at h
    exact lt_irrefl 0 h
  have hAxt : bandMat d m (R' + 1) *ᵥ (fun j => xv j + ε * y j)
      = fun a : Fin (R' + 1) => ε * (-1 : ℝ) ^ (a : ℕ) := by
    have hsplit : (fun j => xv j + ε * y j) = xv + ε • y := by funext j; rfl
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, hAx, hy]
    funext a
    simp
  have halt : Shields.AltIndices (bandMat d m (R' + 1) *ᵥ (fun j => xv j + ε * y j)) R' := by
    refine ⟨id, strictMono_id, fun s => ?_⟩
    rw [hAxt]
    simp only [id_eq, Fin.val_castSucc, Fin.val_succ]
    have hsq : ((-1 : ℝ) ^ (s : ℕ)) * ((-1 : ℝ) ^ (s : ℕ)) = 1 := by rw [← mul_pow]; norm_num
    have hval : (ε * (-1 : ℝ) ^ (s : ℕ)) * (ε * (-1 : ℝ) ^ ((s : ℕ) + 1)) = -(ε * ε) := by
      rw [pow_succ]
      linear_combination (-(ε * ε)) * hsq
    rw [hval]
    nlinarith [hε0]
  have hVD := Shields.altIndices_mulVec_le (rectMinorsNonneg_bandMat hd m (R' + 1)) hxtne halt
  rw [show R' + 1 + m - 1 = R' + m from by omega] at hVD
  -- transport the count back to the pure sine sequence
  have hsign : Shields.jumpCount (Shields.vecExt (fun j => xv j + ε * y j)) (R' + m)
      = Shields.jumpCount (Shields.vecExt xv) (R' + m) := by
    refine Shields.jumpCount_congr_of_sign fun p hp => ?_
    have hpl : p < R' + 1 + m := by omega
    rw [Shields.vecExt_of_lt hpl, Shields.vecExt_of_lt hpl, mul_comm]
    exact hεsign ⟨p, hpl⟩
  have hpure : Shields.jumpCount (Shields.vecExt xv) (R' + m)
      = Shields.jumpCount (sineSeq ‖β‖ β.arg φ) (R' + m) := by
    refine Shields.jumpCount_congr fun p hp => ?_
    rw [Shields.vecExt_of_lt (show p < R' + 1 + m from by omega), hxv]
  have hcount : Shields.jumpCount (sineSeq ‖β‖ β.arg φ) (R' + m) ≤ sineFloor β.arg φ (R' + m) :=
    jumpCount_sineSeq_le hr hψ0 hφ0 (R' + m) hφne
  rw [hsign, hpure] at hVD
  have hnat : R' ≤ sineFloor β.arg φ (R' + m) := le_trans hVD hcount
  have hfl : ((sineFloor β.arg φ (R' + m) : ℕ) : ℝ)
      ≤ (((R' + m : ℕ) : ℝ) * β.arg + φ) / Real.pi := sineFloor_le_div hψ0 hφ0 (R' + m)
  have hcast : (((R' + m : ℕ) : ℝ)) = (R' : ℝ) + m := by push_cast; ring
  rw [hcast] at hfl
  have hchain : (R' : ℝ) ≤ (((R' : ℝ) + m) * β.arg + φ) / Real.pi :=
    le_trans (by exact_mod_cast hnat) hfl
  refine le_trans hchain ?_
  gcongr

/-- **No zero off the negative ray.**  A finite Pólya-frequency symbol cannot vanish at
`\beta^{-1}` when the argument of `\beta` lies in `[0,\pi)`. -/
theorem sum_ne_zero_of_arg_lt_pi (hd : IsPF d) (hdm : 0 < d m) (hvan : ∀ k, m < k → d k = 0)
    {β : ℂ} (hβ : β ≠ 0) (hψ0 : 0 ≤ β.arg) (hψπ : β.arg < Real.pi) :
    ∑ k ∈ Finset.range (m + 1), (d k : ℂ) * (β⁻¹) ^ k ≠ 0 := by
  intro hzero
  have hπ := Real.pi_pos
  have hc : 0 < 1 - β.arg / Real.pi := by
    rw [sub_pos, div_lt_one hπ]; exact hψπ
  obtain ⟨R', hR'⟩ := exists_nat_gt (((m : ℝ) + 1) / (1 - β.arg / Real.pi))
  have hb := sector_bound hd hdm hvan hβ hψ0 hzero R'
  rw [le_div_iff₀ hπ] at hb
  rw [div_lt_iff₀ hc] at hR'
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : ((m : ℝ) + 1) * Real.pi < ((R' : ℝ) * (1 - β.arg / Real.pi)) * Real.pi :=
    mul_lt_mul_of_pos_right hR' hπ
  have h2 : ((R' : ℝ) * (1 - β.arg / Real.pi)) * Real.pi
      = (R' : ℝ) * Real.pi - (R' : ℝ) * β.arg := by field_simp
  rw [h2] at h1
  nlinarith [h1, hb, mul_nonneg hm0 (sub_pos.mpr hψπ).le]

/-! ### The classification -/

theorem mem_negRay_inv_iff {z : ℂ} (hz : z ≠ 0) : z⁻¹ ∈ negRay ↔ z ∈ negRay := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hre : z.re = (z.re / Complex.normSq z) * Complex.normSq z := by field_simp
  have hire : z⁻¹.re = z.re / Complex.normSq z := Complex.inv_re z
  have hiim : z⁻¹.im = -z.im / Complex.normSq z := Complex.inv_im z
  constructor
  · rintro ⟨h1, h2⟩
    rw [hiim, div_eq_zero_iff] at h1
    rw [hire] at h2
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · linarith
      · exact absurd h hn.ne'
    · nlinarith [h2, hn, hre]
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hiim, h1]; simp, ?_⟩
    rw [hire]
    exact div_nonpos_of_nonpos_of_nonneg h2 hn.le

theorem mem_negRay_conj_iff {z : ℂ} : (starRingEnd ℂ) z ∈ negRay ↔ z ∈ negRay := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [Complex.conj_im] at h1
    rw [Complex.conj_re] at h2
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [Complex.conj_im, h1]; simp, by rwa [Complex.conj_re]⟩

/-- **The finite Aissen--Schoenberg--Whitney necessity.**  Every finite Pólya-frequency symbol has
all its complex zeros on the closed negative ray.  A zero anywhere else would put the argument of
its reciprocal strictly inside `(-\pi,\pi)`, and the sector bound rules that out. -/
theorem finiteASW : FiniteASW := by
  intro P hP z₀ hz
  by_contra hnot
  have hone : P.coeff 0 = 1 := hP.one
  have hP0 : P ≠ 0 := fun h => by rw [h] at hone; simp at hone
  have hdm : 0 < P.coeff P.natDegree :=
    lt_of_le_of_ne (hP.pf.nonneg _) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  have hvan : ∀ k, P.natDegree < k → P.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt hk
  -- the evaluation, written as a finite sum
  have hsum : ∑ k ∈ Finset.range (P.natDegree + 1), ((P.coeff k : ℝ) : ℂ) * z₀ ^ k = 0 := by
    rw [Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self P.natDegree)] at hz
    simpa [algebraMap] using hz
  have hz₀ : z₀ ≠ 0 := by
    intro h
    rw [h] at hsum
    rw [Finset.sum_eq_single 0] at hsum
    · rw [hone] at hsum; simp at hsum
    · intro k _ hk
      rw [zero_pow hk, mul_zero]
    · intro hc; exact absurd (Finset.mem_range.mpr (by omega)) hc
  have hβ : z₀⁻¹ ≠ 0 := inv_ne_zero hz₀
  have hβnr : z₀⁻¹ ∉ negRay := fun hc => hnot ((mem_negRay_inv_iff hz₀).mp hc)
  have hargπ : (z₀⁻¹).arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    exact hβnr ⟨h.2, h.1.le⟩
  have harglt : (z₀⁻¹).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) hargπ
  rcases le_or_gt 0 (z₀⁻¹).arg with hpos | hneg
  · exact sum_ne_zero_of_arg_lt_pi hP.pf hdm hvan hβ hpos harglt (by rwa [inv_inv])
  · -- pass to the conjugate zero, whose reciprocal has the opposite argument
    have hsum1 : ∑ k ∈ Finset.range (P.natDegree + 1),
        ((P.coeff k : ℝ) : ℂ) * ((starRingEnd ℂ) z₀) ^ k = 0 := by
      have h := congrArg (starRingEnd ℂ) hsum
      simpa using h
    have hc0 : (starRingEnd ℂ) z₀ ≠ 0 := by
      simpa using hz₀
    have hcinv : ((starRingEnd ℂ) z₀)⁻¹ = (starRingEnd ℂ) z₀⁻¹ := (map_inv₀ _ z₀).symm
    have hargc : ((starRingEnd ℂ) z₀⁻¹).arg = -(z₀⁻¹).arg := by
      rw [Complex.arg_conj, ite_eq_right hargπ]
    refine sum_ne_zero_of_arg_lt_pi hP.pf hdm hvan (inv_ne_zero hc0) ?_ ?_ ?_
    · rw [hcinv, hargc]; linarith
    · rw [hcinv, hargc]
      have := Complex.neg_pi_lt_arg z₀⁻¹
      linarith
    · rw [inv_inv]; exact hsum1

/-! ### The classification has teeth -/

/-- **A non-vacuity witness in the negative direction.**  `1 + z^3` is normalized, nonconstant, and
has the nonreal zero `e^{i\pi/3}`, so the classification refutes total positivity of its coefficient
sequence.  Total positivity is therefore a real restriction on a normalized symbol, and the theorem
above is not satisfied by default. -/
theorem not_isFinitePFPoly_one_add_X_pow_three :
    ¬ IsFinitePFPoly (Polynomial.X ^ 3 + 1 : Polynomial ℝ) := by
  intro hP
  set z : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) with hzdef
  have hz3 : z ^ 3 = -1 := by
    rw [hzdef, ← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * ((Real.pi / 3 : ℝ) * Complex.I) = (Real.pi : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi, Real.sin_pi]
  have hroot : ((Polynomial.X ^ 3 + 1 : Polynomial ℝ).map (algebraMap ℝ ℂ)).eval z = 0 := by
    simp [hz3]
  have hray := finiteASW _ hP z hroot
  have him : z.im = Real.sin (Real.pi / 3) := by
    rw [hzdef, Complex.exp_ofReal_mul_I]
    simp
  have hpos : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h0 : z.im = 0 := hray.1
  rw [him] at h0
  exact absurd h0 (ne_of_gt hpos)

/-! ### Wiring -/

/-- The zeros of a finite Pólya-frequency symbol, with no hypothesis beyond the symbol itself. -/
theorem rootsInNegRay_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    RootsInNegRay (P.map (algebraMap ℝ ℂ)) := finiteASW P hP

/-- **A locally uniform limit of finite Pólya-frequency symbols is a member of the negative-ray
class**, unconditionally: the classification discharges what `isNegRayLimit_of_finiteASW`
assumed. -/
theorem isNegRayLimit_of_isFinitePFPoly {p : ℕ → Polynomial ℝ}
    (hp : ∀ n, IsFinitePFPoly (p n)) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly
      (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z) f Filter.atTop) :
    IsNegRayLimit f :=
  isNegRayLimit_of_finiteASW finiteASW hp hconv

/-- **The zeros of the limit lie on the negative ray.**  This is the classification in the form the
growth analysis consumes: a nonzero locally uniform limit of finite Pólya-frequency symbols vanishes
only on the closed negative ray. -/
theorem mem_negRay_of_isFinitePFPoly {p : ℕ → Polynomial ℝ}
    (hp : ∀ n, IsFinitePFPoly (p n)) {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformly
      (fun n z => ((p n).map (algebraMap ℝ ℂ)).eval z) f Filter.atTop)
    (hne : ∃ w, f w ≠ 0) {z : ℂ} (hz : f z = 0) : z ∈ negRay :=
  (isNegRayLimit_of_isFinitePFPoly hp hconv).mem_negRay hne hz


end EdreiClass

/-! ### Axiom footprint -/

section AxiomCheck

/-- info: 'Shields.altIndices_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.altIndices_mulVec_le

/-- info: 'Shields.signChanges_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.signChanges_mulVec_le

/-- info: 'EdreiClass.sector_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.sector_bound

/-- info: 'EdreiClass.finiteASW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.finiteASW

/-- info: 'EdreiClass.mem_negRay_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.mem_negRay_of_isFinitePFPoly

/-- info: 'EdreiClass.not_isFinitePFPoly_one_add_X_pow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.not_isFinitePFPoly_one_add_X_pow_three

end AxiomCheck
