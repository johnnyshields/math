/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitStep.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitSystem
import SkewRestorationClock.Ribbon.Dominance
import SkewRestorationClock.Ribbon.ChainStep

/-!
# One step of the reduced chain between consecutive units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold` at span zero): "The entry from `x_{i-1}` to `x_i + b` ... is monic in
`h_{b + x_i - x_{i-1}}` with only lower letters elsewhere.  Indeed the Schur complement between these
two extremes uses only intervening flags".

`pos_schur`: for a square `A₀` over `Λ` of nonzero determinant, a column `b₀` and a row `c₀` in the
letters below `h_L`, the ratio `(det A₀ · h_L - c₀ adj(A₀) b₀) / det A₀` is positive in the ordered
field.  `unit_chain_step`: eliminate the regular intermediate unknowns between two consecutive units
`κ < l`: the two unit unknowns satisfy `s W_κ + T W_l = g` with `s` a power series of positive
constant coefficient (the Schur complement) and `g` of the pole order of the forcing.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon HahnSeries
  Matrix

theorem hh0_mem_supported {L : ℕ+} {j : ℤ} (hj : j < (L : ℕ)) :
    hh0 j ∈ MvPolynomial.supported ℚ {k : ℕ+ | k < L} := by
  by_cases h : j ≤ 0
  · rw [hh0_of_nonpos h]; exact Subalgebra.zero_mem _
  · rw [hh0_of_pos (by omega)]
    have hn : 0 < j.toNat := by omega
    have : hh j = MvPolynomial.X ⟨j.toNat, hn⟩ := by
      simp only [hh, show ¬ j < 0 by omega, ite_false, hPos, hn, dite_eq_left]
    rw [this]
    refine (MvPolynomial.X_mem_supported (R := ℚ)).2 ?_
    have h3 : ((⟨j.toNat, hn⟩ : ℕ+) : ℕ) < (L : ℕ) := by
      show j.toNat < (L : ℕ)
      omega
    exact PNat.coe_lt_coe _ _ |>.mp h3

/-- **The Schur complement between two units is positive.** -/
theorem pos_schur {β : Type*} [Fintype β] [DecidableEq β] (A₀ : Matrix β β Lambda)
    (b₀ c₀ : β → Lambda) (L : ℕ+)
    (hA : ∀ a b, A₀ a b ∈ MvPolynomial.supported ℚ {k : ℕ+ | k < L})
    (hb : ∀ a, b₀ a ∈ MvPolynomial.supported ℚ {k : ℕ+ | k < L})
    (hc : ∀ a, c₀ a ∈ MvPolynomial.supported ℚ {k : ℕ+ | k < L}) (hD : A₀.det ≠ 0) :
    0 < letter (A₀.det * MvPolynomial.X L - c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀)) / letter A₀.det := by
  set S0 : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k < L} with hS0
  have hDS : A₀.det ∈ S0 := det_mem_subalgebra' S0 A₀ hA
  have hRS : (-(c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀))) ∈ S0 := by
    refine Subalgebra.neg_mem _ ?_
    refine Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (hc e) ?_
    refine Subalgebra.sum_mem _ fun e' _ => Subalgebra.mul_mem _
      (adjugate_mem_subalgebra S0 A₀ hA e e') (hb e')
  have hDv : ∀ k ∈ A₀.det.vars, k < L := fun k hk => MvPolynomial.mem_supported.mp hDS (by exact hk)
  have hRv : ∀ k ∈ (-(c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀))).vars, k < L := fun k hk =>
    MvPolynomial.mem_supported.mp hRS (by exact hk)
  have hlD : letter A₀.det ≠ 0 := letter_ne_zero hD
  have hy : letter (-(c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀))) / letter A₀.det ∈ lowSub L L :=
    div_mem (letter_mem_lowSub _ hRv (fun hmem => lt_irrefl _ (hRv L hmem)))
      (letter_mem_lowSub _ hDv (fun hmem => lt_irrefl _ (hDv L hmem)))
  have hpos := lowSub_dominated hy
  have e : letter (A₀.det * MvPolynomial.X L - c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀)) / letter A₀.det =
      toLexHom (letterHahn L) + letter (-(c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀))) / letter A₀.det := by
    have h1 : A₀.det * MvPolynomial.X L - c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀) =
        A₀.det * MvPolynomial.X L + (-(c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀))) := by ring
    rw [h1]
    unfold letter
    rw [map_add, map_add, map_mul, map_mul, letterHom_X_eq]
    have hlD' : toLexHom (letterHom A₀.det) ≠ 0 := hlD
    rw [add_div, mul_div_cancel_left₀ _ hlD']
  rw [e]; exact hpos

theorem hh0_eq_X {l κ : ℕ} (h : κ < l) :
    hh0 ((l : ℤ) - (κ : ℤ)) = MvPolynomial.X (⟨l - κ, by omega⟩ : ℕ+) := by
  rw [hh0_of_pos (by omega)]
  have hn : 0 < ((l : ℤ) - (κ : ℤ)).toNat := by omega
  simp only [hh, show ¬ ((l : ℤ) - (κ : ℤ)) < 0 by omega, ite_false, hPos, hn, dite_eq_left]
  congr 1
  apply PNat.eq
  simp only [PNat.mk_coe]
  omega

theorem coeff_zero_det_NSys {β : Type*} [Fintype β] [DecidableEq β] (val row : β → ℕ) :
    (NSys val row).det.coeff 0 =
      letter (Matrix.of fun a b : β => hh0 ((row a : ℤ) - (val b : ℤ))).det := by
  have h1 : (NSys val row).det = expandN (NMat val row).det := by
    rw [NSys_eq_map]; exact (RingHom.map_det expandN (NMat val row)).symm
  have h2 : zeroN (NMat val row).det = ((NMat val row).map zeroN).det :=
    RingHom.map_det zeroN (NMat val row)
  rw [h1, expandN_coeff_zero, h2, zeroN_NMat]

-- the proof elaborates large `set` abbreviations of matrices over Laurent series
set_option maxHeartbeats 1000000 in
/-- **One step of the chain between consecutive units.** -/
theorem unit_chain_step {E : Finset ℕ} {e : ℕ → ℕ} {κ l : ℕ} (hκl : κ < l)
    (hEr : ∀ c ∈ E, κ < c ∧ c < l) (hmono : ∀ a ∈ E, ∀ b ∈ E, a < b → e a < e b)
    (hlt : ∀ c ∈ E, c < e c) (hrow : ∀ c ∈ E, e c < l)
    {WE : ℕ → LaurentSeries KK} {Wκ Wl : LaurentSeries KK} {FE : ℕ → LaurentSeries KK}
    {Fr : LaurentSeries KK} {m : ℤ}
    (eqE : ∀ a ∈ E, ∑ b ∈ E, NN (e a) b * WE b + NN (e a) κ * Wκ = FE a)
    (eqL : ∑ b ∈ E, NN l b * WE b + NN l κ * Wκ + NN l l * Wl = Fr)
    (hFE : ∀ a ∈ E, PoleLE (FE a) m) (hFr : PoleLE Fr m) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g m ∧ s * Wκ + HahnSeries.single (1 : ℤ) (1 : KK) * Wl = g := by
  let val : E → ℕ := fun b => b.1
  let row : E → ℕ := fun b => e b.1
  have hval : StrictMono val := fun a b h => h
  have hrow' : StrictMono row := fun a b h => hmono a.1 a.2 b.1 b.2 h
  have hlt' : ∀ b, val b < row b := fun b => hlt b.1 b.2
  set A : Matrix E E (LaurentSeries KK) := NSys val row with hA
  set AN : Matrix E E LamN := NMat val row with hAN
  set bκN : E → LamN := fun b => hhN ((e b.1 : ℤ) - (κ : ℤ)) with hbκN
  set cN : E → LamN := fun b => hhN ((l : ℤ) - (b.1 : ℤ)) with hcN
  set dκN : LamN := hhN ((l : ℤ) - (κ : ℤ)) with hdκN
  set bκ : E → LaurentSeries KK := fun b => NN (e b.1) κ with hbκ
  set c : E → LaurentSeries KK := fun b => NN l b.1 with hc
  set dκ : LaurentSeries KK := NN l κ with hdκ
  have h1 : A *ᵥ (fun b : E => WE b.1) + Wκ • bκ + Wl • (0 : E → LaurentSeries KK) =
      fun b : E => FE b.1 := by
    funext b
    have := eqE b.1 b.2
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, add_zero]
    rw [← this, ← Finset.sum_coe_sort E (fun b' => NN (e b.1) b' * WE b')]
    simp only [hA, NSys, Matrix.of_apply, val, row, hbκ]
    ring
  have h2 : c ⬝ᵥ (fun b : E => WE b.1) + dκ * Wκ + NN l l * Wl = Fr := by
    simp only [dotProduct, hc, hdκ]
    rw [Finset.sum_coe_sort E (fun b' => NN l b' * WE b')]
    exact eqL
  have hcl := schur_cleared A bκ 0 c dκ (NN l l) Wκ Wl Fr (fun b => WE b.1) (fun b => FE b.1) h1 h2
  have hAeq : A = AN.map expandN := NSys_eq_map val row
  set D := A.det with hD
  have hDeq : D = expandN AN.det := by rw [hD, hAeq]; exact (RingHom.map_det expandN AN).symm
  have hDreg : Regular D := by rw [hDeq]; exact expandN_regular _
  have hD0 : D.coeff 0 ≠ 0 := det_NSys_coeff_zero val row hval hrow' hlt'
  obtain ⟨hDinv, hDinv0, hDmul⟩ := regular_inv_of_coeff hDreg hD0
  set S := D * dκ - c ⬝ᵥ (A.adjugate *ᵥ bκ) with hS
  set SN := AN.det * dκN - cN ⬝ᵥ (AN.adjugate *ᵥ bκN) with hSNdef
  have hSN : S = expandN SN := by
    have := map_cleared expandN AN bκN cN dκN
    rw [hSNdef, this, hS, hD, hAeq]
    rfl
  have hSreg : Regular S := by rw [hSN]; exact expandN_regular _
  have hSc : S.coeff 0 = letter (zeroN SN) := by rw [hSN]; exact expandN_coeff_zero _
  -- the value at `ν = 0`
  set A₀ : Matrix E E Lambda := Matrix.of fun a b : E => hh0 ((row a : ℤ) - (val b : ℤ)) with hA₀
  set b₀ : E → Lambda := fun b => hh0 ((e b.1 : ℤ) - (κ : ℤ)) with hb₀
  set c₀ : E → Lambda := fun b => hh0 ((l : ℤ) - (b.1 : ℤ)) with hc₀
  set L : ℕ+ := ⟨l - κ, by omega⟩ with hL
  have hzS : zeroN SN = A₀.det * MvPolynomial.X L - c₀ ⬝ᵥ (A₀.adjugate *ᵥ b₀) := by
    have hm := map_cleared zeroN AN bκN cN dκN
    have e1 : zeroN dκN = MvPolynomial.X L := by
      rw [hdκN, zeroN_hhN]; exact hh0_eq_X hκl
    have e2 : zeroN ∘ bκN = b₀ := funext fun b => zeroN_hhN _
    have e3 : zeroN ∘ cN = c₀ := funext fun b => zeroN_hhN _
    have e4 : AN.map zeroN = A₀ := zeroN_NMat val row
    rw [hSNdef, hm, e1, e2, e3, e4]
  have hcoeffD : D.coeff 0 = letter A₀.det := coeff_zero_det_NSys val row
  have hA₀ne : A₀.det ≠ 0 :=
    det_hh0_subtype_ne_zero (fun a => (row a : ℤ)) (fun a => (val a : ℤ))
      (fun a b h => by change (row a : ℤ) < row b; exact_mod_cast hrow' h)
      (fun a b h => by change (val a : ℤ) < val b; exact_mod_cast hval h)
      (fun b => by exact_mod_cast hlt' b)
  have hLcast : ((L : ℕ) : ℤ) = (l : ℤ) - (κ : ℤ) := by
    change ((l - κ : ℕ) : ℤ) = _
    omega
  have hpos := pos_schur A₀ b₀ c₀ L
    (fun a b => hh0_mem_supported (by
      have h1 := hrow a.1 a.2
      have h2 := (hEr b.1 b.2).1
      change (e a.1 : ℤ) - (b.1 : ℤ) < ((L : ℕ) : ℤ)
      rw [hLcast]; omega))
    (fun a => hh0_mem_supported (by
      have h1 := hrow a.1 a.2
      change (e a.1 : ℤ) - (κ : ℤ) < ((L : ℕ) : ℤ)
      rw [hLcast]; omega))
    (fun b => hh0_mem_supported (by
      have h2 := (hEr b.1 b.2).1
      change (l : ℤ) - (b.1 : ℤ) < ((L : ℕ) : ℤ)
      rw [hLcast]; omega)) hA₀ne
  rw [← hzS] at hpos
  -- the coefficient `s`
  have hsreg : Regular (S * D⁻¹) := Regular.mul hSreg hDinv
  have hscoeff : (S * D⁻¹).coeff 0 = letter (zeroN SN) / letter A₀.det := by
    rw [coeff0_mul_regular hSreg hDinv, hDinv0, hSc, hcoeffD, div_eq_mul_inv]
  -- the forcing
  set Z : LaurentSeries KK := c ⬝ᵥ (A.adjugate *ᵥ (fun b : E => FE b.1)) with hZ
  have hadjreg : ∀ a b, Regular (A.adjugate a b) := fun a b => by
    have : A.adjugate = (Matrix.adjugate AN).map expandN := by
      have := RingHom.map_adjugate expandN AN
      rw [hAeq]
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this, Matrix.map_apply]
    exact expandN_regular _
  have hZle : PoleLE Z m := by
    refine PoleLE.sum _ _ fun a _ => PoleLE.mul_regular (NN_regular _ _) ?_
    refine PoleLE.sum _ _ fun b _ => PoleLE.mul_regular (hadjreg a b) ?_
    exact hFE b.1 b.2
  have hgle : PoleLE (Fr - D⁻¹ * Z) m := PoleLE.sub hFr (PoleLE.mul_regular hDinv hZle)
  obtain ⟨σ, hσ⟩ := hsreg
  refine ⟨S * D⁻¹, Fr - D⁻¹ * Z, ⟨σ, hσ.symm, ?_⟩, hgle, ?_⟩
  · rw [← ofPowerSeries_coeff_zero, hσ, hscoeff]; exact hpos
  · have e0 : c ⬝ᵥ (A.adjugate *ᵥ (0 : E → LaurentSeries KK)) = 0 := by simp
    rw [e0, sub_zero] at hcl
    rw [NN_self] at hcl
    linear_combination D⁻¹ * hcl - (HahnSeries.single (1 : ℤ) (1 : KK) * Wl - Fr) * hDmul

end SkewRestorationClock.Ribbon.Homog
