-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/HallTailFixedness.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/HallTailFixedness.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/HallTailFixedness.lean (dependency closure of the cell admission)
import SkewPeriodComparison.PositiveReadoutHallTail

/-!
# Fixedness of the effective Hall-tail coefficients

For `thm:hall-tail`, use the coefficients of the actual determinant
presentation of `lem:ordinary-transfer`: the mark, the signed middle
scale, the two cap vectors, and the contracted finite corrections. An
integral coefficient killed over the rationals is killed integrally by
injectivity, hence is killed after reduction. The fresh partials kill
these same polynomials by their support strictly below the period.
-/

namespace SkewPeriodComparison.HallTailFixedness

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OrdinaryTransfer HallIntegralLift OrdinaryPrimeTransfer PositivePrimeTransfer MvPolynomial Matrix
open scoped BigOperators Matrix

noncomputable section

section Cut

variable {p w v r d : ℕ} {R : Type*} [CommRing R]
variable (B : FinalBetaCut p w v r (Fin d)) (h : ℤ → R)

private def leftMinor (j : Fin (v + 1)) : R := leftCofactor (B.leftBulk.left h) j

private def rightMinor (i : Fin (r + 1)) : R := leftCofactor (B.right h)ᵀ i

/-- Constant correction to the cleared incoming column, after contracting the left cap. -/
def incomingCorrection (i : Fin d) : R :=
  ∑ j, leftMinor B h j * h ((B.leftBulk.bulkRows i).val - (B.leftBulk.leftCols j).val : ℤ)

/-- Constant correction to the outgoing row, after contracting the right cap. -/
def outgoingCorrection (j : Fin d) : R :=
  ∑ i, rightMinor B h i * h ((B.rightRows i).val - (B.leftBulk.bulkCols j).val : ℤ)

/-- Constant correction to the cleared cross entry, after contracting both caps. -/
def crossCorrection : R :=
  ∑ j, leftMinor B h j * ∑ i, rightMinor B h i *
    h ((B.rightRows i).val - (B.leftBulk.leftCols j).val : ℤ)

private theorem map_leftMinor {A : Type*} [CommRing A] (f : R →+* A) (j : Fin (v + 1)) :
    f (leftMinor B h j) = leftMinor B (fun b => f (h b)) j := by
  unfold leftMinor leftCofactor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2

private theorem map_rightMinor {A : Type*} [CommRing A] (f : R →+* A) (i : Fin (r + 1)) :
    f (rightMinor B h i) = rightMinor B (fun b => f (h b)) i := by
  unfold rightMinor leftCofactor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2

private theorem map_incomingCorrection {A : Type*} [CommRing A] (f : R →+* A) (i : Fin d) :
    f (incomingCorrection B h i) = incomingCorrection B (fun b => f (h b)) i := by
  simp only [incomingCorrection, map_sum, map_mul, map_leftMinor]

private theorem map_outgoingCorrection {A : Type*} [CommRing A] (f : R →+* A) (j : Fin d) :
    f (outgoingCorrection B h j) = outgoingCorrection B (fun b => f (h b)) j := by
  simp only [outgoingCorrection, map_sum, map_mul, map_rightMinor]

private theorem map_crossCorrection {A : Type*} [CommRing A] (f : R →+* A) :
    f (crossCorrection B h) = crossCorrection B (fun b => f (h b)) := by
  simp only [crossCorrection, map_sum, map_mul, map_leftMinor, map_rightMinor]

end Cut

/-- Fixedness for the explicit final-cut presentation. The finite corrections
are fixed only *after* contraction; individual low entries are not assumed
fixed. The scale is the parameter multiplier for the raw row series. -/
structure EffectiveFixedness (ω : MarkedInner) (s : ℕ) {v r d : ℕ}
    (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d)) : Prop where
  normalizer : pDeriv s (normalizerRow ω) = 0
  scale : pDeriv s ((-1 : Lambda) ^ d * (B.leftBulk.bulk hh |>.map PowerSeries.constantCoeff).det) = 0
  left : ∀ j, pDeriv s (leftCofactor (B.leftBulk.left hh) j) = 0
  right : ∀ i, pDeriv s (leftCofactor (B.right hh)ᵀ i) = 0
  incoming : ∀ i, pDeriv s (incomingCorrection B hh i) = 0
  outgoing : ∀ j, pDeriv s (outgoingCorrection B hh j) = 0
  cross : pDeriv s (crossCorrection B hh) = 0

private abbrev low (p : ℕ) : Subalgebra ℤ IntegralComplete :=
  supported ℤ {j : ℕ+ | (j : ℕ) < p}

private abbrev gen := hallGen (R := ℤ)

private theorem rat_gen (b : ℤ) : ratMap (gen b) = hh b := by
  change ratMap (hallGen (R := ℤ) b) = _
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb, map_zero]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]
    simp [ratMap]

private theorem gen_low {p : ℕ} {b : ℤ} (hb : b < p) : gen b ∈ low p := by
  change hallGen (R := ℤ) b ∈ low p
  rcases lt_trichotomy b 0 with hl | rfl | hr
  · rw [hallGen_of_neg hl]
    exact (low p).zero_mem
  · have h0 : hallGen (R := ℤ) 0 = 1 := by simp [hallGen]
    rw [h0]
    exact (low p).one_mem
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hr.le
    rw [← hj, hallGen_coe]
    change X j ∈ supported ℤ {j : ℕ+ | (j : ℕ) < p}
    rw [supported_eq_adjoin_X]
    exact Algebra.subset_adjoin ⟨j, by change (j : ℕ) < p; omega, rfl⟩

private theorem det_low {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι IntegralComplete) (hM : ∀ i j, M i j ∈ low p) : M.det ∈ low p := by
  rw [Matrix.det_apply']
  exact (low p).sum_mem fun σ _ => (low p).mul_mem ((low p).intCast_mem _)
    ((low p).prod_mem fun j _ => hM (σ j) j)

private theorem cofactor_low {p v : ℕ} (L : Matrix (Fin v) (Fin (v + 1)) IntegralComplete)
    (hL : ∀ i j, L i j ∈ low p) (j : Fin (v + 1)) : leftCofactor L j ∈ low p := by
  unfold leftCofactor
  exact (low p).mul_mem ((low p).pow_mem ((low p).neg_mem (low p).one_mem) _)
    (det_low _ fun i k => hL i (j.succAbove k))

private theorem scale_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) :
    integralScale B ∈ low p := by
  unfold integralScale
  apply (low p).mul_mem ((low p).pow_mem ((low p).neg_mem (low p).one_mem) _)
  apply det_low
  intro i j
  change PowerSeries.constantCoeff (B.leftBulk.bulk gen i j) ∈ low p
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
    PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add]
  exact gen_low (by have := (B.leftBulk.bulkRows i).isLt; omega)

private theorem left_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) (j : Fin (v + 1)) :
    leftMinor B gen j ∈ low p := by
  apply cofactor_low
  intro i k
  change gen (((B.leftBulk.leftRows i).val : ℤ) - (B.leftBulk.leftCols k).val) ∈ low p
  exact gen_low (by have := (B.leftBulk.leftRows i).isLt; omega)

private theorem right_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) (hw : w < p)
    (i : Fin (r + 1)) : rightMinor B gen i ∈ low p := by
  apply cofactor_low
  intro j k
  change gen (((B.rightRows k).val : ℤ) - (B.rightCols j).val) ∈ low p
  exact gen_low (by have := (B.rightRows k).isLt; omega)

private theorem incoming_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) (i : Fin d) :
    incomingCorrection B gen i ∈ low p := by
  unfold incomingCorrection
  refine (low p).sum_mem fun j _ => (low p).mul_mem (left_low B j) (gen_low ?_)
  have := (B.leftBulk.bulkRows i).isLt
  omega

private theorem outgoing_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) (hw : w < p)
    (j : Fin d) : outgoingCorrection B gen j ∈ low p := by
  unfold outgoingCorrection
  refine (low p).sum_mem fun i _ => (low p).mul_mem (right_low B hw i) (gen_low ?_)
  have := (B.rightRows i).isLt
  omega

private theorem cross_low {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) (hw : w < p) :
    crossCorrection B gen ∈ low p := by
  unfold crossCorrection
  refine (low p).sum_mem fun j _ => (low p).mul_mem (left_low B j) ?_
  refine (low p).sum_mem fun i _ => (low p).mul_mem (right_low B hw i) (gen_low ?_)
  have := (B.rightRows i).isLt
  omega

section Symbols

variable {A : Type*} [Field A] (S : Subfield A) (h : ℤ → A) {p : ℕ}

private abbrev Poly := MvPolynomial (Option (Fin p)) S

private theorem eval_const (b : S) :
    residueEval S h (MvPolynomial.C b : Poly S (p := p)) = PowerSeries.C (b : A) := by
  simp [residueEval]

private theorem eval_small (hz : ∀ b < 0, h b = 0) {b : ℤ}
    (hl : -(p : ℤ) < b) (hr : b < p) :
    ∃ f : Poly S (p := p), residueEval S h f = offset h p b := by
  by_cases hb : 0 ≤ b
  · let i : Fin p := ⟨b.toNat, by omega⟩
    have hi : (i.val : ℤ) = b := Int.toNat_of_nonneg hb
    refine ⟨MvPolynomial.X (some i), ?_⟩
    rw [residueEval, MvPolynomial.eval₂Hom_X']
    change offset h p (i.val : ℤ) = _
    rw [hi]
  · let i : Fin p := ⟨(b + p).toNat, by omega⟩
    have hi : (i.val : ℤ) - p = b := by dsimp [i]; omega
    refine ⟨MvPolynomial.X none * MvPolynomial.X (some i), ?_⟩
    rw [map_mul]
    rw [residueEval, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    change PowerSeries.X * residue h p i = _
    rw [← offset_negative h hz, hi]

private theorem eval_wrapped (hz : ∀ b < 0, h b = 0) {b : ℤ}
    (hl : -(p : ℤ) < b) (hr : b < 2 * (p : ℤ)) :
    ∃ f : Poly S (p := p), residueEval S h f =
      PowerSeries.X * offset h p b + PowerSeries.C (h (b - p)) := by
  by_cases hb : b < p
  · obtain ⟨f, hf⟩ := eval_small S h hz hl hb
    refine ⟨MvPolynomial.X none * f, ?_⟩
    rw [map_mul, hf, hz _ (by omega), map_zero, add_zero]
    rw [residueEval, MvPolynomial.eval₂Hom_X']
  · let i : Fin p := ⟨(b - p).toNat, by omega⟩
    have hi : (i.val : ℤ) = b - p := Int.toNat_of_nonneg (by omega)
    have hib : (p : ℤ) + i.val = b := by omega
    refine ⟨MvPolynomial.X (some i), ?_⟩
    have he := offset_wrapped h i
    rw [hib, hi] at he
    rw [residueEval, MvPolynomial.eval₂Hom_X']
    change residue h p i = _
    rw [he, sub_add_cancel]

private theorem eval_linear {γ : Type*} [Fintype γ]
    (v : γ → PowerSeries A) (c : γ → A) (wt : γ → S) (k : S)
    (hk : ∑ j, (wt j : A) * c j = (k : A))
    (hpoly : ∀ j, ∃ f : Poly S (p := p), residueEval S h f = v j + PowerSeries.C (c j)) :
    ∃ f : Poly S (p := p), residueEval S h f = ∑ j, PowerSeries.C (wt j : A) * v j := by
  classical
  choose f hf using hpoly
  refine ⟨(∑ j, MvPolynomial.C (wt j) * f j) - MvPolynomial.C k, ?_⟩
  simp only [map_sub, map_sum, map_mul, eval_const, hf, mul_add, Finset.sum_add_distrib]
  have hsum : (∑ j, PowerSeries.C (wt j : A) * PowerSeries.C (c j)) = PowerSeries.C (k : A) := by
    simp only [← map_mul, ← map_sum, hk]
  rw [hsum, add_sub_cancel_right]

end Symbols

section Reduced

variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev RF := ReducedField ℓ
local instance : Field (RF ℓ) := FractionRing.field (MvPolynomial ℕ+ (ZMod ℓ))
private abbrev value (b : ℤ) : RF ℓ := reduction ℓ (gen b)

private theorem reduced_fixed {p s : ℕ} (f : IntegralComplete) (hf : f ∈ low p)
    (hHall : pDeriv s (ratMap f) = 0) : reduction ℓ f ∈ primeFixedField ℓ p s := by
  exact reduction_mem_primeFixedField ℓ f (fun j hj => mem_supported.mp hf hj) hHall

set_option maxHeartbeats 1000000 in
private theorem symbols_of_fixed_cut {ω : MarkedInner} {s v r d : ℕ}
    (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hw : ω.width < ω.period.toNat) (hf : EffectiveFixedness ω s B) :
    PrimeCutSymbols ℓ s B := by
  let p := ω.period.toNat
  let S := primeFixedField ℓ p s
  let E := residueEval (p := p) S (value ℓ)
  have hz (b : ℤ) (hb : b < 0) : value ℓ b = 0 := by
    change reduction ℓ (hallGen (R := ℤ) b) = _
    rw [hallGen_of_neg hb, map_zero]
  have hl (j : Fin (v + 1)) : leftMinor B (value ℓ) j ∈ S := by
    rw [← map_leftMinor B gen (reduction ℓ)]
    apply reduced_fixed ℓ _ (left_low B j)
    rw [map_leftMinor, show (fun b => ratMap (gen b)) = hh from funext rat_gen]
    exact hf.left j
  have hr (i : Fin (r + 1)) : rightMinor B (value ℓ) i ∈ S := by
    rw [← map_rightMinor B gen (reduction ℓ)]
    apply reduced_fixed ℓ _ (right_low B hw i)
    rw [map_rightMinor, show (fun b => ratMap (gen b)) = hh from funext rat_gen]
    exact hf.right i
  have hIn (i : Fin d) : incomingCorrection B (value ℓ) i ∈ S := by
    rw [← map_incomingCorrection B gen (reduction ℓ)]
    apply reduced_fixed ℓ _ (incoming_low B i)
    rw [map_incomingCorrection, show (fun b => ratMap (gen b)) = hh from funext rat_gen]
    exact hf.incoming i
  have hOut (j : Fin d) : outgoingCorrection B (value ℓ) j ∈ S := by
    rw [← map_outgoingCorrection B gen (reduction ℓ)]
    apply reduced_fixed ℓ _ (outgoing_low B hw j)
    rw [map_outgoingCorrection, show (fun b => ratMap (gen b)) = hh from funext rat_gen]
    exact hf.outgoing j
  have hCross : crossCorrection B (value ℓ) ∈ S := by
    rw [← map_crossCorrection B gen (reduction ℓ)]
    apply reduced_fixed ℓ _ (cross_low B hw)
    rw [map_crossCorrection, show (fun b => ratMap (gen b)) = hh from funext rat_gen]
    exact hf.cross
  let lam (j : Fin (v + 1)) : S := ⟨leftMinor B (value ℓ) j, hl j⟩
  let rho (i : Fin (r + 1)) : S := ⟨rightMinor B (value ℓ) i, hr i⟩
  have hm (i j : Fin d) : ∃ f, E f = B.leftBulk.bulk (value ℓ) i j := by
    apply eval_small S (value ℓ) hz
    · have := (B.leftBulk.bulkCols j).isLt
      omega
    · have := (B.leftBulk.bulkRows i).isLt
      omega
  have ha (i : Fin d) : ∃ f, E f =
      PowerSeries.X * contractedColumn (B.leftBulk.incoming (value ℓ)) (leftMinor B (value ℓ)) i () := by
    let b (j : Fin (v + 1)) : ℤ := (p : ℤ) + (B.leftBulk.bulkRows i).val - (B.leftBulk.leftCols j).val
    let k : S := ⟨incomingCorrection B (value ℓ) i, hIn i⟩
    have hk : (∑ j, (lam j : RF ℓ) * value ℓ (b j - p)) = (k : RF ℓ) := by
      change _ = incomingCorrection B (value ℓ) i
      unfold incomingCorrection
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      dsimp [b]
      ring
    obtain ⟨f, he⟩ := eval_linear S (value ℓ)
      (fun j => PowerSeries.X * offset (value ℓ) p (b j))
      (fun j => value ℓ (b j - p)) lam k hk (fun j => by
        apply eval_wrapped S (value ℓ) hz
        · have := (B.leftBulk.leftCols j).isLt
          dsimp [b]
          omega
        · have := (B.leftBulk.bulkRows i).isLt
          dsimp [b]
          omega)
    refine ⟨f, ?_⟩
    rw [he, contractedColumn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change PowerSeries.C (lam j : RF ℓ) * (PowerSeries.X * offset (value ℓ) p (b j)) =
      PowerSeries.X * (PowerSeries.C (lam j : RF ℓ) * offset (value ℓ) p (b j))
    ring
  have hb (j : Fin d) : ∃ f, E f = ∑ i, PowerSeries.C (rho i : RF ℓ) * B.outgoingSymbol (value ℓ) i j := by
    let b (i : Fin (r + 1)) : ℤ := ((B.rightRows i).val : ℤ) - (B.leftBulk.bulkCols j).val
    let k : S := ⟨outgoingCorrection B (value ℓ) j, hOut j⟩
    apply eval_linear S (value ℓ) (fun i => B.outgoingSymbol (value ℓ) i j)
      (fun i => value ℓ (b i)) rho k rfl
    intro i
    obtain ⟨f, he⟩ := eval_small S (value ℓ) hz
      (p := p) (b := b i) (by have := (B.leftBulk.bulkCols j).isLt; dsimp [b]; omega)
      (by have := (B.rightRows i).isLt; dsimp [b]; omega)
    refine ⟨f, ?_⟩
    rw [he]
    change offset (value ℓ) p (b i) =
      offset (value ℓ) p (b i) - PowerSeries.C (value ℓ (b i)) + PowerSeries.C (value ℓ (b i))
    rw [sub_add_cancel]
  have hc : ∃ f, E f =
      PowerSeries.X * contractedCross
        (fun j => ∑ i, PowerSeries.C (rho i : RF ℓ) * B.crossSymbol (value ℓ) i j)
        (leftMinor B (value ℓ)) () () := by
    let b (j : Fin (v + 1)) (i : Fin (r + 1)) : ℤ :=
      (p : ℤ) + (B.rightRows i).val - (B.leftBulk.leftCols j).val
    let wt (x : Fin (v + 1) × Fin (r + 1)) := lam x.1 * rho x.2
    let k : S := ⟨crossCorrection B (value ℓ), hCross⟩
    have hk : (∑ x, (wt x : RF ℓ) * value ℓ (b x.1 x.2 - p)) = (k : RF ℓ) := by
      rw [Fintype.sum_prod_type]
      change _ = crossCorrection B (value ℓ)
      unfold crossCorrection
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (leftMinor B (value ℓ) j * rightMinor B (value ℓ) i) * value ℓ (b j i - p) =
        leftMinor B (value ℓ) j * (rightMinor B (value ℓ) i *
          value ℓ (((B.rightRows i).val : ℤ) - (B.leftBulk.leftCols j).val))
      rw [show b j i - p = ((B.rightRows i).val : ℤ) - (B.leftBulk.leftCols j).val by
        dsimp [b]; ring]
      rw [mul_assoc]
    have hpoly (x : Fin (v + 1) × Fin (r + 1)) :
        ∃ f : Poly S (p := p), E f =
          PowerSeries.X * offset (value ℓ) p (b x.1 x.2) +
            PowerSeries.C (value ℓ (b x.1 x.2 - p)) := by
      apply eval_wrapped S (value ℓ) hz
      · have := (B.leftBulk.leftCols x.1).isLt
        dsimp [b]
        omega
      · have := (B.rightRows x.2).isLt
        dsimp [b]
        omega
    obtain ⟨f, he⟩ := eval_linear S (value ℓ) (p := p)
      (γ := Fin (v + 1) × Fin (r + 1))
      (fun x => PowerSeries.X * offset (value ℓ) p (b x.1 x.2))
      (fun x => value ℓ (b x.1 x.2 - p)) wt k hk hpoly
    refine ⟨f, ?_⟩
    rw [he, Fintype.sum_prod_type, contractedCross, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change PowerSeries.C ((lam j : RF ℓ) * (rho i : RF ℓ)) *
        (PowerSeries.X * offset (value ℓ) p (b j i)) =
      PowerSeries.X * (PowerSeries.C (lam j : RF ℓ) *
        (PowerSeries.C (rho i : RF ℓ) * offset (value ℓ) p (b j i)))
    rw [map_mul]
    ring
  choose m hm using hm
  choose a ha using ha
  choose b hb using hb
  obtain ⟨c, hc⟩ := hc
  refine ⟨m, fun i _ => a i, fun _ j => b j, fun _ _ => c, Matrix.ext hm, ?_, ?_, ?_⟩
  · exact Matrix.ext fun i j => by cases j; exact ha i
  · exact Matrix.ext fun i j => by cases i; exact hb j
  · exact Matrix.ext fun i j => by cases i; cases j; exact hc

/-- The actual final cut with its rational fixedness identities. The displayed
beta ranges rule out an arbitrary rational presentation with denominators
that could vanish on reduction. -/
def HasEffectiveFixedCut (ω : MarkedInner) (s : ℕ) : Prop :=
  ∃ (v r d : ℕ) (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d)),
    StrictAnti B.leftBulk.bulkRows ∧ StrictAnti B.leftBulk.bulkCols ∧
    StrictAnti B.leftBulk.leftRows ∧ StrictAnti B.leftBulk.leftCols ∧
    StrictAnti B.rightRows ∧ StrictAnti B.rightCols ∧
    (∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi) ∧
    (∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) ∧
    EffectiveFixedness ω s B

/-- Fixedness of the actual characteristic-zero cut produces a prime transfer
at every prime, including `s < P` without a landed mixed chart. -/
theorem positive_prime_transfer_of_effective_fixedness {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary) {s : ℕ}
    (hf : HasEffectiveFixedCut ω s) : Nonempty (PrimeTransfer ω ℓ s) := by
  obtain ⟨v, r, d, B, hBr, hBc, hLr, hLc, hRr, hRc, hrow, hcol, hf⟩ := hf
  have hw : ω.width < ω.period.toNat := by
    have he : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at he
    exact_mod_cast he
  have hi : IntegralPolynomial (normalizerRow ω) := integral_polynomial_cell_schur hω.1.isSkew_W
  have hA : reduction ℓ (liftZ (normalizerRow ω)) ∈ primeFixedField ℓ ω.period.toNat s := by
    apply reduction_mem_primeFixedField
    · intro j hj
      rw [vars_liftZ hi] at hj
      exact (show (j : ℕ) ≤ ω.width from mem_supported.mp
        (cellSchur_mem_smallGens hω.1.isSkew_W) hj).trans_lt hw
    · rw [show ratMap (liftZ (normalizerRow ω)) = normalizerRow ω from map_liftZ hi]
      exact hf.normalizer
  have hθ : reduction ℓ (integralScale B) ∈ primeFixedField ℓ ω.period.toNat s := by
    apply reduced_fixed ℓ _ (scale_low B)
    rw [map_scale]
    simp only [rat_gen]
    exact hf.scale
  exact positive_prime_transfer_of_cut_symbols ℓ hω ho B hBr hBc hLr hLc hRr hRc hrow hcol hA hθ
    (symbols_of_fixed_cut ℓ B hw hf)

/-- `thm:hall-tail` for the effective coefficients of the actual final cut, with
no minimum harmonic or mixed-chart premise. -/
theorem positive_hall_tail_of_effective_fixedness {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary) {e s k : ℕ} (hf : HasEffectiveFixedCut ω s)
    (he : 0 < e) (hclock : ℓ ^ e * s = k * ω.period.toNat) (hk : ¬ ℓ ∣ k)
    (j : ℕ+) (hj : k - s / ω.period.toNat + 1 ≤ (j : ℕ)) :
    pDeriv s (compositionMap ω (pPoly j)) ≠ 0 := by
  obtain ⟨T⟩ := positive_prime_transfer_of_effective_fixedness ℓ hω ho hf
  exact PositiveReadoutHallTail.positive_hall_tail_of_transfer hω ho he hclock hk j hj T

end Reduced

end
end SkewPeriodComparison.HallTailFixedness
