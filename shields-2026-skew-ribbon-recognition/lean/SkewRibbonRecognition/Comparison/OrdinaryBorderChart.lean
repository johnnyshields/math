/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.PairedFinite
import SkewRibbonRecognition.Children.PinchedRowValue
import SkewRibbonRecognition.Cofaces.MatrixPowersRowLiteral
import SkewRibbonRecognition.Cofaces.OrdPinWire2
import SkewRibbonRecognition.Comparison.OrdinaryBorderAlgebra
import SkewRibbonRecognition.Comparison.SplFineF0Pin

/-!
# The actual ordinary returned-column chart

Formalizes `ph:P-borders` in `shields-2026-skew-ribbon-recognition.tex`.
Retains the high mates of the genuine low ports, including the low zero column,
and reads the order-zero and order-one affine terms in that same field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- A non-row finer has a genuine outside denominator: use a proper column, its low mate,
or the mate of zero if the proper column is the returned contact. -/
theorem outsideG_nonempty_of_not_row {L : LandingData} {s t : ℕ}
    (hm : FineMates L s t) (hn : ¬ IsRowDiagram L.μ.E) :
    Nonempty (OutsideG L.μ.E L.μ.width) := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  let P := (cellProfile L.μ.E).2
  have hn' : 0 < (cellProfile L.μ.E).1 :=
    Nat.pos_of_ne_zero (fun e => hn (isRowDiagram_of_profile_zero hJ e))
  let i : Fin (cellProfile L.μ.E).1 := ⟨0, hn'⟩
  let y := properCols P i
  have hy0 : 0 < y := properCols_pos P i
  have hyY : y ∈ betaY L.μ.E := Endpoints.mem_betaY_iff.mpr ⟨i.castSucc, rfl⟩
  have hyN : y < (span L.μ.E : ℤ) := by
    rw [span_eq_xi_zero hJ]
    exact lt_of_le_of_lt (properCols_le_rows P i) (P.xi_strictAnti (Fin.succ_pos i))
  by_cases hv : (L.μ.width : ℤ) < y
  · exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hv, hyN⟩, hyY⟩⟩⟩
  let c := y.toNat
  have hc : (c : ℤ) = y := Int.toNat_of_nonneg hy0.le
  by_cases hct : c = t
  · have ht : t ≠ 0 := by omega
    have h0 : 0 ∈ lowGPositions L t := Finset.mem_filter.mpr
      ⟨by simp, Ne.symm ht, by simpa using zero_mem_betaY L.μ.E⟩
    exact ⟨(hm.lowG 0 h0).choose⟩
  · have hcl : c ∈ lowGPositions L t := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hct, by rwa [hc]⟩
    exact ⟨(hm.lowG c hcl).choose⟩

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial PowerSeries

variable (L : LandingData)

/-- The genuine low numerator ports, with the returned numerator removed. -/
abbrev BorderLowP (s : ℕ) := {a : ℕ // a ∈ (lowPPositions L).erase s}

/-- The genuine low denominator ports, with the normalized unit removed. -/
abbrev BorderLowG (t : ℕ) := {a : ℕ // a ∈ lowGPositions L t}

variable {L} {s t : ℕ}

noncomputable def borderMateP (hm : FineMates L s t) (a : BorderLowP L s) :
    OutsideP L.μ.E L.μ.width :=
  (hm.lowP a (Finset.mem_erase.mp a.2).2 (Finset.mem_erase.mp a.2).1).choose

noncomputable def borderMateG (hm : FineMates L s t) (a : BorderLowG L t) :
    OutsideG L.μ.E L.μ.width := (hm.lowG a a.2).choose

theorem borderMateP_pos (hm : FineMates L s t) (a : BorderLowP L s) :
    (borderMateP hm a).val.toNat = L.μ.period.toNat + a :=
  (hm.lowP a (Finset.mem_erase.mp a.2).2 (Finset.mem_erase.mp a.2).1).choose_spec

theorem borderMateG_pos (hm : FineMates L s t) (a : BorderLowG L t) :
    (borderMateG hm a).val.toNat = L.μ.period.toNat + a := (hm.lowG a a.2).choose_spec

/-- Low coefficients placed at their actual high mates. No value is assigned to a missing mate. -/
noncomputable def borderLow (hm : FineMates L s t) (i : OutIn L) : CoordField (FineCoords L) := by
  classical
  exact (∑ a ∈ ((lowPPositions L).erase s).attach,
    if (.inl (borderMateP hm a) : OutIn L) = i then coordElt (lowPC a) else 0) +
    ∑ a ∈ (lowGPositions L t).attach,
      if (.inr (borderMateG hm a) : OutIn L) = i then coordElt (lowGC a) else 0

private theorem sum_push_mates {I J K A : Type*} [Fintype I] [DecidableEq I] [CommRing K] [CommRing A]
    (S : Finset J) (R : K →+* A) (m : J → I) (x : J → K) (F : I → A) :
    ∑ i, R (∑ a ∈ S, if m a = i then x a else 0) * F i = ∑ a ∈ S, R (x a) * F (m a) := by
  classical
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (m a)]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi), map_zero, zero_mul]
  · simp

/-- The low-mate contraction in any extension, including constant power series. -/
theorem borderLow_contract {A : Type*} [CommRing A]
    (hm : FineMates L s t) (R : CoordField (FineCoords L) →+* A) (F : OutIn L → A) :
    ∑ i, R (borderLow hm i) * F i =
      (∑ a ∈ ((lowPPositions L).erase s).attach,
        R (coordElt (lowPC a)) * F (.inl (borderMateP hm a))) +
      ∑ a ∈ (lowGPositions L t).attach,
        R (coordElt (lowGC a)) * F (.inr (borderMateG hm a)) := by
  classical
  unfold borderLow
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  rw [sum_push_mates, sum_push_mates]

set_option maxHeartbeats 1200000 in
/-- The native compiler read at the target whose next-period mate is the normalized unit.
All records here precede the substitution of the moving returned clock. -/
theorem fine_ordinary_border_isolation {k : ℕ} (B D : Fin k → ℤ)
    (hl : WholeLists L s B D) (hBi : Function.Injective B) (hbs : ∀ b, B b ≠ s)
    (hδ : 0 < L.δ) (hδr : L.δ < (L.μ.period.toNat : ℤ)) (hδv : L.δ ≤ L.μ.width)
    (hs : s ∈ lowPPositions L) (hm : FineMates L s t) :
    let h := alphabet (fineH L t)
    let r := L.μ.period.toNat
    let τ : ℕ := if (s : ℤ) < L.δ then 1 else 0
    let β : ℤ := (s : ℤ) - L.δ + τ * r
    let F (i : OutIn L) := kindF (inKind L i) h r s L.δ B D (inPos L i)
    let R := coordElt (clockCoord L s)
    thetaSeries h r s B D (r + (t : ℤ) - L.δ) =
      -(∑ i, (PowerSeries.X * PowerSeries.C (coordElt (inFine L i)) +
        PowerSeries.C (borderLow hm i)) * F i) -
      PowerSeries.C R * PowerSeries.X ^ (1 - τ) * rowRecordAt h r s B D β := by
  classical
  intro h r τ β F R
  have hr : 0 < r := by omega
  have ha : 0 ≤ (r : ℤ) - L.δ := by omega
  let weightP : ℕ → PowerSeries (CoordField (FineCoords L)) := fun i =>
    lambdaSeries h r s B D ((i : ℤ) + ((r : ℤ) - L.δ))
  let θ : ℕ → PowerSeries (CoordField (FineCoords L)) := fun i =>
    thetaSeries h r s B D ((i : ℤ) + ((r : ℤ) - L.δ))
  have he := border_weighted_compiler (fineNeutralP L) (fineBaseG L t)
    (coeff_zero_fineBaseG_ne_zero L t) r hr s ((r : ℤ) - L.δ) B D ha (by positivity)
    hl.hs hl.hB0 hl.hB hBi hbs
  rw [chartAlphabet_eq_alphabet] at he
  change borderWeight θ (fineBaseG L t) + borderWeight weightP (fineNeutralP L) = 0 at he
  have hPolyP : fineNeutralP L = Polynomial.monomial s R +
      (∑ a ∈ ((lowPPositions L).erase s).attach, Polynomial.monomial a (coordElt (lowPC a))) +
      ∑ p : OutsideP L.μ.E L.μ.width, Polynomial.monomial p.val.toNat (coordElt (outPC p)) := by
    unfold fineNeutralP
    simp only [C_mul_X_pow_eq_monomial]
    let m (a : ℕ) := Polynomial.monomial a (coordElt (lowPC (L := L) a))
    let out := ∑ p : OutsideP L.μ.E L.μ.width, Polynomial.monomial p.val.toNat (coordElt (outPC p))
    change (∑ a ∈ lowPPositions L, m a) + out =
      m s + (∑ a ∈ ((lowPPositions L).erase s).attach, m a.val) + out
    rw [Finset.sum_attach, Finset.add_sum_erase _ _ hs]
  have hPolyG : fineBaseG L t = Polynomial.monomial t 1 +
      (∑ a ∈ (lowGPositions L t).attach, Polynomial.monomial a (coordElt (lowGC a))) +
      ∑ g : OutsideG L.μ.E L.μ.width, Polynomial.monomial g.val.toNat (coordElt (outGC g)) := by
    unfold fineBaseG
    simp only [C_mul_X_pow_eq_monomial]
    rw [show (Polynomial.X : (CoordField (FineCoords L))[X]) ^ t =
      Polynomial.monomial t 1 from Polynomial.X_pow_eq_monomial t]
    let m (a : ℕ) := Polynomial.monomial a (coordElt (lowGC (L := L) a))
    let out := ∑ g : OutsideG L.μ.E L.μ.width, Polynomial.monomial g.val.toNat (coordElt (outGC g))
    change Polynomial.monomial t 1 + (∑ a ∈ lowGPositions L t, m a) + out =
      Polynomial.monomial t 1 + (∑ a ∈ (lowGPositions L t).attach, m a.val) + out
    rw [Finset.sum_attach]
  rw [hPolyP, hPolyG] at he
  simp only [map_add, map_sum, borderWeight_monomial, map_one, one_mul] at he
  have hPlo (a : BorderLowP L s) : weightP a = F (.inl (borderMateP hm a)) := by
    change lambdaSeries h r s B D _ =
      lambdaSeries h r s B D (((borderMateP hm a).val.toNat : ℤ) - L.δ)
    rw [borderMateP_pos]
    congr 1
    push_cast
    ring
  have hGlo (a : BorderLowG L t) : θ a = F (.inr (borderMateG hm a)) := by
    change thetaSeries h r s B D _ =
      thetaSeries h r s B D (((borderMateG hm a).val.toNat : ℤ) - L.δ)
    rw [borderMateG_pos]
    congr 1
    push_cast
    ring
  have hPout (p : OutsideP L.μ.E L.μ.width) : weightP p.val.toNat = PowerSeries.X * F (.inl p) := by
    have hp := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
    change lambdaSeries h r s B D _ = PowerSeries.X * lambdaSeries h r s B D _
    rw [show (p.val.toNat : ℤ) + ((r : ℤ) - L.δ) = r + ((p.val.toNat : ℤ) - L.δ) by ring]
    exact lambdaSeries_period_shift h r hr s _ B D (by omega)
  have hGout (g : OutsideG L.μ.E L.μ.width) : θ g.val.toNat = PowerSeries.X * F (.inr g) := by
    have hg : (L.μ.width : ℤ) < g.val := outsidePosG_gt L g
    change thetaSeries h r s B D _ = PowerSeries.X * thetaSeries h r s B D _
    rw [show (g.val.toNat : ℤ) + ((r : ℤ) - L.δ) = r + ((g.val.toNat : ℤ) - L.δ) by ring]
    exact thetaSeries_period_shift h (fun _ hk => alphabet_neg _ hk) r s _ B D hl.hs hl.hB (by omega)
  have hret : weightP s = PowerSeries.X ^ (1 - τ) * rowRecordAt h r s B D β := by
    obtain ⟨hb₀, hbr, hbe⟩ := rowBeta_range (r := r) (s := (s : ℤ)) (δ := L.δ)
      (by positivity) hl.hs hδ hδr
    have hβ' : β = (s : ℤ) - L.δ + (if (s : ℤ) < L.δ then 1 else 0) * r := by
      dsimp [β, τ]
      split_ifs <;> push_cast <;> omega
    rw [← hβ'] at hb₀ hbr hbe
    have hβ : (s : ℤ) + ((r : ℤ) - L.δ) = β + (↑(1 - τ) : ℤ) * r := by
      dsimp [β, τ]
      split_ifs <;> norm_num <;> ring
    change lambdaSeries h r s B D ((s : ℤ) + ((r : ℤ) - L.δ)) = _
    rw [hβ, lambdaSeries_add_mul h r hr s B D hb₀ hbr, lambdaBase, ite_eq_right hbe]
  have hout : (∑ p : OutsideP L.μ.E L.μ.width, PowerSeries.C (coordElt (outPC p)) * weightP p.val.toNat) +
      (∑ g : OutsideG L.μ.E L.μ.width, PowerSeries.C (coordElt (outGC g)) * θ g.val.toNat) =
      ∑ i : OutIn L, (PowerSeries.X * PowerSeries.C (coordElt (inFine L i))) * F i := by
    rw [Fintype.sum_sum_type]
    have hp : (∑ p : OutsideP L.μ.E L.μ.width,
        PowerSeries.C (coordElt (outPC p)) * weightP p.val.toNat) =
        ∑ p : OutsideP L.μ.E L.μ.width, (PowerSeries.X * PowerSeries.C (coordElt (outPC p))) * F (.inl p) :=
      Finset.sum_congr rfl fun p _ => by rw [hPout]; ring
    have hg : (∑ g : OutsideG L.μ.E L.μ.width,
        PowerSeries.C (coordElt (outGC g)) * θ g.val.toNat) =
        ∑ g : OutsideG L.μ.E L.μ.width, (PowerSeries.X * PowerSeries.C (coordElt (outGC g))) * F (.inr g) :=
      Finset.sum_congr rfl fun g _ => by rw [hGout]; ring
    rw [hp, hg]
    rfl
  have hlo := borderLow_contract hm PowerSeries.C F
  simp only [hPlo, hGlo, hret] at he
  rw [show (r : ℤ) + t - L.δ = (t : ℤ) + ((r : ℤ) - L.δ) by ring]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← hout, hlo]
  change θ t = _
  linear_combination he

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial PowerSeries

variable {L : LandingData} {s t : ℕ}

noncomputable def borderE (L : LandingData) (s : ℕ) : OutIn L → CoordField (FineCoords L)
  | .inl p => if (p.val.toNat : ℤ) = L.δ + s then 1 else 0
  | .inr _ => 0

noncomputable def borderD (L : LandingData) (z : ℤ) : OutIn L → CoordField (FineCoords L)
  | .inl _ => 0
  | .inr g => if (g.val.toNat : ℤ) = z then 1 else 0

private theorem alphabet_poly_add {K : Type*} [CommRing K] (P Q : K[X]) (z : ℤ) :
    alphabet ((P + Q : K[X]) : PowerSeries K) z =
      alphabet (P : PowerSeries K) z + alphabet (Q : PowerSeries K) z := by
  unfold alphabet
  split_ifs <;> simp

private theorem alphabet_poly_sum {K I : Type*} [CommRing K] (S : Finset I) (P : I → K[X]) (z : ℤ) :
    alphabet ((∑ i ∈ S, P i : K[X]) : PowerSeries K) z =
      ∑ i ∈ S, alphabet (P i : PowerSeries K) z := by
  unfold alphabet
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

private theorem alphabet_poly_C_mul_X_pow {K : Type*} [CommRing K] (c : K) (j : ℕ) (z : ℤ) :
    alphabet ((Polynomial.C c * Polynomial.X ^ j : K[X]) : PowerSeries K) z =
      if (j : ℤ) = z then c else 0 := by
  unfold alphabet
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, Polynomial.coeff_coe, Polynomial.coeff_C_mul_X_pow]
    by_cases he : (j : ℤ) = z
    · rw [ite_eq_left he, he.symm, Int.toNat_natCast, ite_eq_left rfl]
    · rw [ite_eq_right he, ite_eq_right (by omega : z.toNat ≠ j)]
  · rw [ite_eq_right hz, ite_eq_right (by omega : (j : ℤ) ≠ z)]

private theorem alphabet_poly_X_pow {K : Type*} [CommRing K] (j : ℕ) (z : ℤ) :
    alphabet (((Polynomial.X : K[X]) ^ j : K[X]) : PowerSeries K) z =
      if (j : ℤ) = z then (1 : K) else 0 := by
  simpa using alphabet_poly_C_mul_X_pow (1 : K) j z

/-- The genuine outside and low-mate numerator terms read the two consecutive border slots. -/
theorem border_e_contractions (hm : FineMates L s t)
    (_hδ : 0 < L.δ) (hrδ : L.δ < (L.μ.period.toNat : ℤ)) (hsv : s ≤ L.μ.width)
    (he : (L.μ.width : ℤ) < L.δ + s) (hs : s ∈ lowPPositions L) :
    (∑ i, borderLow hm i * borderE L s i) =
        alphabet (fineNeutralP L : PowerSeries _) (L.δ + s - L.μ.period.toNat) ∧
      (∑ i, coordElt (inFine L i) * borderE L s i) = alphabet (fineNeutralP L : PowerSeries _) (L.δ + s) := by
  classical
  let v : ℤ := L.μ.width
  let r : ℤ := L.μ.period.toNat
  let z : ℤ := L.δ + s
  have hlo (a : ℕ) (ha : a ∈ lowPPositions L) : (a : ℤ) ≤ v := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    dsimp [v]; omega
  have hout (p : OutsideP L.μ.E L.μ.width) : v < (p.val.toNat : ℤ) := by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1
    dsimp [v]; omega
  have hcoef (b : ℤ) : alphabet (fineNeutralP L : PowerSeries _) b =
      (∑ a ∈ lowPPositions L, if (a : ℤ) = b then coordElt (lowPC a) else 0) +
      ∑ p : OutsideP L.μ.E L.μ.width, if (p.val.toNat : ℤ) = b then coordElt (outPC p) else 0 := by
    unfold fineNeutralP
    simp only [alphabet_poly_add, alphabet_poly_sum, alphabet_poly_C_mul_X_pow, lowPC, outPC]
  constructor
  · have hc := borderLow_contract hm (RingHom.id (CoordField (FineCoords L))) (borderE L s)
    simp only [RingHom.id_apply, borderE, mul_zero, Finset.sum_const_zero, add_zero] at hc
    simp only [borderE]
    rw [hc, hcoef]
    change _ = (∑ a ∈ lowPPositions L, if (a : ℤ) = z - r then coordElt (lowPC a) else 0) +
      ∑ p : OutsideP L.μ.E L.μ.width, if (p.val.toNat : ℤ) = z - r then coordElt (outPC p) else 0
    have hz : (∑ p : OutsideP L.μ.E L.μ.width,
        if (p.val.toNat : ℤ) = z - r then coordElt (outPC p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => ite_eq_right (show (p.val.toNat : ℤ) ≠ z - r by
        have := hout p; dsimp [v, z, r] at *; omega)
    rw [hz, add_zero]
    rw [← Finset.add_sum_erase _ _ hs,
      ite_eq_right (show (s : ℤ) ≠ z - r by dsimp [z, r]; omega), zero_add]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [borderMateP_pos]
    have hiff : ((L.μ.period.toNat + (a : ℕ) : ℕ) : ℤ) = z ↔ (a : ℤ) = z - r := by
      push_cast; dsimp [r]; omega
    by_cases ha : (a : ℤ) = z - r
    · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha), mul_one]
    · rw [ite_eq_right ha, ite_eq_right (fun hh => ha (hiff.mp hh)), mul_zero]
  · rw [hcoef, Fintype.sum_sum_type]
    change _ = (∑ a ∈ lowPPositions L, if (a : ℤ) = z then coordElt (lowPC a) else 0) + _
    have hz : (∑ a ∈ lowPPositions L,
        if (a : ℤ) = z then coordElt (lowPC (L := L) a) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => ite_eq_right (show (a : ℤ) ≠ z by
        have := hlo a ha; dsimp [v, z] at *; omega)
    rw [hz, zero_add]
    simp only [borderE, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun p _ => by
      change coordElt (outPC p) * (if (p.val.toNat : ℤ) = z then 1 else 0) = _
      split_ifs <;> simp

/-- The two denominator terms are the true low and outside monomials, including a genuine
low zero when the carry meets it. The fixed denominator unit contributes to neither slot. -/
theorem border_d_contractions (hm : FineMates L s t)
    (hδ : 0 < L.δ) (hrδ : L.δ < (L.μ.period.toNat : ℤ)) (htv : t ≤ L.μ.width) :
    (∑ i, borderLow hm i * borderD L (L.δ + t) i) =
        fineGz L t (L.δ + t - L.μ.period.toNat) ∧
      (∑ i, coordElt (inFine L i) * borderD L (L.δ + t) i) +
        (∑ i, borderLow hm i * borderD L (L.μ.period.toNat + L.δ + t) i) =
          fineGz L t (L.δ + t) := by
  classical
  let v : ℤ := L.μ.width
  let r : ℤ := L.μ.period.toNat
  let z : ℤ := L.δ + t
  have hout (g : OutsideG L.μ.E L.μ.width) : v < (g.val.toNat : ℤ) := by
    have : (L.μ.width : ℤ) < g.val := outsidePosG_gt L g
    dsimp [v]; omega
  have hcoef (b : ℤ) : fineGz L t b =
      ((if (t : ℤ) = b then 1 else 0) +
        ∑ a ∈ lowGPositions L t, if (a : ℤ) = b then coordElt (lowGC a) else 0) +
      ∑ g : OutsideG L.μ.E L.μ.width, if (g.val.toNat : ℤ) = b then coordElt (outGC g) else 0 := by
    have he : fineGz L t b = alphabet (↑(fineBaseG L t) : PowerSeries (CoordField (FineCoords L))) b := by
      unfold fineGz alphabet
      rw [Polynomial.coeff_coe]
    rw [he]
    unfold fineBaseG
    simp only [alphabet_poly_add, alphabet_poly_sum, alphabet_poly_C_mul_X_pow, alphabet_poly_X_pow,
      lowGC, outGC]
  have hl (b : ℤ) : (∑ i, borderLow hm i * borderD L b i) =
      ∑ a ∈ lowGPositions L t, if (a : ℤ) = b - r then coordElt (lowGC a) else 0 := by
    have hc := borderLow_contract hm (RingHom.id (CoordField (FineCoords L))) (borderD L b)
    simp only [RingHom.id_apply, borderD, mul_zero, Finset.sum_const_zero, zero_add] at hc
    simp only [borderD]
    rw [hc]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [borderMateG_pos]
    have hiff : ((L.μ.period.toNat + (a : ℕ) : ℕ) : ℤ) = b ↔ (a : ℤ) = b - r := by
      push_cast; dsimp [r]; omega
    by_cases he : (a : ℤ) = b - r
    · rw [ite_eq_left he, ite_eq_left (hiff.mpr he), mul_one]
    · rw [ite_eq_right he, ite_eq_right (fun hh => he (hiff.mp hh)), mul_zero]
  have hx : (∑ i, coordElt (inFine L i) * borderD L z i) =
      ∑ g : OutsideG L.μ.E L.μ.width, if (g.val.toNat : ℤ) = z then coordElt (outGC g) else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [borderD, mul_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun g _ => by
      change coordElt (outGC g) * (if (g.val.toNat : ℤ) = z then 1 else 0) = _
      split_ifs <;> simp
  constructor
  · change (∑ i, borderLow hm i * borderD L z i) = fineGz L t (z - r)
    rw [hl, hcoef, ite_eq_right (show (t : ℤ) ≠ z - r by dsimp [z, r]; omega), zero_add]
    have hz : (∑ g : OutsideG L.μ.E L.μ.width,
        if (g.val.toNat : ℤ) = z - r then coordElt (outGC g) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right (show (g.val.toNat : ℤ) ≠ z - r by
        have := hout g; dsimp [v, z, r] at *; omega)
    rw [hz, add_zero]
  · rw [show (L.μ.period.toNat : ℤ) + L.δ + t = r + z by dsimp [r, z]; ring]
    change (∑ i, coordElt (inFine L i) * borderD L z i) +
      (∑ i, borderLow hm i * borderD L (r + z) i) = fineGz L t z
    rw [hx, hl, show r + z - r = z by ring, hcoef,
      ite_eq_right (show (t : ℤ) ≠ z by dsimp [z]; omega), zero_add, add_comm]

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints PowerSeries

noncomputable local instance (priority := 2000) borderAlg {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

/-- Both affine orders, with the actual three intercept vectors. -/
theorem ordinary_border_affine (bd : OrdLandingBundle L s t) (nl : NatListFacts L s t)
    (hs : 1 ≤ s) (ht : t ≤ L.μ.width)
    (hp : (L.μ.width : ℤ) < L.δ + s) [Nonempty (OutsideG L.μ.E L.μ.width)]
    (hf₂ : let B := listOf (landingRows L) (landingRows L).card
           let D := listOf (landingColsOrd L t) (landingRows L).card
           ∀ i j, partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ B D 2 i) = 0) :
    let B := listOf (landingRows L) (landingRows L).card
    let D := listOf (landingColsOrd L t) (landingRows L).card
    let r := L.μ.period.toNat
    let A := fineA t r s L.δ B D
    let R := coordElt (clockCoord L s)
    (∀ i, fineF L t r s L.δ B D 0 i = (∑ j, A i j * borderLow bd.mates j) -
       borderE L s i + R * borderD L (L.δ + t) i) ∧
    (∀ i, fineF L t r s L.δ B D 1 i = (∑ j, A i j * coordElt (inFine L j)) +
       R * borderD L (r + L.δ + t) i) := by
  classical
  intro B D r A R
  have := outsideP_nonempty bd.mates hs
  let mp (a : ℕ) : OutsideP L.μ.E L.μ.width :=
    if ha : a ∈ (lowPPositions L).erase s then borderMateP bd.mates ⟨a, ha⟩ else Classical.arbitrary _
  let mg (a : ℕ) : OutsideG L.μ.E L.μ.width :=
    if ha : a ∈ lowGPositions L t then borderMateG bd.mates ⟨a, ha⟩ else Classical.arbitrary _
  have hmp (a : ℕ) (ha : a ∈ (lowPPositions L).erase s) : (mp a).val.toNat = r + a := by
    unfold mp; rw [dite_eq_left ha]; exact borderMateP_pos bd.mates ⟨a, ha⟩
  have hmg (a : ℕ) (ha : a ∈ lowGPositions L t) : (mg a).val.toNat = r + a := by
    unfold mg; rw [dite_eq_left ha]; exact borderMateG_pos bd.mates ⟨a, ha⟩
  have hlin (i : OutIn L) : (∑ j, A i j * borderLow bd.mates j) = lowLin L s t L.δ B D mp mg i := by
    have key := borderLow_contract bd.mates (RingHom.id (CoordField (FineCoords L))) (A i)
    simp only [RingHom.id_apply] at key
    simp_rw [mul_comm (A i _)]
    rw [key]
    unfold lowLin
    congr 1
    · conv_rhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun (a : BorderLowP L s) _ => ?_
      change coordElt (lowPC a) * A i (.inl (borderMateP bd.mates a)) =
        A i (.inl (mp a)) * coordElt (lowPC a)
      have hm : mp a = borderMateP bd.mates a := by simp only [mp, dite_eq_left a.2]
      rw [hm, mul_comm]
    · conv_rhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun (a : BorderLowG L t) _ => ?_
      change coordElt (lowGC a) * A i (.inr (borderMateG bd.mates a)) =
        A i (.inr (mg a)) * coordElt (lowGC a)
      have hm : mg a = borderMateG bd.mates a := by simp only [mg, dite_eq_left a.2]
      rw [hm, mul_comm]
  have hA₁ : ∀ i j k, partialField (inFine L k) (A i j) = 0 := fun i j k => bd.fb.hess i j k
  have hBX : ∀ b, B b ∈ betaX L.μ.E := fun b => by
    change listOf (landingRows L) (landingRows L).card b ∈ betaX L.μ.E
    rw [← nl.hB b]
    exact (ordinary_pin_list_hyps nl).1 b
  have hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < (r : ℤ) → y ≠ t → ∃ c, D c = y := by
    intro y hy h0 hr hne
    obtain ⟨c, hc⟩ := (ordinary_pin_list_hyps nl).2 y hy h0 hr hne
    exact ⟨c, by change listOf (landingColsOrd L t) (landingRows L).card c = y; rwa [← nl.hC c]⟩
  constructor
  · intro i
    rw [hlin]
    rcases i with p | g
    · obtain ⟨q, hq, hz⟩ := fineF_zero_inl_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hf₂ hA₁
        bd.h0 mp mg hmp hmg p
      by_cases hp : (p.val.toNat : ℤ) = L.δ + s
      · obtain ⟨hl, hv⟩ := fineF_zero_inl_pin bd.lists bd.hD bd.hin mp mg hmp hmg p hp
        rw [hl, hv]
        simp [borderE, borderD, hp]
      · rw [hq, hz hp]
        simp only [borderE, borderD, ite_eq_right hp, Rat.cast_zero, sub_zero, mul_zero, add_zero]
        rfl
    · obtain ⟨q, hq, hz⟩ := fineF_zero_inr_decomp bd.lists bd.hD bd.hin bd.mates bd.hs hf₂ hA₁
        bd.h0 mp mg hmp hmg g
      by_cases hg : (g.val.toNat : ℤ) = L.δ + t
      · have hv := fineF_zero_inr_pin bd.hs ht B D bd.lists bd.hD hBX hCY g hg
        have hL : lowLin L s t L.δ B D mp mg (.inr g) = 0 := by
          unfold lowLin
          rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_add]
          · intro a ha
            have he := partialField_lowG_fineF_zero bd.lists bd.hD bd.hin ha (mg a) (hmg a ha) (.inr g)
            rw [hv, partialField_coordElt, ite_eq_right (by simp [lowGC, clockCoord])] at he
            rw [← he, zero_mul]
          · intro a ha
            have he := partialField_lowP_fineF_zero bd.lists bd.hD bd.hin (Finset.mem_erase.mp ha).2
              (mp a) (hmp a ha) (.inr g)
            rw [hv, partialField_coordElt, ite_eq_right (by
              have hn := (Finset.mem_erase.mp ha).1
              simpa [lowPC, clockCoord] using hn)] at he
            rw [← he, zero_mul]
        rw [hv, hL]
        simp [borderE, borderD, hg, R]
      · rw [hq, hz hg]
        simp only [borderE, borderD, ite_eq_right hg, Rat.cast_zero, sub_zero, zero_mul, mul_zero, add_zero]
        rfl
  · intro i
    have he : fineF L t r s L.δ B D 1 i = (∑ j, A i j * coordElt (inFine L j)) +
        fineB t r s L.δ B D i := by unfold fineB; ring
    rw [he]
    congr 1
    rcases i with p | g
    · have hpr := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).2
      have hr := (period_toNat_pos L).2
      have hN := (period_span L.legal).2
      rw [fineB_inl_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs hf₂ hA₁ bd.hb p (by
        dsimp [r]; omega)]
      simp [borderD]
    · by_cases hg : (g.val.toNat : ℤ) = r + L.δ + t
      · rw [fineB_inr_pin bd.hs ht B D bd.lists bd.hD hBX hCY g (by omega)]
        simp [borderD, hg, R]
      · rw [fineB_inr_eq_zero bd.lists bd.hD bd.hin bd.mates bd.hs hf₂ hA₁ bd.hb g (by omega)]
        simp only [borderD, ite_eq_right hg, mul_zero]

end SkewRibbonRecognition.Comparison
