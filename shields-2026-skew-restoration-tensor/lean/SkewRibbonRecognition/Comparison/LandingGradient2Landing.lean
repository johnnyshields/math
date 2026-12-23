-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient2Landing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient2Landing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient2Landing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Rot
import SkewRibbonRecognition.Comparison.LandingBaseline
import SkewRibbonRecognition.Completion.WholeRotation

/-!
# The baseline identity at a landing from the two orientations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline`: "after summing the two coarse orientations".

`BaselineHyp` is the list of hypotheses of `landing_full_baseline`, and `FullBaseline` its
conclusion on the full ranges `1 ≤ j ≤ M`, `0 ≤ k < M` (`landing_full_baseline_range`).  The second
orientation is the same statement for the half-turn landing `L.rotate`.  The two are combined
only where the half-turn landing carries the same returned coordinates and the same row record as
the landing: `RotTransport` is a ring homomorphism from the coordinate field of `L.rotate` to that
of `L` matching the returned coefficients, the returned phase coordinate and the row record.  Under
it `landing_baseline_J_of_rotSame` gives `∑_n T_n J_{M-n+1+τ} = 0`
(`BaselineJ`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing SkewRibbonRecognition.Endpoints

/-- The hypotheses of `landing_full_baseline`, at the data `(s, t, r, v, B₀, C₀, Q, β, τ)`. -/
structure BaselineHyp (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β τ : ℕ) where
  o : OriginalMark L
  hcurE : CurrentEq L
  hc : L.μ.case = .a
  hph : L.μ.HasPhases s t
  hr : (r : ℤ) = L.μ.period
  hv : (v : ℤ) = L.μ.width
  hBinj : Function.Injective B₀
  hCinj : Function.Injective C₀
  hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y
  hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y
  hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x
  hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y
  hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v
  hδ : 0 < L.δ
  hQ : (Q : ℤ) = L.Q
  hβ : β < r
  hQβ : Q + β = (L.M + τ) * r + s
  hsβ : s ≠ β

/-- The conclusion of `landing_full_baseline` on the full ranges `1 ≤ j ≤ M`, `0 ≤ k < M`. -/
def FullBaseline (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β τ : ℕ) : Prop :=
  ∑ j : Fin L.M, ∑ k : Fin L.M,
    evalOne (landingEv L s) (absAdj (cellProfile L.V).2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ) -
        absAdj (cellProfile L.V').2 ((j.val + 1 : ℕ) : ℤ) (k.val : ℤ)) *
      (-∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + k.val ∧ ℓ + k.val - (L.M + τ) ≤ j.val + 1 then
          PowerSeries.coeff (j.val + 1 - (ℓ + k.val - (L.M + τ)))
            (rowRecordAt (landingBaseAlphabet L s t) r s (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) (β : ℤ)) else 0)) = 0

section Range

theorem profile_flag_bounds {n : ℕ} (P : Profile n) (M : ℕ) (hM : P.xi 0 = M) :
    (∀ i, 1 ≤ P.xi i ∧ P.xi i ≤ M) ∧ ∀ c, 0 ≤ P.zeta c ∧ P.zeta c < M := by
  refine ⟨fun i => ⟨P.xi_pos i, hM ▸ P.xi_strictAnti.antitone (Fin.zero_le i)⟩, fun c => ?_⟩
  have h1 := P.zeta_nonneg c
  have h2 : P.xi c ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le c)
  have h3 := P.xi_sub_zeta c
  have h4 := P.r_pos c
  omega

theorem span_profile_xi (L : LandingData) : (cellProfile L.V).2.xi 0 = (L.M : ℤ) :=
  (span_eq_xi_zero L.connV).symm

theorem span_profile_xi' (L : LandingData) : (cellProfile L.V').2.xi 0 = (L.M : ℤ) := by
  rw [← span_eq_xi_zero L.connV', ← L.span_eq]
  rfl

/-- **`landing_full_baseline` on the full ranges.** -/
theorem landing_full_baseline_range (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (H : BaselineHyp L s t r v B₀ C₀ Q β τ) :
    FullBaseline L s t r B₀ C₀ β τ := by
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have := landing_full_baseline (L := L) H.o H.hcurE H.hc H.hph H.hr H.hv B₀ C₀ H.hBinj H.hCinj
    H.hρ H.hκ H.hBset H.hCset H.hlo H.hδ Q H.hQ β τ H.hβ H.hQβ H.hsβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by omega)
    (fun j => by have := j.2; omega) (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile L.V).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile L.V).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile L.V').2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile L.V').2.zeta i).toNat, by omega⟩, by simp; omega⟩)
  simpa [FullBaseline] using this

end Range

section Transport

variable {F F' : Type*} [CommRing F] [CommRing F']

theorem orientationSum_map (φ : F' →+* F) (a : ℕ → ℕ → F') (R T : ℕ → F') (M τ : ℕ) (rot : Bool) :
    φ (orientationSum a R T M τ rot) =
      orientationSum (fun j k => φ (a j k)) (fun l => φ (R l)) (fun n => φ (T n)) M τ rot := by
  unfold orientationSum
  simp only [map_sum, map_mul, apply_ite φ, map_zero]

/-- `evalOne` at the returned coordinates reads the coherent letter `ℓ ≥ 1` as `R_ℓ`. -/
theorem evalOne_coherentLetter_landing (L : LandingData) (s : ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    evalOne (landingEv L s) (coherentLetter (ℓ : ℤ)) = landingR L ℓ := by
  have hd0 : ¬ ((ℓ : ℤ) < 0) := by omega
  have hd1 : ¬ ((ℓ : ℤ) = 0) := by omega
  simp only [coherentLetter, hd0, hd1, dite_false, map_mul, evalOne_X, evalOne_C, one_mul]
  exact landingEv_x L s ⟨ℓ, hℓ⟩

end Transport

set_option maxHeartbeats 1000000 in
-- the coordinate fields of the two landings are elaborated side by side
/-- The half-turn landing carries the same returned coordinates and the same row record: a ring
homomorphism from the coordinate field of `L.rotate` to that of `L` matching the returned phase
coordinate `ρ = P'_s`, the returned coefficients `R_ℓ` (`ℓ ≥ 1`) and the coefficients of the row
record `T = L_β`. -/
structure RotTransport (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (β : ℕ) where
  φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L)
  rho : φ (landingX L.rotate (.inr (.inr (.inl (.inl s))))) =
    landingX L (.inr (.inr (.inl (.inl s))))
  ret : ∀ ℓ : ℕ, 1 ≤ ℓ → φ (landingR L.rotate ℓ) = landingR L ℓ
  record : ∀ n : ℕ, φ (PowerSeries.coeff n (rowRecordAt (landingBaseAlphabet L.rotate s t) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))) =
    PowerSeries.coeff n (rowRecordAt (landingBaseAlphabet L s t) r s
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))

theorem RotTransport.evalOne_comp {L : LandingData} {s t r : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {β : ℕ} (tr : RotTransport L s t r B₀ C₀ β) (x : GradedRing) :
    tr.φ (evalOne (landingEv L.rotate s) x) = evalOne (landingEv L s) x := by
  have h1 : tr.φ.comp (landingEv L.rotate s) = landingEv L s := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun o => ?_)
    · exact congrArg (fun f => f q) (RingHom.ext_rat (tr.φ.comp ((landingEv L.rotate s).comp
        MvPolynomial.C)) ((landingEv L s).comp MvPolynomial.C))
    · rcases o with _ | ℓ
      · simp only [RingHom.comp_apply, landingEv_rho]
        exact tr.rho
      · simp only [RingHom.comp_apply, landingEv_x]
        exact tr.ret ℓ ℓ.pos
  have h2 : tr.φ.comp (evalOne (landingEv L.rotate s)) = evalOne (landingEv L s) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp only [RingHom.comp_apply, evalOne_C]
      exact congrArg (fun f => f q) h1
    · simp only [RingHom.comp_apply, evalOne_X, map_one]
  exact congrArg (fun f => f x) h2

section Final

/-- The record of the row `β` of the whole alphabet of the landing. -/
noncomputable def landingRecord (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (β : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  PowerSeries.coeff n (rowRecordAt (landingBaseAlphabet L s t) r s
    (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))

/-- The difference array of the two coarse factors of a landing at the returned coordinates. -/
noncomputable def landingArray (L : LandingData) (s : ℕ) (j k : ℕ) : CoordField (LandingCoords L) :=
  evalOne (landingEv L s) (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
    absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))

theorem fullBaseline_orientation (L : LandingData) {s t r : ℕ} {k' : ℕ} {B₀ C₀ : Fin k' → ℕ}
    {β τ : ℕ} (h : FullBaseline L s t r B₀ C₀ β τ) :
    orientationSum (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ false
      = 0 := by
  refine orientationSum_false_of_indexed (m := Fin L.M) (landingArray L s) (landingR L)
    (landingRecord L s t r B₀ C₀ β) L.M τ (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun a b h => Fin.ext h)
    (fun j => ⟨by omega, by have := j.2; omega⟩)
    (fun k => k.2) (fun j h1 h2 => ⟨⟨j - 1, by omega⟩, by simp; omega⟩)
    (fun k hk => ⟨⟨k, hk⟩, rfl⟩) ?_
  exact h

theorem orientationSum_congr_R {K : Type*} [CommRing K] (a : ℕ → ℕ → K) (R R' T : ℕ → K)
    (M τ : ℕ) (rot : Bool) (h : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ M → R ℓ = R' ℓ) :
    orientationSum a R T M τ rot = orientationSum a R' T M τ rot := by
  unfold orientationSum
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [h ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2]

theorem absAdj_cellProfile_rotate {D : Diagram} (hD : IsConnectedSkew D) (j k : ℤ) :
    absAdj (cellProfile (SkewGluing.rotate D)).2 j k = absAdj (cellProfile D).2.rotate j k := by
  rw [cellProfile_rotate hD]

/-- The data under which the two orientations of the baseline can be summed: the baseline
hypotheses at the landing and at the half-turn landing, with the same data `(s, t, r, v, B₀, C₀,
Q, β, τ)`, and the transport of the returned coordinates and the row record. -/
structure RotSameData (L : LandingData) (s t r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β τ : ℕ) where
  H : BaselineHyp L s t r v B₀ C₀ Q β τ
  Hrot : BaselineHyp L.rotate s t r v B₀ C₀ Q β τ
  tr : RotTransport L s t r B₀ C₀ β

/-- **`ph:ordinary-baseline`, for a landing whose half-turn has the same data.**  The two coarse
orientations of the whole comparison sum to `∑_n T_n J_{M-n+1+τ} = 0`. -/
theorem landing_baseline_J_of_rotSame (L : LandingData) {s t r v : ℕ} {k' : ℕ}
    {B₀ C₀ : Fin k' → ℕ} {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ) (hτ : τ ≤ 1) :
    BaselineJ (landingArray L s) (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ := by
  have E1 := fullBaseline_orientation L (landing_full_baseline_range L D.H)
  have E1r := fullBaseline_orientation L.rotate (landing_full_baseline_range L.rotate D.Hrot)
  have hMr : L.rotate.M = L.M := span_rotate
  have hV := L.connV
  have hV' := L.connV'
  have E2 := congrArg D.tr.φ E1r
  rw [orientationSum_map, map_zero] at E2
  have E3 : orientationSum (fun j k : ℕ => evalOne (landingEv L s)
      (absAdj (cellProfile L.V).2.rotate (j : ℤ) k - absAdj (cellProfile L.V').2.rotate (j : ℤ) k))
      (landingR L) (landingRecord L s t r B₀ C₀ β) L.M τ false = 0 := by
    rw [← E2, hMr]
    rw [orientationSum_congr_R _ (landingR L) (fun l => D.tr.φ (landingR L.rotate l)) _ _ _ _
      (fun ℓ h1 _ => (D.tr.ret ℓ h1).symm)]
    congr 1
    · funext j k
      rw [← D.tr.evalOne_comp]
      unfold landingArray
      change _ = D.tr.φ (evalOne (landingEv L.rotate s)
        (absAdj (cellProfile (SkewGluing.rotate L.V)).2 (j : ℤ) k -
          absAdj (cellProfile (SkewGluing.rotate L.V')).2 (j : ℤ) k))
      rw [absAdj_cellProfile_rotate hV, absAdj_cellProfile_rotate hV']
    · funext n
      exact (D.tr.record n).symm
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  exact baselineJ_of_rotation (cellProfile L.V).2 (cellProfile L.V').2 hs L.M τ hτ
    (span_profile_xi L) (span_profile_xi' L) (evalOne (landingEv L s)) (landingR L)
    (landingRecord L s t r B₀ C₀ β) (fun ℓ hℓ => evalOne_coherentLetter_landing L s ℓ hℓ) E1 E3

end Final

end SkewRibbonRecognition.Comparison
