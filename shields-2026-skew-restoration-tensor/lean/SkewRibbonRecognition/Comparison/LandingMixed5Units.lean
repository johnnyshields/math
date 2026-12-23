-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed5Units.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed5Units.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed5Units.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinaryPoint
import SkewRibbonRecognition.Comparison.LandingMixed3Fine
import SkewRibbonRecognition.Comparison.LandingMixed4Lists

/-!
# The fixed determinants of the grade-zero mixed chart are units

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`ph:source-chart`, `ph:mixed-baseline-det`): "Both factors are nonzero weak
skew determinants", at a mixed (d) finer on the grade-zero chart `mixedNeutralH`.

The native columns `(Y_J ∩ [0, r)) \ {t}` of a mixed finer are the square baseline columns
`C₀ ∪ {s}` (`landingColsMix_eq`), so the rows `X_J ∩ (0, r)` and these columns are interlaced
(`native_counts`), and so are their parts at most the width.  The point of the chart with the
letters of `Λ` below `r` (`ordinary_point`) does not depend on the case, so the determinant of any
interlaced listing at the letters of `mixedNeutralH` is nonzero (`mixed_neutral_jt_det_ne_zero`),
and the constant fixed block and the actual fixed matrix have unit determinants
(`mixed_fixed_units`, `mixed_landing_units` on the native lists).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Polynomial
open scoped Matrix

section MixedUnits

variable {L : LandingData}

/-- **An interlaced Jacobi–Trudi determinant of the grade-zero letters is nonzero.**  The letters of
`mixedNeutralH`, read on any listing `ρ` of rows below `r` and `κ` of nonnegative
columns whose value sets are interlaced, have a nonzero Jacobi–Trudi determinant: specialized at
`ordinary_point` they are the letters of `Λ`, where the determinant is a nonzero skew Schur
function. -/
theorem mixed_neutral_jt_det_ne_zero {r : ℕ} (hr : (r : ℤ) = L.μ.period) {t : ℕ}
    (ht : (t : ℤ) ∈ betaY L.μ.E) (htv : t ≤ L.μ.width)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ κ : ι → ℤ) (hρr : ∀ i, ρ i < r)
    (hκ0 : ∀ j, 0 ≤ κ j) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
    {R C : Finset ℤ} (hρ : ∀ y, y ∈ R ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ C ↔ ∃ j, κ j = y)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    (Matrix.of fun i j => alphabet (mixedNeutralH L t) (ρ i - κ j)).det ≠ 0 := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := ordinary_point hr ht htv
  set P := MvPolynomial (LandingCoords L) ℚ
  set GX : P[X] := baseGPoly L (fun i => MvPolynomial.X i) t
  set PX : P[X] := neutralPoly L (fun i => MvPolynomial.X i)
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (baseGPoly L c t).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_baseGPoly, hevX]
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hevu, h, map_zero])
  set Rr := Localization.Away u
  have hinjP : Function.Injective (algebraMap P Rr) :=
    IsLocalization.injective Rr (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have hiP : Function.Injective (algebraMap P (CoordField (LandingCoords L))) :=
    IsFractionRing.injective P _
  have huK : IsUnit (algebraMap P (CoordField (LandingCoords L)) u) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hu0)
  have huΛ : IsUnit (ev u) := isUnit_iff_ne_zero.mpr (by rw [hevu]; exact hc0)
  set f : Rr →+* CoordField (LandingCoords L) := IsLocalization.Away.lift u huK
  set φ : Rr →+* FractionRing Lambda := IsLocalization.Away.lift u huΛ
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ (hinjP h), fun h => congrArg _ (hiP h)⟩
  have hfP : ∀ a : P, f (algebraMap P Rr a) = algebraMap P _ a := IsLocalization.Away.lift_eq u huK
  have hφP : ∀ a : P, φ (algebraMap P Rr a) = ev a := IsLocalization.Away.lift_eq u huΛ
  set U : Rrˣ := (IsLocalization.Away.algebraMap_isUnit (S := Rr) u).unit
  have hGR : (GX.map (algebraMap P Rr)).coeff 0 = (U : Rr) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → Rr := polyLetter (PX.map (algebraMap P Rr)) (GX.map (algebraMap P Rr)) U
  have hX : ((algebraMap P (CoordField (LandingCoords L))) ∘ fun i => (MvPolynomial.X i : P)) =
      landingX L := by
    funext i; rfl
  have hfR : ∀ n, f (hR n) = alphabet (mixedNeutralH L t) n := by
    intro n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P Rr) = algebraMap P (CoordField (LandingCoords L)) :=
      RingHom.ext hfP
    rw [e1, map_neutralPoly, map_baseGPoly, hX, ← landingNeutralP_eq]
    unfold alphabet mixedNeutralH
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rfl
    · omega
  have hφ : ∀ n : ℤ, n < r → φ (hR n) = hΛ n := by
    intro n hn
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : φ.comp (algebraMap P Rr) = ev := RingHom.ext hφP
    rw [e1, map_neutralPoly, map_baseGPoly, hevX]
    split_ifs with h
    · rw [hΛ_of_neg h]
    · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]
  set MR : Matrix ι ι Rr := Matrix.of fun i j => hR (ρ i - κ j)
  have hMK : (Matrix.of fun i j => alphabet (mixedNeutralH L t) (ρ i - κ j)) = MR.map f := by
    ext i j; simp [MR, hfR]
  have hMΛ : MR.map φ = Matrix.of fun i j => hΛ (ρ i - κ j) := by
    ext i j
    simp only [MR, Matrix.map_apply, Matrix.of_apply]
    exact hφ _ (by have := hρr i; have := hκ0 j; omega)
  have hΛdet := det_listing_ne_zero ρ κ hρi hκi hρ hκ hcount
  rw [← hMΛ, show (MR.map φ).det = φ MR.det from (RingHom.map_det φ MR).symm] at hΛdet
  rw [hMK, show (MR.map f).det = f MR.det from (RingHom.map_det f MR).symm]
  intro h0
  exact hΛdet (by rw [(map_eq_zero_iff f hf).mp h0, map_zero])

end MixedUnits

/-! ### The fixed determinants are units -/

section MixedUnits2

variable {L : LandingData}

/-- **`hDu₀`, `hD₀` on the grade-zero ordinary chart.**  At a case-(a) finer with phases `(s, t)`,
on the native row list `B₀` of `X_J ∩ (0, r)` and the native column list `C₀` of
`(Y_J ∩ [0, r)) \ {t}`, indexed so that a row and a column of the same index lie on the same side
of `v`, the fixed block `D(u)` and the actual fixed matrix have unit determinants. -/
theorem mixed_fixed_units (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases s t) (M r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) r
        (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det ∧
    IsUnit (actualFixed (mixedNeutralH L t) M r v B₀ C₀).det := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0', hts', hsv', hv1'⟩ := mixed_phases hl hc hph
  have htY : ((t : ℕ) : ℤ) ∈ betaY L.μ.E :=
    (mem_betaY_iff_Yw hJ _).mpr ⟨by omega, by omega, (mixed_slots hl hc hph).2.1⟩
  have htv : t ≤ L.μ.width := by omega
  have hBr : ∀ i, B₀ i < r := fun i => by
    have := (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).2; omega
  set H := mixedNeutralH L t
  have hcard : (nativeCols L.μ (t : ℤ)).card = (nativeRows L.μ).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).1
  have hcount : ∀ θ, ((nativeCols L.μ (t : ℤ)).filter (θ ≤ ·)).card ≤
      ((nativeRows L.μ).filter (θ ≤ ·)).card :=
    (ordinary_counts hJ hr1 (by omega) (mixed_heights hl).2.1 htY (by omega)).2
  have hBi : Function.Injective fun b => (B₀ b : ℤ) := fun x y h => hBinj (by simpa using h)
  have hCi : Function.Injective fun c => (C₀ c : ℤ) := fun x y h => hCinj (by simpa using h)
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have e : (PowerSeries.constantCoeff (R := CoordField (LandingCoords L))).mapMatrix
        (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) =
        Matrix.of fun i j => alphabet H ((B₀ i : ℤ) - C₀ j) := by
      ext i j
      simp [fixedBlock, respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [e]
    exact isUnit_iff_ne_zero.mpr (mixed_neutral_jt_det_ne_zero hr htY htv
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (fun i => by have := hBr i; omega)
      (fun j => by positivity) hBi hCi hρ hκ hcount)
  · refine isUnit_iff_ne_zero.mpr (det_ne_zero_of_blocks _ (fun p q hpq => ?_) fun a => ?_)
    · simp only [actualFixed, Matrix.of_apply, hEntry]
      refine ite_eq_right fun h => absurd h ?_
      have h1 : p.1.1.val * r + r ≤ q.1.1.val * r := by
        have := Nat.mul_le_mul_right r (show p.1.1.val + 1 ≤ q.1.1.val from hpq)
        rwa [add_mul, one_mul] at this
      have := hBr p.1.2
      omega
    · set S := {p : FixIdx M v B₀ // p.1.1 = a}
      have hent : (Matrix.of fun (p q : S) => actualFixed H M r v B₀ C₀ p q) =
          Matrix.of fun (p q : S) => alphabet H ((B₀ p.1.1.2 : ℤ) - C₀ q.1.1.2) := by
        ext p q
        simp only [actualFixed, Matrix.of_apply, hEntry_eq_alphabet]
        rw [p.2, q.2]
        congr 1
        push_cast; ring
      rw [hent]
      have hρS : Function.Injective fun p : S => (B₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hBinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      have hκS : Function.Injective fun p : S => (C₀ p.1.1.2 : ℤ) := by
        intro p p' h
        have h2 : p.1.1.2 = p'.1.1.2 := hCinj (by simpa using h)
        exact Subtype.ext (Subtype.ext (Prod.ext (p.2.trans p'.2.symm) h2))
      by_cases haM : a.val < M
      · have mk : ∀ i : Fin k', ∃ p : S, p.1.1.2 = i := fun i =>
          ⟨⟨⟨(a, i), Or.inl haM⟩, rfl⟩, rfl⟩
        refine mixed_neutral_jt_det_ne_zero hr htY htv _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS (R := nativeRows L.μ)
          (C := nativeCols L.μ (t : ℤ)) (fun y => ?_) (fun y => ?_) hcount
        · rw [hρ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
        · rw [hκ]
          constructor
          · rintro ⟨i, rfl⟩; obtain ⟨p, hp⟩ := mk i; exact ⟨p, by rw [hp]⟩
          · rintro ⟨p, rfl⟩; exact ⟨p.1.1.2, rfl⟩
      · have haM' : a.val = M := by have := a.isLt; omega
        have hret : ∀ p : S, B₀ p.1.1.2 ≤ v := fun p => by
          have h := p.1.2
          simp only [Retained, p.2, haM', lt_self_iff_false, false_or] at h
          exact h
        have mk : ∀ i : Fin k', B₀ i ≤ v → ∃ p : S, p.1.1.2 = i := fun i hi =>
          ⟨⟨⟨(a, i), Or.inr hi⟩, rfl⟩, rfl⟩
        have hq1 : (1 : ℤ) ≤ (v : ℤ) + 1 := by omega
        have hqN : (v : ℤ) + 1 ≤ span L.μ.E := by omega
        have hq : hwd L.μ.E ((v : ℤ) + 1 - 1) = 1 := by
          rw [show (v : ℤ) + 1 - 1 = L.μ.width by omega]; exact (mixed_heights hl).1
        obtain ⟨-, hcnt⟩ := ordinary_counts hJ hq1 hqN hq htY (by omega)
        refine mixed_neutral_jt_det_ne_zero hr htY htv _ _ (fun p => by
          have := hBr p.1.1.2; omega) (fun _ => by positivity) hρS hκS
          (R := (betaX L.μ.E).filter (· < (v : ℤ) + 1))
          (C := ((betaY L.μ.E).filter (· < (v : ℤ) + 1)).erase (t : ℤ)) (fun y => ?_)
          (fun y => ?_) hcnt
        · constructor
          · intro hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
            obtain ⟨i, hi⟩ := (hρ y).mp (Finset.mem_filter.mpr ⟨h1, by omega⟩)
            obtain ⟨p, hp⟩ := mk i (by omega)
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := (hρ _).mpr ⟨p.1.1.2, rfl⟩
            have := hret p
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, by omega⟩
        · constructor
          · intro hy
            obtain ⟨hyt, hy2⟩ := Finset.mem_erase.mp hy
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy2
            obtain ⟨i, hi⟩ := (hκ y).mp
              (Finset.mem_erase.mpr ⟨hyt, Finset.mem_filter.mpr ⟨h1, by omega⟩⟩)
            obtain ⟨p, hp⟩ := mk i ((hlo i).mpr (by omega))
            exact ⟨p, by rw [hp, hi]⟩
          · rintro ⟨p, rfl⟩
            have h := Finset.mem_erase.mp ((hκ _).mpr ⟨p.1.1.2, rfl⟩)
            have := (hlo _).mp (hret p)
            exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp h.2).1, by omega⟩⟩

variable {s t : ℕ}

/-- **`hDu₀` and `hD₀` at the native lists of a mixed landing.** -/
theorem mixed_landing_units (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det ∧
    IsUnit (actualFixed (mixedNeutralH L t) L.M L.μ.period.toNat L.μ.width (natRows L)
      (natColsMix L s t)).det := by
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  exact mixed_fixed_units hc hph L.M L.μ.period.toNat L.μ.width
    (Int.toNat_of_nonneg (by omega)) rfl (natRows L) (natColsMix L s t) nl.hBinj nl.hCinj
    nl.hρ nl.hκ nl.hlo

end MixedUnits2

end SkewRibbonRecognition.Comparison
