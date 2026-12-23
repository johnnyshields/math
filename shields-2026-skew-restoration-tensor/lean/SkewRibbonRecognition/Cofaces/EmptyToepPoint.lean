-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyToepPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyToepPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyToepPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.EmptyToepSecond
import SkewRibbonRecognition.Cofaces.OrdinarySecondPoint
import SkewRibbonRecognition.Cofaces.RowRecordGenH

/-!
# The second response at the empty amplified point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer: at a
point `c0` of the horizon-two coordinates whose alphabet agrees with the letters of `Λ` through
`2r`, `[u²] F_{P_p} = a · α_g`.

* `empty_second_response_point`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Polynomial

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem empty_second_response_pointZ (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hW : L.μ.W = ∅) (hc : L.μ.case = .a) (hs : s = 0) (ht : t = 0)
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb2 : p.val - L.δ < L.μ.period)
    (hline : (p.val.toNat : ℤ) + g.val.toNat = s + L.μ.period.toNat + L.δ + t)
    (a : ℚ) (hA : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (a : CoordField (LandingCoords L)))
    (cZ : LandingCoords L → FractionRing Lambda)
    (hG0 : (chartG L cZ s t).coeff 0 ≠ 0)
    (hagree : ∀ m : ℤ, m < L.μ.period → pointAlphabetW L cZ s t m = hΛ m) :
    coeffZ 2 (kindF true (pointAlphabetW L cZ s t)
        L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (p.val.toNat : ℤ))
      = (a : FractionRing Lambda) * cZ (.inr (.inl (⟨L.M - 1, by
        have := L.span_ge; unfold LandingData.M; omega⟩, .inr g))) := by
  classical
  have hM2 : 2 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := by subst hs ht; exact emptyPhases (L := L) hW
  have hw0 := emptyWidth (L := L) hW
  have hlist : (∀ x, x ∈ Finset.univ.image (listOf (landingRows L) (landingRows L).card) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
      (∀ y, y ∈ Finset.univ.image (listOf (landingColsOrd L t) (landingRows L).card) ↔
        y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ (t : ℤ)) := by
    subst hs ht
    exact ⟨(landing_listingsE hc hW).2.2.1, by simpa using (landing_listingsE hc hW).2.2.2⟩
  have hlinj : Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
      Function.Injective (listOf (landingColsOrd L t) (landingRows L).card) := by
    subst hs ht
    exact ⟨(landing_listingsE hc hW).1, (landing_listingsE hc hW).2.1⟩
  have hgen := empty_second_response_numerator_branch hb hcurE hW hc hs ht σ hsh p g hb2 hline
  rw [hA] at hgen
  set ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval cZ).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = cZ := by
    funext i; simp [hev]
  have hG : (chartG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 := by
    rw [hevX]; exact hG0
  obtain ⟨R, _, f, φ, ι, hR, hinj, hfι, hφι, hfα, hφα, hunit, -⟩ :=
    chart_localization_waves (L := L) s t ev hG
  rw [hevX] at hφα
  -- the unit
  have hBC : ∀ b c, (listOf (landingRows L) (landingRows L).card) b -
      (listOf (landingColsOrd L t) (landingRows L).card) c < L.μ.period.toNat := by
    intro b c
    obtain ⟨hB, hC⟩ := hlist
    obtain ⟨-, h1a, h1b⟩ := ((hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    obtain ⟨-, h2a, h2b, -⟩ := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hsC : ∀ c, (s : ℤ) - (listOf (landingColsOrd L t) (landingRows L).card) c <
      L.μ.period.toNat := by
    intro c
    obtain ⟨hB, hC⟩ := hlist
    obtain ⟨-, h2a, h2b, -⟩ := ((hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hdet : (Matrix.of fun b c : Fin (landingRows L).card =>
      φ (hR ((listOf (landingRows L) (landingRows L).card) b -
        (listOf (landingColsOrd L t) (landingRows L).card) c))).det ≠ 0 := by
    have := ordinary_blockZero_det_ne_zero_genH hΛ
      (fun {k} {ξ ζ} hξ hζ hle => by rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle)
      L.legal hc hph _ _ hlinj.1 hlinj.2 hlist.1 hlist.2
    convert this using 2
    ext b c
    simp only [Matrix.of_apply, blockZero]
    rw [hφα, hagree]
    have := hBC b c
    have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
    omega
  have hD := isUnit_fixedBlock_det_of_spec φ hunit hR L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) hdet
  have hfα' : (fun m => f (hR m)) = landingAlphabet L s t := funext hfα
  have hφα' : (fun m => φ (hR m)) = pointAlphabetW L cZ s t := funext hφα
  have e1 := coeffZ_kindF_map f hR L.μ.period.toNat (s : ℤ) L.δ _ _ hBC hsC hD true
    (p.val.toNat : ℤ) (fun h => absurd h (by simp)) 2
  have e2 := coeffZ_kindF_map φ hR L.μ.period.toNat (s : ℤ) L.δ _ _ hBC hsC hD true
    (p.val.toNat : ℤ) (fun h => absurd h (by simp)) 2
  rw [hfα'] at e1
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at e1 e2
  rw [hφα'] at e2
  rw [e1] at hgen
  set X0 := coeffZ 2 (kindF true hR L.μ.period.toNat (s : ℤ) L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card) (p.val.toNat : ℤ)) with hX0
  set wcoord : LandingCoords L := .inr (.inl (⟨L.M - 1, by omega⟩, .inr g)) with hw
  have hcQ : f (ι (algebraMap ℚ (CoordPoly L) a)) = (a : CoordField (LandingCoords L)) := by
    have : f (ι (algebraMap ℚ (CoordPoly L) a)) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (algebraMap ℚ (CoordPoly L) a) := by
      rw [← hfι]; rfl
    rw [this]
    exact eq_ratCast ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
      (algebraMap ℚ (CoordPoly L))) a
  have hxw : f (ι (MvPolynomial.X wcoord)) = landingX L wcoord := by
    have : f (ι (MvPolynomial.X wcoord)) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X wcoord) := by
      rw [← hfι]; rfl
    rw [this]; rfl
  have hY : X0 = ι (algebraMap ℚ (CoordPoly L) a) * ι (MvPolynomial.X wcoord) := by
    apply hinj
    rw [map_mul, hcQ, hxw]
    exact hgen
  have e3 : φ X0 = (a : FractionRing Lambda) * cZ wcoord := by
    have h1 : ∀ x, φ (ι x) = ev x := fun x => RingHom.congr_fun hφι x
    rw [hY, map_mul, h1, h1]
    have : ev (algebraMap ℚ (CoordPoly L) a) = (a : FractionRing Lambda) :=
      eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) a
    rw [this]
    simp [hev]
  rw [e2, e3]

end SkewRibbonRecognition
