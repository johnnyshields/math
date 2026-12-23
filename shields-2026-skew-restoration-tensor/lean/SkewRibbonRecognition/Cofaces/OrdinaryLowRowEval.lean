-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRowEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRowEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowRowEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLowEval
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows
import SkewRibbonRecognition.Cofaces.ProfileMem
import SkewRibbonRecognition.Cofaces.CofaceDecompRow

/-!
# The ordinary response at a numerator input on a row below `r`, at a point of a field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:first-response`: at
an available numerator input `p` whose target `b = p - δ` is a row of `J` with `0 < b < r`, the
first response is `[u¹] L_b`, which is the entry `λ_b` of the extended left row.  For an
outside-constant entry it is a quotient `pp / qq` of non-outside polynomials with `qq(c) ≠ 0` at
every good point `c`, and `λ_b(c) · qq(c) = pp(c)`.

* `lamE_at_row`, `ordinaryValueLowP_rational`.
* `cofaceGcoh_mem_top`, `cofaceCcoh_mem_top`, `cofaceCorr_mem`: membership in `ℚ(h_0, …, h_N)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

/-- The extended row at a native row is the order-one coefficient of its left record. -/
theorem lamE_at_row {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B C : Fin k → ℤ) (hB : Function.Injective B) (hpos : ∀ β, 0 < B β) (hs : 0 ≤ s)
    {b : ℤ} {β : Fin k} (hβ : B β = b) (hbr : b < r) :
    lamE h r s B C b = PowerSeries.coeff 1 (Comparison.leftRecord h r s B C β) := by
  unfold lamE
  have h1 : (if b = (r : ℤ) + s then (-1 : K) else 0) = 0 := if_neg (by omega)
  have h2 : ∑ β', (if B β' = b then PowerSeries.coeff 1 (Comparison.leftRecord h r s B C β')
      else 0) = PowerSeries.coeff 1 (Comparison.leftRecord h r s B C β) := by
    rw [Finset.sum_eq_single β]
    · simp [hβ]
    · intro β' _ hne
      rw [if_neg]
      intro e
      exact hne (hB (e.trans hβ.symm))
    · simp
  have h3 : ∑ β', (if (r : ℤ) + B β' = b then
      PowerSeries.coeff 0 (Comparison.leftRecord h r s B C β') else 0) = 0 :=
    Finset.sum_eq_zero fun β' _ => if_neg (by have := hpos β'; omega)
  rw [h1, h2, h3]; ring

section Mem

variable {n : ℕ} (P : Profile n) {N : ℕ} (hN : P.xi 0 = (N : ℤ))
include hN

/-- **`G_j ∈ letterField N`.** -/
theorem cofaceGcoh_mem_top (j : Fin n) : cofaceGcoh P j ∈ letterField N := by
  unfold cofaceGcoh
  refine Subfield.neg_mem _ ?_
  simp only [mulVec, dotProduct, zeroColG]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (properMatrix_inv_mem P hN j i)
    (cohH_mem_letterField (properRows_lt_top P hN i))

/-- **`C_j ∈ letterField N`.** -/
theorem cofaceCcoh_mem_top (j : Fin n) : cofaceCcoh P j ∈ letterField N := by
  refine cofaceGcoh_mem_top P.rotate (N := N) ?_ j
  rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; omega

/-- **The correction row lies in `letterField N`.** -/
theorem cofaceCorr_mem (t : ℤ) (i : Fin n) : cofaceCorr P t i ∈ letterField N := by
  classical
  unfold cofaceCorr
  split_ifs with h
  · exact properMatrix_inv_mem P hN _ i
  · exact Subfield.zero_mem _

end Mem

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 1600000 in
-- the localization argument unfolds the left record at the point and at the base
/-- **The ordinary value at a numerator input on a native row, through the extended left row.** -/
theorem ordinaryValueLowP_rational (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hxX : p.val - L.δ ∈ betaX L.μ.E) (hb1 : 0 < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p))
    {K : Type*} [Field K] [Algebra ℚ K] (c : LandingCoords L → K)
    (hG : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
    (h0pt : (blockZero (pointAlphabet c s.toNat t.toNat)
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det ≠ 0) :
    ∃ pp qq : CoordPoly L, (∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars) ∧
      MvPolynomial.aeval c qq ≠ 0 ∧
      lamE (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat s
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t.toNat) (landingRows L).card) (p.val - L.δ) *
        MvPolynomial.aeval c qq = MvPolynomial.aeval c pp := by
  classical
  set ev : CoordPoly L →+* K := (MvPolynomial.aeval c : CoordPoly L →ₐ[ℚ] K).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  rw [← hevX] at hG h0pt
  set a := landingF₁ L s.toNat t.toNat σ (.inl p) with ha
  have hpd : ∀ k ∈ outsideCoordSet L, partialField k a = 0 := by
    rintro k ⟨j, rfl⟩
    have := h j
    rcases j with p' | g' <;> simpa [outsideDer] using this
  set pp := IsFractionRing.num (MvPolynomial (LandingCoords L) ℚ) a with hp
  set qq : CoordPoly L :=
    (IsFractionRing.den (MvPolynomial (LandingCoords L) ℚ) a : CoordPoly L) with hq
  have hq0 : qq ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den _ a).2
  have hrel : IsRelPrime pp qq := IsFractionRing.num_den_reduced _ a
  have hrep : a = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) pp /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq :=
    (IsFractionRing.mk'_num_den' (MvPolynomial (LandingCoords L) ℚ) a).symm
  have hv : ∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars := fun j hj =>
    notMem_vars_num_den (hpd j hj)
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hq0
  obtain ⟨R, _, f, φ, ι, hR, hf, e1, e2, hfR, hφR, hunit, hsurj⟩ :=
    letter_localization s.toNat t.toNat ev hG
  have hφ' : (fun m => φ (hR m)) =
      pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat := funext hφR
  have hf' : (fun m => f (hR m)) = landingBaseAlphabet L s.toNat t.toNat := funext hfR
  set B := listOf (landingRows L) (landingRows L).card with hB
  set C := listOf (landingColsOrd L t.toNat) (landingRows L).card with hC
  have hu : IsUnit (blockZero hR B C).det := by
    refine hunit _ ?_
    rw [RingHom.map_det]
    have : φ.mapMatrix (blockZero hR B C) =
        blockZero (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat) B C := by
      ext i j; simp [blockZero, ← hφR]
    rw [this]; exact h0pt
  set b := p.val - L.δ with hbdef
  set VR : R := lamR hR L.μ.period.toNat s B C b with hVR
  have hl := L.legal
  obtain ⟨hBi, hCi, hBB, hCC⟩ := landing_listings hc hW hph
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by
    have := (ordWords hl hW hc hph); omega)
  have hs0 : 0 ≤ s := by have := (ordWords hl hW hc hph); omega
  have hbs : b ≠ s := fun e => phase_s_notMem_betaX hc hph hW (e ▸ hxX)
  have hbm : b ∈ landingRows L := by
    exact (mem_image_listOf _ rfl b).1 (by
      have := (hBB b).2 ⟨hxX, hb1, hb2⟩
      exact this)
  obtain ⟨β, -, hβ⟩ := Finset.mem_image.mp (((hBB b).2 ⟨hxX, hb1, hb2⟩))
  have hpos : ∀ β', 0 < B β' := fun β' =>
    ((hBB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ β'))).2.1
  have hF : a = PowerSeries.coeff 1 (Comparison.leftRecord (landingBaseAlphabet L s.toNat t.toNat)
      L.μ.period.toNat s B C β) := by
    rw [ha]
    exact landingF₁_inl_native hc hW hph σ p hbm hbs β hβ
  have hlamf : ∀ x, f (lamR hR L.μ.period.toNat s B C x) =
      lamE (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s B C x := fun x => by
    rw [lamR_map f hR _ s B C hu, hf']
  have hlamφ : ∀ x, φ (lamR hR L.μ.period.toNat s B C x) =
      lamE (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat) L.μ.period.toNat s B C x :=
    fun x => by rw [lamR_map φ hR _ s B C hu, hφ']
  have hf1 : f VR = a := by
    rw [hVR, hlamf, lamE_at_row _ _ s B C hBi hpos hs0 hβ (by rw [Int.toNat_of_nonneg (by omega)]; exact hb2), hF]
  have hφ1 : φ VR = lamE (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
      L.μ.period.toNat s B C b := by
    rw [hVR, hlamφ]
  -- the denominator does not vanish at the point
  obtain ⟨a', s', hs'ev, has⟩ := hsurj VR
  have hcross : pp * s' = a' * qq := by
    apply hiP
    have h2 := congrArg f has
    simp only [map_mul, hf1] at h2
    have e3 : f (ι s') = algebraMap _ _ s' := by rw [← e1]; rfl
    have e4 : f (ι a') = algebraMap _ _ a' := by rw [← e1]; rfl
    rw [e3, e4] at h2
    rw [map_mul, map_mul]
    rw [hrep] at h2
    field_simp at h2
    linear_combination h2
  have hqs : qq ∣ s' := by
    have : qq ∣ pp * s' := ⟨a', by rw [hcross, mul_comm]⟩
    exact hrel.symm.dvd_of_dvd_mul_left this
  have hqev : ev qq ≠ 0 := by
    obtain ⟨d', hd'⟩ := hqs
    intro h0
    apply hs'ev
    rw [hd', map_mul, h0, zero_mul]
  -- the relation
  have keyR : VR * ι qq = ι pp := by
    apply hf
    rw [map_mul, hf1]
    have h1 : f (ι qq) = algebraMap _ _ qq := by rw [← e1]; rfl
    have h2 : f (ι pp) = algebraMap _ _ pp := by rw [← e1]; rfl
    rw [h1, h2, hrep]
    field_simp
  have := congrArg φ keyR
  rw [map_mul, hφ1] at this
  have h3 : φ (ι qq) = ev qq := by rw [← e2]; rfl
  have h4 : φ (ι pp) = ev pp := by rw [← e2]; rfl
  rw [h3, h4, hevX] at this
  exact ⟨pp, qq, hv, hqev, this⟩

end Landing

end SkewRibbonRecognition
