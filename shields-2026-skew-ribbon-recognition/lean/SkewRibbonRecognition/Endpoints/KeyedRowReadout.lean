/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryTerminalPositive
import SkewRibbonRecognition.Comparison.SplReturnedLow
import SkewRibbonRecognition.Endpoints.CofactorEquality

/-!
# Read the shifted mark minors at order zero

Formalizes the general-phase `ph:mixed-upper-sign` reader in
`shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints Matrix Polynomial

private theorem sum_keyedAdj_contact {n : ℕ} (P : Profile n) {t y : ℤ}
    (ht : ∃ j, P.zeta j = t) (hy : ∃ j, P.zeta j = y) (hne : y ≠ t) :
    ∑ i, algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi i) t) * hF (P.xi i - y) = 0 := by
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨j0, hj0⟩ := ht
  have hj : j0 ≠ j := fun h => hne (by rw [← h, hj0])
  have e : ∀ i, algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi i) t) =
      adjugate (jtF P.xi P.zeta) j0 i := fun i => algebraMap_keyedAdj P i j0 rfl hj0
  simp_rw [e]
  have h := congrFun (congrFun (Matrix.adjugate_mul (jtF P.xi P.zeta)) j0) j
  rw [Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero] at h
  rw [← h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [jtF, SkewGluing.jtMatrix, hF]

private theorem actual_mark_row_zero {L : LandingData} {s t : ℤ}
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases s t)
    {k : ℕ} (B C : Fin k → ℤ) (hBi : Function.Injective B) (hCi : Function.Injective C)
    (hB : ∀ x, x ∈ Finset.univ.image B ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C ↔ y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    {β : ℤ} (hβv : β ≤ L.μ.width) (hβs : β ≠ s) :
    PowerSeries.coeff 0 (rowRecordAt hF L.μ.period.toNat s B C β) =
      -algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W β t) /
        algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s t) := by
  classical
  let W := (cellProfile L.μ.W).2
  let A := fun x => algebraMap Lambda (FractionRing Lambda) (keyedAdj W x t)
  have hl := L.legal
  obtain ⟨hs, hsv, ht, htv, _, hvr, _, _⟩ := ordWords hl hW hc hp
  obtain ⟨_, hr⟩ := period_toNat_pos L
  have hBX := pivot_betaX_W hl hc hp hW
  have hBY := pivot_betaY_W hl hc hp hW
  have hXW (x : ℤ) : x ∈ betaX L.μ.W ↔ x = s ∨ (x ∈ betaX L.μ.E ∧ x ≤ L.μ.width) := by
    rw [hBX, Finset.mem_insert, cutBp, Finset.mem_filter]
  have htW : t ∈ betaY L.μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
  have hΓ : A s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr (ordinary_clock hl hc hp hW).1
  have hsX := ordinary_s_not_mem_betaX hl (Or.inr ⟨hW, hp⟩) hc
  have hsum (f : ℤ → FractionRing Lambda) :
      ∑ x ∈ betaX L.μ.W, f x = f s + ∑ b, if B b ≤ L.μ.width then f (B b) else 0 := by
    rw [← Finset.add_sum_erase (betaX L.μ.W) f ((hXW s).2 (Or.inl rfl)), ← Finset.sum_filter,
      ← Finset.sum_image (f := f) (fun a _ b _ hab => hBi hab)]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hns, hx⟩
      rcases (hXW x).1 hx with rfl | ⟨hJ, hxv⟩
      · exact absurd rfl hns
      · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ((hB x).2 ⟨hJ, betaX_pos hJ, by omega⟩)
        exact ⟨b, by rwa [hb], hb⟩
    · rintro ⟨b, hb, rfl⟩
      have hJ := ((hB (B b)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b))).1
      exact ⟨fun he => hsX (he ▸ hJ), (hXW _).2 (Or.inr ⟨hJ, hb⟩)⟩
  have hco (c : Fin k) (hcv : C c ≤ L.μ.width) :
      ∑ x ∈ betaX L.μ.W, A (((L.μ.period.toNat : ℤ) + x) - L.μ.period.toNat) * hF (x - C c) = 0 := by
    have hh := (hC (C c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have hyW : C c ∈ betaY L.μ.W := by
      rw [hBY, Finset.mem_insert, cutCp, Finset.mem_filter]
      exact Or.inr ⟨hh.1, hcv, hh.2.2.2⟩
    simp only [add_sub_cancel_left]
    rw [betaX, Finset.sum_image (fun i _ j _ h => W.xi_strictAnti.injective h)]
    exact sum_keyedAdj_contact W (mem_betaY_iff.mp htW) (mem_betaY_iff.mp hyW) hh.2.2.2
  have h0 := ordinary_blockZero_det_ne_zero hl hW hc hp B C hBi hCi hB hC
  have hsol (b : Fin k) := leftRecord_order_zero_eq hF (fun _ hn => hF_neg hn)
    L.μ.period.toNat s L.μ.width hsv B C h0 (fun z => A (z - L.μ.period.toNat))
    (-1 / A s) (betaX L.μ.W) hsum hco (by simp only [add_sub_cancel_left]; field_simp) b
  unfold rowRecordAt
  by_cases hex : ∃ b, B b = β
  · rw [dite_eq_left hex, hsol, hex.choose_spec, ite_eq_left hβv, add_sub_cancel_left]
    change -1 / A s * A β = -A β / A s
    ring
  · rw [dite_eq_right hex, map_zero]
    have hnot : β ∉ betaX L.μ.W := fun h => by
      rcases (hXW β).1 h with e | ⟨hJ, hJv⟩
      · exact hβs e
      · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ((hB β).2 ⟨hJ, betaX_pos hJ, by omega⟩)
        exact hex ⟨b, hb⟩
    have hz : markCofactor L.μ.W β t = 0 :=
      keyedAdj_eq_zero_of_not_row W (fun h => hnot (mem_betaX_iff.mpr h))
    rw [hz, map_zero, neg_zero, zero_div]

private theorem actual_normalized_mark_G {L : LandingData} {s t : ℤ}
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases s t)
    {y : ℤ} (hy : 0 ≤ y) (hyv : y ≤ L.μ.width) :
    gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 t =
      algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s y) /
        algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s t) := by
  classical
  let J := (cellProfile L.μ.E).2
  let W := (cellProfile L.μ.W).2
  let A := fun z => algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s z)
  obtain ⟨_, hX, hY, hs⟩ := ordinary_mark_flags L.legal hc hp hW
  obtain ⟨_, hsv, ht, htv⟩ := ordinary_phases L.legal hc hp hW
  obtain ⟨hΓ, hG, _⟩ := mark_solve_lists J W hX hY hs hsv
  have hΓ0 : A 0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hΓ
  have hΓt : A t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr
    (ordinary_clock L.legal hc hp hW).1
  have hratio (z : ℤ) (hz : 0 ≤ z) (hzv : z ≤ L.μ.width) : gfullK hΛ J z = A z / A 0 := by
    by_cases h0 : z = 0
    · rw [h0, gfullK_zero, div_self hΓ0]
    by_cases he : ∃ j, properCols J j = z
    · obtain ⟨j, hj⟩ := he
      rw [← hj, show properCols J j = J.zeta j.castSucc from rfl,
        gfullK_castSucc, cofaceGK_hΛ_eq]
      exact hG j (properCols J j) rfl (by rw [hj]; exact hzv)
    · have ha : ∀ i, J.zeta i ≠ z := fun i hi => by
        have hn : i ≠ Fin.last _ := fun h => h0 (by rw [← hi, h, Profile.zeta_last])
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hn
        exact he ⟨j, hi⟩
      have hwz : markCofactor L.μ.W s z = 0 := keyedAdj_eq_zero_of_not_col W (fun hw => by
        rcases (hY z).1 hw with h | ⟨h, _⟩
        · exact h0 h
        · exact he h)
      rw [gfullK_eq_zero hΛ J z ha]
      change 0 = A z / A 0
      rw [show A z = 0 by dsimp [A]; rw [hwz, map_zero], zero_div]
  change gfullK hΛ J y / gfullK hΛ J t = A y / A t
  rw [hratio y hy hyv, hratio t ht htv.le]
  field_simp

/-- The general order-zero keyed readout of `ph:mixed-upper-sign`. The phase window is precisely
`δ ≤ s`, `t ≤ w`; row and column slots need not be present. -/
theorem keyed_row_zero_of_ordinary_value {L : LandingData} {s t : ℕ}
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hδ : 0 < L.δ) (hsδ : L.δ ≤ s) (htw : t ≤ L.w) (hval : RowValueZero L s t) :
    keyAdj (betaDiagramOf (cellProfile L.μ.W).2) ((s : ℤ) - L.δ) t =
      keyAdj (betaDiagramOf (cellProfile L.μ.W).2) s (L.δ + t) := by
  classical
  let β : ℤ := (s : ℤ) - L.δ
  let y : ℤ := L.δ + t
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsOrd L t) (landingRows L).card
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_listings hc hW hp
  simp only [Int.toNat_natCast] at hBi hCi hB hC
  obtain ⟨hs, hsw, ht, htW, _, hvr, hN, _⟩ := ordWords L.legal hW hc hp
  obtain ⟨_, hrz⟩ := period_toNat_pos L
  have hδw : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hβv : β ≤ L.μ.width := by dsimp [β]; omega
  have hβs : β ≠ s := by dsimp [β]; omega
  have hy0 : 0 ≤ y := by dsimp [y]; omega
  have hyv : y ≤ L.μ.width := by dsimp [y]; omega
  have hycast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
  have hval' : PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L s t)
      L.μ.period.toNat s B C β) = -(landingBaseG L s t).coeff y.toNat := by
    unfold RowValueZero at hval
    simpa only [ite_eq_right (not_lt.mpr hsδ), Nat.cast_zero, sub_zero, zero_mul, add_zero,
      zero_add, ite_eq_left hy0, β, y, B, C] using hval
  have hnm : ¬L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨R, _, f, φ, ι, hR, c, hf, hfι, hφι, hunit, hcp, hgt, hfR, hφR⟩ :=
    ordinary_neutral_point_ring hc (Or.inr ⟨hW, hp⟩)
  let D := blockZero hR B C
  let G := chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t
  let linearRead (a : ℤ → R) : R := if h : ∃ b, B b = β then L0R a s B C h.choose else 0
  have heφ (z : ℤ) (hz : z < L.μ.period) : φ (hR z) = hF z := hφR z (by omega)
  have hef (z : ℤ) (hz : z < L.μ.period) : f (hR z) = landingBaseAlphabet L s t z := by
    rw [hfR]
    have e : neutralAlphabet L s t z = alphabet ((landingNeutralP L :
        PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s t) z := by
      unfold neutralAlphabet chartAlphabet alphabet landingBaseGinv
      by_cases hz : z < 0 <;> simp [hz]
    rw [e]
    apply neutral_alphabet_eq_base_lt_shift hnm
    omega
  have hDmap {K : Type} [Field K] (m : R →+* K) (h : ℤ → K)
      (hm : ∀ z < L.μ.period, m (hR z) = h z) : D.map m = blockZero h B C := by
    ext i j
    change m (hR (B i - C j)) = h (B i - C j)
    apply hm
    have hi := ((hB (B i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
    have hj := ((hC (C j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
    omega
  have hphys := ordinary_blockZero_det_ne_zero L.legal hW hc hp B C hBi hCi hB hC
  have hu : IsUnit D.det := hunit _ (by
    rw [RingHom.map_det]
    change (D.map φ).det ≠ 0
    rwa [hDmap φ hF heφ])
  have hread {K : Type} [Field K] (m : R →+* K) (h : ℤ → K)
      (hm : ∀ z < L.μ.period, m (hR z) = h z) :
      m (linearRead hR) = PowerSeries.coeff 0 (rowRecordAt h L.μ.period.toNat s B C β) := by
    unfold linearRead rowRecordAt
    by_cases hex : ∃ b, B b = β
    · rw [dite_eq_left hex, dite_eq_left hex, L0R_map m _ _ _ _ hu]
      have hdet : (blockZero h B C).det ≠ 0 := by
        rw [← hDmap m h hm]
        change (m.mapMatrix D).det ≠ 0
        rw [← RingHom.map_det]
        exact (hu.map m).ne_zero
      rw [coeff0_leftRecord_eq _ _ _ _ _ hdet]
      unfold L0R
      have hρ : (fun c => m (hR ((s : ℤ) - C c))) = fun c => h ((s : ℤ) - C c) := by
        funext c
        apply hm
        have hcc := ((hC (C c)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c))).2.1
        omega
      rw [hρ, ← blockZero_map, hDmap m h hm]
    · rw [dite_eq_right hex, dite_eq_right hex, map_zero, map_zero]
  have hgf : f (ι (G.coeff y.toNat)) = (landingBaseG L s t).coeff y.toNat := by
    change (f.comp ι) _ = _
    rw [hfι, ← Polynomial.coeff_map, map_chartBaseG]
    rfl
  have ht' : gfullK hΛ (cellProfile L.μ.E).2 t / gfullK hΛ (cellProfile L.μ.E).2 t = 1 :=
    div_self hgt
  have hGs (z : ℤ) (hz : z ∉ betaY L.μ.E) :
      gfullK hΛ (cellProfile L.μ.E).2 z / gfullK hΛ (cellProfile L.μ.E).2 t = 0 := by
    rw [gfullK_eq_zero _ _ _ (fun i hi => hz (mem_betaY_iff.mpr ⟨i,hi⟩)), zero_div]
  have hgφ : φ (ι (G.coeff y.toNat)) =
      gfullK hΛ (cellProfile L.μ.E).2 y / gfullK hΛ (cellProfile L.μ.E).2 t := by
    change (φ.comp ι) _ = _
    rw [hφι, ← Polynomial.coeff_map, map_chartBaseG]
    have ee : (MvPolynomial.aeval c).toRingHom ∘
        (fun x : LandingCoords L => (MvPolynomial.X x : CoordPoly L)) = c := by
      funext x; exact MvPolynomial.aeval_X c x
    rw [ee, hcp]
    have h := coeff_chartBaseG_finePoint hc hW hp hΛ _ ht' hGs y.toNat
    simpa only [Int.toNat_natCast, hycast] using h
  have he : linearRead hR = -ι (G.coeff y.toNat) := by
    apply hf
    rw [hread f _ hef, map_neg, hgf]
    exact hval'
  have hePhys := congrArg φ he
  rw [hread φ hF heφ, map_neg, hgφ, actual_mark_row_zero hc hW hp B C hBi hCi hB hC hβv hβs,
    actual_normalized_mark_G hc hW hp hy0 hyv, neg_div, neg_inj] at hePhys
  have hΓ := (ordinary_clock L.legal hc hp hW).1
  have hΓ' : algebraMap Lambda (FractionRing Lambda) (markCofactor L.μ.W s t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hΓ
  exact keyAdj_eq_of_keyedAdj_eq _ ((IsFractionRing.injective Lambda _)
    ((div_left_inj' hΓ').mp hePhys))

end SkewRibbonRecognition
