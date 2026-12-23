-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/MarkedFlagCalibration.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/MarkedFlagCalibration.lean (dependency closure of the cell admission)
import Mathlib.GroupTheory.Perm.Fin
import SkewJacobiNegative.BetaEndpointCounts
import SkewAreaInduction.HalfBand
import SkewAreaInduction.NativeFlagIntervals

/-!
# Exact suffixes of the calibrated generic flags

The terminal interval of a marked row has the full generic lists of the shorter
calibration. The seam is closed, and fixed ports are read with their typed neutral
values rather than from the changing endpoint bits of the outer row.
-/

namespace SkewAreaInduction
open scoped Matrix

open SkewGluing
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (letterOf)

private theorem calibration_connected {η : MarkedInner} (hη : η.IsLegal)
    {m : ℕ} (hm : 0 < m) : IsConnectedSkew (markedRowCells η m) :=
  hη.isConnectedSkew_compose (isConnectedSkew_rowCells (by exact_mod_cast hm))

private theorem calibration_span {η : MarkedInner} (hη : η.IsLegal)
    {m : ℕ} (hm : 0 < m) : (span (markedRowCells η m) : ℤ) = (m : ℤ) * η.period + η.width := by
  rw [markedRowCells_span hη hm]
  push_cast
  rw [Int.toNat_of_nonneg hη.period_pos.le]

/-- The actual normalized beta lists are supported in the closed native interval. -/
theorem native_beta_bounds {D : Diagram} (hD : IsConnectedSkew D) :
    betaX D ⊆ Finset.Icc 0 (span D : ℤ) ∧ betaY D ⊆ Finset.Icc 0 (span D : ℤ) := by
  constructor
  · intro k hk
    rcases (SkewRibbonPeriod.betaX_iff_word hD k).mp hk with h | ⟨h₀, hN, _⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, h.le⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, hN.le⟩
  · intro k hk
    rcases (SkewRibbonPeriod.betaY_iff_word hD k).mp hk with rfl | ⟨h₀, hN, _⟩
    · exact Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, hN.le⟩

/-- The two closed words give the literal membership bits of the actual beta lists. -/
theorem native_beta_words {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ (span D : ℤ)) :
    (k ∈ betaX D ↔ Xw D k = 1) ∧ (k ∈ betaY D ↔ Yw D k = 1) := by
  rw [SkewRibbonPeriod.betaX_iff_word hD, SkewRibbonPeriod.betaY_iff_word hD]
  have hpos := span_pos hD
  by_cases h₀ : k = 0
  · subst k
    simp [Xw_zero, Yw_zero, show (0 : ℤ) ≠ (span D : ℤ) by omega]
  by_cases htop : k = (span D : ℤ)
  · subst k
    simp [Xw_span hpos, Yw_span hpos, show span D ≠ 0 by omega]
  have h₁ : 1 ≤ k := by omega
  have hlt : k < (span D : ℤ) := lt_of_le_of_ne hN htop
  rw [Xw_of_mem h₁ hlt, Yw_of_mem h₁ hlt]
  simp [h₀, htop, h₁, hlt]

/-- Neither calibrated generic list contains a flag outside its actual closed span. -/
theorem markedGenericFlags_bounds {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t m
    let I := Finset.Icc (0 : ℤ) (span (markedRowCells η m) : ℤ)
    B.1 ⊆ I ∧ B.2 ⊆ I := by
  let M := markedRowCells η m
  let I := Finset.Icc (0 : ℤ) (span M : ℤ)
  let x := (m : ℤ) * η.period + s
  have hM : IsConnectedSkew M := calibration_connected hη hm
  obtain ⟨hX, hY⟩ := native_beta_bounds hM
  obtain ⟨⟨hs₀, hsN, ht₀, htN⟩, _, _, _, hw₀, _⟩ := hph.facts hη
  have hpm : 0 ≤ (m : ℤ) * η.period := mul_nonneg (by positivity) hη.period_pos.le
  have hN : (span M : ℤ) = (m : ℤ) * η.period + η.widthZ := calibration_span hη hm
  have hx : x ∈ I := Finset.mem_Icc.mpr ⟨by dsimp only [x]; omega, by dsimp only [x]; omega⟩
  have ht : t ∈ I := Finset.mem_Icc.mpr ⟨ht₀, by omega⟩
  cases hc : η.case <;> simp only [markedGenericFlags, hc]
  · change (betaX M).erase x ⊆ I ∧ (betaY M).erase t ⊆ I
    exact ⟨(Finset.erase_subset _ _).trans hX, (Finset.erase_subset _ _).trans hY⟩
  · change insert t (betaX M) ⊆ I ∧ insert x (betaY M) ⊆ I
    exact ⟨Finset.insert_subset_iff.mpr ⟨ht, hX⟩, Finset.insert_subset_iff.mpr ⟨hx, hY⟩⟩
  · change insert t ((betaX M).erase x) ⊆ I ∧ betaY M ⊆ I
    exact ⟨Finset.insert_subset_iff.mpr ⟨ht, (Finset.erase_subset _ _).trans hX⟩, hY⟩
  · change betaX M ⊆ I ∧ insert x ((betaY M).erase t) ⊆ I
    exact ⟨hX, Finset.insert_subset_iff.mpr ⟨hx, (Finset.erase_subset _ _).trans hY⟩⟩

/-- Away from the ports the calibration changes neither of the two actual beta words. -/
private theorem generic_off_ports {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) {k : ℤ}
    (hk₀ : 0 ≤ k) (hkN : k ≤ (span (markedRowCells η m) : ℤ)) :
    (k % η.period ∉ holesB η.case s t →
      (k ∈ (markedGenericFlags η s t m).1 ↔ Xw (markedRowCells η m) k = 1)) ∧
    (k % η.period ∉ holesA η.case s t →
      (k ∈ (markedGenericFlags η s t m).2 ↔ Yw (markedRowCells η m) k = 1)) := by
  let x := (m : ℤ) * η.period + s
  obtain ⟨⟨hs₀, hsN, ht₀, htN⟩, _, _, _, _, hw⟩ := hph.facts hη
  have hx : x % η.period = s := by
    dsimp only [x]
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hs₀ (hsN.trans_lt hw)]
  have ht : t % η.period = t := Int.emod_eq_of_lt ht₀ (htN.trans_lt hw)
  have hnx (h : k % η.period ≠ s) : k ≠ x := fun e => h (e.symm ▸ hx)
  have hnt (h : k % η.period ≠ t) : k ≠ t := fun e => h (e.symm ▸ ht)
  obtain ⟨hX, hY⟩ := native_beta_words (calibration_connected hη hm) hk₀ hkN
  cases hc : η.case <;> constructor
  · intro h
    have hn := hnx (by simpa only [hc, holesB, Finset.mem_singleton] using h)
    simp only [markedGenericFlags, hc, Finset.mem_erase]
    exact (and_iff_right hn).trans hX
  · intro h
    have hn := hnt (by simpa only [hc, holesA, Finset.mem_singleton] using h)
    simp only [markedGenericFlags, hc, Finset.mem_erase]
    exact (and_iff_right hn).trans hY
  · intro h
    have hn := hnt (by simpa only [hc, holesB, Finset.mem_singleton] using h)
    simpa only [markedGenericFlags, hc, Finset.mem_insert, hn, false_or] using hX
  · intro h
    have hn := hnx (by simpa only [hc, holesA, Finset.mem_singleton] using h)
    simpa only [markedGenericFlags, hc, Finset.mem_insert, hn, false_or, x] using hY
  · intro h
    have hns : k % η.period ≠ s := fun e => h (by simp [holesB, e])
    have hnt' : k % η.period ≠ t := fun e => h (by simp [holesB, e])
    simp only [markedGenericFlags, hc, Finset.mem_insert, Finset.mem_erase, hnt hnt', false_or]
    exact (and_iff_right (hnx hns)).trans hX
  · intro _
    simpa only [markedGenericFlags, hc] using hY
  · intro _
    simpa only [markedGenericFlags, hc] using hX
  · intro h
    have hns : k % η.period ≠ s := fun e => h (by simp [holesA, e])
    have hnt' : k % η.period ≠ t := fun e => h (by simp [holesA, e])
    have hne : k ≠ (m : ℤ) * η.period + s := hnx hns
    simp only [markedGenericFlags, hc, Finset.mem_insert, Finset.mem_erase, hne, false_or]
    exact (and_iff_right (hnt hnt')).trans hY

private theorem generic_suffix_at {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) (a b : ℕ) (hb : 0 < b) {k : ℤ}
    (hk : 0 ≤ k) (hkN : k ≤ (span (markedRowCells η b) : ℤ)) :
    let d := (a : ℤ) * η.period
    let B := markedGenericFlags η s t b
    let A := markedGenericFlags η s t (a + b)
    (k + d ∈ A.1 ↔ k ∈ B.1) ∧ (k + d ∈ A.2 ↔ k ∈ B.2) := by
  intro d B A
  let j := k / η.period
  have hp := hη.period_pos
  have hab : 0 < a + b := by omega
  have hA := calibration_span hη hab
  have hB := calibration_span hη hb
  push_cast at hA
  rw [add_mul] at hA
  have hN : (span (markedRowCells η (a + b)) : ℤ) =
      (span (markedRowCells η b) : ℤ) + d := by dsimp only [d]; omega
  have hd : 0 ≤ d := mul_nonneg (by positivity) hp.le
  have hk' : 0 ≤ k + d := add_nonneg hk hd
  have hkN' : k + d ≤ (span (markedRowCells η (a + b)) : ℤ) := by omega
  have hres : (k + d) % η.period = k % η.period := Int.add_mul_emod_self_right ..
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk hp.le
  have he : k = j * η.period + k % η.period := by
    change k = (k / η.period) * η.period + k % η.period
    rw [mul_comm (k / η.period) η.period]
    exact (Int.mul_ediv_add_emod k η.period).symm
  have hjN : j ≤ (b : ℤ) := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right (show (b : ℤ) + 1 ≤ j by omega) hp.le
    rw [add_mul, one_mul] at hmul
    have hw : (η.width : ℤ) < η.period := hη.2.2.1.2
    have hr : 0 ≤ k % η.period := Int.emod_nonneg _ hp.ne'
    omega
  have hs' (u : ℤ) (h : k % η.period = u) : k = j * η.period + u := by rwa [h] at he
  have hl' (u : ℤ) (h : k % η.period = u) : k + d = (j + (a : ℤ)) * η.period + u := by
    rw [hs' u h, add_mul]
    dsimp only [d]
    ring
  have houterA : IsConnectedSkew (rowCells 0 (↑(a + b) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hab)
  have houterB : IsConnectedSkew (rowCells 0 (b : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hb)
  have houterSpan : (span (rowCells 0 (↑(a + b) : ℤ)) : ℤ) =
      (a : ℤ) + span (rowCells 0 (b : ℤ)) := by
    rw [SkewMarkedFactor.span_rowCells', SkewMarkedFactor.span_rowCells', Nat.cast_add]
  obtain ⟨hnX, hnY⟩ := native_words_suffix hη hph hf houterA houterB (by positivity : (0 : ℤ) ≤ a)
    houterSpan hk hkN
  obtain ⟨hsX, hsY⟩ := generic_off_ports hη hph hb hk hkN
  obtain ⟨hlX, hlY⟩ := generic_off_ports hη hph hab hk' hkN'
  have hor (h : k % η.period ∉ holesB η.case s t) : k + d ∈ A.1 ↔ k ∈ B.1 :=
    (hlX (by rwa [hres])).trans ((by rw [hnX h] :
      Xw (markedRowCells η (a + b)) (k + d) = 1 ↔ Xw (markedRowCells η b) k = 1).trans (hsX h).symm)
  have hoc (h : k % η.period ∉ holesA η.case s t) : k + d ∈ A.2 ↔ k ∈ B.2 :=
    (hlY (by rwa [hres])).trans ((by rw [hnY h] :
      Yw (markedRowCells η (a + b)) (k + d) = 1 ↔ Yw (markedRowCells η b) k = 1).trans (hsY h).symm)
  have hBport := markedGenericFlags_ports hη hph hb hj₀ hjN
  have hAport := markedGenericFlags_ports hη hph hab (j := j + (a : ℤ)) (by omega) (by omega)
  cases hcase : η.case <;> simp only [hcase] at hBport hAport
  · change j * η.period + s ∉ B.1 ∧ j * η.period + t ∉ B.2 at hBport
    change (j + (a : ℤ)) * η.period + s ∉ A.1 ∧ (j + (a : ℤ)) * η.period + t ∉ A.2 at hAport
    constructor
    · by_cases h : k % η.period = s
      · rw [hl' s h, hs' s h]
        exact iff_of_false hAport.1 hBport.1
      · exact hor (by simpa only [hcase, holesB, Finset.mem_singleton] using h)
    · by_cases h : k % η.period = t
      · rw [hl' t h, hs' t h]
        exact iff_of_false hAport.2 hBport.2
      · exact hoc (by simpa only [hcase, holesA, Finset.mem_singleton] using h)
  · change j * η.period + s ∈ B.2 ∧ j * η.period + t ∈ B.1 at hBport
    change (j + (a : ℤ)) * η.period + s ∈ A.2 ∧ (j + (a : ℤ)) * η.period + t ∈ A.1 at hAport
    constructor
    · by_cases h : k % η.period = t
      · rw [hl' t h, hs' t h]
        exact iff_of_true hAport.2 hBport.2
      · exact hor (by simpa only [hcase, holesB, Finset.mem_singleton] using h)
    · by_cases h : k % η.period = s
      · rw [hl' s h, hs' s h]
        exact iff_of_true hAport.1 hBport.1
      · exact hoc (by simpa only [hcase, holesA, Finset.mem_singleton] using h)
  · change j * η.period + s ∉ B.1 ∧ j * η.period + t ∈ B.1 at hBport
    change (j + (a : ℤ)) * η.period + s ∉ A.1 ∧ (j + (a : ℤ)) * η.period + t ∈ A.1 at hAport
    constructor
    · by_cases h : k % η.period = s
      · rw [hl' s h, hs' s h]
        exact iff_of_false hAport.1 hBport.1
      · by_cases h' : k % η.period = t
        · rw [hl' t h', hs' t h']
          exact iff_of_true hAport.2 hBport.2
        · exact hor (by simp [hcase, holesB, h, h'])
    · exact hoc (by simp [hcase, holesA])
  · change j * η.period + s ∈ B.2 ∧ j * η.period + t ∉ B.2 at hBport
    change (j + (a : ℤ)) * η.period + s ∈ A.2 ∧ (j + (a : ℤ)) * η.period + t ∉ A.2 at hAport
    constructor
    · exact hor (by simp [hcase, holesB])
    · by_cases h : k % η.period = s
      · rw [hl' s h, hs' s h]
        exact iff_of_true hAport.1 hBport.1
      · by_cases h' : k % η.period = t
        · rw [hl' t h', hs' t h']
          exact iff_of_false hAport.2 hBport.2
        · exact hoc (by simp [hcase, holesA, h, h'])

private theorem exact_suffix_of_membership {A B : Finset ℤ} {d N : ℤ}
    (hA : A ⊆ Finset.Icc 0 (N + d)) (hB : B ⊆ Finset.Icc 0 N)
    (h : ∀ k, 0 ≤ k → k ≤ N → (k + d ∈ A ↔ k ∈ B)) :
    A.filter (d ≤ ·) = B.image (· + d) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hz, hd⟩
    have hN := (Finset.mem_Icc.mp (hA hz)).2
    have he : z - d + d = z := sub_add_cancel _ _
    exact ⟨z - d, (h _ (by omega) (by omega)).mp (he.symm ▸ hz), he⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk₀, hkN⟩ := Finset.mem_Icc.mp (hB hk)
    exact ⟨(h k hk₀ hkN).mpr hk, by omega⟩

/-- Restricting the two complete generic beta lists to the terminal interval of `b`
periods gives exactly the translated shorter calibration. The cutoff retains the seam,
and the rightmost partial period is not discarded. -/
theorem markedGenericFlags_suffix {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) (a b : ℕ) (hb : 0 < b) :
    let d := (a : ℤ) * η.period
    let B := markedGenericFlags η s t b
    let A := markedGenericFlags η s t (a + b)
    A.1.filter (d ≤ ·) = B.1.image (· + d) ∧
      A.2.filter (d ≤ ·) = B.2.image (· + d) := by
  intro d B A
  have hab : 0 < a + b := by omega
  obtain ⟨hAr, hAc⟩ := markedGenericFlags_bounds hη hph hab
  obtain ⟨hBr, hBc⟩ := markedGenericFlags_bounds hη hph hb
  have hA := calibration_span hη hab
  have hB := calibration_span hη hb
  push_cast at hA
  rw [add_mul] at hA
  have hN : (span (markedRowCells η (a + b)) : ℤ) =
      (span (markedRowCells η b) : ℤ) + d := by dsimp only [d]; omega
  change A.1 ⊆ Finset.Icc 0 (span (markedRowCells η (a + b)) : ℤ) at hAr
  change A.2 ⊆ Finset.Icc 0 (span (markedRowCells η (a + b)) : ℤ) at hAc
  rw [hN] at hAr hAc
  exact ⟨exact_suffix_of_membership hAr hBr
    (fun _ hk hN => (generic_suffix_at hη hf hph a b hb hk hN).1),
    exact_suffix_of_membership hAc hBc
      (fun _ hk hN => (generic_suffix_at hη hf hph a b hb hk hN).2)⟩

private noncomputable def suffixEquiv {A B : Finset ℤ} {d : ℤ}
    (h : A.filter (d ≤ ·) = B.image (· + d)) : ↥B ≃ ↥(A.filter (d ≤ ·)) := by
  let move (k : ↥B) : ↥(A.filter (d ≤ ·)) :=
    ⟨(k : ℤ) + d, h.symm ▸ Finset.mem_image.mpr ⟨k, k.property, rfl⟩⟩
  apply Equiv.ofBijective move
  constructor
  · intro x y e
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val e)
  · intro y
    have hy : (y : ℤ) ∈ B.image (· + d) := (Finset.ext_iff.mp h (y : ℤ)).mp y.property
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- In the exact suffix row and column types, the restriction of the physical beta
matrix is the whole shorter calibrated matrix. The same translation moves both lists,
so the raw indices (including zero) agree before any solve or determinant is taken. -/
theorem markedGenericFlags_suffix_matrix {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) (a b : ℕ) (hb : 0 < b) :
    let d := (a : ℤ) * η.period
    let B := markedGenericFlags η s t b
    let A := markedGenericFlags η s t (a + b)
    ∃ (eR : ↥B.1 ≃ ↥(A.1.filter (d ≤ ·))) (eC : ↥B.2 ≃ ↥(A.2.filter (d ≤ ·))),
      (∀ i, (eR i : ℤ) = (i : ℤ) + d) ∧
      (∀ j, (eC j : ℤ) = (j : ℤ) + d) ∧
      (Matrix.of (fun (i : ↥A.1) (j : ↥A.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ)))).submatrix
        (fun i => ⟨(eR i : ℤ), (Finset.mem_filter.mp (eR i).property).1⟩)
        (fun j => ⟨(eC j : ℤ), (Finset.mem_filter.mp (eC j).property).1⟩) =
      Matrix.of (fun (i : ↥B.1) (j : ↥B.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ))) := by
  intro d B A
  obtain ⟨hr, hc⟩ := markedGenericFlags_suffix hη hf hph a b hb
  refine ⟨suffixEquiv hr, suffixEquiv hc, fun _ => rfl, fun _ => rfl, ?_⟩
  exact physicalBetaMatrix_submatrix_affine _ _ _ _ _ _ d (fun _ => rfl) (fun _ => rfl)

private theorem generic_first_at {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) {k : ℤ}
    (hk : 0 ≤ k) (hk' : k < η.period) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    (k ∈ A.1 ↔ k ∈ B.1) ∧ (k ∈ A.2 ↔ k ∈ B.2) := by
  intro B A
  have hp := hη.period_pos
  have hbound (v : ℕ) (hv : 0 < v) : k ≤ (span (markedRowCells η v) : ℤ) := by
    have he := calibration_span hη hv
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ v by omega) hp.le
    rw [one_mul] at hmul
    omega
  have hrow (v : ℕ) (hv : 0 < v) : IsConnectedSkew (rowCells 0 (v : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hv)
  obtain ⟨hLA, hLA'⟩ := native_words_first_period hη hph hf (hrow m hm)
    (hrow 1 Nat.one_pos) hk hk'
  obtain ⟨hGA, hGA'⟩ := generic_off_ports hη hph hm hk (hbound m hm)
  obtain ⟨hGB, hGB'⟩ := generic_off_ports hη hph Nat.one_pos hk (hbound 1 Nat.one_pos)
  have hor (h : k % η.period ∉ holesB η.case s t) : k ∈ A.1 ↔ k ∈ B.1 := by
    change k ∈ (markedGenericFlags η s t m).1 ↔ k ∈ (markedGenericFlags η s t 1).1
    rw [hGA h, hGB h, hLA h]
  have hoc (h : k % η.period ∉ holesA η.case s t) : k ∈ A.2 ↔ k ∈ B.2 := by
    change k ∈ (markedGenericFlags η s t m).2 ↔ k ∈ (markedGenericFlags η s t 1).2
    rw [hGA' h, hGB' h, hLA' h]
  have hm' : (0 : ℤ) ≤ m := by positivity
  have hpa := markedGenericFlags_ports hη hph hm (j := 0) le_rfl hm'
  have hpb := markedGenericFlags_ports hη hph Nat.one_pos (j := 0) le_rfl (by norm_num)
  rw [Int.emod_eq_of_lt hk hk'] at hor hoc
  cases hcase : η.case <;> simp only [hcase, zero_mul, zero_add] at hpa hpb
  · change s ∉ A.1 ∧ t ∉ A.2 at hpa
    change s ∉ B.1 ∧ t ∉ B.2 at hpb
    constructor
    · by_cases h : k = s
      · subst k
        exact iff_of_false hpa.1 hpb.1
      · exact hor (by simpa only [hcase, holesB, Finset.mem_singleton] using h)
    · by_cases h : k = t
      · subst k
        exact iff_of_false hpa.2 hpb.2
      · exact hoc (by simpa only [hcase, holesA, Finset.mem_singleton] using h)
  · change s ∈ A.2 ∧ t ∈ A.1 at hpa
    change s ∈ B.2 ∧ t ∈ B.1 at hpb
    constructor
    · by_cases h : k = t
      · subst k
        exact iff_of_true hpa.2 hpb.2
      · exact hor (by simpa only [hcase, holesB, Finset.mem_singleton] using h)
    · by_cases h : k = s
      · subst k
        exact iff_of_true hpa.1 hpb.1
      · exact hoc (by simpa only [hcase, holesA, Finset.mem_singleton] using h)
  · change s ∉ A.1 ∧ t ∈ A.1 at hpa
    change s ∉ B.1 ∧ t ∈ B.1 at hpb
    constructor
    · by_cases h : k = s
      · subst k
        exact iff_of_false hpa.1 hpb.1
      · by_cases h' : k = t
        · subst k
          exact iff_of_true hpa.2 hpb.2
        · exact hor (by simp [hcase, holesB, h, h'])
    · exact hoc (by simp [hcase, holesA])
  · change s ∈ A.2 ∧ t ∉ A.2 at hpa
    change s ∈ B.2 ∧ t ∉ B.2 at hpb
    constructor
    · exact hor (by simp [hcase, holesB])
    · by_cases h : k = s
      · subst k
        exact iff_of_true hpa.1 hpb.1
      · by_cases h' : k = t
        · subst k
          exact iff_of_false hpa.2 hpb.2
        · exact hoc (by simp [hcase, holesA, h, h'])

/-- The first whole period has exactly the same generic flags at every positive length. -/
theorem markedGenericFlags_first_period {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    A.1.filter (· < η.period) = B.1.filter (· < η.period) ∧
      A.2.filter (· < η.period) = B.2.filter (· < η.period) := by
  intro B A
  obtain ⟨hA, hA'⟩ := markedGenericFlags_bounds hη hph hm
  obtain ⟨hB, hB'⟩ := markedGenericFlags_bounds hη hph Nat.one_pos
  have eq {X Y : Finset ℤ} {N M : ℤ} (hX : X ⊆ Finset.Icc 0 N) (hY : Y ⊆ Finset.Icc 0 M)
      (h : ∀ k, 0 ≤ k → k < η.period → (k ∈ X ↔ k ∈ Y)) :
      X.filter (· < η.period) = Y.filter (· < η.period) := by
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(h k (Finset.mem_Icc.mp (hX h₁)).1 h₂).mp h₁, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨(h k (Finset.mem_Icc.mp (hY h₁)).1 h₂).mpr h₁, h₂⟩⟩
  exact ⟨eq hA hB (fun _ h₁ h₂ => (generic_first_at hη hf hph hm h₁ h₂).1),
    eq hA' hB' (fun _ h₁ h₂ => (generic_first_at hη hf hph hm h₁ h₂).2)⟩

private theorem cardinality_from_periods (S : ℕ → Finset ℤ) (f : ℤ)
    (hfirst : ∀ m > 0, (S m).filter (· < f) = (S 1).filter (· < f))
    (hsuffix : ∀ m > 0, (S (m + 1)).filter (f ≤ ·) = (S m).image (· + f)) :
    ∀ m > 0, (S m).card =
      m * ((S 1).filter (· < f)).card + ((S 1).filter (f ≤ ·)).card := by
  have hsplit (m : ℕ) :
      (S m).card = ((S m).filter (· < f)).card + ((S m).filter (f ≤ ·)).card := by
    simpa only [not_lt] using (Finset.card_filter_add_card_filter_not (s := S m) (· < f)).symm
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro _
    by_cases hm : m = 0
    · subst m
      simpa only [Nat.zero_add, one_mul] using hsplit 1
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    calc
      _ = ((S 1).filter (· < f)).card + (S m).card := by
        rw [hsplit (m + 1), hfirst (m + 1) (by omega), hsuffix m hm',
          Finset.card_image_of_injective _ (add_left_injective f)]
      _ = _ := by rw [ih hm', Nat.add_mul, one_mul]; omega

/-- Each shorter calibration loses only whole-period generic flags; both last partial
blocks contribute the same constants at every positive length. -/
theorem markedGenericFlags_card_periods {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    A.1.card = m * (B.1.filter (· < η.period)).card + (B.1.filter (η.period ≤ ·)).card ∧
      A.2.card = m * (B.2.filter (· < η.period)).card + (B.2.filter (η.period ≤ ·)).card := by
  refine ⟨cardinality_from_periods (fun j => (markedGenericFlags η s t j).1) η.period
    (fun _ h => (markedGenericFlags_first_period hη hf hph h).1) ?_ m hm,
    cardinality_from_periods (fun j => (markedGenericFlags η s t j).2) η.period
    (fun _ h => (markedGenericFlags_first_period hη hf hph h).2) ?_ m hm⟩
  · intro j hj
    simpa only [Nat.cast_one, one_mul, Nat.add_comm 1 j] using
      (markedGenericFlags_suffix hη hf hph 1 j hj).1
  · intro j hj
    simpa only [Nat.cast_one, one_mul, Nat.add_comm 1 j] using
      (markedGenericFlags_suffix hη hf hph 1 j hj).2

private theorem indicator_eq_bit {p : Prop} [Decidable p] {z : ℤ}
    (hz : z = 0 ∨ z = 1) (h : p ↔ z = 1) : (if p then 1 else 0) = z := by
  rcases hz with hz | hz
  · rw [ite_eq_right (fun hp => by have := h.mp hp; omega), hz]
  · rw [ite_eq_left (h.mpr hz), hz]

private theorem beta_height_eq_hwd {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk : 0 ≤ k) (hkN : k ≤ (span D : ℤ)) :
    SkewRibbonPeriod.height (betaX D) (betaY D) k = hwd D k := by
  have read (z : ℤ) (hz : 0 ≤ z) (hzN : z ≤ (span D : ℤ)) :
      SkewRibbonPeriod.indicator (betaX D) z = Xw D z ∧
      SkewRibbonPeriod.indicator (betaY D) z = Yw D z := by
    obtain ⟨hX, hY⟩ := native_beta_words hD hz hzN
    exact ⟨indicator_eq_bit (Xw_bit hD hz hzN) hX, indicator_eq_bit (Yw_bit hD hz hzN) hY⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction n with
  | zero =>
    have empty_below {S : Finset ℤ} (hS : S ⊆ Finset.Icc 0 (span D : ℤ)) :
        S.filter (· ≤ (-1 : ℤ)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun z hz hle => ?_
      have h₀ := (Finset.mem_Icc.mp (hS hz)).1
      omega
    obtain ⟨hX, hY⟩ := native_beta_bounds hD
    have h₀ : SkewRibbonPeriod.height (betaX D) (betaY D) (-1) = 0 := by
      simp only [SkewRibbonPeriod.height, empty_below hX, empty_below hY,
        Finset.card_empty, Nat.cast_zero, sub_zero]
    obtain ⟨hx, hy⟩ := read 0 le_rfl (by positivity)
    have he := SkewRibbonPeriod.height_step (betaX D) (betaY D) 0
    rw [zero_sub, h₀, sub_zero, hx, hy, Xw_zero, Yw_zero, sub_zero] at he
    simpa only [Nat.cast_zero, hwd_zero] using he
  | succ n ih =>
    have hk' : (n : ℤ) + 1 ≤ (span D : ℤ) := by exact_mod_cast hkN
    have hold := ih (by positivity) (by omega)
    obtain ⟨hx, hy⟩ := read ((n : ℤ) + 1) (by positivity) hk'
    have he := SkewRibbonPeriod.height_step (betaX D) (betaY D) ((n : ℤ) + 1)
    rw [add_sub_cancel_right, hold, hx, hy] at he
    rw [Nat.cast_succ, hwd_succ D (by positivity)]
    omega

/-- The first whole period has the same number of generic row and column flags.
The actual marked row has sampled height one; removing the active initial port
lowers it to zero before the active terminal port. -/
theorem markedGenericFlags_prefix_card_eq {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t m
    (B.1.filter (· < η.period)).card = (B.2.filter (· < η.period)).card := by
  intro B
  have hrow : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hpos : (0 : ℤ) < (span (rowCells 0 (m : ℤ)) : ℤ) := by
    rw [SkewMarkedFactor.span_rowCells']
    exact_mod_cast hm
  have hsamp := (hη.hwd_compose_private hf hrow (j := 0) le_rfl hpos).2
  change hwd (markedRowCells η m) (0 * η.period + η.period - 1) = _ at hsamp
  simp only [zero_mul, zero_add, hwd_zero] at hsamp
  have hspan := calibration_span hη hm
  have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m by omega) hη.period_pos.le
  rw [one_mul] at hmul
  have hheight := beta_height_eq_hwd (calibration_connected hη hm)
    (show 0 ≤ η.period - 1 by omega)
    (show η.period - 1 ≤ (span (markedRowCells η m) : ℤ) by omega)
  rw [hsamp] at hheight
  obtain ⟨⟨hs₀, _, _, htN⟩, _, _, _, _, hw⟩ := hph.facts hη
  have ht : t ≤ η.period - 1 := by omega
  have hx : ¬ (m : ℤ) * η.period + s ≤ η.period - 1 := by omega
  have hg := (markedGenericFlags_height hη hph hm).2 (η.period - 1)
  change SkewRibbonPeriod.height B.1 B.2 (η.period - 1) =
    SkewRibbonPeriod.height (betaX (markedRowCells η m)) (betaY (markedRowCells η m)) (η.period - 1) -
      (if t ≤ η.period - 1 then 1 else 0) + (if (m : ℤ) * η.period + s ≤ η.period - 1 then 1 else 0) at hg
  rw [hheight, ite_eq_left ht, ite_eq_right hx] at hg
  have filt (U : Finset ℤ) : U.filter (· ≤ η.period - 1) = U.filter (· < η.period) :=
    Finset.filter_congr fun _ _ => by omega
  unfold SkewRibbonPeriod.height at hg
  rw [filt B.1, filt B.2] at hg
  omega

/-- The complete generic basis at positive length consists of the one-period basis
and one balanced whole-period contribution for each additional outer level. -/
theorem markedGenericFlags_card {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    let ℓ := (B.1.filter (· < η.period)).card
    A.1.card = (m - 1) * ℓ + B.1.card ∧ A.2.card = (m - 1) * ℓ + B.2.card := by
  intro B A ℓ
  obtain ⟨hr, hc⟩ := markedGenericFlags_card_periods hη hf hph hm
  have hs (U : Finset ℤ) : U.card = (U.filter (· < η.period)).card + (U.filter (η.period ≤ ·)).card := by
    simpa only [not_lt] using
      (Finset.card_filter_add_card_filter_not (s := U) (· < η.period)).symm
  have hm' (k : ℕ) : m * k = (m - 1) * k + k := by
    have e : m - 1 + 1 = m := by omega
    calc
      m * k = (m - 1 + 1) * k := by rw [e]
      _ = _ := by rw [Nat.add_mul, one_mul]
  change A.1.card = m * ℓ + (B.1.filter (η.period ≤ ·)).card at hr
  change A.2.card = m * (B.2.filter (· < η.period)).card + (B.2.filter (η.period ≤ ·)).card at hc
  have hp := markedGenericFlags_prefix_card_eq hη hf hph (m := 1) Nat.one_pos
  change ℓ = (B.2.filter (· < η.period)).card at hp
  constructor
  · rw [hr, hm', hs B.1]
    change (m - 1) * ℓ + ℓ + _ = (m - 1) * ℓ + (ℓ + _)
    exact Nat.add_assoc _ _ _
  · rw [hc, ← hp, hm', hs B.2, ← hp, Nat.add_assoc]

private theorem marked_prefix_of_native_words {η : MarkedInner} (hη : η.IsLegal)
    {s t : ℤ} (hph : η.HasPhases s t) {a m : ℕ} (ha : 0 < a) (ham : a ≤ m)
    (hwords : ∀ k : ℤ, 0 ≤ k → k ≤ (a : ℤ) * η.period + η.widthZ →
      (k % η.period ∉ holesB η.case s t →
        Xw (markedRowCells η m) k = Xw (markedRowCells η a) k) ∧
      (k % η.period ∉ holesA η.case s t →
        Yw (markedRowCells η m) k = Yw (markedRowCells η a) k)) :
    let d := (a : ℤ) * η.period + η.widthZ
    let A := markedGenericFlags η s t m
    let B := markedGenericFlags η s t a
    A.1.filter (· ≤ d) = B.1 ∧ A.2.filter (· ≤ d) = B.2 := by
  intro d A B
  have hm : 0 < m := ha.trans_le ham
  have hp := hη.period_pos
  have hw : η.widthZ < η.period := hη.2.2.1.2
  have hs : (span (markedRowCells η a) : ℤ) = d := calibration_span hη ha
  have hlarge : d ≤ (span (markedRowCells η m) : ℤ) := by
    have h := mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ m by exact_mod_cast ham) hp.le
    have hn : (span (markedRowCells η m) : ℤ) = (m : ℤ) * η.period + η.widthZ :=
      calibration_span hη hm
    change (a : ℤ) * η.period + η.widthZ ≤ _
    omega
  have at_flag (k : ℤ) (hk : 0 ≤ k) (hkN : k ≤ d) :
      (k ∈ A.1 ↔ k ∈ B.1) ∧ (k ∈ A.2 ↔ k ∈ B.2) := by
    let q := k / η.period
    have hq₀ : 0 ≤ q := Int.ediv_nonneg hk hp.le
    have hqN : q ≤ (a : ℤ) := by
      have hcut : k < ((a : ℤ) + 1) * η.period := by
        rw [add_mul, one_mul]
        change k ≤ (a : ℤ) * η.period + η.widthZ at hkN
        omega
      have hq : q < (a : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr hcut
      omega
    have h₁ (u : ℤ) (h : k % η.period = u) : k = q * η.period + u := by
      rw [← h, mul_comm]
      exact (Int.mul_ediv_add_emod k η.period).symm
    obtain ⟨hX, hY⟩ := hwords k hk hkN
    obtain ⟨hAX, hAY⟩ := generic_off_ports hη hph hm hk (hkN.trans hlarge)
    obtain ⟨hBX, hBY⟩ := generic_off_ports hη hph ha hk (hkN.trans_eq hs.symm)
    have hor (h : k % η.period ∉ holesB η.case s t) : k ∈ A.1 ↔ k ∈ B.1 := by
      change k ∈ (markedGenericFlags η s t m).1 ↔ k ∈ (markedGenericFlags η s t a).1
      rw [hAX h, hBX h, hX h]
    have hoc (h : k % η.period ∉ holesA η.case s t) : k ∈ A.2 ↔ k ∈ B.2 := by
      change k ∈ (markedGenericFlags η s t m).2 ↔ k ∈ (markedGenericFlags η s t a).2
      rw [hAY h, hBY h, hY h]
    have hpa := markedGenericFlags_ports hη hph hm hq₀
      (hqN.trans (show (a : ℤ) ≤ m by exact_mod_cast ham))
    have hpb := markedGenericFlags_ports hη hph ha hq₀ hqN
    cases he : η.case <;> simp only [he] at hpa hpb
    · change q * η.period + s ∉ A.1 ∧ q * η.period + t ∉ A.2 at hpa
      change q * η.period + s ∉ B.1 ∧ q * η.period + t ∉ B.2 at hpb
      constructor
      · by_cases h : k % η.period = s
        · rw [h₁ s h]
          exact iff_of_false hpa.1 hpb.1
        · exact hor (by simpa only [he, holesB, Finset.mem_singleton] using h)
      · by_cases h : k % η.period = t
        · rw [h₁ t h]
          exact iff_of_false hpa.2 hpb.2
        · exact hoc (by simpa only [he, holesA, Finset.mem_singleton] using h)
    · change q * η.period + s ∈ A.2 ∧ q * η.period + t ∈ A.1 at hpa
      change q * η.period + s ∈ B.2 ∧ q * η.period + t ∈ B.1 at hpb
      constructor
      · by_cases h : k % η.period = t
        · rw [h₁ t h]
          exact iff_of_true hpa.2 hpb.2
        · exact hor (by simpa only [he, holesB, Finset.mem_singleton] using h)
      · by_cases h : k % η.period = s
        · rw [h₁ s h]
          exact iff_of_true hpa.1 hpb.1
        · exact hoc (by simpa only [he, holesA, Finset.mem_singleton] using h)
    · change q * η.period + s ∉ A.1 ∧ q * η.period + t ∈ A.1 at hpa
      change q * η.period + s ∉ B.1 ∧ q * η.period + t ∈ B.1 at hpb
      constructor
      · by_cases h : k % η.period = s
        · rw [h₁ s h]
          exact iff_of_false hpa.1 hpb.1
        · by_cases h' : k % η.period = t
          · rw [h₁ t h']
            exact iff_of_true hpa.2 hpb.2
          · exact hor (by simp [he, holesB, h, h'])
      · exact hoc (by simp [he, holesA])
    · change q * η.period + s ∈ A.2 ∧ q * η.period + t ∉ A.2 at hpa
      change q * η.period + s ∈ B.2 ∧ q * η.period + t ∉ B.2 at hpb
      constructor
      · exact hor (by simp [he, holesB])
      · by_cases h : k % η.period = s
        · rw [h₁ s h]
          exact iff_of_true hpa.1 hpb.1
        · by_cases h' : k % η.period = t
          · rw [h₁ t h']
            exact iff_of_false hpa.2 hpb.2
          · exact hoc (by simp [he, holesA, h, h'])
  obtain ⟨hAX, hAY⟩ := markedGenericFlags_bounds hη hph hm
  obtain ⟨hBX, hBY⟩ := markedGenericFlags_bounds hη hph ha
  have finish {X Y : Finset ℤ} (hX : X ⊆ Finset.Icc 0 (span (markedRowCells η m) : ℤ))
      (hY : Y ⊆ Finset.Icc 0 (span (markedRowCells η a) : ℤ))
      (h : ∀ k, 0 ≤ k → k ≤ d → (k ∈ X ↔ k ∈ Y)) :
      X.filter (· ≤ d) = Y := by
    ext k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hN⟩
      exact (h k (Finset.mem_Icc.mp (hX hk)).1 hN).mp hk
    · intro hk
      obtain ⟨hk₀, hkN⟩ := Finset.mem_Icc.mp (hY hk)
      have hN := hkN.trans_eq hs
      exact ⟨(h k hk₀ hN).mpr hk, hN⟩
  exact ⟨finish hAX hBX (fun _ hk hN => (at_flag _ hk hN).1),
    finish hAY hBY (fun _ hk hN => (at_flag _ hk hN).2)⟩

/-- The complete generic prefix through the shorter marked row's terminal cap is
literally that shorter row's calibration, with neither beta list translated. -/
theorem markedGenericFlags_prefix {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    let d := (a : ℤ) * η.period + η.widthZ
    let A := markedGenericFlags η s t m
    let B := markedGenericFlags η s t a
    A.1.filter (· ≤ d) = B.1 ∧ A.2.filter (· ≤ d) = B.2 := by
  apply marked_prefix_of_native_words hη hph ha ham
  intro k hk hkN
  have hm := ha.trans_le ham
  have hD : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hE : IsConnectedSkew (rowCells 0 (a : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast ha)
  have hdiff : (0 : ℤ) ≤ (m : ℤ) - a := by omega
  have hspan : (span (rowCells 0 (m : ℤ)) : ℤ) =
      (m : ℤ) - a + span (rowCells 0 (a : ℤ)) := by
    rw [SkewMarkedFactor.span_rowCells', SkewMarkedFactor.span_rowCells', sub_add_cancel]
  have hcut : (span (markedRowCells η a) : ℤ) = (a : ℤ) * η.period + η.widthZ :=
    calibration_span hη ha
  exact native_words_prefix hη hph hf hD hE hdiff hspan hk (hkN.trans_eq hcut.symm)

private def prefixEquiv {A B : Finset ℤ} {d : ℤ}
    (h : A.filter (· ≤ d) = B) : ↥B ≃ ↥(A.filter (· ≤ d)) where
  toFun x := ⟨(x : ℤ), (Finset.ext_iff.mp h (x : ℤ)).mpr x.property⟩
  invFun x := ⟨(x : ℤ), (Finset.ext_iff.mp h (x : ℤ)).mp x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem prefix_matrix_of_flags {A B : Finset ℤ × Finset ℤ} {d : ℤ}
    (hr : A.1.filter (· ≤ d) = B.1) (hc : A.2.filter (· ≤ d) = B.2) :
    ∃ (eR : ↥B.1 ≃ ↥(A.1.filter (· ≤ d))) (eC : ↥B.2 ≃ ↥(A.2.filter (· ≤ d))),
      (∀ i, (eR i : ℤ) = (i : ℤ)) ∧ (∀ j, (eC j : ℤ) = (j : ℤ)) ∧
      (Matrix.of (fun (i : ↥A.1) (j : ↥A.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ)))).submatrix
        (fun i => ⟨(eR i : ℤ), (Finset.mem_filter.mp (eR i).property).1⟩)
        (fun j => ⟨(eC j : ℤ), (Finset.mem_filter.mp (eC j).property).1⟩) =
      Matrix.of (fun (i : ↥B.1) (j : ↥B.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ))) := by
  refine ⟨prefixEquiv hr, prefixEquiv hc, fun _ => rfl, fun _ => rfl, ?_⟩
  exact physicalBetaMatrix_submatrix_affine _ _ _ _ _ _ 0 (fun i => (add_zero (i : ℤ)).symm)
    (fun j => (add_zero (j : ℤ)).symm)

/-- The physical prefix matrix, in the actual restricted index types, is the full
shorter marked calibration. Both index equivalences preserve the integer labels. -/
theorem markedGenericFlags_prefix_matrix {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    let d := (a : ℤ) * η.period + η.widthZ
    let A := markedGenericFlags η s t m
    let B := markedGenericFlags η s t a
    ∃ (eR : ↥B.1 ≃ ↥(A.1.filter (· ≤ d))) (eC : ↥B.2 ≃ ↥(A.2.filter (· ≤ d))),
      (∀ i, (eR i : ℤ) = (i : ℤ)) ∧ (∀ j, (eC j : ℤ) = (j : ℤ)) ∧
      (Matrix.of (fun (i : ↥A.1) (j : ↥A.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ)))).submatrix
        (fun i => ⟨(eR i : ℤ), (Finset.mem_filter.mp (eR i).property).1⟩)
        (fun j => ⟨(eC j : ℤ), (Finset.mem_filter.mp (eC j).property).1⟩) =
      Matrix.of (fun (i : ↥B.1) (j : ↥B.2) =>
        letterOf physicalCoframeLetters ((i : ℤ) - (j : ℤ))) := by
  obtain ⟨hr, hc⟩ := markedGenericFlags_prefix hη hf hph ha ham
  exact prefix_matrix_of_flags hr hc

private theorem card_before_translation {A B : Finset ℤ} {q r : ℤ} {w : ℕ}
    (h : A.filter (q ≤ ·) = B.image (· + q)) (hr : 0 ≤ r)
    (hcard : A.card = w + B.card) :
    (A.filter (· < q + r)).card = w + (B.filter (· < r)).card := by
  have hbelow : (A.filter (· < q)).card = w := by
    have hp := Finset.card_filter_add_card_filter_not (s := A) (· < q)
    simp only [not_lt, h, Finset.card_image_of_injective _ (add_left_injective q)] at hp
    omega
  have e₀ : (A.filter (· < q + r)).filter (· < q) = A.filter (· < q) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hk, _⟩, hl⟩
      exact ⟨hk, hl⟩
    · rintro ⟨hk, hl⟩
      exact ⟨⟨hk, by omega⟩, hl⟩
  have e₁ : (A.filter (· < q + r)).filter (q ≤ ·) =
      (A.filter (q ≤ ·)).filter (· < q + r) := by
    ext k
    simp only [Finset.mem_filter]
    tauto
  have e₂ : (B.image (· + q)).filter (· < q + r) = (B.filter (· < r)).image (· + q) := by
    rw [Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun x _ => by omega
  have hp := Finset.card_filter_add_card_filter_not (s := A.filter (· < q + r)) (· < q)
  simp only [not_lt, e₀, e₁, hbelow, h, e₂,
    Finset.card_image_of_injective _ (add_left_injective q)] at hp
  exact hp.symm

private theorem card_after_translation {A B : Finset ℤ} {q r : ℤ}
    (h : A.filter (q ≤ ·) = B.image (· + q)) (hr : 0 ≤ r) :
    (A.filter (q + r < ·)).card = (B.filter (r < ·)).card := by
  have ht : A.filter (q + r < ·) = (A.filter (q ≤ ·)).filter (q + r < ·) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, ht⟩
      exact ⟨⟨hk, by omega⟩, ht⟩
    · rintro ⟨⟨hk, _⟩, ht⟩
      exact ⟨hk, ht⟩
  have hfilter : (B.image (· + q)).filter (q + r < ·) = (B.filter (r < ·)).image (· + q) := by
    rw [Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun x _ => by omega
  rw [ht, h, hfilter, Finset.card_image_of_injective _ (add_left_injective q)]

/-- In the actual one-row probe, the initial flag-count cut is fixed. The terminal
cut has exactly `(m-1)` balanced periods below it, and its upper flag count is fixed.
These are counts in the complete generic lists, before inserting or selecting a port. -/
theorem markedGenericFlags_one_row_cuts {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    let ℓ := (B.1.filter (· < η.period)).card
    let x := (m : ℤ) * η.period + s
    let x₁ := η.period + s
    (A.1.filter (· < t)).card = (B.1.filter (· < t)).card ∧
    (A.2.filter (· < t)).card = (B.2.filter (· < t)).card ∧
    (A.1.filter (· < x)).card = (m - 1) * ℓ + (B.1.filter (· < x₁)).card ∧
    (A.2.filter (· < x)).card = (m - 1) * ℓ + (B.2.filter (· < x₁)).card ∧
    (A.1.filter (x < ·)).card = (B.1.filter (x₁ < ·)).card ∧
    (A.2.filter (x < ·)).card = (B.2.filter (x₁ < ·)).card := by
  intro B A ℓ x x₁
  let q := ((m - 1 : ℕ) : ℤ) * η.period
  have hma : m - 1 + 1 = m := by omega
  have hcast : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast hma.symm
  have hx : x = q + x₁ := by
    dsimp only [x, q, x₁]
    rw [hcast, add_mul, one_mul]
    ring
  obtain ⟨⟨hs₀, _, _, htN⟩, _, _, _, _, hwidth⟩ := hph.facts hη
  have hpos : 0 ≤ x₁ := by dsimp only [x₁]; have := hη.period_pos; omega
  have ht : t < η.period := htN.trans_lt hwidth
  have restrict (U : Finset ℤ) : (U.filter (· < η.period)).filter (· < t) = U.filter (· < t) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hk, _⟩, hkt⟩
      exact ⟨hk, hkt⟩
    · rintro ⟨hk, hkt⟩
      exact ⟨⟨hk, hkt.trans ht⟩, hkt⟩
  obtain ⟨hfr, hfc⟩ := markedGenericFlags_first_period hη hf hph hm
  have initial {U V : Finset ℤ} (h : U.filter (· < η.period) = V.filter (· < η.period)) :
      (U.filter (· < t)).card = (V.filter (· < t)).card := by
    rw [← restrict U, ← restrict V, h]
  obtain ⟨hsr, hsc⟩ := markedGenericFlags_suffix hη hf hph (m - 1) 1 Nat.one_pos
  rw [hma] at hsr hsc
  obtain ⟨hcr, hcc⟩ := markedGenericFlags_card hη hf hph hm
  rw [hx]
  exact ⟨initial hfr, initial hfc, card_before_translation hsr hpos hcr,
    card_before_translation hsc hpos hcc, card_after_translation hsr hpos,
    card_after_translation hsc hpos⟩

/-- Sorting one last slot into a descending label list costs exactly the number of slots
after its sorted position. The other positions retain their relative order. -/
theorem one_port_sort_sign {n : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (hmono : StrictMono (p ∘ Fin.castSucc)) :
    p.sign = (-1 : ℤˣ) ^ (n - (p (Fin.last n)).val) := by
  cases n with
  | zero =>
    have h : p = Equiv.refl _ := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      have h₁ := (p i).isLt
      have h₂ := i.isLt
      change (p i).val = i.val
      omega
    simp [h]
  | succ n =>
    let z := p (Fin.last (n + 1))
    let q := (finRotate (n + 2)).trans (Equiv.Perm.decomposeFin'Symm z (Equiv.refl _))
    have hlast : q (Fin.last (n + 1)) = z := by
      simp only [q, Equiv.trans_apply, finRotate_last, Equiv.Perm.decomposeFin'Symm_zero]
    have hcast (i : Fin (n + 1)) : q i.castSucc = z.succAbove i := by
      have hr : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simp only [q, Equiv.trans_apply, hr, Equiv.Perm.decomposeFin'Symm_succ, Equiv.refl_apply]
    have hRange : Set.range (p ∘ Fin.castSucc) = Set.range z.succAbove := by
      ext w
      change (∃ i : Fin (n + 1), p i.castSucc = w) ↔
        (∃ i : Fin (n + 1), z.succAbove i = w)
      rw [Fin.exists_succAbove_eq_iff]
      constructor
      · rintro ⟨i, rfl⟩ e
        exact (Fin.castSucc_lt_last i).ne (p.injective e)
      · intro hz
        obtain ⟨u, hu⟩ := p.surjective w
        have h := fun e : u = Fin.last (n + 1) => hz (hu.symm.trans (congrArg p e))
        exact ⟨u.castPred h, by simpa only [Function.comp_apply, Fin.castSucc_castPred] using hu⟩
    have hs := (hmono.range_inj_of_wellFoundedLT (Fin.strictMono_succAbove z)).mp hRange
    have he : p = q := by
      apply Equiv.ext
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast.symm
      · exact (congrFun hs j).trans (hcast j).symm
    rw [he, hlast]
    simp only [q, Equiv.Perm.sign_trans, Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.sign_refl,
      mul_one, sign_finRotate, show n + 2 - 1 = n + 1 by omega]
    have hz : z.val ≤ n + 1 := Nat.lt_succ_iff.mp z.isLt
    have hw : n + 1 = (n + 1 - z.val) + z.val := (Nat.sub_add_cancel hz).symm
    conv_lhs => arg 2; rw [hw, pow_add]
    calc
      _ = ((-1 : ℤˣ) ^ z.val * (-1 : ℤˣ) ^ z.val) * (-1 : ℤˣ) ^ (n + 1 - z.val) :=
        by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]

/-- In a descending enumeration, the last-slot sorting sign is determined by the
number of actual labels smaller than the inserted one. -/
theorem one_port_sort_sign_of_labels {n : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (hmono : StrictMono (p ∘ Fin.castSucc)) (v : Fin (n + 1) → ℤ) (hv : StrictAnti v) :
    p.sign = (-1 : ℤˣ) ^ ((Finset.univ.image v).filter (· < v (p (Fin.last n)))).card := by
  let z := p (Fin.last n)
  have h : (Finset.univ.image v).filter (· < v z) = (Finset.Ioi z).image v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hv.lt_iff_gt.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hv hi⟩
  rw [one_port_sort_sign p hmono, h, Finset.card_image_of_injective _ hv.injective, Fin.card_Ioi,
    Nat.add_sub_cancel]

/-- The exact two-axis determinant sign for an insert-insert one-pair border.
Both permutations put the old generic slots and the final inserted slot into the
specified descending arrays. The sign holds for every entry reading, hence for all caps. -/
theorem one_row_insert_insert_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y : Fin n → ℤ) (x y : ℤ)
    (R C : Fin (n + 1) → ℤ) (hR : StrictAnti R) (hC : StrictAnti C)
    (p q : Equiv.Perm (Fin (n + 1))) (hp : StrictMono (p ∘ Fin.castSucc))
    (hq : StrictMono (q ∘ Fin.castSucc))
    (hr : ∀ i : Fin n, R (p i.castSucc) = X i) (hrx : R (p (Fin.last n)) = x)
    (hc : ∀ j : Fin n, C (q j.castSucc) = Y j) (hcy : C (q (Fin.last n)) = y)
    (hrange : Finset.univ.image R = insert x (Finset.univ.image X))
    (hcrange : Finset.univ.image C = insert y (Finset.univ.image Y)) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) true true).det =
      (-1 : K) ^ (((Finset.univ.image X).filter (· < x)).card +
        ((Finset.univ.image Y).filter (· < y)).card) *
        (Matrix.of fun i j => a (R i) (C j)).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => a (R i) (C j)
  have h : coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) true true =
      (M.submatrix p q).submatrix e e := by
    rw [coordinatePortBorder_hh]
    apply Matrix.ext
    intro i j
    have er (i : Fin n ⊕ Fin 1) : R (p (e i)) = Sum.elim X (fun _ : Fin 1 => x) i := by
      rcases i with i | i
      · exact hr i
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hrx
    have ec (i : Fin n ⊕ Fin 1) : C (q (e i)) = Sum.elim Y (fun _ : Fin 1 => y) i := by
      rcases i with i | i
      · exact hc i
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hcy
    change a (Sum.elim X (fun _ : Fin 1 => x) i) (Sum.elim Y (fun _ : Fin 1 => y) j) =
      a (R (p (e i))) (C (q (e j)))
    rw [er, ec]
  have hM : M.submatrix p q = (M.submatrix id q).submatrix p id := rfl
  have hRcount : ((Finset.univ.image R).filter (· < x)).card =
      ((Finset.univ.image X).filter (· < x)).card := by
    rw [hrange]
    have e : (insert x (Finset.univ.image X)).filter (· < x) =
        (Finset.univ.image X).filter (· < x) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact ⟨hz, hlt⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨Or.inr hz, hlt⟩
    rw [e]
  have hCcount : ((Finset.univ.image C).filter (· < y)).card =
      ((Finset.univ.image Y).filter (· < y)).card := by
    rw [hcrange]
    have e : (insert y (Finset.univ.image Y)).filter (· < y) =
        (Finset.univ.image Y).filter (· < y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact ⟨hz, hlt⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨Or.inr hz, hlt⟩
    rw [e]
  have hps := one_port_sort_sign_of_labels p hp R hR
  have hqs := one_port_sort_sign_of_labels q hq C hC
  rw [hrx, hRcount] at hps
  rw [hcy, hCcount] at hqs
  rw [h, Matrix.det_submatrix_equiv_self e, hM, Matrix.det_permute, Matrix.det_permute', hps, hqs]
  push_cast
  rw [pow_add, mul_assoc]

/-- The four one-pair order exponents, with deleting a slot counted from its descending
index. For the horizontal/vertical splice the pair of removed-slot indices is reduced
modulo two before evaluating the sign. -/
def oneRowPortOrderExponent (ac : AttachCase) (X Y : Finset ℤ) (x y : ℤ) : ℕ :=
  match ac with
  | .a => (X.filter (· < x)).card + (Y.filter (· < y)).card
  | .b => (X.card - 1 - (X.filter (· < y)).card) + (Y.filter (x < ·)).card + 1
  | .c => (X.filter (· < x)).card + (X.filter (· < y)).card
  | .d => X.card + (Y.filter (x < ·)).card + (Y.filter (· < y)).card

private theorem card_strict_cut_lt {U : Finset ℤ} {k : ℤ} (hk : k ∈ U) :
    (U.filter (· < k)).card < U.card := by
  have hs : U.filter (· < k) ⊆ U.erase k := by
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨hlt.ne, hx⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hk] at hc
  have hp := Finset.card_pos.mpr ⟨k, hk⟩
  omega

/-- Each attachment case has a single affine period contribution to its one-pair
order exponent; only the one-period data affect the constant term. -/
theorem oneRowPortOrderExponent_eq {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    let ℓ := (B.1.filter (· < η.period)).card
    oneRowPortOrderExponent η.case A.1 A.2 ((m : ℤ) * η.period + s) t =
      (m - 1) * ℓ + oneRowPortOrderExponent η.case B.1 B.2 (η.period + s) t := by
  intro B A ℓ
  obtain ⟨hXt, hYt, hXx, _, _, hYx⟩ := markedGenericFlags_one_row_cuts hη hf hph hm
  obtain ⟨hcard, _⟩ := markedGenericFlags_card hη hf hph hm
  have ht := markedGenericFlags_ports hη hph Nat.one_pos (j := 0) le_rfl (by norm_num)
  cases hc : η.case <;> simp only [hc, oneRowPortOrderExponent, zero_mul, zero_add] at ht ⊢
  all_goals dsimp only [A, B, ℓ] at *
  · rw [hYt, hXx]
    omega
  · obtain ⟨_, hmem⟩ := ht
    have hb := card_strict_cut_lt hmem
    change ((markedGenericFlags η s t 1).1.filter (· < t)).card <
      (markedGenericFlags η s t 1).1.card at hb
    rw [hXt, hYx, hcard]
    omega
  · rw [hXt, hXx]
    omega
  · rw [hYx, hYt, hcard]
    omega

private theorem one_selector_column_det {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (r c : Fin (n + 1))
    (h : ∀ i, M i c = if i = r then 1 else 0) :
    M.det = (-1 : K) ^ (r.val + c.val) *
      (M.submatrix r.succAbove c.succAbove).det := by
  rw [Matrix.det_succ_column M c, Finset.sum_eq_single r]
  · rw [h r, ite_eq_left rfl, mul_one]
  · intro i _ hi
    rw [h i, ite_eq_right hi, mul_zero, zero_mul]
  · simp

private theorem one_selector_row_det {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (r c : Fin (n + 1))
    (h : ∀ j, M r j = if j = c then 1 else 0) :
    M.det = (-1 : K) ^ (r.val + c.val) *
      (M.submatrix r.succAbove c.succAbove).det := by
  rw [Matrix.det_succ_row M r, Finset.sum_eq_single c]
  · rw [h c, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [h j, ite_eq_right hj, mul_zero, zero_mul]
  · simp

/-- A one-pair selector border pays exactly the two deletion indices and the sign
of the selector pair. No entry conditions are imposed on its physical block. -/
theorem one_row_selector_pair_signed {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p q : Fin (n + 1)) :
    (selectorBorder A (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)).det =
      (-1 : K) ^ (p.val + q.val + 1) * (A.submatrix p.succAbove q.succAbove).det := by
  let e : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2) := finSumFinEquiv
  let B := selectorBorder A (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)
  let M := B.submatrix e.symm e.symm
  let V := M.submatrix p.castSucc.succAbove Fin.castSucc
  have hl : e.symm (Fin.last (n + 1)) = .inr 0 := finSumFinEquiv_symm_last
  have hc (i : Fin (n + 1)) : e.symm i.castSucc = .inl i := finSumFinEquiv_symm_apply_castSucc i
  have hcol (i : Fin (n + 2)) : M i (Fin.last (n + 1)) = if i = p.castSucc then 1 else 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change B (e.symm (Fin.last (n + 1))) (e.symm (Fin.last (n + 1))) = _
      rw [hl]
      simp [B, selectorBorder, Matrix.fromBlocks, (Fin.castSucc_lt_last p).ne.symm]
    · change B (e.symm j.castSucc) (e.symm (Fin.last (n + 1))) = _
      rw [hc, hl]
      simp [B, selectorBorder, Matrix.fromBlocks]
  have hrow (j : Fin (n + 1)) : V (Fin.last n) j = if j = q then 1 else 0 := by
    change B (e.symm (p.castSucc.succAbove (Fin.last n))) (e.symm j.castSucc) = _
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last p).ne, hl, hc]
    simp [B, selectorBorder, Matrix.fromBlocks]
  have hV : V.submatrix Fin.castSucc q.succAbove = A.submatrix p.succAbove q.succAbove := by
    apply Matrix.ext
    intro i j
    change B (e.symm (p.castSucc.succAbove i.castSucc)) (e.symm (q.succAbove j).castSucc) = _
    rw [Fin.castSucc_succAbove_castSucc, hc, hc]
    rfl
  have he : M.det = B.det := Matrix.det_submatrix_equiv_self e.symm B
  have h₁ := one_selector_column_det M p.castSucc (Fin.last (n + 1)) hcol
  have h₂ := one_selector_row_det V (Fin.last n) q hrow
  rw [Fin.succAbove_last] at h₁
  change M.det = (-1 : K) ^ (p.val + (n + 1)) * V.det at h₁
  rw [Fin.val_last, Fin.succAbove_last] at h₂
  change V.det = (-1 : K) ^ (n + q.val) * (V.submatrix Fin.castSucc q.succAbove).det at h₂
  rw [hV] at h₂
  rw [← he, h₁, h₂, ← mul_assoc, ← pow_add]
  have hsign : p.val + (n + 1) + (n + q.val) = (p.val + q.val + 1) + 2 * n := by omega
  rw [hsign, pow_add, pow_mul]
  simp

/-- The physical minor of the one-pair insert-row/selector-column reading, before
sorting its new final row. Its signed Laplace term uses the actual removed row. -/
theorem one_row_insert_selector_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y : Fin (n + 1) → ℤ) (x y : ℤ) (p : Fin (n + 1))
    (hX : Function.Injective X) (hp : X p = y) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) true false).det =
      (-1 : K) ^ (p.val + (n + 1)) *
        (Matrix.of (fun i j => a (Fin.lastCases x (X ∘ p.succAbove) i) (Y j))).det := by
  let e : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2) := finSumFinEquiv
  let U := Matrix.of (fun (i : Fin (n + 1) ⊕ Fin 1) (j : Fin (n + 1)) =>
    a (Sum.elim X (fun _ : Fin 1 => x) i) (Y j))
  let Z := selectorBorder U (Sum.inl ∘ fun _ : Fin 1 => p) (Empty.elim : Empty → Fin (n + 1))
  let B := Z.submatrix Sum.inl (id : Fin (n + 1) ⊕ Fin 1 → Fin (n + 1) ⊕ Fin 1)
  let M := B.submatrix e.symm e.symm
  have hb : coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) true false = B :=
    coordinatePortBorder_hv a X Y _ _ (fun _ : Fin 1 => p) hX (fun _ => hp)
  have hl : e.symm (Fin.last (n + 1)) = .inr 0 := finSumFinEquiv_symm_last
  have hc (i : Fin (n + 1)) : e.symm i.castSucc = .inl i := finSumFinEquiv_symm_apply_castSucc i
  have hcol (i : Fin (n + 2)) : M i (Fin.last (n + 1)) = if i = p.castSucc then 1 else 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Z (.inl (e.symm (Fin.last (n + 1)))) (e.symm (Fin.last (n + 1))) = _
      rw [hl]
      simp [Z, selectorBorder, Matrix.fromBlocks, (Fin.castSucc_lt_last p).ne.symm]
    · change Z (.inl (e.symm j.castSucc)) (e.symm (Fin.last (n + 1))) = _
      rw [hc, hl]
      simp [Z, selectorBorder, Matrix.fromBlocks]
  have hminor : M.submatrix p.castSucc.succAbove Fin.castSucc =
      Matrix.of (fun i j => a (Fin.lastCases x (X ∘ p.succAbove) i) (Y j)) := by
    apply Matrix.ext
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change Z (.inl (e.symm (p.castSucc.succAbove (Fin.last n)))) (e.symm j.castSucc) = _
      rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last p).ne, hl, hc]
      simp [Z, U, selectorBorder, Matrix.fromBlocks, Fin.lastCases_last, Matrix.of_apply]
    · change Z (.inl (e.symm (p.castSucc.succAbove i.castSucc))) (e.symm j.castSucc) = _
      rw [Fin.castSucc_succAbove_castSucc, hc, hc]
      simp [Z, U, selectorBorder, Matrix.fromBlocks, Fin.lastCases_castSucc, Function.comp_apply]
  have he : M.det = B.det := Matrix.det_submatrix_equiv_self e.symm B
  have hd := one_selector_column_det M p.castSucc (Fin.last (n + 1)) hcol
  rw [Fin.succAbove_last, hminor] at hd
  rw [hb, ← he]
  exact hd

/-- The selector-row/insert-column reading is the transpose of the preceding exact
one-pair minor. This keeps the actual deleted column and all raw labels. -/
theorem one_row_selector_insert_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y : Fin (n + 1) → ℤ) (x y : ℤ) (q : Fin (n + 1))
    (hY : Function.Injective Y) (hq : Y q = x) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) false true).det =
      (-1 : K) ^ (q.val + (n + 1)) *
        (Matrix.of (fun i j => a (X i) (Fin.lastCases y (Y ∘ q.succAbove) j))).det := by
  let aT := fun u v => a v u
  have hT : coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) false true =
      (coordinatePortBorder aT Y X (fun _ : Fin 1 => y) (fun _ : Fin 1 => x) true false)ᵀ := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [coordinatePortBorder, Matrix.fromBlocks, Matrix.transpose_apply, aT]
  rw [hT, Matrix.det_transpose, one_row_insert_selector_signed aT Y X y x q hY hq]
  congr 1
  rw [← Matrix.det_transpose (Matrix.of fun i j => a (X i) (Fin.lastCases y (Y ∘ q.succAbove) j))]
  rfl

/-- The descending index of a genuine label is the number of larger labels. -/
theorem descending_flag_rank {n : ℕ} (v : Fin n → ℤ) (hv : StrictAnti v) (p : Fin n) :
    p.val = ((Finset.univ.image v).filter (v p < ·)).card := by
  have he : (Finset.univ.image v).filter (v p < ·) = (Finset.Iio p).image v := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hv.lt_iff_gt.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hv hi⟩
  rw [he, Finset.card_image_of_injective _ hv.injective, Fin.card_Iio]

private theorem descending_flag_rank_complement {n : ℕ}
    (v : Fin (n + 1) → ℤ) (hv : StrictAnti v) (p : Fin (n + 1)) :
    p.val = (Finset.univ.image v).card - 1 -
      ((Finset.univ.image v).filter (· < v p)).card := by
  have he : (Finset.univ.image v).filter (· < v p) = (Finset.Ioi p).image v := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hv.lt_iff_gt.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hv hi⟩
  rw [he, Finset.card_image_of_injective _ hv.injective,
    Finset.card_image_of_injective _ hv.injective, Fin.card_Ioi, Finset.card_univ,
    Fintype.card_fin]
  have h := p.isLt
  omega

/-- The selector-selector case has exactly the calibrated order exponent in descending
coordinates. No factor depends on the chosen reading of the physical entries. -/
theorem one_row_selector_pair_orderExponent_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y : Fin (n + 1) → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (p q : Fin (n + 1)) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => Y q) (fun _ : Fin 1 => X p) false false).det =
      (-1 : K) ^ oneRowPortOrderExponent .b (Finset.univ.image X) (Finset.univ.image Y)
        (Y q) (X p) *
        ((Matrix.of fun i j => a (X i) (Y j)).submatrix p.succAbove q.succAbove).det := by
  rw [coordinatePortBorder_vv a X Y _ _ (fun _ => p) (fun _ => q)
    hX.injective hY.injective (fun _ => rfl) (fun _ => rfl),
    one_row_selector_pair_signed, oneRowPortOrderExponent,
    ← descending_flag_rank_complement X hX p, ← descending_flag_rank Y hY q]

private theorem image_appended_flag {n : ℕ} (u : Fin n → ℤ) (x : ℤ) :
    Finset.univ.image (Fin.lastCases x u) = insert x (Finset.univ.image u) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro h
      exact Or.inl (by simpa only [Fin.lastCases_last] using h.symm)
    · intro h
      exact Or.inr ⟨j, by simpa only [Fin.lastCases_castSucc] using h⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨Fin.last n, by simp only [Fin.lastCases_last]⟩
    · exact ⟨i.castSucc, by simpa only [Fin.lastCases_castSucc] using hi⟩

private theorem image_removed_flag {n : ℕ} (u : Fin (n + 1) → ℤ)
    (hu : Function.Injective u) (p : Fin (n + 1)) :
    Finset.univ.image (u ∘ p.succAbove) = (Finset.univ.image u).erase (u p) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun e => Fin.succAbove_ne p i (hu e), p.succAbove i, rfl⟩
  · rintro ⟨hn, i, rfl⟩
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun e => hn (congrArg u e))
    exact ⟨j, congrArg u hj⟩

private theorem filtered_insert_strict (U : Finset ℤ) (x : ℤ) :
    (insert x U).filter (· < x) = U.filter (· < x) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hz, hl⟩
    · exact (lt_irrefl _ hl).elim
    · exact ⟨hz, hl⟩
  · rintro ⟨hz, hl⟩
    exact ⟨Or.inr hz, hl⟩

private theorem sorted_replace_flag {n : ℕ} (v R : Fin (n + 1) → ℤ) (x : ℤ)
    (p : Fin (n + 1)) (r : Equiv.Perm (Fin (n + 1))) (hv : StrictAnti v)
    (hR : StrictAnti R) (hr : ∀ i, R (r i) = Fin.lastCases x (v ∘ p.succAbove) i) :
    r.sign = (-1 : ℤˣ) ^ (((Finset.univ.image v).filter (· < x)).card -
      if v p < x then 1 else 0) := by
  have hmono : StrictMono (r ∘ Fin.castSucc) := by
    intro i j hij
    apply hR.lt_iff_gt.mp
    change R (r j.castSucc) < R (r i.castSucc)
    rw [hr, hr]
    simpa only [Fin.lastCases_castSucc, Function.comp_apply] using hv (Fin.strictMono_succAbove p hij)
  have hlabel : R (r (Fin.last n)) = x := by
    simpa only [Fin.lastCases_last] using hr (Fin.last n)
  have himg : Finset.univ.image R = insert x ((Finset.univ.image v).erase (v p)) := by
    calc
      _ = Finset.univ.image (R ∘ r) := by rw [← Finset.image_image, Finset.image_univ_equiv]
      _ = _ := by
        rw [show R ∘ r = Fin.lastCases x (v ∘ p.succAbove) from funext hr,
          image_appended_flag, image_removed_flag v hv.injective p]
  rw [one_port_sort_sign_of_labels r hmono R hR, hlabel, himg,
    filtered_insert_strict, Finset.filter_erase]
  by_cases hp : v p < x
  · rw [ite_eq_left hp, Finset.card_erase_of_mem]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ p), hp⟩
  · rw [ite_eq_right hp, Nat.sub_zero, Finset.erase_eq_of_notMem]
    exact fun h => hp (Finset.mem_filter.mp h).2

/-- The mixed insert-row reading in descending physical coordinates has the calibrated
order exponent. Moving the new row into place crosses the surviving smaller rows,
not the deleted initial row. -/
theorem one_row_insert_selector_orderExponent_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y R : Fin (n + 1) → ℤ) (x : ℤ) (p : Fin (n + 1))
    (hX : StrictAnti X) (hR : StrictAnti R) (hxy : X p < x)
    (r : Equiv.Perm (Fin (n + 1))) (hr : ∀ i, R (r i) = Fin.lastCases x (X ∘ p.succAbove) i) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => X p) true false).det =
      (-1 : K) ^ oneRowPortOrderExponent .c (Finset.univ.image X) (Finset.univ.image Y) x (X p) *
        (Matrix.of (fun i j => a (R i) (Y j))).det := by
  let M := Matrix.of (fun i j => a (R i) (Y j))
  have he : (Matrix.of (fun i j => a (Fin.lastCases x (X ∘ p.succAbove) i) (Y j))) =
      M.submatrix r id := by
    apply Matrix.ext
    intro i j
    change a (Fin.lastCases x (X ∘ p.succAbove) i) (Y j) = a (R (r i)) (Y j)
    rw [hr]
  have hsign := sorted_replace_flag X R x p r hX hR hr
  rw [ite_eq_left hxy] at hsign
  rw [one_row_insert_selector_signed a X Y x (X p) p hX.injective rfl, he, Matrix.det_permute,
    hsign, oneRowPortOrderExponent]
  push_cast
  rw [← mul_assoc, ← pow_add]
  have hc : (Finset.univ.image X).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hX.injective, Finset.card_univ, Fintype.card_fin]
  have hp := descending_flag_rank_complement X hX p
  have h₁ : 0 < ((Finset.univ.image X).filter (· < x)).card :=
    Finset.card_pos.mpr ⟨X p, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ p), hxy⟩⟩
  have h₂ := card_strict_cut_lt (Finset.mem_image_of_mem X (Finset.mem_univ p))
  have hpow : (p.val + (n + 1)) + (((Finset.univ.image X).filter (· < x)).card - 1) =
      ((Finset.univ.image X).filter (· < x)).card +
        ((Finset.univ.image X).filter (· < X p)).card + 2 * p.val := by omega
  rw [hpow, pow_add, pow_mul]
  simp [M]

/-- The mixed insert-column reading in descending physical coordinates has the calibrated
order exponent. The deleted terminal column lies above, not below, the inserted label. -/
theorem one_row_selector_insert_orderExponent_signed {K : Type*} [CommRing K] {n : ℕ}
    (a : ℤ → ℤ → K) (X Y C : Fin (n + 1) → ℤ) (y : ℤ) (q : Fin (n + 1))
    (hX : StrictAnti X) (hY : StrictAnti Y) (hC : StrictAnti C) (hxy : y < Y q)
    (r : Equiv.Perm (Fin (n + 1))) (hr : ∀ j, C (r j) = Fin.lastCases y (Y ∘ q.succAbove) j) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => Y q) (fun _ : Fin 1 => y) false true).det =
      (-1 : K) ^ oneRowPortOrderExponent .d (Finset.univ.image X) (Finset.univ.image Y) (Y q) y *
        (Matrix.of (fun i j => a (X i) (C j))).det := by
  let M := Matrix.of (fun i j => a (X i) (C j))
  have he : (Matrix.of (fun i j => a (X i) (Fin.lastCases y (Y ∘ q.succAbove) j))) =
      M.submatrix id r := by
    apply Matrix.ext
    intro i j
    change a (X i) (Fin.lastCases y (Y ∘ q.succAbove) j) = a (X i) (C (r j))
    rw [hr]
  have hsign := sorted_replace_flag Y C y q r hY hC hr
  rw [ite_eq_right (not_lt.mpr hxy.le), Nat.sub_zero] at hsign
  rw [one_row_selector_insert_signed a X Y (Y q) y q hY.injective rfl, he, Matrix.det_permute',
    hsign, oneRowPortOrderExponent]
  push_cast
  rw [← mul_assoc, ← pow_add, ← descending_flag_rank Y hY q]
  have hxCard : (Finset.univ.image X).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hX.injective, Finset.card_univ, Fintype.card_fin]
  rw [hxCard, add_comm q.val (n + 1)]

private theorem horizontal_words_zero {m z : ℤ} (h₀ : 1 ≤ z) (hN : z < m) :
    wordB (rowCells 0 m) z = 0 ∧ wordA (rowCells 0 m) z = 0 := by
  have hlo (k : ℤ) (hk₀ : 0 ≤ k) (hkN : k < m) : diagLo (rowCells 0 m) k = 0 :=
    diagLo_rowCells hk₀ hkN
  have hhi (k : ℤ) (hk₀ : 0 ≤ k) (hkN : k < m) : diagHi (rowCells 0 m) k = 0 := by
    apply diagHi_eq_of (l := 0)
    · rw [zero_add]
      exact mem_rowCells.mpr ⟨rfl, hk₀, hkN⟩
    · intro i hi
      have h := (mem_rowCells.mp hi).1
      omega
  have hmin : minContent (rowCells 0 m) = 0 := minContent_rowCells (by omega)
  simp only [wordA, wordB, bitA, bitB, hmin, zero_add, hlo (z - 1) (by omega) (by omega),
    hlo z (by omega) hN, hhi (z - 1) (by omega) (by omega), hhi z (by omega) hN, sub_zero, and_self]

private theorem betaX_horizontal {m : ℕ} (hm : 0 < m) :
    betaX (rowCells 0 (m : ℤ)) = {(m : ℤ)} := by
  have hO : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hspan : span (rowCells 0 (m : ℤ)) = m := SkewMarkedFactor.span_rowCells'
  ext z
  rw [SkewRibbonPeriod.betaX_iff_word hO, hspan, Finset.mem_singleton]
  refine or_iff_left ?_
  rintro ⟨hz₀, hzN, hz⟩
  have he := (horizontal_words_zero hz₀ hzN).1
  omega

private theorem betaY_horizontal {m : ℕ} (hm : 0 < m) :
    betaY (rowCells 0 (m : ℤ)) = {(0 : ℤ)} := by
  have hO : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hspan : span (rowCells 0 (m : ℤ)) = m := SkewMarkedFactor.span_rowCells'
  ext z
  rw [SkewRibbonPeriod.betaY_iff_word hO, Finset.mem_singleton]
  refine or_iff_left ?_
  rintro ⟨hz₀, hzN, hz⟩
  rw [hspan] at hzN
  have he := (horizontal_words_zero hz₀ hzN).2
  omega

/-- The actual one-row composite changes precisely the two calibrated endpoint flags
in the prescribed types; this is a statement about the full native beta sets. -/
theorem markedRowCells_flag_edits {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {s t : ℤ} (hph : η.HasPhases s t) {m : ℕ} (hm : 0 < m) :
    let A := markedGenericFlags η s t m
    let x := (m : ℤ) * η.period + s
    (betaX (markedRowCells η m), betaY (markedRowCells η m)) =
      match η.case with
      | .a => (insert x A.1, insert t A.2)
      | .b => (A.1.erase t, A.2.erase x)
      | .c => (insert x (A.1.erase t), A.2)
      | .d => (A.1, insert t (A.2.erase x)) := by
  intro A x
  have hO : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hspan : span (rowCells 0 (m : ℤ)) = m := SkewMarkedFactor.span_rowCells'
  have he := (markedRawFlags_eq hη hf hph hO).symm
  change (betaX (markedRowCells η m), betaY (markedRowCells η m)) = _ at he
  change (betaX (markedRowCells η m), betaY (markedRowCells η m)) =
    (let G := markedGenericFlags η s t (span (rowCells 0 (m : ℤ)))
     let P := (betaX (rowCells 0 (m : ℤ))).image (fun j => j * η.period + s)
     let Q := (betaY (rowCells 0 (m : ℤ))).image (fun j => j * η.period + t)
     match η.case with
     | .a => (G.1 ∪ P, G.2 ∪ Q)
     | .b => (G.1 \ Q, G.2 \ P)
     | .c => ((G.1 \ Q) ∪ P, G.2)
     | .d => (G.1, (G.2 \ P) ∪ Q)) at he
  simp only [hspan, betaX_horizontal hm, betaY_horizontal hm, Finset.image_singleton, zero_mul,
    zero_add, Finset.union_singleton, Finset.sdiff_singleton_eq_erase] at he
  exact he

private theorem sorted_flags_match {n : ℕ} (u v : Fin n → ℤ)
    (hu : StrictAnti u) (hv : StrictAnti v)
    (h : Finset.univ.image u = Finset.univ.image v) : u = v :=
  SkewJacobiNegative.BetaEndpointCounts.strictAnti_eq_of_image u v hu hv h

private theorem flag_order_equiv {n : ℕ} (ordered placed : Fin n → ℤ)
    (_ho : Function.Injective ordered) (hp : Function.Injective placed)
    (he : Finset.univ.image ordered = Finset.univ.image placed) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ordered (p i) = placed i := by
  classical
  have hm (i : Fin n) : ∃ j, ordered j = placed i := by
    have hi : placed i ∈ Finset.univ.image ordered := by
      rw [he]
      exact Finset.mem_image_of_mem placed (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  choose p h using hm
  have hinj : Function.Injective p := by
    intro i j hij
    apply hp
    rw [← h i, ← h j, hij]
  exact ⟨Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩, h⟩

private theorem append_flag_injective {n : ℕ} {u : Fin n → ℤ} {x : ℤ}
    (hu : Function.Injective u) (hx : x ∉ Finset.univ.image u) :
    Function.Injective (Fin.lastCases x u) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> intro h
  · rfl
  · exact (hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using h.symm⟩)).elim
  · exact (hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using h⟩)).elim
  · exact congrArg Fin.castSucc (hu (by simpa only [Fin.lastCases_castSucc] using h))

private theorem placed_append_strictMono {n : ℕ} {u : Fin n → ℤ}
    {v : Fin (n + 1) → ℤ} {x : ℤ} {p : Equiv.Perm (Fin (n + 1))}
    (hu : StrictAnti u) (hv : StrictAnti v) (h : ∀ i, v (p i) = Fin.lastCases x u i) :
    StrictMono (p ∘ Fin.castSucc) := by
  intro i j hij
  apply hv.lt_iff_gt.mp
  change v (p j.castSucc) < v (p i.castSucc)
  rw [h, h]
  simpa only [Fin.lastCases_castSucc] using hu hij

/-- The calibrated one-pair sign, normalized against length one. It multiplies every
entry reading by the same scalar, so this identity holds for a whole and all its caps. -/
theorem oneRowPortOrderSign_eq {K : Type*} [CommRing K] {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {m : ℕ} (hm : 0 < m) :
    let B := markedGenericFlags η s t 1
    let A := markedGenericFlags η s t m
    let ℓ := (B.1.filter (· < η.period)).card
    (-1 : K) ^ oneRowPortOrderExponent η.case A.1 A.2 ((m : ℤ) * η.period + s) t =
      (-1 : K) ^ oneRowPortOrderExponent η.case B.1 B.2 (η.period + s) t *
        (-1 : K) ^ ((m - 1) * ℓ) := by
  intro B A ℓ
  have h := oneRowPortOrderExponent_eq hη hf hph hm
  change oneRowPortOrderExponent η.case A.1 A.2 ((m : ℤ) * η.period + s) t =
    (m - 1) * ℓ + oneRowPortOrderExponent η.case B.1 B.2 (η.period + s) t at h
  rw [h, pow_add, mul_comm]

private theorem image_card_of_strictAnti {n : ℕ} (u : Fin n → ℤ) (hu : StrictAnti u) :
    (Finset.univ.image u).card = n := by
  rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]

private theorem det_cast_inputs {K : Type*} [CommRing K] {n r : ℕ}
    (a : ℤ → ℤ → K) (u v : Fin n → ℤ) (h : r = n) :
    (Matrix.of (fun i j : Fin r => a (u (Fin.cast h i)) (v (Fin.cast h j)))).det =
      (Matrix.of (fun i j => a (u i) (v j))).det := by
  cases h
  rfl

open scoped BigOperators in
/-- The sorting sign of a one-pair coordinate border, given the exact edits to
its two strictly descending survivor arrays.  The raw entry reading is arbitrary. -/
theorem onePairActualBorder_orderExponent {K : Type*} [CommRing K]
    (ac : AttachCase) (x t : ℤ) {n r : ℕ} (X Y : Fin n → ℤ) (U V : Fin r → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hU : StrictAnti U) (hV : StrictAnti V)
    (G : Finset ℤ × Finset ℤ)
    (hXset : Finset.univ.image X = G.1) (hYset : Finset.univ.image Y = G.2)
    (hrs : (Finset.univ.image U, Finset.univ.image V) = match ac with
      | .a => (insert x G.1, insert t G.2)
      | .b => (G.1.erase t, G.2.erase x)
      | .c => (insert x (G.1.erase t), G.2)
      | .d => (G.1, insert t (G.2.erase x)))
    (hOcc : (fun branch : AttachCase => match branch with
      | .a => x ∉ G.1 ∧ t ∉ G.2
      | .b => x ∈ G.2 ∧ t ∈ G.1
      | .c => x ∉ G.1 ∧ t ∈ G.1 ∧ t < x
      | .d => x ∈ G.2 ∧ t ∉ G.2 ∧ t < x) ac)
    (a : ℤ → ℤ → K) :
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => t)
      ((fun branch : AttachCase => match branch with | .a | .c => true | _ => false) ac)
      ((fun branch : AttachCase => match branch with | .a | .d => true | _ => false) ac)).det =
    (-1 : K) ^ oneRowPortOrderExponent ac G.1 G.2 x t *
      (Matrix.of fun i j => a (U i) (V j)).det := by
  classical
  have nX : G.1.card = n := hXset ▸ image_card_of_strictAnti X hX
  have nY : G.2.card = n := hYset ▸ image_card_of_strictAnti Y hY
  have rX := image_card_of_strictAnti U hU
  have rY := image_card_of_strictAnti V hV
  cases hac : ac <;> simp only [hac] at hrs hOcc
  · obtain ⟨hx, hy⟩ := hOcc
    have heX := congrArg Prod.fst hrs
    have heY := congrArg Prod.snd hrs
    dsimp only at heX heY
    have hdim : r = n + 1 := by
      rw [heX, Finset.card_insert_of_notMem hx, nX] at rX
      exact rX.symm
    let RX := fun i : Fin (n + 1) => U (Fin.cast hdim.symm i)
    let CY := fun i : Fin (n + 1) => V (Fin.cast hdim.symm i)
    have haR : StrictAnti RX := hU.comp_strictMono (Fin.cast_strictMono _)
    have haC : StrictAnti CY := hV.comp_strictMono (Fin.cast_strictMono _)
    have hRX : Finset.univ.image RX = insert x (Finset.univ.image X) := by
      rw [hXset, ← heX]
      change Finset.univ.image (U ∘ finCongr hdim.symm) = Finset.univ.image U
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have hCY : Finset.univ.image CY = insert t (Finset.univ.image Y) := by
      rw [hYset, ← heY]
      change Finset.univ.image (V ∘ finCongr hdim.symm) = Finset.univ.image V
      rw [← Finset.image_image, Finset.image_univ_equiv]
    obtain ⟨p, hp⟩ := flag_order_equiv RX (Fin.lastCases x X) haR.injective
      (append_flag_injective hX.injective (by rwa [hXset])) (hRX.trans (image_appended_flag X x).symm)
    obtain ⟨q, hq⟩ := flag_order_equiv CY (Fin.lastCases t Y) haC.injective
      (append_flag_injective hY.injective (by rwa [hYset])) (hCY.trans (image_appended_flag Y t).symm)
    have h := one_row_insert_insert_signed a X Y x t RX CY haR haC p q
      (placed_append_strictMono hX haR hp) (placed_append_strictMono hY haC hq)
      (fun i => by simpa only [Fin.lastCases_castSucc] using hp i.castSucc)
      (by simpa only [Fin.lastCases_last] using hp (Fin.last n))
      (fun j => by simpa only [Fin.lastCases_castSucc] using hq j.castSucc)
      (by simpa only [Fin.lastCases_last] using hq (Fin.last n)) hRX hCY
    rw [hXset, hYset] at h
    change _ = _ * (Matrix.of (fun i j : Fin (n + 1) =>
      a (U (Fin.cast hdim.symm i)) (V (Fin.cast hdim.symm j)))).det at h
    rw [det_cast_inputs a U V hdim.symm] at h
    simpa only [hac, oneRowPortOrderExponent] using h
  · obtain ⟨hx, hy⟩ := hOcc
    have hpos : 0 < n := by rw [← nX]; exact Finset.card_pos.mpr ⟨t, hy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hXset.symm ▸ hy)
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hYset.symm ▸ hx)
    have heX := congrArg Prod.fst hrs
    have heY := congrArg Prod.snd hrs
    dsimp only at heX heY
    have hdim : r = k := by
      rw [heX, Finset.card_erase_of_mem hy, nX] at rX
      omega
    let RX := fun i : Fin k => U (Fin.cast hdim.symm i)
    let CY := fun i : Fin k => V (Fin.cast hdim.symm i)
    have haR : StrictAnti RX := hU.comp_strictMono (Fin.cast_strictMono _)
    have haC : StrictAnti CY := hV.comp_strictMono (Fin.cast_strictMono _)
    have hxR : RX = X ∘ p.succAbove := by
      apply sorted_flags_match RX _ haR (hX.comp_strictMono (Fin.strictMono_succAbove p))
      change Finset.univ.image (U ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heX,
        image_removed_flag X hX.injective p, hXset, hp]
    have hyR : CY = Y ∘ q.succAbove := by
      apply sorted_flags_match CY _ haC (hY.comp_strictMono (Fin.strictMono_succAbove q))
      change Finset.univ.image (V ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heY,
        image_removed_flag Y hY.injective q, hYset, hq]
    have hminor : ((Matrix.of fun i j => a (X i) (Y j)).submatrix p.succAbove q.succAbove).det =
        (Matrix.of fun i j => a (U i) (V j)).det := by
      change (Matrix.of fun i j => a ((X ∘ p.succAbove) i) ((Y ∘ q.succAbove) j)).det = _
      rw [← hxR, ← hyR]
      exact det_cast_inputs a U V hdim.symm
    have h := one_row_selector_pair_orderExponent_signed a X Y hX hY p q
    rw [hp, hq, hXset, hYset, hminor] at h
    simpa only [hac] using h
  · obtain ⟨hx, hy, hsxt⟩ := hOcc
    have hpos : 0 < n := by rw [← nX]; exact Finset.card_pos.mpr ⟨t, hy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hXset.symm ▸ hy)
    have heX := congrArg Prod.fst hrs
    have heY := congrArg Prod.snd hrs
    dsimp only at heX heY
    have hdim : r = k + 1 := by
      rw [heY, nY] at rY
      exact rY.symm
    let RX := fun i : Fin (k + 1) => U (Fin.cast hdim.symm i)
    let CY := fun i : Fin (k + 1) => V (Fin.cast hdim.symm i)
    have haR : StrictAnti RX := hU.comp_strictMono (Fin.cast_strictMono _)
    have haC : StrictAnti CY := hV.comp_strictMono (Fin.cast_strictMono _)
    have hxR : Finset.univ.image RX = Finset.univ.image (Fin.lastCases x (X ∘ p.succAbove)) := by
      change Finset.univ.image (U ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heX, image_appended_flag,
        image_removed_flag X hX.injective p, hXset, hp]
    have hyR : CY = Y := by
      apply sorted_flags_match CY Y haC hY
      change Finset.univ.image (V ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heY, hYset]
    have hnew : x ∉ Finset.univ.image (X ∘ p.succAbove) := by
      rw [image_removed_flag X hX.injective p, hXset]
      exact fun h => hx (Finset.mem_of_mem_erase h)
    obtain ⟨r, hr⟩ := flag_order_equiv RX _ haR.injective
      (append_flag_injective (hX.comp_strictMono (Fin.strictMono_succAbove p)).injective hnew) hxR
    have h := one_row_insert_selector_orderExponent_signed a X Y RX x p hX haR
      (by rwa [hp]) r hr
    rw [hp, hXset, hYset] at h
    conv at h => rhs; rw [← hyR]
    change _ = _ * (Matrix.of (fun i j : Fin (k + 1) =>
      a (U (Fin.cast hdim.symm i)) (V (Fin.cast hdim.symm j)))).det at h
    rw [det_cast_inputs a U V hdim.symm] at h
    simpa only [hac] using h
  · obtain ⟨hx, hy, hsxt⟩ := hOcc
    have hpos : 0 < n := by rw [← nY]; exact Finset.card_pos.mpr ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hYset.symm ▸ hx)
    have heX := congrArg Prod.fst hrs
    have heY := congrArg Prod.snd hrs
    dsimp only at heX heY
    have hdim : r = k + 1 := by
      rw [heX, nX] at rX
      exact rX.symm
    let RX := fun i : Fin (k + 1) => U (Fin.cast hdim.symm i)
    let CY := fun i : Fin (k + 1) => V (Fin.cast hdim.symm i)
    have haR : StrictAnti RX := hU.comp_strictMono (Fin.cast_strictMono _)
    have haC : StrictAnti CY := hV.comp_strictMono (Fin.cast_strictMono _)
    have hxR : RX = X := by
      apply sorted_flags_match RX X haR hX
      change Finset.univ.image (U ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heX, hXset]
    have hyR : Finset.univ.image CY = Finset.univ.image (Fin.lastCases t (Y ∘ q.succAbove)) := by
      change Finset.univ.image (V ∘ finCongr hdim.symm) = _
      rw [← Finset.image_image, Finset.image_univ_equiv, heY, image_appended_flag,
        image_removed_flag Y hY.injective q, hYset, hq]
    have hnew : t ∉ Finset.univ.image (Y ∘ q.succAbove) := by
      rw [image_removed_flag Y hY.injective q, hYset]
      exact fun h => hy (Finset.mem_of_mem_erase h)
    obtain ⟨r, hr⟩ := flag_order_equiv CY _ haC.injective
      (append_flag_injective (hY.comp_strictMono (Fin.strictMono_succAbove q)).injective hnew) hyR
    have h := one_row_selector_insert_orderExponent_signed a X Y CY t q hX hY haC
      (by rwa [hq]) r hr
    rw [hq, hXset, hYset] at h
    conv at h => rhs; rw [← hxR]
    change _ = _ * (Matrix.of (fun i j : Fin (k + 1) =>
      a (U (Fin.cast hdim.symm i)) (V (Fin.cast hdim.symm j)))).det at h
    rw [det_cast_inputs a U V hdim.symm] at h
    simpa only [hac] using h

/-- The actual descending beta arrays of a positive marked row give exactly the
calibrated one-pair sign, simultaneously for every raw entry reading. -/
theorem markedRowActualBorder_orderExponent {K : Type*} [CommRing K] {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {m : ℕ} (hm : 0 < m) {n : ℕ} (X Y : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hYset : Finset.univ.image Y = (markedGenericFlags η s t m).2)
    (a : ℤ → ℤ → K) :
    let G := markedGenericFlags η s t m
    let x := (m : ℤ) * η.period + s
    let R := (cellProfile (markedRowCells η m)).2
    (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => t)
      (markedInsertRow η) (markedInsertCol η)).det =
    (-1 : K) ^ oneRowPortOrderExponent η.case G.1 G.2 x t *
      (Matrix.of fun i j => a (R.xi i) (R.zeta j)).det := by
  intro G x R
  have hrs := markedRowCells_flag_edits hη hf hph hm
  have hport₀ := markedGenericFlags_ports hη hph hm (j := 0) le_rfl (by positivity)
  have hportN := markedGenericFlags_ports hη hph hm (j := (m : ℤ)) (by positivity) le_rfl
  have hsxt : t < x := by
    obtain ⟨⟨hs₀, _, _, ht⟩, _, _, _, _, hw⟩ := hph.facts hη
    have hmτ := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m by omega) hη.period_pos.le
    rw [one_mul] at hmτ
    change t < (m : ℤ) * η.period + s
    omega
  have hOcc : match η.case with
      | .a => x ∉ G.1 ∧ t ∉ G.2
      | .b => x ∈ G.2 ∧ t ∈ G.1
      | .c => x ∉ G.1 ∧ t ∈ G.1 ∧ t < x
      | .d => x ∈ G.2 ∧ t ∉ G.2 ∧ t < x := by
    cases hac : η.case <;> simp only [hac, zero_mul, zero_add] at hport₀ hportN
    · exact ⟨hportN.1, hport₀.2⟩
    · exact ⟨hportN.1, hport₀.2⟩
    · exact ⟨hportN.1, hport₀.2, hsxt⟩
    · exact ⟨hportN.1, hport₀.2, hsxt⟩
  have h := onePairActualBorder_orderExponent η.case x t X Y R.xi R.zeta hX hY
    R.xi_strictAnti R.zeta_strictAnti G hXset hYset hrs hOcc a
  cases hac : η.case <;> simpa only [hac, markedInsertRow, markedInsertCol] using h

/-- The exact physical border sign for a positive marked row, with the constant
term paid by its own length-one calibration. It is independent of the raw entry reading. -/
theorem markedRowActualBorder_affine_sign {K : Type*} [CommRing K] {η : MarkedInner}
    (hη : η.IsLegal) (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {m : ℕ} (hm : 0 < m) {n : ℕ} (X Y : Fin n → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXset : Finset.univ.image X = (markedGenericFlags η s t m).1)
    (hYset : Finset.univ.image Y = (markedGenericFlags η s t m).2) :
    let B := markedGenericFlags η s t 1
    let ℓ := (B.1.filter (· < η.period)).card
    let x := (m : ℤ) * η.period + s
    let R := (cellProfile (markedRowCells η m)).2
    ∀ a : ℤ → ℤ → K,
      (coordinatePortBorder a X Y (fun _ : Fin 1 => x) (fun _ : Fin 1 => t)
        (markedInsertRow η) (markedInsertCol η)).det =
      (((-1 : K) ^ oneRowPortOrderExponent η.case B.1 B.2 (η.period + s) t) *
        (-1 : K) ^ ((m - 1) * ℓ)) * (Matrix.of fun i j => a (R.xi i) (R.zeta j)).det := by
  intro B ℓ x R a
  have h := markedRowActualBorder_orderExponent hη hf hph hm X Y hX hY hXset hYset a
  have hs := oneRowPortOrderSign_eq (K := K) hη hf hph hm
  exact h.trans (congrArg (· * (Matrix.of fun i j => a (R.xi i) (R.zeta j)).det) hs)

/-- The coarse outer of a positive horizontal calibration has profile rank zero:
its one raw row is the true length and its one raw column is the initial zero. -/
theorem markedRowCells_outer_rank_zero {m : ℕ} (hm : 0 < m) :
    let P := cellProfile (rowCells 0 (m : ℤ))
    P.1 = 0 ∧ P.2.xi 0 = (m : ℤ) ∧ P.2.zeta 0 = 0 := by
  intro P
  have hO : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hr := congrArg Finset.card (betaX_horizontal hm)
  change (Finset.univ.image P.2.xi).card = ({(m : ℤ)} : Finset ℤ).card at hr
  rw [image_card_of_strictAnti P.2.xi P.2.xi_strictAnti, Finset.card_singleton] at hr
  have hz : P.1 = 0 := by omega
  have hxi := (SkewRibbonPeriod.span_eq_xi_zero hO).symm
  rw [SkewMarkedFactor.span_rowCells'] at hxi
  have hi : (0 : Fin (P.1 + 1)) = Fin.last P.1 := Fin.ext (by simp [hz])
  exact ⟨hz, hxi, hi ▸ P.2.zeta_last⟩

end SkewAreaInduction
