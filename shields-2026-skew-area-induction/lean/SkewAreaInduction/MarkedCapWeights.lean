/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.MarkedCapAssembly
import SkewAreaInduction.MarkedZeroCalibration

/-!
# One scale for all coarse separations

The signed physical calibration at separation zero supplies the same scale as
positive one-row calibrations. The length-dependent sign and period determinant
are diagonal weights on the coarse rows and columns, also for the true cap.
-/

namespace SkewAreaInduction

open SkewGluing SkewCoframeRigidity.Coframe
open scoped BigOperators

private theorem capped_profile_det {r : ℕ} (P : Profile r) (cap : ℕ) (N : ℤ)
    (hN : P.xi 0 = N) :
    (Matrix.of fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel N cap (P.xi i) - P.zeta j)).det =
    algebraMap Lambda PhysicalCoframeField (cellSchur (rowProbeProfile P cap).cells) := by
  have hM : (Matrix.of fun i j =>
      letterOf physicalCoframeLetters (terminalRowLabel N cap (P.xi i) - P.zeta j)) =
      fullMatrixOf physicalCoframeLetters (profileBetaDiagram (rowProbeProfile P cap)) := by
    rw [rowProbeProfile_fullMatrix]
    ext i k
    by_cases hi : i = 0
    · subst i
      rw [Matrix.updateRow_self]
      change letterOf physicalCoframeLetters
        (terminalRowLabel N cap (P.xi 0) - P.zeta k) =
        letterOf physicalCoframeLetters (P.xi 0 + cap - P.zeta k)
      exact congrArg (fun z : ℤ => letterOf physicalCoframeLetters (z - P.zeta k)) (ite_eq_left hN)
    · rw [Matrix.updateRow_ne hi]
      have hn : P.xi i ≠ N := fun h => hi (P.xi_strictAnti.injective (h.trans hN.symm))
      change letterOf physicalCoframeLetters (terminalRowLabel N cap (P.xi i) - P.zeta k) =
        letterOf physicalCoframeLetters (P.xi i - P.zeta k)
      exact congrArg (fun z : ℤ => letterOf physicalCoframeLetters (z - P.zeta k)) (ite_eq_right hn)
  rw [hM, cellSchur_cells]
  exact physical_schur_eq (rowProbeProfile P cap)

set_option maxHeartbeats 1100000 in
private theorem markedRowCappedResponse_signed {η : MarkedInner} (hη : η.IsLegal)
    (hf : 2 ≤ η.period) {s t : ℤ} (hph : η.HasPhases s t)
    {j n : ℕ} (hj : 0 < j) (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hSX : Finset.univ.image X = (markedGenericFlags η s t j).1)
    (hSY : Finset.univ.image Y = (markedGenericFlags η s t j).2) (cap : ℕ) :
    let G := markedGenericFlags η s t 1
    let ℓ := (G.1.filter (· < η.period)).card
    let e := oneRowPortOrderExponent η.case G.1 G.2 (η.period + s) t
    let N := (SkewGluing.span (markedRowCells η j) : ℤ)
    let f := algebraMap Lambda PhysicalCoframeField
    let D := Matrix.of fun i k => letterOf physicalCoframeLetters (terminalRowLabel N cap (X i) - Y k)
    D.det * markedRightResponse X Y N ((j : ℤ) * η.period + s) t cap
        (markedInsertRow η) (markedInsertCol η) =
      (((-1 : PhysicalCoframeField) ^ e) * (-1) ^ ((j - 1) * ℓ)) *
        f (cellSchur (rowProbeProfile (cellProfile (markedRowCells η j)).2 cap).cells) := by
  intro G ℓ e N f D
  let R := (cellProfile (markedRowCells η j)).2
  let x := fun _ : Fin 1 => (j : ℤ) * η.period + s
  let y := fun _ : Fin 1 => t
  let wr := markedInsertRow η
  let wc := markedInsertCol η
  let a (u v : ℤ) := letterOf physicalCoframeLetters (terminalRowLabel N cap u - v)
  let B := coordinatePortBorder a X Y x y wr wc
  have hd : D.det ≠ 0 := actualCappedBasis_ne_zero hη hph hj X Y hX hY hSX hSY cap
  have hb : B.det = D.det * (markedPortEffective B).det :=
    markedPortEffective_det B hd
  have hq : (markedPortEffective B).det =
      markedRightResponse X Y N (x 0) (y 0) cap wr wc := by
    let : Unique (Fin 1) := { default := 0, uniq := fun i => Fin.ext (by have := i.isLt; omega) }
    rw [Matrix.det_unique]
    exact markedPortEffective_eq_rightResponse X Y x y wr wc N cap 0 0
  rw [hq] at hb
  have hsig := markedRowActualBorder_affine_sign hη hf hph hj X Y hX hY hSX hSY a
  let E := Matrix.of (fun i k => a (R.xi i) (R.zeta k))
  let σ : PhysicalCoframeField := (-1) ^ e * (-1) ^ ((j - 1) * ℓ)
  change B.det = σ * E.det at hsig
  have hO : IsConnectedSkew (rowCells 0 (j : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hj)
  have hF : IsConnectedSkew (markedRowCells η j) := hη.isConnectedSkew_compose hO
  have hrow : R.xi 0 = N := (SkewRibbonPeriod.span_eq_xi_zero hF).symm
  have hdet : E.det = f (cellSchur (rowProbeProfile R cap).cells) :=
    capped_profile_det R cap N hrow
  exact (hb.symm.trans hsig).trans (congrArg (σ * ·) hdet)

private theorem marked_row_coarse_generator {η : MarkedInner} (hη : η.IsLegal)
    {j : ℕ} (hj : 0 < j) :
    let f := algebraMap Lambda PhysicalCoframeField
    let A := f (SkewMarkedFactor.normalizerRow η)
    let B := f (SkewMarkedFactor.normalizerColumn η)
    let C := f (SkewMarkedFactor.normalizerDiagonal η)
    f (cellSchur (markedRowCells η j)) =
      (A * (B * C) ^ j) * markedCapFieldMap hη (physicalCoframeLetters j) := by
  intro f A B C
  let p : ℕ+ := ⟨j, hj⟩
  have h := markedCapAlphabet_generator hη p
  have hraw : physicalCoframeLetters j = f (MvPolynomial.X p) := by
    unfold physicalCoframeLetters
    simp only [SkewGluing.hPos, dite_eq_left hj, f, p]
  rw [hraw, markedCapFieldMap_algebraMap]
  dsimp only at h
  rw [SkewMarkedFactor.rowComposite_eq] at h
  change markedCapAlphabet η (MvPolynomial.X p) =
    f (cellSchur (markedRowCells η j)) / (A * (B * C) ^ j) at h
  rw [h]
  obtain ⟨hA, hB, hC⟩ := SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal
  have hi := IsFractionRing.injective Lambda PhysicalCoframeField
  have hn : A * (B * C) ^ j ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff f hi).mpr hA) (pow_ne_zero _
      (mul_ne_zero ((map_ne_zero_iff f hi).mpr hB) ((map_ne_zero_iff f hi).mpr hC)))
  exact (div_mul_cancel₀ _ hn).symm.trans (mul_comm _ _)

private theorem rowProbeProfile_zero_local {r : ℕ} (P : Profile r) : rowProbeProfile P 0 = P := by
  cases P
  simp [rowProbeProfile]

private theorem signed_period_scale {K : Type*} [Field K] (A c B Δ ε : K)
    (hΔ : Δ ≠ 0) (χ : K) (hχ : χ * χ = 1) {j : ℕ} (hj : 0 < j) :
    (ε * χ ^ (j - 1)) * (A * c ^ j) / (Δ ^ (j - 1) * B) =
      ((χ * Δ) * (ε * A) / B) * (χ * c / Δ) ^ j := by
  have hp : (j - 1) + 1 = j := by omega
  have hd : Δ ^ j = Δ ^ (j - 1) * Δ := by rw [← pow_succ, hp]
  have hs : χ ^ j = χ ^ (j - 1) * χ := by rw [← pow_succ, hp]
  rw [div_pow, mul_pow, hd, hs, div_mul_div_comm]
  have hn : (χ * Δ * (ε * A)) * ((χ ^ (j - 1) * χ) * c ^ j) =
      (ε * χ ^ (j - 1) * (A * c ^ j)) * Δ := by
    calc
      _ = (ε * χ ^ (j - 1) * (A * c ^ j)) * Δ * (χ * χ) := by ring
      _ = _ := by rw [hχ, mul_one]
  rw [hn, show B * (Δ ^ (j - 1) * Δ) = (Δ ^ (j - 1) * B) * Δ by ring,
    mul_div_mul_right _ _ hΔ]

private theorem scale_raw {K : Type*} [Field K] (a : ℕ → K) (s scale : K)
    (hscale : scale ≠ 0) {u v : ℕ} :
    s * scale ^ u * letterOf a ((u : ℤ) - v) * (scale ^ v)⁻¹ =
      if v ≤ u then s * scale ^ (u - v) * a (u - v) else 0 := by
  by_cases h : v ≤ u
  · rw [ite_eq_left h, ← Nat.cast_sub h, letterOf_natCast]
    have hp : scale ^ u = scale ^ (u - v) * scale ^ v := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [hp]
    field_simp [hscale]
  · rw [ite_eq_right h, letterOf_of_neg _ (by omega), mul_zero, zero_mul]

set_option maxHeartbeats 4200000 in
/-- A right cap of arbitrary positive length has the normalized coarse terminal
row expansion for every legal Mark, including mixed and empty attachments. -/
theorem markedCapExpansion_right {η : MarkedInner} (hη : η.IsLegal) (hf : 2 ≤ η.period)
    {O : Diagram} (hO : IsConnectedSkew O) : MarkedCapExpansionAt η hη O false := by
  obtain ⟨s, t, hph⟩ := hη.exists_hasPhases
  let m := SkewGluing.span O
  have hm : 0 < m := by have := SkewGluing.span_pos hO; omega
  let G := markedGenericFlags η s t 1
  let ℓ := (G.1.filter (· < η.period)).card
  obtain ⟨L, hL, hSL⟩ := exists_beta_enumeration (G.1.filter (· < η.period)) rfl
  obtain ⟨M, hM, hSM⟩ := exists_beta_enumeration (G.2.filter (· < η.period))
    (markedGenericFlags_prefix_card_eq hη hf hph Nat.one_pos).symm
  obtain ⟨n, U, V, hU, hV, hSU, hSV, _⟩ :=
    exists_markedGenericFlags_basis hη hph (m := 1) Nat.one_pos
  obtain ⟨k, X, Y, hX, hY, hSX, hSY, _⟩ := exists_markedGenericFlags_basis hη hph hm
  let Δ := (Matrix.of fun i j => letterOf physicalCoframeLetters (L i - M j)).det
  let B := (Matrix.of fun i j => letterOf physicalCoframeLetters (U i - V j)).det
  let e := oneRowPortOrderExponent η.case G.1 G.2 (η.period + s) t
  let ε : PhysicalCoframeField := (-1) ^ e
  let χ : PhysicalCoframeField := (-1) ^ ℓ
  let f := algebraMap Lambda PhysicalCoframeField
  let A := f (SkewMarkedFactor.normalizerRow η)
  let C := f (SkewMarkedFactor.normalizerColumn η) * f (SkewMarkedFactor.normalizerDiagonal η)
  let scale := χ * C / Δ
  let S₀ := (χ * Δ) * (ε * A) / B
  let N := (SkewGluing.span (markedRowCells η m) : ℤ)
  let b := markedInsertRow η
  let c := markedInsertCol η
  let a := fun j => markedCapFieldMap hη (physicalCoframeLetters j)
  let P := (cellProfile O).2
  let R := (cellProfile (η.compose O)).2
  let Capped {r : ℕ} (x y : Fin r → ℤ) (u : ℕ) (cap : ℕ) :
      Matrix (Fin r) (Fin r) PhysicalCoframeField :=
    Matrix.of fun i j => letterOf physicalCoframeLetters
      (terminalRowLabel (SkewGluing.span (markedRowCells η u)) cap (x i) - y j)
  have hnorm : A = f (cellSchur η.W) := rfl
  obtain ⟨hΔ, hz⟩ := markedZeroResponse_and_basis hη hf hph U V L M hU hV hL hM
    hSU hSV hSL hSM
  change Δ ≠ 0 at hΔ
  change markedRightResponse U V (SkewGluing.span (markedRowCells η 1))
    (η.period + s) (η.period + t) 0 b c = (χ * Δ) * (ε * f (cellSchur η.W)) / B at hz
  rw [← hnorm] at hz
  have hχ : χ * χ = 1 := by unfold χ; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hχ₀ : χ ≠ 0 := fun h => by rw [h, zero_mul] at hχ; exact zero_ne_one hχ
  have hC : C ≠ 0 := by
    obtain ⟨_, h₁, h₂⟩ := SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal
    have hi := IsFractionRing.injective Lambda PhysicalCoframeField
    exact mul_ne_zero ((map_ne_zero_iff f hi).mpr h₁) ((map_ne_zero_iff f hi).mpr h₂)
  have hscale : scale ≠ 0 := div_ne_zero (mul_ne_zero hχ₀ hC) hΔ
  have hweights {j r : ℕ} (hj : 0 < j) (U' V' : Fin r → ℤ)
      (hU' : StrictAnti U') (hV' : StrictAnti V')
      (hSU' : Finset.univ.image U' = (markedGenericFlags η s t j).1)
      (hSV' : Finset.univ.image V' = (markedGenericFlags η s t j).2) (cap : ℕ) :
      ((Capped U' V' j cap).det *
        markedRightResponse U' V' (SkewGluing.span (markedRowCells η j))
          ((j : ℤ) * η.period + s) t cap b c) / (Capped U' V' j 0).det =
        S₀ * scale ^ j * (markedRowHeadFactor η j * markedRowCap η j cap false) := by
    let g := markedRowHeadFactor η j * markedRowCap η j cap false
    have hd := markedGenericFlags_det_geometric hη hf hph L M U V
      hL hM hU hV hSL hSM hSU hSV j hj r U' V' hU' hV' hSU' hSV'
    have hd' : (Capped U' V' j 0).det = Δ ^ (j - 1) * B := by
      simpa only [Capped, terminalRowLabel_zero] using hd
    have hcal := markedRowCappedResponse_signed hη hf hph hj U' V' hU' hV' hSU' hSV' cap
    have hc := markedRowCap_with_headFactor hη hj cap false
    change f (cellSchur (rowProbeProfile (cellProfile (markedRowCells η j)).2 cap).cells) /
      (A * C ^ j) = g at hc
    have hn : A * C ^ j ≠ 0 := by
      have hA := (SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal).1
      exact mul_ne_zero ((map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hA)
        (pow_ne_zero _ hC)
    have hprod := (div_eq_iff hn).mp hc
    have hsig : ((-1 : PhysicalCoframeField) ^ ((j - 1) * ℓ)) = χ ^ (j - 1) := by
      rw [Nat.mul_comm, pow_mul]
    change (Capped U' V' j cap).det * _ = (ε * (-1) ^ ((j - 1) * ℓ)) * _ at hcal
    rw [hd', hcal, hsig, hprod]
    calc
      _ = ((ε * χ ^ (j - 1)) * (A * C ^ j) / (Δ ^ (j - 1) * B)) * g := by ring
      _ = _ := by rw [signed_period_scale A C B Δ ε hΔ χ hχ hj]
  have hwhole {j r : ℕ} (hj : 0 < j) (U' V' : Fin r → ℤ)
      (hU' : StrictAnti U') (hV' : StrictAnti V')
      (hSU' : Finset.univ.image U' = (markedGenericFlags η s t j).1)
      (hSV' : Finset.univ.image V' = (markedGenericFlags η s t j).2) :
      markedRightResponse U' V' (SkewGluing.span (markedRowCells η j))
          ((j : ℤ) * η.period + s) t 0 b c = S₀ * scale ^ j * a j := by
    have hd : (Capped U' V' j 0).det ≠ 0 :=
      actualCappedBasis_ne_zero hη hph hj U' V' hU' hV' hSU' hSV' 0
    have hh := hweights hj U' V' hU' hV' hSU' hSV' 0
    rw [mul_comm (Capped U' V' j 0).det, mul_div_cancel_right₀ _ hd] at hh
    have hco := markedRowCap_with_headFactor hη hj 0 false
    change f (cellSchur (rowProbeProfile (cellProfile (markedRowCells η j)).2 0).cells) /
      (A * C ^ j) = _ at hco
    have hF : IsConnectedSkew (markedRowCells η j) :=
      hη.isConnectedSkew_compose (isConnectedSkew_rowCells (by exact_mod_cast hj))
    rw [rowProbeProfile_zero_local, cellSchur_cells, ← cellSchur_of_isConnectedSkew hF,
      marked_row_coarse_generator hη hj] at hco
    have hn : A * C ^ j ≠ 0 := by
      have hA := (SkewMarkedFactor.normalizers_ne_zero hη.readoutLegal).1
      exact mul_ne_zero ((map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hA)
        (pow_ne_zero _ hC)
    change (A * C ^ j) * a j / (A * C ^ j) = _ at hco
    rw [mul_comm (A * C ^ j), mul_div_cancel_right₀ _ hn] at hco
    exact hh.trans (congrArg (S₀ * scale ^ j * ·) hco.symm)
  have hs := (hph.facts hη).1.2.1
  have ht := (hph.facts hη).1.2.2.1
  have hOrdinary (p q : ℕ) (hp : 0 < p) (hpm : p ≤ m) :
      markedRightResponse X Y N ((p : ℤ) * η.period + s) ((q : ℤ) * η.period + t) 0 b c =
        S₀ * scale ^ p * letterOf a ((p : ℤ) - q) * (scale ^ q)⁻¹ := by
    rw [scale_raw a S₀ scale hscale]
    rcases lt_trichotomy p q with hlt | heq | hgt
    · rw [ite_eq_right (not_le.mpr hlt)]
      exact markedRightResponse_uncapped_negative hη hf hph hp hlt hpm X Y hX hY hSX hSY
    · subst q
      simp only [le_rfl, ite_true, Nat.sub_self, pow_zero, mul_one, a, physicalCoframeLetters_zero,
        map_one]
      obtain ⟨r, Z, W, hZ, hW, hSZ, hSW, _⟩ := exists_markedGenericFlags_basis hη hph hp
      have hpre := markedRightResponse_prefix hη hf hph hp hpm X Y Z W hX hY hZ hW
        hSX hSY hSZ hSW (y := (p : ℤ) * η.period + t)
        (show (p : ℤ) * η.period + s ≤ (p : ℤ) * η.period + η.widthZ by omega)
      have hp' : p - 1 + 1 = p := by omega
      have hSZ' : Finset.univ.image Z = (markedGenericFlags η s t (p - 1 + 1)).1 := by rwa [hp']
      have hSW' : Finset.univ.image W = (markedGenericFlags η s t (p - 1 + 1)).2 := by rwa [hp']
      have htail := markedRightResponse_suffix_ports hη hf hph (p - 1) 1 Nat.one_pos Z W U V
        hZ hW hU hV hSZ' hSW' hSU hSV (η.period + s) (η.period + t)
        (add_nonneg hη.period_pos.le ht) 0
      have hcast : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hp'
      have ha (u : ℤ) : η.period + u + ((p - 1 : ℕ) : ℤ) * η.period = (p : ℤ) * η.period + u := by
        rw [← hcast]
        ring
      dsimp only at htail
      rw [hp', ha, ha] at htail
      exact hpre.trans (htail.trans hz)
    · rw [ite_eq_left hgt.le]
      have hj : 0 < p - q := by omega
      obtain ⟨_, Z, W, hZ, hW, hSZ, hSW, _⟩ := exists_markedGenericFlags_basis hη hph hj
      exact (markedRightResponse_uncapped_positive hη hf hph hgt hpm X Y Z W
        hX hY hZ hW hSX hSY hSZ hSW).trans (hwhole hj Z W hZ hW hSZ hSW)
  have hTop : R.xi 0 = N := by
    calc
      _ = (SkewGluing.span (η.compose O) : ℤ) :=
        (SkewRibbonPeriod.span_eq_xi_zero (hη.isConnectedSkew_compose hO)).symm
      _ = _ := MarkedInner.span_compose hO hη
      _ = N := by
        unfold N
        rw [markedRowCells_span hη hm]
        push_cast
        rw [Int.toNat_of_nonneg hη.period_pos.le]
  have hX0 : P.xi 0 = (m : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hO).symm
  let u := fun i => (P.xi i).toNat
  let v := fun j => (P.zeta j).toNat
  have hu (i) : (u i : ℤ) = P.xi i := Int.toNat_of_nonneg (P.xi_pos i).le
  have hv (j) : (v j : ℤ) = P.zeta j := Int.toNat_of_nonneg (P.zeta_nonneg j)
  have hu0 : u 0 = m := by exact_mod_cast (hu 0).trans hX0
  have huv (j) : v j < m := by
    have hj := (SkewRibbonPeriod.betaY_bounds hO
      (Finset.mem_image_of_mem P.zeta (Finset.mem_univ j))).2
    exact_mod_cast (show (v j : ℤ) < (m : ℤ) from hv j ▸ hj)
  let l := fun i => S₀ * scale ^ u i
  let rr := fun j => (scale ^ v j)⁻¹
  let x := fun i => P.xi i * η.period + s
  let y := fun j => P.zeta j * η.period + t
  let D cap := coordinatePortBorder (fun i j =>
    letterOf physicalCoframeLetters (terminalRowLabel (R.xi 0) cap i - j)) X Y x y b c
  let target cap := (fullMatrixOf a (profileBetaDiagram P)).updateRow 0 (fun j =>
    letterOf (fun k => markedRowHeadFactor η k * markedRowCap η k cap false) (P.xi 0 - P.zeta j))
  have ho : ∀ cap i j, i ≠ 0 → markedPortEffective (D cap) i j =
      l i * target cap i j * rr j := by
    intro cap i j hi
    have hp : 0 < u i := by have := P.xi_pos i; rw [← hu] at this; omega
    have hpm : u i < m := by
      have := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
      rw [hX0, ← hu] at this
      exact_mod_cast this
    change markedPortEffective (D cap) i j = _
    dsimp only [D]
    rw [markedPortEffective_eq_rightResponse, hTop]
    change markedRightResponse X Y N (P.xi i * η.period + s) (P.zeta j * η.period + t) cap b c = _
    rw [← hu i, ← hv j]
    have hxs : (u i : ℤ) * η.period + s ≤ (u i : ℤ) * η.period + η.widthZ := by omega
    rw [markedRightResponse_cap_before_prefix hη hf hph hp hpm X Y hX hY hSX hSY hxs cap,
      hOrdinary (u i) (v j) hp hpm.le]
    simp only [target, Matrix.updateRow_ne hi]
    change _ = l i * letterOf a (P.xi i - P.zeta j) * rr j
    rw [← hu i, ← hv j]
  have hterm : ∀ cap j, ((D cap).submatrix Sum.inl Sum.inl).det /
      ((D 0).submatrix Sum.inl Sum.inl).det * markedPortEffective (D cap) 0 j =
        l 0 * target cap 0 j * rr j := by
    intro cap j
    let q := v j
    let d := m - q
    have hq := huv j
    have hd : 0 < d := by dsimp [d, q]; omega
    have hqd : q + d = m := by dsimp [d, q]; omega
    obtain ⟨r, Z, W, hZ, hW, hSZ, hSW, _⟩ := exists_markedGenericFlags_basis hη hph hd
    have hSX' : Finset.univ.image X = (markedGenericFlags η s t (q + d)).1 := by rwa [hqd]
    have hSY' : Finset.univ.image Y = (markedGenericFlags η s t (q + d)).2 := by rwa [hqd]
    have hratio := markedGenericFlags_suffix_detRatio hη hf hph q d hd X Y Z W hX hY
      hZ.injective hW.injective hSX' hSY' hSZ hSW cap
    change (Capped X Y (q + d) cap).det / (Capped X Y (q + d) 0).det = _ at hratio
    rw [hqd] at hratio
    have hresp := markedRightResponse_suffix hη hf hph q d hd X Y Z W hX hY hZ hW
      hSX' hSY' hSZ hSW cap
    have hx : (d : ℤ) * η.period + s + (q : ℤ) * η.period = (m : ℤ) * η.period + s := by
      have hcast : (q : ℤ) + (d : ℤ) = (m : ℤ) := by exact_mod_cast hqd
      rw [← hcast]
      ring
    dsimp only at hresp
    rw [hqd, hx, add_comm t] at hresp
    dsimp only [D]
    rw [markedPortEffective_eq_rightResponse, hTop]
    change (Capped X Y m cap).det / (Capped X Y m 0).det *
      markedRightResponse X Y N (P.xi 0 * η.period + s) (P.zeta j * η.period + t) cap b c = _
    rw [hX0, ← hv j, hratio, hresp, div_mul_eq_mul_div,
      hweights hd Z W hZ hW hSZ hSW cap]
    simp only [target, Matrix.updateRow_self]
    change _ = S₀ * scale ^ u 0 *
      letterOf (fun k => markedRowHeadFactor η k * markedRowCap η k cap false)
        (P.xi 0 - P.zeta j) * (scale ^ q)⁻¹
    rw [hu0, hX0, ← hv j, scale_raw _ S₀ scale hscale, ite_eq_left hq.le]
  obtain ⟨K, hK⟩ := markedActualRightCap_det_from_weights hη hf hph hO X Y hX hY hSX hSY
    l rr ho hterm
  exact markedCapExpansionAt_of_terminal_det hη hO K (fun cap _ => hK cap)

/-- Complete actual cap expansions in both orientations, with no cap identity assumed. -/
theorem orientedMarkedCoframeExpansion_actual : OrientedMarkedCoframeExpansion :=
  oriented_coframe_expansion_of_caps
    (oriented_marked_caps_of_right fun _ hη hf _ hO => markedCapExpansion_right hη hf hO)

/-- Distinct literal members of an actual lower equal-whole class have independent
strict-half columns under the unchanged lower-area package. -/
theorem cellHalfBand_rank {n : ℕ} (hJ : JointPackage n)
    {F : Diagram} (hF : IsConnectedSkew F) (hn : F.card < n + 1)
    {ι : Type*} [Fintype ι] (D : ι → Diagram) (hD : ∀ i, IsConnectedSkew (D i))
    (hFull : ∀ i, cellSchur F = cellSchur (D i))
    (hliteral : Function.Injective (cellProfile ∘ D)) :
    LinearIndependent PhysicalCoframeField (fun i => cellHalfBand (SkewGluing.span F) (D i)) :=
  cellHalfBand_rank_of_oriented_expansion hJ orientedMarkedCoframeExpansion_actual hF hn
    D hD hFull hliteral

/-- Equality of the paid sum band determines the multiset of literal lower members. -/
theorem halfBand_multiset_eq {n : ℕ} (hJ : JointPackage n)
    {F : Diagram} (hF : IsConnectedSkew F) (hn : F.card < n + 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → Diagram)
    (hD : ∀ i, IsConnectedSkew (D i)) (hFull : ∀ i, cellSchur F = cellSchur (D i))
    (hliteral : Function.Injective (cellProfile ∘ D)) {a b : Multiset ι}
    (hpaid : ∀ k : Fin (halfBandLength (SkewGluing.span F)),
      (a.map (fun i => cellHalfBand (SkewGluing.span F) (D i) k)).sum =
      (b.map (fun i => cellHalfBand (SkewGluing.span F) (D i) k)).sum) : a = b :=
  halfBand_multiset_eq_of_oriented_expansion hJ orientedMarkedCoframeExpansion_actual hF hn
    D hD hFull hliteral hpaid

/-- Independently supplied ordered half-band coordinates separate tensor products of
actual lower equal-whole classes. This does not place those observations on a parent. -/
theorem cellHalfBand_ordered_products {n m : ℕ} (hJ : JointPackage n)
    {ι : Fin m → Type*} [∀ i, Fintype (ι i)] (F : Fin m → Diagram)
    (D : (i : Fin m) → ι i → Diagram) (hF : ∀ i, IsConnectedSkew (F i))
    (hn : ∀ i, (F i).card < n + 1) (hD : ∀ i j, IsConnectedSkew (D i j))
    (hFull : ∀ i j, cellSchur (F i) = cellSchur (D i j))
    (hlit : ∀ i, Function.Injective (cellProfile ∘ D i)) :
    LinearIndependent PhysicalCoframeField
      (fun d : (∀ i, ι i) => fun k : (∀ i, Fin (halfBandLength (SkewGluing.span (F i)))) =>
        ∏ i, cellHalfBand (SkewGluing.span (F i)) (D i (d i)) (k i)) :=
  cellHalfBand_ordered_products_of_oriented_expansion hJ orientedMarkedCoframeExpansion_actual
    F D hF hn hD hFull hlit

end SkewAreaInduction
