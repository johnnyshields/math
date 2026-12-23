/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridAll

/-!
# The grid unknowns are constants of every derivation fixing the coarse generators

The constants of the grid unknowns of a profile in the residue field are fixed by any derivation
of the residue field that kills the raw letters and the residue images of polynomials of span below
the period, and fixes the residue images of the modified generators of the row probes.  The
protected spectators of the selected residue are one family; `SpectatorLow` is the whole of what
the proof reads of it.  The slot lemmas here are the ingredients of
`Rational.grid_unknowns_general_der₀`, which states the conclusion with the grid and the long probe on
separate boards.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial
  Finset

namespace Rational

open PeriodicModule

/-- A derivation of the residue field is a derivation in the sense of `IsDer`. -/
theorem der_isDer {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    {c : SelectedCoordinate X hX} (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) :
    IsDer (fun x : OtherField c.top => δ x) :=
  ⟨fun a b => δ.map_add a b, fun a b => by simp [smul_eq_mul]⟩

/-- **What the grid argument reads of a spectator.**  The derivation kills every raw letter of
index below the period and the residue image of every polynomial of span below the period. -/
def SpectatorLow {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (π : ℤ)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) : Prop :=
  (∀ k : ℕ, (k : ℤ) < π → δ (residuePhysicalLetters c k) = 0) ∧
    ∀ f : CornerGluing.Lambda, (polynomialSpan f : ℤ) < π → δ (c.residueMap f) = 0

/-- The protected spectators satisfy it. -/
theorem protected_spectator_low {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {π : ℤ} (hπ : π ≤ (c.top : ℤ)) {I : Type*} [Fintype I]
    (index : I → ℕ+) (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) :
    SpectatorLow c π (protectedResidueSpectator c index hindex weight) :=
  ⟨fun k hk => protected_spectator_low_letter c index hindex weight (by omega),
    fun f hf => protected_residue_spectator_fixes_low c index hindex weight f (by omega)⟩

/-- **The monic response of a probe is fixed by every such derivation fixing the coarse generator.** -/
theorem protected_residue_monic_coarse_fixed_der {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal) (_hp : ω.period ≤ (c.top : ℤ))
    (m M : ℕ+) (hM : (M : ℤ) = (m : ℤ) * ω.period + ω.width)
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ)
    (hy : δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) :
    δ (c.residueMap (ω.modifiedGenerator hω m) /
        c.residueMap (pderiv M (ω.modifiedGenerator hω m))) = 0 := by
  have hlow (f : CornerGluing.Lambda) (hf : (polynomialSpan f : ℤ) < ω.period) :
      δ (c.residueMap f) = 0 := hsp.2 f hf
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  have hA := hlow _ (hω.normal_mark_spans.1.trans_lt hw)
  have hB := hlow _ (hω.normal_mark_spans.2.trans_lt hw)
  have hT := hlow _ (hω.normalTheta_span_le.trans_lt (max_lt hp₀ (by omega)))
  have hC := hlow _ (hω.normalC_span_le.trans_lt (max_lt hp₀ (by omega)))
  apply residue_monic_row_quotient_fixed c hω m M δ hy
  rw [hω.pderiv_modifiedGenerator_top m M hM]
  simp only [map_mul, map_pow, map_neg, map_one]
  simp [Derivation.leibniz, Derivation.leibniz_pow, hA, hB, hT, hC]

/-- **The slot-row residual of the long probe is a constant of an arbitrary derivation.** -/
theorem slot_hterm_der {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ) {m M n r d : ℕ} (hm : 0 < m)
    (hmM : m < M) (hs0 : 0 ≤ s) (hs : s < ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top)) (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb n).trans R)
      (Fin.castSuccEmb.trans C) * B = 1)
    (hAB' : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb r).trans R')
      (Fin.castSuccEmb.trans C') * B' = 1)
    (hy : δ
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    δ
      (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
        (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) ns) = 0 := by
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hDer := der_isDer δ
  obtain ⟨hPs, hMtop⟩ := native_probe_schur_top hω hm P hP
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hPs]
    exact residue_native_row_probe_cofactor_regular c hωc hper ⟨m, hm⟩ P.topVar hMtop
  have hmon : Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) :=
    residue_probe_convolution_is_monic c P R C hR hC B hAB hreg
  have hown := residue_native_row_probe_original_coarse c hωc hper ⟨m, hm⟩ P hPs hMtop
  have hmon' := residue_probe_creation_monic c P hreg
  have hratio : c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) =
      c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩) /
        c.residueMap (pderiv P.topVar
          ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩)) := by
    rw [← hmon']
    exact hown
  refine slot_hterm_of_probes hω hph hp hac c hDer hm hmM hs0 hs P Q hP hQ R C R' C' hR hC hR' hC'
    B B' hAB hAB' (fun k hk => ?_) ?_ hns
  · exact hsp.1 k (by
      have : (ω.width : ℤ) < ω.period := hwp
      have h2 : k ≤ ω.width := hk
      omega)
  · change δ
      (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
    rw [hmon, hratio]
    exact protected_residue_monic_coarse_fixed_der c hωc hper ⟨m, hm⟩ P.topVar hMtop δ hsp hy



/-- **The terminal residual of the long probe is a constant of an arbitrary derivation, row slot
`s = w`, any width.** -/
theorem terminal_hterm_der {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    (hsw : s = ω.widthZ)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ) {m M n r d : ℕ} (hm : 0 < m)
    (hmM : m < M) (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top)) (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb n).trans R)
      (Fin.castSuccEmb.trans C) * B = 1)
    (hAB' : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb r).trans R')
      (Fin.castSuccEmb.trans C') * B' = 1)
    (hy : δ
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0) :
    δ
      (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
        (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) (R 0).val) = 0 := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hpp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  obtain ⟨hSP, hwP⟩ := native_probe_profile_words hω hm P hP
  have htop : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hS : ((R 0).val : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hR 0, ← htop, hSP]
  have hSn : (R 0).val = m * ω.period.toNat + ω.width := by
    have : (((R 0).val : ℕ) : ℤ) = ((m * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpp, hS]; rfl
    exact_mod_cast this
  obtain ⟨h1, h2, h3, h4⟩ := native_probe_flag_relations_ac hω hph hp hac hm hmM P Q hP hQ R C R' C'
    hR hC hR' hC'
  obtain ⟨g1, g2⟩ := native_probe_flag_relations_terminal_ac hω hph hp hac hsw hm hmM P Q hP hQ R C R' C'
    hR hC hR' hC'
  obtain ⟨-, hcuts⟩ := native_row_probe_physical_cuts hω hp hM0
  have hcS : HasSquareCutBefore (fun i : Fin r => (R' i.succ).val)
      (fun i : Fin r => (C' i.castSucc).val) ((R 0).val + 1) := by
    rw [hSn]
    exact probe_cut_embedded Q hQ R' C' hR' hC' (hcuts.2 m hmM)
  have hQY : ∀ i : Fin r, ((Fin.succEmb r).trans R' i).val < (R 0).val →
      ∃ j : Fin n, (Fin.succEmb n).trans R j = (Fin.succEmb r).trans R' i := by
    intro i hi
    have : ((R' i.succ).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by
      rw [← hS]; exact_mod_cast hi
    exact h1 i this
  have hYQ : ∀ j : Fin n, ∃ i : Fin r,
      (Fin.castSuccEmb.trans C') i = (Fin.castSuccEmb.trans C) j := h2
  have hYlt : ∀ j : Fin n, ((Fin.castSuccEmb.trans C) j).val < (R 0).val := by
    intro j
    have := h3 j
    rw [← hS] at this
    exact_mod_cast this
  have hnoR : ∀ i : Fin r, ((Fin.succEmb r).trans R' i).val ≠ (R 0).val := by
    intro i hi
    apply h4 i
    have : ((R' i.succ).val : ℤ) = ((R 0).val : ℤ) := by exact_mod_cast hi
    rw [this, hS, hsw]
  have hnoC := top_col_absent_of_count ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C)
    ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') (S := (R 0).val) hQY hYQ hYlt hnoR hcS
  -- the two creation columns agree up to the short top
  have hBA : B * (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)).submatrix
      ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) = 1 := mul_eq_one_comm.mp hAB
  have hrows : Set.range ((Fin.succEmb n).trans R) ⊆ Set.range ((Fin.succEmb r).trans R') := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := g1 j
    exact ⟨i, hi⟩
  have hrowL : ∀ j : Fin n, (((Fin.succEmb n).trans R) j).val ≤ (R 0).val := by
    intro j
    have := (profile_beta_range' P j).1
    rw [hSP] at this
    have h5 := hR j.succ
    have h6 : (((R j.succ).val : ℤ)) < (m : ℤ) * ω.period + ω.widthZ := by rw [h5]; exact this.2
    have : ((R j.succ).val : ℤ) ≤ ((R 0).val : ℤ) := by rw [hS]; exact h6.le
    exact_mod_cast this
  have hcols : ∀ k : Fin (d + 1), k.val ≤ (R 0).val →
      (k ∈ Set.range ((Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).trans C) ↔
        k ∈ Set.range ((Fin.castSuccEmb : Fin r ↪ Fin (r + 1)).trans C')) := by
    intro k hk
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h2 j
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have hne : ((Fin.castSuccEmb.trans C') i).val ≠ (R 0).val := hnoC i
      have hlt : ((C' i.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by
        rw [← hS]
        have : (C' i.castSucc).val < (R 0).val := lt_of_le_of_ne hk hne
        exact_mod_cast this
      obtain ⟨j, hj⟩ := g2 i hlt
      exact ⟨j, hj⟩
  have hpre := creation_prefix_eq_of_literal_flags (residuePhysicalLetters c)
    ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) ((Fin.succEmb r).trans R')
    (Fin.castSuccEmb.trans C') B B' (R 0).val hAB hBA hAB' hrows hrowL hcols
  have he := creation_prefix_convolution_eq (residuePhysicalLetters c)
    (creationColumn (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))
    (creationColumn (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))
    (Nat.lt_succ_iff.mp (R 0).isLt) hpre
  -- the monic response of the short probe is a constant
  obtain ⟨hPs, hMtop⟩ := native_probe_schur_top hω hm P hP
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hPs]
    exact residue_native_row_probe_cofactor_regular c hωc hper ⟨m, hm⟩ P.topVar hMtop
  have hmon : Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) :=
    residue_probe_convolution_is_monic c P R C hR hC B hAB hreg
  have hown := residue_native_row_probe_original_coarse c hωc hper ⟨m, hm⟩ P hPs hMtop
  have hmon' := residue_probe_creation_monic c P hreg
  have hratio : c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) =
      c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩) /
        c.residueMap (pderiv P.topVar
          ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩)) := by
    rw [← hmon']
    exact hown
  change δ
    (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
  rw [← he]
  change δ
    (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
  rw [hmon, hratio]
  exact protected_residue_monic_coarse_fixed_der c hωc hper ⟨m, hm⟩ P.topVar hMtop δ hsp hy



/-- **The column coefficient of the long probe is a constant of an arbitrary derivation.** -/
theorem slot_col_der {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hc : ω.case = .b ∨ ω.case = .d)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ) {m M n r d : ℕ} (hm : 0 < m)
    (hmM : m < M) (hs0 : 0 ≤ s) (hsw : s ≤ ω.widthZ)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top)) (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hAB : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb n).trans R)
      (Fin.castSuccEmb.trans C) * B = 1)
    (hAB' : (residuePhysicalRawMatrix c (d + 1)).submatrix ((Fin.succEmb r).trans R')
      (Fin.castSuccEmb.trans C') * B' = 1)
    (hy : δ
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)) ns) = 0 := by
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hDer := der_isDer δ
  obtain ⟨hPs, hMtop⟩ := native_probe_schur_top hω hm P hP
  have hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0 := by
    rw [hPs]
    exact residue_native_row_probe_cofactor_regular c hωc hper ⟨m, hm⟩ P.topVar hMtop
  have hmon : Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) :=
    residue_probe_convolution_is_monic c P R C hR hC B hAB hreg
  have hown := residue_native_row_probe_original_coarse c hωc hper ⟨m, hm⟩ P hPs hMtop
  have hmon' := residue_probe_creation_monic c P hreg
  have hratio : c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) =
      c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩) /
        c.residueMap (pderiv P.topVar
          ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator hωc ⟨m, hm⟩)) := by
    rw [← hmon']
    exact hown
  refine slot_col_of_probes hω hph hp hc c hDer hm hmM hs0 hsw P Q hP hQ R C R' C' hR hC hR' hC'
    B B' hAB hAB' (fun k hk => ?_) ?_ hns
  · exact hsp.1 k (by
      have : (ω.width : ℤ) < ω.period := hwp
      have h2 : k ≤ ω.width := hk
      omega)
  · change δ
      (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
    rw [hmon, hratio]
    exact protected_residue_monic_coarse_fixed_der c hωc hper ⟨m, hm⟩ P.topVar hMtop δ hsp hy



/-- **A derivation killing a lower residue field satisfies `SpectatorLow`.**  If it kills every
element of the field generated by the surviving generators of index below `K`, where
`π ≤ K` and `π ≤ c.top`, then it kills the raw letters below `π` and the residue images of the
polynomials of span below `π`.  The plain chart derivative in one surviving generator of index
`K ≥ π` is an example (`residueGeneratorDeriv_lower`); it does not in general fix the
modified generators of the row probes, which stay a separate hypothesis `hy`. -/
theorem spectator_low_of_lower {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {π : ℤ} (hπ : π ≤ (c.top : ℤ)) (K : ℕ+) (hK : π ≤ (K : ℤ))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hδ : ∀ x ∈ residueLowerField c.top K, δ x = 0) : SpectatorLow c π δ := by
  have hsupp : ∀ p : CornerGluing.Lambda, p ∈ supported ℚ {j : ℕ+ | (j : ℤ) < π} →
      c.residueMap p ∈ residueLowerField c.top K := by
    intro p hp
    apply supported_map_mem_subfield c.residueMap _ _ _ hp
    intro j hj
    have hj' : (j : ℤ) < π := hj
    have he : j ≠ c.top := by
      intro h; subst h; omega
    exact c.residue_other_mem_lower K j he (by
      change (j : ℕ) < (K : ℕ)
      omega)
  refine ⟨fun k hk => ?_, fun f hf => hδ _ (hsupp f ?_)⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [residuePhysicalLetters_zero]
      exact δ.map_one_eq_zero
    · apply hδ
      let j : ℕ+ := ⟨k, hk0⟩
      have h1 : residuePhysicalLetters c k = c.residueMap (MvPolynomial.X j) := by
        simp only [residuePhysicalLetters]
        rw [← hh_pnat]
        rfl
      rw [h1]
      apply hsupp
      apply X_mem_supported.mpr
      change (k : ℤ) < π
      exact hk
  · apply mem_supported.mpr
    intro j hj
    have := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hj
    change (j : ℤ) < π
    have h2 : (j : ℕ) ≤ polynomialSpan f := this
    omega

/-- **The plain chart derivative satisfies `SpectatorLow`.**  The derivative in the surviving
generator `h_j`, `j ≠ c.top`, `π ≤ j` and `π ≤ c.top`, kills the raw letters and the residue images
of the polynomials of span below `π`.  It need not fix the modified generators of the row probes. -/
theorem chart_derivative_spectator_low {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX) {π : ℤ}
    (hπ : π ≤ (c.top : ℤ)) (j : ℕ+) (hne : j ≠ c.top) (hj : π ≤ (j : ℤ)) :
    SpectatorLow c π (residueGeneratorDeriv c.top ⟨j, hne⟩) :=
  spectator_low_of_lower c hπ j hj _ (fun _ hx => residueGeneratorDeriv_lower c.top ⟨j, hne⟩ hx)

/-- A weighted finite sum of derivations, evaluated pointwise. -/
theorem weighted_derivation_sum_apply {N : ℕ+} {I : Type*} [Fintype I]
    (δ : I → Derivation ℚ (OtherField N) (OtherField N)) (weight : I → OtherField N)
    (x : OtherField N) :
    (∑ i : I, weight i • δ i) x = ∑ i : I, weight i * δ i x := by
  let ev : Derivation ℚ (OtherField N) (OtherField N) →+ OtherField N :=
    ⟨⟨fun f => f x, rfl⟩, fun _ _ => Derivation.add_apply x⟩
  change ev (∑ i : I, weight i • δ i) = _
  rw [map_sum]
  rfl

/-- **A weighted finite sum of derivations satisfying `SpectatorLow` satisfies it.** -/
theorem spectator_low_sum {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {π : ℤ} {I : Type*} [Fintype I]
    (δ : I → Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hδ : ∀ i, SpectatorLow c π (δ i)) (weight : I → OtherField c.top) :
    SpectatorLow c π (∑ i : I, weight i • δ i) := by
  refine ⟨fun k hk => ?_, fun f hf => ?_⟩
  · rw [weighted_derivation_sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(hδ i).1 k hk, mul_zero]
  · rw [weighted_derivation_sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(hδ i).2 f hf, mul_zero]

end Rational

end SkewRestorationBash
