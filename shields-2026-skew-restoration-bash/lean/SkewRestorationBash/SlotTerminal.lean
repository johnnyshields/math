/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotCuts
import SkewRestorationBash.SlotFlagsAll
import SkewRestorationBash.ProbeTerminalResidual
import SkewRestorationBash.GridNarrow
import SkewRestorationBash.PivotCount

/-!
# The terminal residual of the long probe at the row slot `s = w`, any width

For attachment (a) with the row slot at the terminal residue `s = w`, the `M`-block and `m`-block
row probes have the same proper flags below the span `S = m p + w` of the shorter one, and the
square cut before `S + 1` of the longer probe excludes a column at `S`.  Their creation columns
agree up to `S`, so the product with the raw series at `S` is the monic response of the shorter
probe.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

namespace Rational

/-- The cut before `S + 1` forces the long probe to retain no column at `S`, when it retains no row at
`S` and its flags below `S` are those of the short probe. -/
theorem top_col_absent_of_count {N : ℕ} {J K0 : Type*} [Fintype J] [DecidableEq J] [Fintype K0]
    [DecidableEq K0] (rowsY colsY : J ↪ Fin N) (rowsQ colsQ : K0 ↪ Fin N) {S : ℕ}
    (hQY : ∀ i, (rowsQ i).val < S → ∃ j, rowsY j = rowsQ i)
    (hYQ : ∀ j, ∃ i, colsQ i = colsY j) (hYlt : ∀ j, (colsY j).val < S)
    (hnoR : ∀ i, (rowsQ i).val ≠ S)
    (hR : HasSquareCutBefore (fun i => (rowsQ i).val) (fun i => (colsQ i).val) (S + 1)) :
    ∀ i, (colsQ i).val ≠ S := by
  classical
  intro i0 hi0
  let Jc := {i : K0 // (rowsQ i).val < S + 1}
  have hcol : ∀ j, ∃ i : Jc, colsQ i.val = colsY j := by
    intro j
    obtain ⟨i, hi⟩ := hYQ j
    have hc : (colsQ i).val < S + 1 := by rw [hi]; have := hYlt j; omega
    exact ⟨⟨i, (hR i).mpr hc⟩, hi⟩
  choose f hf using hcol
  have hfinj : Function.Injective f := by
    intro a b hab
    have : colsY a = colsY b := by rw [← hf a, ← hf b, hab]
    exact colsY.injective this
  have hrow : ∀ i : Jc, ∃ j : J, rowsY j = rowsQ i.val := by
    intro i
    have hlt : (rowsQ i.val).val < S := by
      have h1 := i.property
      have h2 := hnoR i.val
      omega
    exact hQY i.val hlt
  choose g hg using hrow
  have hginj : Function.Injective g := by
    intro a b hab
    have : rowsQ a.val = rowsQ b.val := by rw [← hg a, ← hg b, hab]
    exact Subtype.ext (rowsQ.injective this)
  have hi0c : (rowsQ i0).val < S + 1 := (hR i0).mpr (show (colsQ i0).val < S + 1 by omega)
  have hnot : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj ⟨i0, hi0c⟩
    have h1 := hf j
    rw [hj] at h1
    have h2 := hYlt j
    simp only at h1
    rw [← h1] at h2
    omega
  have h1 : Fintype.card J < Fintype.card Jc :=
    Fintype.card_lt_of_injective_not_surjective f hfinj hnot
  have h2 : Fintype.card Jc ≤ Fintype.card J := Fintype.card_le_of_injective g hginj
  omega

end Rational

namespace Rational

open PeriodicModule SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

/-- **The terminal residual of the long probe is a constant of the protected spectator, row slot
`s = w`, any width.** -/
theorem terminal_hterm_protected {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    (hsw : s = ω.widthZ)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) {I : Type*} [Fintype I] (index : I → ℕ+)
    (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) {m M n r d : ℕ} (hm : 0 < m)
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
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0) :
    protectedResidueSpectator c index hindex weight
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
  change protectedResidueSpectator c index hindex weight
    (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
  rw [← he]
  change protectedResidueSpectator c index hindex weight
    (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
  rw [hmon, hratio]
  exact protected_residue_monic_coarse_fixed c hωc hper ⟨m, hm⟩ P.topVar hMtop index hindex
    weight hy

end Rational

end SkewRestorationBash
