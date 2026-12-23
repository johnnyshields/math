/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotColumn
import SkewRestorationBash.SlotWordsAll
import SkewRestorationBash.SlotCuts
import SkewRestorationBash.SlotProtected
import SkewRestorationBash.GridNarrow

/-!
# The column coefficient of the long native row probe at its column slot

For a legal mark of attachment (b) or (d), of any width and any phase `0 ≤ s ≤ w`, the `M`-block row
probe retains a column at the slot position `m p + s`, `1 ≤ m < M`, and the `m`-block row probe does
not.  The coefficient of the creation column of the long probe at that position is a constant of
every derivation that kills the raw letters of index at most `w` and the monic response of the
short probe.  This is the contact input of the probe form of the grid unknowns at a column slot of
the profile's absent column.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

namespace Rational

open PeriodicModule

/-- **The column coefficient of the long probe at the column slot is a constant.** -/
theorem slot_col_of_probes {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hc : ω.case = .b ∨ ω.case = .d)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {m M n r d : ℕ} (hm : 0 < m)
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
    (hraw : ∀ k, k ≤ ω.width → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)))
      (R 0).val) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)) ns) = 0 := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hpp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  obtain ⟨hSP, hwP⟩ := native_probe_profile_words hω hm P hP
  obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM0 Q hQ
  have htop : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hS : ((R 0).val : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hR 0, ← htop, hSP]
  have hSn : (R 0).val = m * ω.period.toNat + ω.width := by
    have : (((R 0).val : ℕ) : ℤ) = ((m * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpp, hS]; rfl
    exact_mod_cast this
  have hnsS : ns ≤ (R 0).val := by
    have : (ns : ℤ) ≤ ((R 0).val : ℤ) := by rw [hns, hS]; omega
    exact_mod_cast this
  have hmp : 0 < (m : ℤ) * ω.period := mul_pos (by exact_mod_cast hm) hpos
  have hns0 : (0 : ℤ) < ns := by rw [hns]; omega
  let S : Fin (d + 1) := R 0
  let nF : Fin (d + 1) := ⟨ns, lt_of_le_of_lt hnsS (R 0).isLt⟩
  have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
  -- word facts
  obtain ⟨hYn, hQn⟩ := probe_slot_col_values hω hph hp hc hm hmM
  rw [← hns] at hYn hQn
  -- the cuts of the long probe
  obtain ⟨-, hcuts⟩ := native_row_probe_physical_cuts hω hp hM0
  have hcA : HasSquareCutBefore (fun i : Fin r => (R' i.succ).val)
      (fun i : Fin r => (C' i.castSucc).val) (m * ω.period.toNat) :=
    probe_cut_embedded Q hQ R' C' hR' hC' (hcuts.1 m hm hmM.le)
  have hcS : HasSquareCutBefore (fun i : Fin r => (R' i.succ).val)
      (fun i : Fin r => (C' i.castSucc).val) ((R 0).val + 1) := by
    rw [hSn]
    exact probe_cut_embedded Q hQ R' C' hR' hC' (hcuts.2 m hmM)
  -- flag relations
  have hcX : ω.case = .b ∨ ω.case = .d ∨ False := by
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hQY : ∀ i : Fin r, ((Fin.succEmb r).trans R' i).val < S.val →
      ∃ j : Fin n, (Fin.succEmb n).trans R j = (Fin.succEmb r).trans R' i := by
    intro i hi
    have hr := (profile_beta_range' Q i).1
    have hk : ((R' i.succ).val : ℤ) = Q.xi i.succ := hR' i.succ
    rw [hSQ] at hr
    have hkS : ((R' i.succ).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by
      rw [← hS]; exact_mod_cast hi
    have hk0 : (0 : ℤ) < ((R' i.succ).val : ℤ) := by rw [hk]; exact hr.1
    have hkM : ((R' i.succ).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hX : Xw (nativeRowProbe ω M) ((R' i.succ).val : ℤ) = 1 :=
      ((hwQ _ hk0 hkM).1).mp ⟨i, hk.symm⟩
    have hXm : Xw (nativeRowProbe ω m) ((R' i.succ).val : ℤ) = 1 := by
      rw [← native_probe_X_agree hω hph hp hm hmM hk0 hkS (by
        rcases hc with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))]
      exact hX
    obtain ⟨j, hj⟩ := ((hwP _ hk0 hkS).1).mpr hXm
    refine ⟨j, Fin.ext ?_⟩
    have hj' : P.xi j.succ = ((R' i.succ).val : ℤ) := hj
    have h1 := hR j.succ
    rw [hj'] at h1
    exact_mod_cast h1
  have hYQ : ∀ j : Fin n, ∃ i : Fin r,
      (Fin.castSuccEmb.trans C') i = (Fin.castSuccEmb.trans C) j := by
    intro j
    have hr := (profile_beta_range' P j).2
    have hk : ((C j.castSucc).val : ℤ) = P.zeta j.castSucc := hC j.castSucc
    rw [hSP] at hr
    have hk0 : (0 : ℤ) < ((C j.castSucc).val : ℤ) := by rw [hk]; exact hr.1
    have hkS : ((C j.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by rw [hk]; exact hr.2
    have hY : Yw (nativeRowProbe ω m) ((C j.castSucc).val : ℤ) = 1 :=
      ((hwP _ hk0 hkS).2).mp ⟨j, hk.symm⟩
    have hkn : ((C j.castSucc).val : ℤ) ≠ (m : ℤ) * ω.period + s := by
      intro h
      rw [h, ← hns, hYn] at hY
      exact absurd hY (by norm_num)
    have hkM : ((C j.castSucc).val : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by
      have := mul_le_mul_of_nonneg_right hmM'.le hpos.le
      omega
    have hYM : Yw (nativeRowProbe ω M) ((C j.castSucc).val : ℤ) = 1 := by
      rw [native_probe_Y_agree hω hph hp hm hmM hk0 hkS (Or.inr (Or.inr hkn))]; exact hY
    obtain ⟨i, hi⟩ := ((hwQ _ hk0 hkM).2).mpr hYM
    refine ⟨i, Fin.ext ?_⟩
    have hi' : Q.zeta i.castSucc = ((C j.castSucc).val : ℤ) := hi
    have h1 := hC' i.castSucc
    rw [hi'] at h1
    exact_mod_cast h1
  have hYlt : ∀ j : Fin n, ((Fin.castSuccEmb.trans C) j).val < S.val := by
    intro j
    have := (profile_beta_range' P j).2
    rw [hSP] at this
    have h1 : ((C j.castSucc).val : ℤ) = P.zeta j.castSucc := hC j.castSucc
    have : ((C j.castSucc).val : ℤ) < ((R 0).val : ℤ) := by rw [hS, h1]; exact this.2
    exact_mod_cast this
  have hnY : nF ∉ Set.range ((Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).trans C) := by
    rintro ⟨j, hj⟩
    have hjn : ((C j.castSucc).val : ℤ) = ns := by
      have := congrArg Fin.val hj
      exact_mod_cast this
    have hr := (profile_beta_range' P j).2
    have h1 : ((C j.castSucc).val : ℤ) = P.zeta j.castSucc := hC j.castSucc
    rw [hSP] at hr
    have hk0 : (0 : ℤ) < ((C j.castSucc).val : ℤ) := by rw [h1]; exact hr.1
    have hkS : ((C j.castSucc).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by rw [h1]; exact hr.2
    have hY : Yw (nativeRowProbe ω m) ((C j.castSucc).val : ℤ) = 1 :=
      ((hwP _ hk0 hkS).2).mp ⟨j, h1.symm⟩
    rw [hjn, hYn] at hY
    exact absurd hY (by norm_num)
  have hnQ : nF ∈ Set.range ((Fin.castSuccEmb : Fin r ↪ Fin (r + 1)).trans C') := by
    have hkM : (ns : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by
      have := mul_lt_mul_of_pos_right hmM' hpos
      rw [hns]; omega
    obtain ⟨i, hi⟩ := ((hwQ _ hns0 hkM).2).mpr hQn
    refine ⟨i, Fin.ext ?_⟩
    have hi' : Q.zeta i.castSucc = (ns : ℤ) := hi
    have h1 := hC' i.castSucc
    rw [hi'] at h1
    exact_mod_cast h1
  obtain ⟨iS, hiS⟩ := pivot_row_of_col_count ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C)
    ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') (S := S.val) (n := nF) hQY hYQ hYlt hnQ
    hnY (Nat.lt_succ_of_le hnsS) hcS
  have hSQ' : ∃ i, (Fin.succEmb r).trans R' i = S := ⟨iS, Fin.ext hiS⟩
  have hsum : S.val + 1 - m * ω.period.toNat = ω.width + 1 := by
    show (R 0).val + 1 - m * ω.period.toNat = ω.width + 1
    omega
  have han : m * ω.period.toNat ≤ ns := by
    have h6 : ((m * ω.period.toNat : ℕ) : ℤ) ≤ (ns : ℤ) := by push_cast; rw [hpp, hns]; omega
    exact_mod_cast h6
  exact slot_col_of_flags c hδ ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B hAB
    ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B' hAB' S nF (a := m * ω.period.toNat)
    (by show m * ω.period.toNat ≤ (R 0).val; omega) han hnsS (by change ns ≠ 0; omega) hQY hYQ hYlt hnY hSQ' hcA hcS
    (by intro k hk; rw [hsum] at hk; exact hraw k (by omega)) hχ

/-- **The column coefficient of the long probe is a constant of the protected spectator.** -/
theorem slot_col_protected {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hc : ω.case = .b ∨ ω.case = .d)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    (hper : ω.period ≤ (c.top : ℤ)) {I : Type*} [Fintype I] (index : I → ℕ+)
    (hindex : ∀ i, c.top < index i) (weight : I → OtherField c.top) {m M n r d : ℕ} (hm : 0 < m)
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
    (hy : protectedResidueSpectator c index hindex weight
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    protectedResidueSpectator c index hindex weight (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)) ns) = 0 := by
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hDer := protected_spectator_isDer c index hindex weight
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
  · exact protected_spectator_low_letter c index hindex weight (by
      have : (ω.width : ℤ) < c.top := lt_of_lt_of_le hwp hper
      have h2 : k ≤ ω.width := hk
      omega)
  · change protectedResidueSpectator c index hindex weight
      (Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1))) (R 0).val) = 0
    rw [hmon, hratio]
    exact protected_residue_monic_coarse_fixed c hωc hper ⟨m, hm⟩ P.topVar hMtop index hindex
      weight hy

end Rational

end SkewRestorationBash
