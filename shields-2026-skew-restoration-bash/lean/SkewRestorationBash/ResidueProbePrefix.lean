/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LivePoleInventory
import SkewRestorationBash.ResidueProbeMonic
import SkewRestorationBash.NativeProbeFlags

/-!
# Prefix equality for actual shortened row probes

The truncated difference is supported in the smaller literal columns and
annihilated on its literal rows. The smaller full proper inverse suffices;
no equality of the two whole functions or their unspecialized coframes is used.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

section

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "Mat" => Matrix (Fin (d + 1)) (Fin (d + 1)) K
local notation "Vec" => Fin (d + 1) → K

private theorem creation_exterior_response {I C : Type*} [Fintype I] [Fintype C]
    (H : Mat) (rows : I ↪ Fin (d + 1)) (cols : C ↪ Fin (d + 1)) (B : Matrix C I K)
    (k : Fin (d + 1)) (hk : k ∉ Set.range cols) :
    creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1) k =
      (Pi.single (0 : Fin (d + 1)) (1 : K) : Vec) k := by
  have h (j : Fin (d + 1)) : embeddedNegativeInverse rows cols B k j = 0 :=
    embedded_entry_zero rows cols B k j (Or.inl hk)
  simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct, h, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- A full prefix row probe can be used in place of its longer continuation
through the shorter true top. The hypotheses concern the two literal flag
lists and their actual inverses over the same field. -/
theorem creation_prefix_eq_of_literal_flags
    {I C J D : Type*} [Fintype I] [Fintype C] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq C] [DecidableEq J]
    (raw : ℕ → K) (rows : I ↪ Fin (d + 1)) (cols : C ↪ Fin (d + 1))
    (rows' : J ↪ Fin (d + 1)) (cols' : D ↪ Fin (d + 1))
    (B : Matrix C I K) (B' : Matrix D J K) (L : ℕ)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    (hAB' : (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' * B' = 1)
    (hrows : Set.range rows ⊆ Set.range rows')
    (hrowL : ∀ i, (rows i).val ≤ L)
    (hcols : ∀ k : Fin (d + 1), k.val ≤ L → (k ∈ Set.range cols ↔ k ∈ Set.range cols')) :
    let H := Shields.toeplitzLower raw (d + 1)
    let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
    let g' := creationColumn (embeddedNegativeInverse rows' cols' B') H (Pi.single 0 1)
    ∀ k : Fin (d + 1), k.val ≤ L → g k = g' k := by
  classical
  let H : Mat := Shields.toeplitzLower raw (d + 1)
  let g : Vec := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
  let g' : Vec := creationColumn (embeddedNegativeInverse rows' cols' B') H (Pi.single 0 1)
  let u : Vec := fun k => if k.val ≤ L then g k - g' k else 0
  have hu (k : Fin (d + 1)) (hk : k ∉ Set.range cols) : u k = 0 := by
    by_cases h : k.val ≤ L
    · have hk' : k ∉ Set.range cols' := fun h' => hk ((hcols k h).mpr h')
      change (if k.val ≤ L then g k - g' k else 0) = 0
      rw [ite_eq_left h]
      have hshort : g k = (Pi.single (0 : Fin (d + 1)) 1 : Vec) k :=
        creation_exterior_response H rows cols B k hk
      have hlong : g' k = (Pi.single (0 : Fin (d + 1)) 1 : Vec) k :=
        creation_exterior_response H rows' cols' B' k hk'
      rw [hshort, hlong, sub_self]
    · exact ite_eq_right h
  have hgr : (H *ᵥ g) ∘ rows = 0 := creation_column_on_retained_rows rows cols H B _ hAB
  have hgr' : (H *ᵥ g') ∘ rows' = 0 := creation_column_on_retained_rows rows' cols' H B' _ hAB'
  have hrow (i : I) : (H *ᵥ u) (rows i) = 0 := by
    have hcut : (H *ᵥ u) (rows i) = (H *ᵥ (g - g')) (rows i) := by
      change (∑ j, H (rows i) j * u j) = ∑ j, H (rows i) j * (g j - g' j)
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val ≤ L
      · simp only [u, ite_eq_left h]
      · have hh : H (rows i) j = 0 := by
          change Shields.toeplitzLower raw (d + 1) (rows i) j = 0
          have hle := hrowL i
          rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]
        rw [hh, zero_mul, zero_mul]
    obtain ⟨j, hj⟩ := hrows ⟨i, rfl⟩
    rw [hcut, Matrix.mulVec_sub, Pi.sub_apply]
    have hg₁ : (H *ᵥ g) (rows i) = 0 := congrFun hgr i
    have hg₂ : (H *ᵥ g') (rows i) = 0 := hj ▸ congrFun hgr' j
    rw [hg₁, hg₂, sub_zero]
  have hret : H.submatrix rows cols *ᵥ (u ∘ cols) = 0 := by
    funext i
    change (∑ j : C, H (rows i) (cols j) * u (cols j)) = 0
    calc
      _ = ∑ j ∈ (Finset.univ : Finset C).image cols, H (rows i) j * u j :=
        (Finset.sum_image cols.injective.injOn).symm
      _ = (H *ᵥ u) (rows i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        rw [hu j (fun ⟨l, hl⟩ => hj (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)),
          mul_zero]
      _ = 0 := hrow i
  have huc : u ∘ cols = 0 := by
    have hh := congrArg (B *ᵥ ·) hret
    rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  change ∀ k : Fin (d + 1), k.val ≤ L → g k = g' k
  intro k hk
  have hu0 : u k = 0 := by
    by_cases hc : k ∈ Set.range cols
    · obtain ⟨j, rfl⟩ := hc
      exact congrFun huc j
    · exact hu k hc
  change (if k.val ≤ L then g k - g' k else 0) = 0 at hu0
  rw [ite_eq_left hk] at hu0
  exact sub_eq_zero.mp hu0

/-- Prefix equality reads the same terminal convolution from the short solve
and its prolonged reference. The square window includes its true last row. -/
theorem creation_prefix_convolution_eq (raw : ℕ → K) (g g' : Vec) {L : ℕ} (hL : L ≤ d)
    (h : ∀ k : Fin (d + 1), k.val ≤ L → g k = g' k) :
    Shields.convCoeff raw (columnCoefficients g) L =
      Shields.convCoeff raw (columnCoefficients g') L := by
  unfold Shields.convCoeff
  apply Finset.sum_congr rfl
  intro i hi
  have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hiD : i < d + 1 := Nat.lt_succ_iff.mpr (hiL.trans hL)
  let j : Fin (d + 1) := ⟨i, hiD⟩
  simp only [columnCoefficients, dite_eq_left hiD]
  exact congrArg (raw (L - i) * ·) (h j hiL)

end

open SkewGluing

private theorem native_probe_original_strict_words {ω : MarkedInner} (hω : ω.IsLegal)
    {m n : ℕ} (hm : 0 < m) (P : CornerGluing.Profile n)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m)) :
    let K := (m : ℤ) * ω.period + ω.widthZ
    (span P.cells : ℤ) = K ∧
    ∀ k : ℤ, 0 < k → k < K →
      (k ∈ Set.range (fun i : Fin n => P.xi i.succ) ↔ Xw (nativeRowProbe ω m) k = 1) ∧
      (k ∈ Set.range (fun i : Fin n => P.zeta i.castSucc) ↔ Yw (nativeRowProbe ω m) k = 1) := by
  let D := rowCells 0 (m : ℤ)
  let F := nativeRowProbe ω m
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by exact_mod_cast hm)
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hs : span D = m := by dsimp [D]; rw [span_rowCells, sub_zero, Int.toNat_natCast]
  have hFs : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    change (span (ω.compose D) : ℤ) = _
    exact (MarkedInner.span_compose hD hω).trans (by rw [hs]; rfl)
  obtain ⟨u, hu⟩ := hP
  change P.cells = translate u F at hu
  have hS : (span P.cells : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hu, span_translate, hFs]
  refine ⟨hS, fun k hk hK => ?_⟩
  have hh := original_profile_proper_flag_words P hk (by rwa [hS])
  have ht : k < (span F : ℤ) := by rwa [hFs]
  have hT : k < (span (translate u F) : ℤ) := by rwa [span_translate]
  have hw : Xw (translate u F) k = Xw F k ∧ Yw (translate u F) k = Yw F k := by
    rw [Xw_of_mem (by omega) hT, Xw_of_mem (by omega) ht,
      Yw_of_mem (by omega) hT, Yw_of_mem (by omega) ht,
      wordB_translate hF u (by omega) ht, wordA_translate hF u (by omega) ht]
    exact ⟨rfl, rfl⟩
  simpa only [hu, hw.1, hw.2] using hh

private theorem profile_proper_beta_range {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
      (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
  have ht : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hx := P.xi_strictAnti (Fin.succ_pos i)
  rw [← ht] at hx
  have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hy
  exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩

/-- For two actual row probes, the shorter proper row list is contained in
the longer one. The shorter proper column list is exactly the part of the
longer proper column list through the shorter true top. -/
theorem native_row_probe_profiles_prefix_ranges {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {m M n r : ℕ} (hm : 0 < m) (hmM : m < M)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M)) :
    let L := (m : ℤ) * ω.period + ω.widthZ
    Set.range (fun i : Fin n => P.xi i.succ) ⊆ Set.range (fun i : Fin r => Q.xi i.succ) ∧
    ∀ k : ℤ, k ≤ L →
      (k ∈ Set.range (fun i : Fin n => P.zeta i.castSucc) ↔
        k ∈ Set.range (fun i : Fin r => Q.zeta i.castSucc)) := by
  let L := (m : ℤ) * ω.period + ω.widthZ
  let A := (M : ℤ) * ω.period + ω.widthZ
  have hM : 0 < M := hm.trans hmM
  have hL : L < A := by
    have h := mul_lt_mul_of_pos_right (by exact_mod_cast hmM : (m : ℤ) < (M : ℤ)) hω.period_pos
    dsimp [L, A]
    linarith only [h]
  obtain ⟨hS, hshort⟩ := native_probe_original_strict_words hω hm P hP
  obtain ⟨hA, hlong⟩ := native_probe_original_strict_words hω hM Q hQ
  obtain ⟨hpre, _, hend⟩ := native_row_probe_prefix_words hω ha hw hp hm hmM
  constructor
  · rintro k ⟨i, rfl⟩
    let k := P.xi i.succ
    have hh := (profile_proper_beta_range P i).1
    rw [hS] at hh
    have h₁ := (hshort k hh.1 hh.2).1.mp ⟨i, rfl⟩
    exact (hlong k hh.1 (hh.2.trans hL)).1.mpr ((hpre k hh.1 hh.2).1.symm.trans h₁)
  · intro k hk
    by_cases h₀ : 0 < k
    · by_cases hlt : k < L
      · rw [(hshort k h₀ hlt).2, (hlong k h₀ (hlt.trans hL)).2,
          (hpre k h₀ hlt).2]
      · have he : k = L := by omega
        rw [(hlong k h₀ (hk.trans_lt hL)).2, he, hend]
        constructor
        · rintro ⟨i, hi⟩
          change P.zeta i.castSucc = L at hi
          have hh := (profile_proper_beta_range P i).2.2
          rw [hS, hi] at hh
          omega
        · intro hh
          omega
    · constructor
      · rintro ⟨i, hi⟩
        change P.zeta i.castSucc = k at hi
        have hh := (profile_proper_beta_range P i).2.1
        omega
      · rintro ⟨i, hi⟩
        change Q.zeta i.castSucc = k at hi
        have hh := (profile_proper_beta_range Q i).2.1
        omega

open SkewCornerDescent.Matrix MvPolynomial

private theorem cast_physical_range {I : Type*} {d : ℕ}
    (e : I ↪ Fin (d + 1)) (f : I → ℤ)
    (h : ∀ i, ((e i).val : ℤ) = f i) (k : Fin (d + 1)) :
    k ∈ Set.range e ↔ (k.val : ℤ) ∈ Set.range f := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, (h j).symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Fin.ext (by exact_mod_cast (h j).trans hj)⟩

/-- The prolonged actual probe's convolution at the shorter true terminal
is the same-residue monic quotient of that actual short row probe. Both
inverse solves use the original full proper lists in a common ambient
window. -/
theorem residue_long_probe_at_short_top {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hw : ω.widthZ ≤ 1) (hp : 2 ≤ ω.period)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {m M n r d : ℕ} (hm : 0 < m) (hmM : m < M)
    (P : CornerGluing.Profile n) (Q : CornerGluing.Profile r)
    (hP : ∃ u, P.cells = translate u (nativeRowProbe ω m))
    (hQ : ∃ u, Q.cells = translate u (nativeRowProbe ω M))
    (R C : Fin (n + 1) ↪ Fin (d + 1)) (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR : ∀ i, ((R i).val : ℤ) = P.xi i) (hC : ∀ i, ((C i).val : ℤ) = P.zeta i)
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i)
    (B : Matrix (Fin n) (Fin n) (OtherField c.top))
    (B' : Matrix (Fin r) (Fin r) (OtherField c.top))
    (hreg : c.residueMap (pderiv P.topVar P.schur) ≠ 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let rows := (Fin.succEmb n).trans R
    let cols := Fin.castSuccEmb.trans C
    let rows' := (Fin.succEmb r).trans R'
    let cols' := Fin.castSuccEmb.trans C'
    H.submatrix rows cols * B = 1 →
    B * H.submatrix rows cols = 1 →
    H.submatrix rows' cols' * B' = 1 →
    let g' := creationColumn (embeddedNegativeInverse rows' cols' B') H (Pi.single 0 1)
    Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g') (R 0).val =
      c.residueMap P.schur / c.residueMap (pderiv P.topVar P.schur) := by
  dsimp only
  intro hAB hBA hAB'
  let rows := (Fin.succEmb n).trans R
  let cols := Fin.castSuccEmb.trans C
  let rows' := (Fin.succEmb r).trans R'
  let cols' := Fin.castSuccEmb.trans C'
  let H := residuePhysicalRawMatrix c (d + 1)
  let g := creationColumn (embeddedNegativeInverse rows cols B) H (Pi.single 0 1)
  let g' := creationColumn (embeddedNegativeInverse rows' cols' B') H (Pi.single 0 1)
  obtain ⟨hRpart, hCpart⟩ := native_row_probe_profiles_prefix_ranges hω ha hw hp hm hmM P Q hP hQ
  have htop : ((R 0).val : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    have h := (native_probe_original_strict_words hω hm P hP).1
    change (CornerGluing.span P.cells : ℤ) = _ at h
    rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe] at h
    exact (hR 0).trans h
  have hrows : Set.range rows ⊆ Set.range rows' := by
    intro k hk
    apply (cast_physical_range rows' (fun i => Q.xi i.succ) (fun i => hR' i.succ) k).mpr
    exact hRpart ((cast_physical_range rows (fun i => P.xi i.succ) (fun i => hR i.succ) k).mp hk)
  have hrowL (i : Fin n) : (rows i).val ≤ (R 0).val := by
    have h : ((rows i).val : ℤ) ≤ ((R 0).val : ℤ) := by
      change ((R i.succ).val : ℤ) ≤ _
      rw [hR, hR]
      exact P.xi_strictAnti.antitone (Fin.zero_le _)
    exact_mod_cast h
  have hcols (k : Fin (d + 1)) (hk : k.val ≤ (R 0).val) :
      k ∈ Set.range cols ↔ k ∈ Set.range cols' := by
    have hk' : (k.val : ℤ) ≤ ((R 0).val : ℤ) := by exact_mod_cast hk
    rw [htop] at hk'
    exact (cast_physical_range cols (fun i => P.zeta i.castSucc) (fun i => hC i.castSucc) k).trans
      ((hCpart _ hk').trans
        (cast_physical_range cols' (fun i => Q.zeta i.castSucc) (fun i => hC' i.castSucc) k).symm)
  have hpre := creation_prefix_eq_of_literal_flags (residuePhysicalLetters c)
    rows cols rows' cols' B B' (R 0).val hAB hBA hAB' hrows hrowL hcols
  have he := creation_prefix_convolution_eq (residuePhysicalLetters c) g g'
    (Nat.lt_succ_iff.mp (R 0).isLt) hpre
  change Shields.convCoeff (residuePhysicalLetters c) (columnCoefficients g') (R 0).val = _
  rw [← he]
  exact residue_probe_convolution_is_monic c P R C hR hC B hAB hreg

end SkewRestorationBash
