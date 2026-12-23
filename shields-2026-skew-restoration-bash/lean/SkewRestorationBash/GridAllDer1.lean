/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridAllDer0

/-!
# The grid unknowns with the row-slot input stated at the positions the probe does not retain

`Rational.grid_unknowns_general_der₀` asks every extra row of the profile to sit at a row slot.  An
extra row at a residue that is not a slot sits where the probe retains a row as well, and the
product of the probe with the raw series is zero there.  So only the extra rows at positions where
the probe retains no row need to be slots, which is the form here.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial
  Finset

namespace Rational

open PeriodicModule

/-- **The grid unknowns of a profile, every attachment, any width; the probes on a board of size
`d₀ + 1`.** -/
theorem grid_unknowns_general_der₁ {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp2 : 2 ≤ ω.period)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (hper : ω.period ≤ (c.top : ℤ))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ)
    {D d d₀ : ℕ} {I1 C1 J1 D1 : Type*} [Fintype I1] [Fintype C1] [Fintype J1] [Fintype D1]
    [DecidableEq I1] [DecidableEq C1] [DecidableEq J1] [DecidableEq D1]
    (rows : I1 ↪ Fin (D + 1)) (cols : C1 ↪ Fin (D + 1)) (B : Matrix C1 I1 (OtherField c.top))
    (hAB : (Shields.toeplitzLower (residuePhysicalLetters c) (D + 1)).submatrix rows cols * B = 1)
    (rows' : J1 ↪ Fin (d + 1)) (cols' : D1 ↪ Fin (d + 1)) (B' : Matrix D1 J1 (OtherField c.top))
    (hAB' : (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)).submatrix rows' cols' = 1)
    (hdD : d ≤ D) (hr1 : ∀ j, ∃ i, (rows i).val = (rows' j).val)
    (hc2 : ∀ i, (cols i).val ≤ d → ∃ j, (cols' j).val = (cols i).val)
    (hzero' : 0 ∉ Set.range cols')
    {p : ℕ} (hpp : (p : ℤ) = ω.period) {I C : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hdM : d + 1 = M * p) (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p)
    (hA : Invertible' I C (residuePhysicalLetters c))
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols' → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows' r).val = j * p + i)
    {r₀ : ℕ} (Q : CornerGluing.Profile r₀) (hQ : ∃ v, Q.cells = translate v (nativeRowProbe ω M))
    (hdd₀ : M * p ≤ d₀ + 1) (R₀ C₀ : Fin (r₀ + 1) ↪ Fin (d₀ + 1)) (hR₀ : ∀ i, ((R₀ i).val : ℤ) = Q.xi i)
    (hC₀ : ∀ i, ((C₀ i).val : ℤ) = Q.zeta i)
    (rows₀ cols₀ : Fin r₀ ↪ Fin (d₀ + 1)) (hrows₀ : rows₀ = (Fin.succEmb r₀).trans R₀)
    (hcols₀ : cols₀ = Fin.castSuccEmb.trans C₀) (B₀ : Matrix (Fin r₀) (Fin r₀) (OtherField c.top))
    (hAB₀ : (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)).submatrix rows₀ cols₀ * B₀ = 1)
    (hcol₀ : ∀ k : Fin (d₀ + 1), k ∈ Set.range cols₀ → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow₀ : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows₀ r).val = j * p + i)
    (hlow : ∀ r, r < p → δ (columnCoefficients
      (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
        (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)) (Pi.single 0 1)) r) = 0)
    (hlowprod : ∀ r, r < p → δ
      (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₀ cols₀ B₀)
        (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)) (Pi.single 0 1))) r) = 0)
    (hext : ∀ j r, (j, r) ∈ extraRows p M I rows' → ∀ m, 1 ≤ m → m ≤ j →
      ¬ (∃ i, (rows₀ i).val = m * p + r) →
      (((r : ℤ) = s ∧ (ω.case = .a ∨ ω.case = .c)) ∨ ((r : ℤ) = t ∧ (ω.case = .b ∨ ω.case = .c))))
    (hcabs : ∀ j r, (j, r) ∈ absentColumns p M C cols' → ∀ m, 1 ≤ m → m ≤ j →
      (((r : ℤ) = t ∧ (ω.case = .a ∨ ω.case = .d)) ∨
        ((r : ℤ) = s ∧ (ω.case = .b ∨ ω.case = .d)) ∨
        ((r : ℤ) ∉ holesA ω.case s t ∧
          Yw ω.E (natPos ω.period (M : ℤ) ((m * ω.period.toNat + r : ℕ) : ℤ)) = 0)))
    (hshort : ∀ m, 1 ≤ m → m < M → ∃ (n : ℕ) (P : CornerGluing.Profile n)
      (R C : Fin (n + 1) ↪ Fin (d₀ + 1)) (B : Matrix (Fin n) (Fin n) (OtherField c.top)),
      (∃ u, P.cells = translate u (nativeRowProbe ω m)) ∧
      (∀ i, ((R i).val : ℤ) = P.xi i) ∧ (∀ i, ((C i).val : ℤ) = P.zeta i) ∧
      (residuePhysicalRawMatrix c (d₀ + 1)).submatrix ((Fin.succEmb n).trans R)
        (Fin.castSuccEmb.trans C) * B = 1)
    (hy : ∀ (m : ℕ) (hm : 0 < m), m < M → δ
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0) :
    ∃ U : ℕ → OtherField c.top, U 0 = 1 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower (residuePhysicalLetters c) (D + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ Finset.range M, U k * shiftSeq (k * p) (columnCoefficients (creationColumn
          (embeddedNegativeInverse rows₀ cols₀ B₀) (Shields.toeplitzLower (residuePhysicalLetters c)
            (d₀ + 1)) (Pi.single 0 1))) n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hp0 : 0 < p := by
    have : (0 : ℤ) < ω.period := by omega
    exact_mod_cast hpp ▸ this
  have hptn : ω.period.toNat = p := by omega
  have hδ := der_isDer δ
  obtain ⟨hs0, hsw⟩ := phases_row_le hph
  obtain ⟨ht0, htw⟩ := phases_col_le hph
  have hzero₀ : 0 ∉ Set.range cols₀ := by
    rintro ⟨i, hi⟩
    subst hcols₀
    have h1 := hC₀ i.castSucc
    have h2 := Q.zeta_strictAnti (Fin.castSucc_lt_last i)
    have h3 := Q.zeta_nonneg (Fin.last r₀)
    have h4 : ((C₀ i.castSucc).val : ℤ) = 0 := by
      have : (C₀ i.castSucc).val = 0 := by simpa using congrArg Fin.val hi
      exact_mod_cast this
    omega
  have hcolc : ∀ j r, (j, r) ∈ absentColumns p M C cols' → ∀ m, 1 ≤ m → m ≤ j →
      δ (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₀ cols₀ B₀)
        (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)) (Pi.single 0 1))
        (m * p + r)) = 0 := by
    intro j r hjr m hm1 hmj
    have hmem : j < M ∧ r < p := by
      simp only [absentColumns, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
      exact ⟨hjr.1.1, hjr.1.2⟩
    have hmM : m < M := lt_of_le_of_lt hmj hmem.1
    have hlt : m * p + r < d₀ + 1 := by
      have : m * p + r < M * p := by nlinarith [hmem.2]
      omega
    have hnoc : (((r : ℤ) = t ∧ (ω.case = .a ∨ ω.case = .d)) ∨ ((r : ℤ) ∉ holesA ω.case s t ∧
        Yw ω.E (natPos ω.period (M : ℤ) ((m * ω.period.toNat + r : ℕ) : ℤ)) = 0)) →
        δ (columnCoefficients (creationColumn
          (embeddedNegativeInverse rows₀ cols₀ B₀)
          (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)) (Pi.single 0 1))
          (m * p + r)) = 0 := by
      intro habs
      have h := probe_no_column_at hω hph hp2 hM Q hQ cols₀
        (fun i => by subst hcols₀; exact hC₀ i.castSucc) hm1 hmM
        (by rw [hptn]; exact hmem.2) habs
      rw [hptn] at h
      have hz := creation_zero_off_columns (residuePhysicalLetters c) cols₀ rows₀ B₀ hlt
        (by have := Nat.mul_pos hm1 hp0; omega) h
      rw [hz]; exact hδ.zero
    rcases hcabs j r hjr m hm1 hmj with h | h | h
    · exact hnoc (Or.inl h)
    · -- the column slot of attachments (b), (d)
      obtain ⟨hrs, hbd⟩ := h
      obtain ⟨n, P, R, C', B1, hPc, hR, hC1, hAB1⟩ := hshort m hm1 hmM
      subst hrows₀ hcols₀
      have hns : ((m * p + r : ℕ) : ℤ) = (m : ℤ) * ω.period + s := by
        push_cast; rw [hpp, hrs]
      exact slot_col_der hω hph hp2 hbd c hper δ hsp hm1 hmM hs0 hsw P Q hPc hQ
        R C' R₀ C₀ hR hC1 hR₀ hC₀ B1 B₀ hAB1 hAB₀ (hy m hm1 hmM) hns
    · exact hnoc (Or.inr h)
  have hterm : ∀ j r, (j, r) ∈ extraRows p M I rows' → ∀ m, 1 ≤ m → m ≤ j →
      ¬ (∃ i, (rows₀ i).val = m * p + r) →
      δ (rawProdCoeff (residuePhysicalLetters c)
        (columnCoefficients (creationColumn (embeddedNegativeInverse rows₀ cols₀ B₀)
          (Shields.toeplitzLower (residuePhysicalLetters c) (d₀ + 1)) (Pi.single 0 1)))
        (m * p + r)) = 0 := by
    intro j r hjr m hm1 hmj hnorow
    have hjM : j < M := by
      simp only [extraRows, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
      exact hjr.1.1
    have hmM : m < M := lt_of_le_of_lt hmj hjM
    rcases hext j r hjr m hm1 hmj hnorow with ⟨hrs, hac⟩ | ⟨hrt, hbc⟩
    · obtain ⟨n, P, R, C', B1, hPc, hR, hC1, hAB1⟩ := hshort m hm1 hmM
      subst hrows₀ hcols₀
      rcases lt_or_eq_of_le hsw with hlt | heq
      · have hns : ((m * p + r : ℕ) : ℤ) = (m : ℤ) * ω.period + s := by
          push_cast; rw [hpp, hrs]
        exact slot_hterm_der hω hph hp2 hac c hper δ hsp hm1 hmM hs0 hlt P Q hPc
          hQ R C' R₀ C₀ hR hC1 hR₀ hC₀ B1 B₀ hAB1 hAB₀ (hy m hm1 hmM) hns
      · have hres := terminal_hterm_der hω hph hp2 hac heq c hper δ hsp hm1 hmM
          P Q hPc hQ R C' R₀ C₀ hR hC1 hR₀ hC₀ B1 B₀ hAB1 hAB₀ (hy m hm1 hmM)
        obtain ⟨hSP, -⟩ := native_probe_profile_words hω hm1 P hPc
        have htop : (span P.cells : ℤ) = P.xi 0 := by
          change (CornerGluing.span P.cells : ℤ) = _
          rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
        have hpos : (R 0).val = m * p + r := by
          have h3 : ((R 0).val : ℤ) = (m : ℤ) * p + r := by
            rw [hR 0, ← htop, hSP, hpp, ← heq, hrs]
          exact_mod_cast h3
        rw [← hpos]
        exact hres
    · -- the row slot at the column phase: the long probe retains the row
      exfalso
      apply hnorow
      have hmM' : (m : ℤ) < M := by exact_mod_cast hmM
      have hpos := hω.period_pos
      have hwp : ω.widthZ < ω.period := hω.2.2.1.2
      obtain ⟨hSQ, hwQ⟩ := native_probe_profile_words hω hM Q hQ
      have hk0 : (0 : ℤ) < ((m * p + r : ℕ) : ℤ) := by
        have : (0 : ℤ) < (m : ℤ) * ω.period := mul_pos (by exact_mod_cast hm1) hpos
        push_cast; rw [hpp, hrt]; omega
      have hkM : ((m * p + r : ℕ) : ℤ) < (M : ℤ) * ω.period + ω.widthZ := by
        have := mul_le_mul_of_nonneg_right (show ((m : ℤ) + 1) ≤ M by omega) hpos.le
        push_cast; rw [hpp, hrt]; nlinarith
      have hX : Xw (nativeRowProbe ω M) ((m * p + r : ℕ) : ℤ) = 1 := by
        have := probe_row_at_t hω hph hp2 hbc hM hm1 hmM
        have e : ((m * p + r : ℕ) : ℤ) = (m : ℤ) * ω.period + t := by push_cast; rw [hpp, hrt]
        rw [e]; exact this
      obtain ⟨i, hi⟩ := ((hwQ _ hk0 hkM).1).mpr hX
      refine ⟨i, ?_⟩
      subst hrows₀
      have hi' : Q.xi i.succ = ((m * p + r : ℕ) : ℤ) := hi
      have h1 := hR₀ i.succ
      rw [hi'] at h1
      exact_mod_cast h1
  subst hrows₀ hcols₀
  exact grid_unknowns_coarse_of_probe₀ hδ (residuePhysicalLetters c) rows cols B hAB rows' cols' B'
    hAB' hBA' hdD hr1 hc2 hzero' hp0 hM hdM hI hC hA hcol hrow hdd₀ _ _ B₀ hAB₀ hzero₀ hcol₀ hrow₀ hlow
    hlowprod hcolc hterm


end Rational

end SkewRestorationBash
