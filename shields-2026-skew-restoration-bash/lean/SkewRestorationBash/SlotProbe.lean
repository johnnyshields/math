/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotCuts
import SkewRestorationBash.SlotFlagsAll

/-!
# The slot-row residual of the long native row probe

For a legal mark of attachment (a) of any width and any row phase `s < w`, the product of the raw
series with the creation column of the `M`-block row probe at the slot position `m p + s`,
`1 ≤ m < M`, is a constant of every derivation that kills the raw letters of index at most `w` and
the monic response of the `m`-block row probe.  This is the `hterm` input of the probe form of the
grid unknowns at a row slot below the terminal residue, with the native cuts of the probe as the
only cut input.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

namespace Rational

open PeriodicModule

/-- **The slot-row residual of the long row probe is a constant.** -/
theorem slot_hterm_of_probes {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) (hac : ω.case = .a ∨ ω.case = .c)
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {δ : OtherField c.top → OtherField c.top} (hδ : IsDer δ) {m M n r d : ℕ} (hm : 0 < m)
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
    (hraw : ∀ k, k ≤ ω.width → δ (residuePhysicalLetters c k) = 0)
    (hχ : δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B)
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1)))
      (R 0).val) = 0)
    {ns : ℕ} (hns : (ns : ℤ) = (m : ℤ) * ω.period + s) :
    δ (rawProdCoeff (residuePhysicalLetters c) (columnCoefficients (creationColumn
      (embeddedNegativeInverse ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B')
      (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)) (Pi.single 0 1))) ns) = 0 := by
  have hM0 : 0 < M := hm.trans hmM
  have hpos := hω.period_pos
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hpp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hwz : (ω.width : ℤ) = ω.widthZ := rfl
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
  -- the position of the slot row
  have hnsS : ns < (R 0).val := by
    have : (ns : ℤ) < ((R 0).val : ℤ) := by rw [hns, hS]; omega
    exact_mod_cast this
  let S : Fin (d + 1) := R 0
  let nF : Fin (d + 1) := ⟨ns, lt_trans hnsS (R 0).isLt⟩
  -- flag relations of the two probes
  obtain ⟨h1, h2, h3, h4⟩ := native_probe_flag_relations_ac hω hph hp hac hm hmM P Q hP hQ R C R' C'
    hR hC hR' hC'
  -- the cuts of the long probe
  obtain ⟨-, hcuts⟩ := native_row_probe_physical_cuts hω hp hM0
  have hcA : HasSquareCutBefore (fun i : Fin r => (R' i.succ).val)
      (fun i : Fin r => (C' i.castSucc).val) (m * ω.period.toNat) :=
    probe_cut_embedded Q hQ R' C' hR' hC' (hcuts.1 m hm hmM.le)
  have hcS : HasSquareCutBefore (fun i : Fin r => (R' i.succ).val)
      (fun i : Fin r => (C' i.castSucc).val) ((R 0).val + 1) := by
    rw [hSn]
    exact probe_cut_embedded Q hQ R' C' hR' hC' (hcuts.2 m hmM)
  -- translate the flag relations
  have hQY : ∀ i : Fin r, ((Fin.succEmb r).trans R' i).val < S.val →
      ∃ j : Fin n, (Fin.succEmb n).trans R j = (Fin.succEmb r).trans R' i := by
    intro i hi
    have : ((R' i.succ).val : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by
      rw [← hS]; exact_mod_cast hi
    exact h1 i this
  have hYQ : ∀ j : Fin n, ∃ i : Fin r,
      (Fin.castSuccEmb.trans C') i = (Fin.castSuccEmb.trans C) j := h2
  have hYlt : ∀ j : Fin n, ((Fin.castSuccEmb.trans C) j).val < S.val := by
    intro j
    have := h3 j
    rw [← hS] at this
    exact_mod_cast this
  -- the short probe retains the slot row
  have hn : nF ∈ Set.range ((Fin.succEmb n).trans R) := by
    have hk0 : (0 : ℤ) < (ns : ℤ) := by
      rw [hns]; have := mul_pos (show (0 : ℤ) < m by exact_mod_cast hm) hpos; omega
    have hkK : (ns : ℤ) < (m : ℤ) * ω.period + ω.widthZ := by rw [hns]; omega
    have hX1 : Xw (nativeRowProbe ω m) (ns : ℤ) = 1 := by
      have := probe_slot_x_ac hω hph hp hac hm (j := (m : ℤ)) (by positivity) le_rfl
      rw [← hns] at this
      rw [this]; simp
    obtain ⟨j, hj⟩ := ((hwP _ hk0 hkK).1).mpr hX1
    refine ⟨j, Fin.ext ?_⟩
    have hj' : P.xi j.succ = (ns : ℤ) := hj
    have h5 := hR j.succ
    rw [hj'] at h5
    exact_mod_cast h5
  have hnQ : nF ∉ Set.range ((Fin.succEmb r).trans R') := by
    rintro ⟨i, hi⟩
    apply h4 i
    have : ((R' i.succ).val : ℤ) = ns := by
      have := congrArg Fin.val hi
      exact_mod_cast this
    rw [this, hns]
  obtain ⟨iS, hiS⟩ := pivot_row_of_count ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C)
    ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') (S := S.val) (n := nF) hQY hYQ hn hnQ
    hcS hYlt
  have hSQ : ∃ i, (Fin.succEmb r).trans R' i = S := ⟨iS, Fin.ext hiS⟩
  -- assemble
  have hsum : S.val + 1 - m * ω.period.toNat = ω.width + 1 := by omega
  exact slot_hterm_of_flags c hδ ((Fin.succEmb n).trans R) (Fin.castSuccEmb.trans C) B hAB
    ((Fin.succEmb r).trans R') (Fin.castSuccEmb.trans C') B' hAB' S nF (a := m * ω.period.toNat)
    (by omega) (by change m * ω.period.toNat ≤ ns; have : (ns : ℤ) = (m : ℤ) * ω.period + s := hns
                   have h6 : ((m * ω.period.toNat : ℕ) : ℤ) ≤ (ns : ℤ) := by push_cast; rw [hpp, this]; omega
                   exact_mod_cast h6)
    hnsS.le hQY hYQ hYlt hn hSQ hcA hcS
    (by intro k hk; rw [hsum] at hk; exact hraw k (by omega)) hχ

end Rational

end SkewRestorationBash
