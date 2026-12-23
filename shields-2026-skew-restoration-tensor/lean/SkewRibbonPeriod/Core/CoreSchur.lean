-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreSchur.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreZeroFree
import SkewRibbonPeriod.CoreClass.Final

/-!
# The core diagram is the cell diagram of the residual core

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), with `lem:core-class`.

`coreDiagram_eq_residual`: for a connected skew diagram `S` with full beta diagram `D`, the
word-defined core `coreDiagram S` is a translate of the cell diagram of the profile of the residual
core of `D`.  `cellSchur_coreDiagram_eq` then transfers `lem:core-class`: Schur-equal connected
diagrams have Schur-equal cores.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative MarkedInnerFacts

theorem coreDiagram_eq_residual {n : ℕ} (P : SkewClassInflation.Profile n) (u : ℤ × ℤ) :
    ∃ v : ℤ × ℤ, coreDiagram (translate u (profileCells P)) =
      translate v (profileCells
        ((P.toBetaDiagram.residualCore (Gluing.Profile.toBetaDiagram_connected P)).toProfile
          (P.toBetaDiagram.residualCore_connected (Gluing.Profile.toBetaDiagram_connected P)))) := by
  set S := translate u (profileCells P) with hS
  have hSc : IsConnectedSkew S := isConnectedSkew_translate u (profileCells_connected P)
  set D := P.toBetaDiagram with hDdef
  have hD : D.Connected := Gluing.Profile.toBetaDiagram_connected P
  set C := D.residualCore hD with hC
  have hCc := D.residualCore_connected hD
  set Q := C.toProfile hCc with hQ
  have hQc : IsConnectedSkew (profileCells Q) := profileCells_connected Q
  have hX : IsConnectedSkew (coreDiagram S) := coreDiagram_isConnectedSkew hSc
  have hspS : span S = P.xi 0 := by
    rw [hS, span_translate]
    have := profileCells_span P
    exact_mod_cast this
  have hxiQ : Q.xi 0 = P.xi 0 := by
    have := congrFun (BetaDiagram.toProfile_xi C hCc) 0
    rw [hQ, this]
    have e1 : C.row 0 = D.row 0 := D.residualCore_top hD
    have e2 : C.col (Fin.last (D.residualOrder - 1)) = D.col (Fin.last n) :=
      D.residualCore_bottom hD
    rw [e1, e2]
    have : P.zeta (Fin.last n) = 0 := P.zeta_last
    simp only [hDdef, Gluing.Profile.toBetaDiagram] at *
    omega
  have hbot : D.col (Fin.last n) = 0 := P.zeta_last
  have hzQ : ∀ j, Q.zeta j = C.col (Fin.cast (by rfl) j) := by
    intro j
    have := congrFun (BetaDiagram.toProfile_zeta C hCc) j
    rw [hQ, this]
    have e2 : C.col (Fin.last (D.residualOrder - 1)) = D.col (Fin.last n) :=
      D.residualCore_bottom hD
    rw [e2, hbot]; simp
  have hxQ : ∀ i, Q.xi i = C.row (Fin.cast (by rfl) i) := by
    intro i
    have := congrFun (BetaDiagram.toProfile_xi C hCc) i
    rw [hQ, this]
    have e2 : C.col (Fin.last (D.residualOrder - 1)) = D.col (Fin.last n) :=
      D.residualCore_bottom hD
    rw [e2, hbot]; simp
  have memQA : ∀ k : ℤ, (∃ j, Q.zeta j = k) ↔ k ∈ D.colSet \ D.rowSet := by
    intro k
    rw [← BetaDiagram.residualCore_colSet D hD]
    constructor
    · rintro ⟨j, hj⟩
      rw [hzQ] at hj
      exact hj ▸ Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    · intro hk
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
      exact ⟨j, by rw [hzQ]; exact hj⟩
  have memQB : ∀ k : ℤ, (∃ i, Q.xi i = k) ↔ k ∈ D.rowSet \ D.colSet := by
    intro k
    rw [← BetaDiagram.residualCore_rowSet D hD]
    constructor
    · rintro ⟨j, hj⟩
      rw [hxQ] at hj
      exact hj ▸ Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    · intro hk
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
      exact ⟨j, by rw [hxQ]; exact hj⟩
  have memPA : ∀ k : ℤ, (∃ j, P.zeta j = k) ↔ k ∈ D.colSet := by
    intro k
    constructor
    · rintro ⟨j, hj⟩
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    · intro hk
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
      exact ⟨j, hj⟩
  have memPB : ∀ k : ℤ, (∃ i, P.xi i = k) ↔ k ∈ D.rowSet := by
    intro k
    constructor
    · rintro ⟨j, hj⟩
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    · intro hk
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
      exact ⟨j, hj⟩
  have hSA : ∀ k : ℕ, 1 ≤ k → k < P.xi 0 → wordA S (k : ℤ) = Profile.wordA P k := by
    intro k h1 h2
    rw [hS, wordA_translate (profileCells_connected P) u (by omega) (by
      rw [profileCells_span]; omega)]
    unfold wordA
    rw [Profile.minContent_profileCells, zero_add]
    exact Profile.bitA_profileCells P (by omega) (by omega)
  have hSB : ∀ k : ℕ, 1 ≤ k → k < P.xi 0 → wordB S (k : ℤ) = Profile.wordB P k := by
    intro k h1 h2
    rw [hS, wordB_translate (profileCells_connected P) u (by omega) (by
      rw [profileCells_span]; omega)]
    unfold wordB
    rw [Profile.minContent_profileCells, zero_add]
    exact Profile.bitB_profileCells P (by omega) (by omega)
  have hspQ : (span (profileCells Q) : ℤ) = P.xi 0 := by rw [profileCells_span]; exact hxiQ
  have hspX : span (coreDiagram S) = span (profileCells Q) := by
    have h1 := span_coreDiagram hSc
    have : (span (profileCells Q) : ℤ) = span S := by rw [hspQ]; exact_mod_cast hspS.symm
    have h2 : span (profileCells Q) = span S := by exact_mod_cast this
    rw [h1, h2]
  obtain ⟨v, hv⟩ := eq_translate_of_bits hQc hX hspX.symm
    (fun k hk1 hk2 => by
      have hk2' : (k : ℤ) < P.xi 0 := by
        have : (k : ℤ) < span (profileCells Q) := by exact_mod_cast hk2
        omega
      have e1 : bitA (profileCells Q) (minContent (profileCells Q) + k) = Profile.wordA Q k := by
        rw [Profile.minContent_profileCells, zero_add]
        exact Profile.bitA_profileCells Q (by omega) (by omega)
      have hwA : Profile.wordA Q k = coreA S k := by
        show _ = max (wordA S (k : ℤ) - wordB S (k : ℤ)) 0
        rw [hSA k hk1 (by omega), hSB k hk1 (by omega)]
        unfold Profile.wordA Profile.wordB
        simp only [memQA, memPA, memPB]
        by_cases a : (k : ℤ) ∈ D.colSet <;> by_cases b : (k : ℤ) ∈ D.rowSet <;> simp [a, b]
      have e2 : bitA (coreDiagram S) (minContent (coreDiagram S) + k) = coreA S k :=
        wordA_coreDiagram hSc hk1 (by have := span_coreDiagram hSc; omega)
      rw [e1, e2, hwA])
    (fun k hk1 hk2 => by
      have hk2' : (k : ℤ) < P.xi 0 := by
        have : (k : ℤ) < span (profileCells Q) := by exact_mod_cast hk2
        omega
      have e1 : bitB (profileCells Q) (minContent (profileCells Q) + k) = Profile.wordB Q k := by
        rw [Profile.minContent_profileCells, zero_add]
        exact Profile.bitB_profileCells Q (by omega) (by omega)
      have hwB : Profile.wordB Q k = coreB S k := by
        show _ = max (wordB S (k : ℤ) - wordA S (k : ℤ)) 0
        rw [hSA k hk1 (by omega), hSB k hk1 (by omega)]
        unfold Profile.wordA Profile.wordB
        simp only [memQB, memPA, memPB]
        by_cases a : (k : ℤ) ∈ D.colSet <;> by_cases b : (k : ℤ) ∈ D.rowSet <;> simp [a, b]
      have e2 : bitB (coreDiagram S) (minContent (coreDiagram S) + k) = coreB S k :=
        wordB_coreDiagram hSc hk1 (by have := span_coreDiagram hSc; omega)
      rw [e1, e2, hwB])
  exact ⟨v, hv⟩

/-- **`lem:core-class` on actual diagrams.**  Schur-equal connected skew diagrams have Schur-equal
zero-free cores. -/
theorem cellSchur_coreDiagram_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (h : cellSchur F = cellSchur H) :
    cellSchur (coreDiagram F) = cellSchur (coreDiagram H) := by
  obtain ⟨n, P, u, hu⟩ := exists_profile_cells hF
  obtain ⟨m, P', u', hu'⟩ := exists_profile_cells hH
  obtain ⟨v, hv⟩ := coreDiagram_eq_residual P u
  obtain ⟨v', hv'⟩ := coreDiagram_eq_residual P' u'
  have hSP : cellSchur F = P.toBetaDiagram.schur := by
    rw [hu, cellSchur_translate]
    unfold profileCells
    rw [SkewGluing.cellSchur_cells, gluingProfile_schur]
  have hSP' : cellSchur H = P'.toBetaDiagram.schur := by
    rw [hu', cellSchur_translate]
    unfold profileCells
    rw [SkewGluing.cellSchur_cells, gluingProfile_schur]
  obtain ⟨-, -, -, h4⟩ := core_class_actual P.toBetaDiagram P'.toBetaDiagram
    (Gluing.Profile.toBetaDiagram_connected P) (Gluing.Profile.toBetaDiagram_connected P')
    (by rw [← hSP, ← hSP']; exact h)
  rw [hu, hu', hv, hv', cellSchur_translate, cellSchur_translate]
  exact h4

end SkewRibbonPeriod
