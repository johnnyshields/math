/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ProbeInverseExists
import SkewRestorationBash.GridAllDer0Witness

/-!
# Non-vacuity of the grid unknowns on a mark with a nonempty probe

`Rational.grid_unknowns_general_der₀` is applied with every hypothesis supplied to the legal mark
`ωH` with inner `E = {(0,1), (1,0), (1,1)}`, lower copy `{(1,0)}`, displacement `(-1,1)` and
attachment (c): period `p = 2`, width one, phases `(s, t) = (1, 0)`, and `M = 2`.  The long probe is
the 2-block row probe, whose profile has top `5`, proper rows `4, 2` and proper columns `4, 2`; its
inverse block `B₀` is the nonsingular inverse of the proper Toeplitz block
(`exists_probe_inverse`).  The grid is the truncation of the probe at `M p = 4`: one row and one
column at position `2`, inverse `[1]`.  The short probe (`m = 1`) has profile with top `3`, rows
`2`, columns `2`.  The derivation is zero and the residue sets are `I = C = ∅`.

What this does not cover: `I` and `C` are empty (the probe's proper rows sit at multiples of `p`,
which `hrow₀` cannot read as residues in `I`), so `hA` is trivial; the derivation is zero, so
`hlow`, `hlowprod` and `hy` are trivial.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

namespace GridWitnessHook

open Rational PeriodicModule

private def ωH : MarkedInner where
  E := {(0, 1), (1, 0), (1, 1)}
  W := {(1, 0)}
  v := (-1, 1)
  case := .c

private theorem hωH : ωH.IsLegal := by decide +kernel

private theorem hphH : ωH.HasPhases 1 0 := by
  obtain ⟨s, t, h⟩ := hωH.exists_hasPhases
  have hw : ωH.widthZ = 1 := by decide
  rcases h with ⟨h1, -⟩ | ⟨-, h1, h2, h3, h4, h5, h6⟩
  · exact absurd h1 (by decide)
  · have hs : s = 1 := by omega
    have ht : t = 0 := by omega
    subst hs ht
    exact Or.inr ⟨by decide, h1, h2, h3, h4, h5, h6⟩

/-- The profile of the 2-block probe: rows `1, 2, 2`, overlaps `0, 0`. -/
private def Q2 : CornerGluing.Profile 2 where
  r := ![1, 2, 2]
  g := ![0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the 1-block probe: rows `1, 2`, overlap `0`. -/
private def Q1 : CornerGluing.Profile 1 where
  r := ![1, 2]
  g := ![0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

private def R2 : Fin 3 ↪ Fin 6 := ⟨![5, 4, 2], by decide⟩
private def C2 : Fin 3 ↪ Fin 6 := ⟨![4, 2, 0], by decide⟩
private def R1 : Fin 2 ↪ Fin 6 := ⟨![3, 2], by decide⟩
private def C1 : Fin 2 ↪ Fin 6 := ⟨![2, 0], by decide⟩
private def pt : Fin 1 ↪ Fin 4 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem pt_val (i : Fin 1) : (pt i).val = 2 := rfl

private theorem Q2_cells : Q2.cells = translate (1, 2) (nativeRowProbe ωH 2) := by decide +kernel
private theorem Q1_cells : Q1.cells = translate (0, 1) (nativeRowProbe ωH 1) := by decide +kernel
private theorem Q2_xi : ∀ i, ((R2 i).val : ℤ) = Q2.xi i := by decide +kernel
private theorem Q2_zeta : ∀ i, ((C2 i).val : ℤ) = Q2.zeta i := by decide +kernel
private theorem Q1_xi : ∀ i, ((R1 i).val : ℤ) = Q1.xi i := by decide +kernel
private theorem Q1_zeta : ∀ i, ((C1 i).val : ℤ) = Q1.zeta i := by decide +kernel

private theorem hYH : IsConnectedSkew (nativeRowProbe ωH 2) :=
  hωH.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))

private theorem span_YH : CornerGluing.span (nativeRowProbe ωH 2) = 5 := by decide +kernel

theorem nonempty_probe_witness : True := by
  obtain ⟨c⟩ := exists_selectedCoordinate hYH
  have hper : ωH.period ≤ (c.top : ℤ) := by
    have := c.span_eq
    rw [span_YH] at this
    have h2 : ωH.period = 2 := by decide
    have h5 : ((c.top : ℕ) : ℤ) = 5 := by exact_mod_cast this
    rw [h2]
    change (2 : ℤ) ≤ ((c.top : ℕ) : ℤ)
    omega
  have hsp : SpectatorLow c ωH.period
      (0 : Derivation ℚ (OtherField c.top) (OtherField c.top)) :=
    ⟨fun k _ => by simp, fun f _ => by simp⟩
  obtain ⟨B₀, hB₀⟩ := exists_probe_inverse hωH c hper (m := 2) (by norm_num) Q2
    ⟨(1, 2), Q2_cells⟩ R2 C2 Q2_xi Q2_zeta
  obtain ⟨B₁, hB₁⟩ := exists_probe_inverse hωH c hper (m := 1) (by norm_num) Q1
    ⟨(0, 1), Q1_cells⟩ R1 C1 Q1_xi Q1_zeta
  have hbase : ∀ n, (Shields.toeplitzLower (residuePhysicalLetters c) n) = residuePhysicalRawMatrix c n :=
    fun n => rfl
  have hone : (Shields.toeplitzLower (residuePhysicalLetters c) (3 + 1)).submatrix pt pt *
      (1 : Matrix (Fin 1) (Fin 1) (OtherField c.top)) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [pt_val, Shields.toeplitzLower_apply]
    exact residuePhysicalLetters_zero c
  have hone2 : (1 : Matrix (Fin 1) (Fin 1) (OtherField c.top)) *
      (Shields.toeplitzLower (residuePhysicalLetters c) (3 + 1)).submatrix pt pt = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [pt_val, Shields.toeplitzLower_apply]
    exact residuePhysicalLetters_zero c
  have := grid_unknowns_general_der₀ (ω := ωH) hωH (s := 1) (t := 0) hphH (by decide)
    (Y := nativeRowProbe ωH 2) (hY := hYH) c hper 0 hsp
    (D := 3) (d := 3) (d₀ := 5) (I1 := Fin 1) (C1 := Fin 1) (J1 := Fin 1) (D1 := Fin 1)
    pt pt 1 hone pt pt 1 hone hone2
    (p := 2) (I := ∅) (C := ∅) (M := 2) (hM := by decide)
    (Q := Q2) (R₀ := R2) (C₀ := C2)
    (rows₀ := (Fin.succEmb 2).trans R2) (cols₀ := Fin.castSuccEmb.trans C2) (B₀ := B₀)
    (hdD := le_rfl) (hr1 := fun j => ⟨j, rfl⟩) (hc2 := fun i _ => ⟨i, rfl⟩)
    (hzero' := by
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp [pt_val] at this)
    (hpp := by decide) (hdM := by decide)
    (hI := fun i hi => absurd hi (by simp)) (hC := fun c hc => absurd hc (by simp))
    (hA := fun b => ⟨fun _ => 0, ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩,
      fun y hy => funext fun c => hy.1 c (by simp)⟩)
    (hcol := by
      rintro k ⟨i, rfl⟩ _
      left
      simp [pt_val])
    (hrow := fun j _ i hi => absurd hi (by simp))
    (hQ := ⟨(1, 2), Q2_cells⟩) (hdd₀ := by decide)
    (hR₀ := Q2_xi) (hC₀ := Q2_zeta)
    (hrows₀ := rfl) (hcols₀ := rfl)
    (hAB₀ := hB₀)
    (hcol₀ := by
      rintro k ⟨i, rfl⟩ hk
      left
      fin_cases i
      · simp [C2] at hk
      · simp [C2])
    (hrow₀ := fun j _ i hi => absurd hi (by simp))
    (hlow := fun r _ => by simp) (hlowprod := fun r _ => by simp)
    (hext := by
      intro j r hjr
      right
      refine ⟨?_, Or.inr rfl⟩
      simp only [extraRows, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
      obtain ⟨⟨hj, hr⟩, ⟨i, hi⟩, -⟩ := hjr
      simp [pt_val] at hi
      omega)
    (hcabs := by
      intro j r hjr
      exfalso
      simp only [absentColumns, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
      obtain ⟨⟨hj, hr⟩, hne, hnc, hres⟩ := hjr
      have hr0 : r = 0 := by
        rcases hres with h | h
        · exact h
        · simp at h
      apply hnc
      refine ⟨0, ?_⟩
      rw [pt_val]
      omega)
    (hshort := by
      intro m hm hm2
      have h1 : m = 1 := by omega
      subst h1
      exact ⟨1, Q1, R1, C1, B₁, ⟨(0, 1), Q1_cells⟩, Q1_xi, Q1_zeta, hB₁⟩)
    (hy := fun m hm _ => by simp)
  trivial

end GridWitnessHook

end SkewRestorationBash
