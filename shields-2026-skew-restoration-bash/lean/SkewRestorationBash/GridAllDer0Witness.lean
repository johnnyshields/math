/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LongProbeBoard

/-!
# Non-vacuity of the grid unknowns: every hypothesis discharged

The theorem `Rational.grid_unknowns_general_der₀` is applied below, with every hypothesis supplied,
to the legal mark `rowInnerThree` (inner `(3)`, period `p = 2`, width one, attachment (a), phases
`(s, t) = (1, 0)`) with `M = 2`.  The long probe is the row `(5)`, so its profile has no proper rows
and its inverse data is the empty matrix; the short probe (`m = 1`) is the row `(3)`.  The selected
coordinate is that of the connected diagram `nativeRowProbe rowInnerThree 2`, the derivation is
zero, and the grid board is `d + 1 = M p = 4` with the probes on a board of size `d₀ + 1 = 6`.

What this does not cover: the grid data (`rows`, `cols`, `rows'`, `cols'`, the Toeplitz inverses
`B`, `B'`) is empty, so its hypotheses hold with nothing to check, and the probe inverses are
the empty matrices of a one-row profile.  A nonempty inverse over the residue field is not
constructed here.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

namespace GridWitness
open Rational PeriodicModule

private theorem hω3 : rowInnerThree.IsLegal := by decide

private theorem hph : rowInnerThree.HasPhases 1 0 := by
  obtain ⟨s, t, h⟩ := hω3.exists_hasPhases
  have hw : rowInnerThree.widthZ = 1 := by decide
  rcases h with ⟨h1, -⟩ | ⟨-, h1, h2, h3, h4, h5, h6⟩
  · exact absurd h1 (by decide)
  · have hs : s = 1 := by omega
    have ht : t = 0 := by omega
    subst hs ht
    exact Or.inr ⟨by decide, h1, h2, h3, h4, h5, h6⟩


private def rowProfile (n : ℕ) (hn : 0 < n) : CornerGluing.Profile 0 where
  r := fun _ => n
  g := fun i => i.elim0
  r_pos := fun _ => hn
  g_lt_castSucc := fun i => i.elim0
  g_lt_succ := fun i => i.elim0

private def e0 (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun a => a.elim0⟩

private def top1 (n m : ℕ) (h : m < n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => ⟨m, h⟩, fun a b _ => Subsingleton.elim a b⟩

private theorem rowProfile_xi (n : ℕ) (hn : 0 < n) (i : Fin 1) :
    (rowProfile n hn).xi i = n := by
  simp [CornerGluing.Profile.xi, CornerGluing.Profile.zeta, rowProfile]

private theorem rowProfile_zeta (n : ℕ) (hn : 0 < n) (i : Fin 1) :
    (rowProfile n hn).zeta i = 0 := by
  simp [CornerGluing.Profile.zeta, rowProfile]

private theorem rowProfile_cells : (rowProfile 5 (by norm_num)).cells =
    translate (0, 0) (nativeRowProbe rowInnerThree 2) := by decide +kernel

private theorem rowProfile_cells' : (rowProfile 3 (by norm_num)).cells =
    translate (0, 0) (nativeRowProbe rowInnerThree 1) := by decide +kernel


private theorem hY : IsConnectedSkew (nativeRowProbe rowInnerThree 2) :=
  hω3.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))

private theorem span_Y : CornerGluing.span (nativeRowProbe rowInnerThree 2) = 5 := by decide +kernel

example : True := by
  obtain ⟨c⟩ := exists_selectedCoordinate hY
  have hper : rowInnerThree.period ≤ (c.top : ℤ) := by
    have := c.span_eq
    rw [span_Y] at this
    have h2 : rowInnerThree.period = 2 := by decide
    have h5 : ((c.top : ℕ) : ℤ) = 5 := by exact_mod_cast this
    rw [h2]
    change (2 : ℤ) ≤ ((c.top : ℕ) : ℤ)
    omega
  have hsp : SpectatorLow c rowInnerThree.period
      (0 : Derivation ℚ (OtherField c.top) (OtherField c.top)) :=
    ⟨fun k _ => by simp, fun f _ => by simp⟩
  have := grid_unknowns_general_der₀ (ω := rowInnerThree) hω3 (s := 1) (t := 0) hph (by decide)
    (Y := nativeRowProbe rowInnerThree 2) (hY := hY) c hper 0 hsp
    (D := 3) (d := 3) (d₀ := 5) (I1 := Fin 0) (C1 := Fin 0) (J1 := Fin 0) (D1 := Fin 0)
    (e0 _) (e0 _) (1 : Matrix (Fin 0) (Fin 0) _) (e0 _) (e0 _) (1 : Matrix (Fin 0) (Fin 0) _)
    (p := 2) (I := ∅) (C := ∅) (M := 2) (hM := by decide)
    (Q := rowProfile 5 (by norm_num)) (R₀ := top1 6 5 (by norm_num)) (C₀ := top1 6 0 (by norm_num))
    (rows₀ := e0 _) (cols₀ := e0 _) (B₀ := 1)
    (hAB := Subsingleton.elim _ _) (hAB' := Subsingleton.elim _ _) (hBA' := Subsingleton.elim _ _)
    (hdD := by decide) (hr1 := fun j => j.elim0) (hc2 := fun i => i.elim0)
    (hzero' := fun h => by obtain ⟨i, _⟩ := h; exact i.elim0)
    (hpp := by decide) (hdM := by decide)
    (hI := fun i hi => absurd hi (by simp)) (hC := fun c hc => absurd hc (by simp))
    (hA := fun b => ⟨fun _ => 0, ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩,
      fun y hy => funext fun c => hy.1 c (by simp)⟩)
    (hcol := fun k hk => by obtain ⟨i, _⟩ := hk; exact i.elim0)
    (hrow := fun j _ i hi => absurd hi (by simp))
    (hQ := ⟨(0, 0), rowProfile_cells⟩) (hdd₀ := by decide)
    (hR₀ := fun i => by rw [rowProfile_xi]; rfl)
    (hC₀ := fun i => by rw [rowProfile_zeta]; rfl)
    (hrows₀ := Subsingleton.elim _ _) (hcols₀ := Subsingleton.elim _ _)
    (hAB₀ := Subsingleton.elim _ _)
    (hcol₀ := fun k hk => by obtain ⟨i, _⟩ := hk; exact i.elim0)
    (hrow₀ := fun j _ i hi => absurd hi (by simp))
    (hlow := fun r _ => by simp) (hlowprod := fun r _ => by simp)
    (hext := fun j r hjr => by simp [extraRows] at hjr)
    (hcabs := by
      intro j r hjr m hm hmj
      left
      simp only [absentColumns, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
      refine ⟨?_, Or.inl rfl⟩
      rcases hjr.2.2.2 with h | h
      · simp [h]
      · simp at h)
    (hshort := by
      intro m hm hm2
      have h1 : m = 1 := by omega
      subst h1
      exact ⟨0, rowProfile 3 (by norm_num), top1 6 3 (by norm_num), top1 6 0 (by norm_num), 1,
        ⟨(0, 0), rowProfile_cells'⟩, fun i => by rw [rowProfile_xi]; rfl,
        fun i => by rw [rowProfile_zeta]; rfl, Subsingleton.elim _ _⟩)
    (hy := fun m hm _ => by simp)
  trivial

end GridWitness

end SkewRestorationBash
