/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ActionR0Chart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.HeadFlags
import SkewRestorationClock.Grid.TerminalCap
import SkewRestorationClock.Operators.HeadsInitBlock
import SkewRestorationClock.Grid.LineOfAction
import SkewRestorationClock.Operators.HeadsCuts
import SkewRestorationClock.Compensation.FreeAction

/-!
# From an agreement on `R_0` in the global gauge to the action of the head on `R_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column» (`lem:free-action`):
"its principal projection agrees on `R_0` with a native neutral projection", in the gauge of the initial head.

`terminal_agree_of_between`: a padded inverse `L` whose flags lie between the two caps of the slot agrees on
`R_0` with the adjoint of the initial head of the turned read (the right-end `lem:include`), for the explicit end
boards `blk 0 0 (w + 1)` and `antiT (blk (M p) (M p) (w + 1))`.
`gram_low_agree`: the Gram series `H U U'` of the whole board agrees through degree `w` with that of the two end
blocks.
`actionR0_of_agreesOnR0`: from `AgreesOnR0 W_glob (P_{L_1}) (blk (projOp m L) (j p) (j p) (w + 1))` for a native `L_1`
(global gauge and global Gram series) to the action of the head on `R_0` for the first neutral list `L_0`, in the
local gauge of the initial block.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- The initial block of the proper board: the initial head board of the plus read. -/
noncomputable abbrev endBoardInit {n : ℕ} (P : Profile n) (w : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  Operators.blk (Prof.properPaddedInverse P) 0 0 (w + 1)

/-- The turn of the terminal block of the proper board: the initial head board of the turned read. -/
noncomputable abbrev endBoardTurn {n : ℕ} (P : Profile n) (w M p : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  antiT (Operators.blk (Prof.properPaddedInverse P) (M * p) (M * p) (w + 1))

/-- The Gram series of the end boards. -/
noncomputable abbrev endGram {n : ℕ} (P : Profile n) (w M p : ℕ) : LambdaField⟦X⟧ :=
  jtSeries * unitU w (endBoardInit P w) jtSeries * unitU w (endBoardTurn P w M p) jtSeries

/-- **The right-end `lem:include` for a head between the caps.** -/
theorem terminal_agree_of_between {r p w M : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} {X : Finset ℕ × Finset ℕ}
    (hbX : BetweenCaps (slotHead cs s t R C 0 1) (slotHead cs s t R C 1 0) X)
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hL : IsPaddedInverse (mulMat w jtSeries) L
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ X.2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ X.1)) :
    ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
      projOpOf L jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
        adj (gram w (endGram P w M p))
          (projOpOf (endBoardTurn P w M p) jtSeries (unitU w (endBoardTurn P w M p) jtSeries)) *ᵥ x := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hlt : w < Prof.span P := by omega
  have hL0 := Prof.isPaddedInverse_properPaddedInverse P
  have hA := isPaddedInverse_blk hL0 hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have hB := isPaddedInverse_blk hL0 hwM hcut2
    (by rw [show M * p + (w + 1) = Prof.span P + 1 by omega]; exact Cell.isCut_top _)
  have hJ := hB.antiT
  rw [antiT_mulMat] at hJ
  obtain ⟨f1, f2, f3⟩ := headLists_last_flags P hwM hspan hpos
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU w (endBoardInit P w) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hA.row_eq_zero 0 (zero_notMem_winSel_cols P hw0))]
    exact one_ne_zero
  have hU' : constantCoeff (unitU w (endBoardTurn P w M p) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hJ.row_eq_zero 0 f3)]
    exact one_ne_zero
  have nest := nesting_of_between
    (IA := winSel 0 w hw0 (Finset.univ.image (Prof.properRow P)))
    (CA := winSel 0 w hw0 (Finset.univ.image (Prof.properCol P)))
    (CJ := (winSel (M * p) w hwM (Finset.univ.image (Prof.properRow P))).map Fin.revPerm.toEmbedding)
    (IJ := (winSel (M * p) w hwM (Finset.univ.image (Prof.properCol P))).map Fin.revPerm.toEmbedding)
    (by rw [← hI]; exact headLists_zero_flags P hw0 hlt)
    (by rw [← hT]; exact f1) (by rw [← hT]; exact f2) hbX
  exact terminalCap_of_include hH hU hU' hJ hL f3 nest.2 (fun n _ => rfl)

/-- **The Gram series of the whole board agrees through degree `w` with that of the end blocks.** -/
theorem gram_low_agree {r p w M : ℕ} (P : Profile (r + 1))
    (hspan : M * p + w = Prof.span P)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p)) :
    ∀ n ≤ w, coeff n (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) =
      coeff n (endGram P w M p) := by
  have hw1 : w + 1 ≤ Prof.span P + 1 := by omega
  have a1 := unitU_blk_agree (H := jtSeries) (Prof.properPaddedInverse P) (w := w) hw1
    (by simpa using hcut1)
  have hcA : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1) :=
    Cell.isCut_antiT_of _ (by rw [show Prof.span P + 1 - (w + 1) = M * p by omega]; exact hcut2)
  have a2 := unitU_blk_agree (H := jtSeries) (antiT (Prof.properPaddedInverse P)) (w := w) hw1 hcA
  have e : blk (antiT (Prof.properPaddedInverse P)) 0 0 (w + 1) = endBoardTurn P w M p := by
    rw [blk_antiT (Prof.properPaddedInverse P) (a := M * p) (a' := 0) (ℓ := w + 1) (by omega)]
  rw [e] at a2
  intro n hn
  have h1 : ∀ k, k ≤ w → coeff k (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff k (jtSeries * unitU w (endBoardInit P w) jtSeries) := fun k hk =>
    Operators.coeff_mul_congr_right (fun i hi => a1 i hi) hk
  exact Operators.coeff_mul_congr (B := w + 1) (fun k hk => h1 k (by omega))
    (fun k hk => a2 k (by omega)) (by omega)

/-- **The action of the head on `R_0`** from an agreement on `R_0` with a native projection in the global
gauge. -/
theorem actionR0_of_agreesOnR0 {r p w M j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    (hwj : j * p + (w + 1) ≤ Prof.span P + 1)
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hL₁ : IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) ∨
      IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1))
    (hag : AgreesOnR0 (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (projOpOf L₁ jtSeries (unitU w (endBoardInit P w) jtSeries))
      (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (j * p) (j * p)
        (w + 1)))
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) :
    ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x := by
  intro x hx
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  obtain ⟨hb0, hb1⟩ := neutral_between hbase
  -- the kernel of the global Gram series is that of the end boards
  have hρ : rhoRow w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
      unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) = rhoRow w (endGram P w M p) := by
    funext k
    unfold rhoRow
    exact gram_low_agree P hspan hcut1 hcut2 _ (Nat.sub_le _ _)
  have hx' : rhoRow w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
      unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ⬝ᵥ x = 0 := by
    rw [hρ]; exact hx
  -- the head block of the global projection is the local one
  have hU0 : constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries
      ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0 (Prof.properPadded_zero_notMem P))]
    exact one_ne_zero
  have hag0 := unitU_blk_agree (H := jtSeries) (Prof.properPaddedInverse P) (w := w) (by omega)
    (by simpa using hcut1)
  have e1 := blk_projOpOf_local (Prof.properPaddedInverse P) jtSeries
    (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) hwj c1 c2 _ hag0 hU0
  have hhead : Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (j * p) (j * p)
      (w + 1) = projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (endBoardInit P w) jtSeries) := e1
  have h1 := hag x hx'
  rw [hhead] at h1
  have t₀ := terminal_agree_of_between P hb0 hspan hpos hcut1 hcut2 hI hT L₀ h₀ x hx
  have t₁ : projOpOf L₁ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
      adj (gram w (endGram P w M p))
        (projOpOf (endBoardTurn P w M p) jtSeries (unitU w (endBoardTurn P w M p) jtSeries)) *ᵥ x := by
    rcases hL₁ with h | h
    · exact terminal_agree_of_between P hb0 hspan hpos hcut1 hcut2 hI hT L₁ h x hx
    · exact terminal_agree_of_between P hb1 hspan hpos hcut1 hcut2 hI hT L₁ h x hx
  rw [h1, t₁, t₀]

/-- **The adjoint of a turned neutral head is the native projection in the initial gauge.**  If the neutral head
`Bm` of the turned read is `P_{B, U_c}` with a gauge `U_c` agreeing through degree `w` with that of the initial
head of the turned read, and `W` agrees through degree `w` with the Gram series of the end boards, then
`Bm^* = P_{B^*, U}` with `U` the gauge of the initial head of the plus read. -/
theorem adj_turned_head {r p w M : ℕ} (P : Profile (r + 1))
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    {W Uc : LambdaField⟦X⟧} (hW : ∀ n ≤ w, coeff n W = coeff n (endGram P w M p))
    (hUc0 : constantCoeff Uc ≠ 0)
    (hUc : ∀ n ≤ w, coeff n Uc = coeff n (unitU w (endBoardTurn P w M p) jtSeries))
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    adj (gram w W) (projOpOf B jtSeries Uc) =
      projOpOf (antiT B) jtSeries (unitU w (endBoardInit P w) jtSeries) := by
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hL0 := Prof.isPaddedInverse_properPaddedInverse P
  have hA := isPaddedInverse_blk hL0 hw0 (Cell.isCut_zero _) (by simpa using hcut1)
  have hU : constantCoeff (unitU w (endBoardInit P w) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ jtSeries (hA.row_eq_zero 0 (zero_notMem_winSel_cols P hw0))]
    exact one_ne_zero
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hgram : ∀ n ≤ w, coeff n (endGram P w M p) =
      coeff n (jtSeries * Uc * unitU w (endBoardInit P w) jtSeries) := by
    intro n hn
    have h1 : ∀ k, k ≤ w → coeff k (jtSeries * Uc) =
        coeff k (jtSeries * unitU w (endBoardTurn P w M p) jtSeries) :=
      fun k hk => Operators.coeff_mul_congr_right (fun i hi => hUc i hi) hk
    have h2 := Operators.coeff_mul_congr (B := w + 1) (f := jtSeries * Uc)
      (f' := jtSeries * unitU w (endBoardTurn P w M p) jtSeries) (g := unitU w (endBoardInit P w) jtSeries)
      (g' := unitU w (endBoardInit P w) jtSeries) (fun k hk => h1 k (by omega)) (fun _ _ => rfl)
      (n := n) (by omega)
    rw [h2]
    unfold endGram
    rw [mul_right_comm jtSeries (unitU w (endBoardInit P w) jtSeries)]
  rw [projOpOf_antiT_adj hH hUc0 hU B]
  have hg : gram w W = gram w (jtSeries * Uc * unitU w (endBoardInit P w) jtSeries) := by
    refine Operators.gram_congr fun n hn => ?_
    rw [hW n hn]
    exact hgram n hn
  rw [hg]

/-- **`hnat` of `actionR0_of_free_action_strip` from the turned child board.**  The neutral head `Bm` of the
opposite child is `P_{B, U_c}` for a board `B` whose turn `B^*` is a padded inverse with the flags of one of the two
neutral lists, and a gauge `U_c` agreeing through degree `w` with that of the initial head of the turned read. -/
theorem native_of_turned_board {r p w M : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    {Bm B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {Uc : LambdaField⟦X⟧}
    (hB : Bm = projOpOf B jtSeries Uc) (hUc0 : constantCoeff Uc ≠ 0)
    (hUc : ∀ n ≤ w, coeff n Uc = coeff n (unitU w (endBoardTurn P w M p) jtSeries))
    (hLB : IsPaddedInverse (mulMat w jtSeries) (antiT B)
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) ∨
      IsPaddedInverse (mulMat w jtSeries) (antiT B)
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1)) :
    ∃ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      (IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) ∨
       IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1)) ∧
      adj (gram w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)) Bm =
        projOpOf L₁ jtSeries (unitU w (endBoardInit P w) jtSeries) :=
  ⟨antiT B, hLB, by
    rw [hB]
    exact adj_turned_head P hspan hpos hcut1 hcut2 (gram_low_agree P hspan hcut1 hcut2) hUc0 hUc B⟩

/-- **The action of the head on `R_0` from the conclusion of any strip form of `lem:free-action`**
(`free_action_final_strip_closed`, `_gridded`, `_inl`, `_inr`): `hfin` is that conclusion for the proper board of
the mate and the child head `Bm`, and `hnat` says that the adjoint of `Bm` is a native projection. -/
theorem actionR0_of_strip_agreement {r p w M j : ℕ} (P : Profile (r + 1))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s t R C)
    (hspan : M * p + w = Prof.span P) (hpos : 0 < M * p)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    (hwj : j * p + (w + 1) ≤ Prof.span P + 1)
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    {Bm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hfin : AgreesOnR0 (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (adj (gram w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
        unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)) Bm)
      (Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) (j * p) (j * p)
        (w + 1)))
    (hnat : ∃ L₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      (IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) ∨
       IsPaddedInverse (mulMat w jtSeries) L₁
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 1 1).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 1 1).1)) ∧
      adj (gram w (jtSeries * unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)) Bm =
        projOpOf L₁ jtSeries (unitU w (endBoardInit P w) jtSeries))
    (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (h₀ : IsPaddedInverse (mulMat w jtSeries) L₀
      (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
      (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1)) :
    ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
      projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
        (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
      projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x := by
  obtain ⟨L₁, hL₁, hA⟩ := hnat
  rw [hA] at hfin
  exact actionR0_of_agreesOnR0 P hbase hspan hpos hcut1 hcut2 c1 c2 hwj hI hT L₁ hL₁ hfin L₀ h₀

end SkewRestorationClock.Grid
