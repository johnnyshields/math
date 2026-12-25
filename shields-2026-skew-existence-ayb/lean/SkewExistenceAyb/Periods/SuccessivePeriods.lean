/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Periods
import SkewExistenceAyb.LastColumn.Data
import SkewExistenceAyb.Boundary.Oriented
import SkewExistenceAyb.Boundary.Items

/-!
# `prop:successive-periods` and `lem:physical-window`

The private upper rows, the conclusion of `lem:physical-window`, and the two statements, for use
as named hypotheses.  The measurement data of `sec:cells` (grids, fitted profiles, restricted
growth, the three alternatives) are not defined; they are the predicate parameters `Window` and
`Measured`.

`prop:successive-periods` is proved from `lem:physical-window`, the entrance of the measurements
into it, and the comparisons of `subsec:cell-exterior` to `subsec:cell-completion`, each taken as
a named statement.  The proof is the closing step, from ordered bounds to the common template.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewRestorationClock.Words LastColumn

/-- The end of the band of the row `i`: the head end if `i` lies in a head `[jb, jb + ρ]`, the
end of the period otherwise. -/
def periodBandEnd (b ρ i : ℕ) : ℕ := if i % b ≤ ρ then i / b * b + ρ + 1 else (i / b + 1) * b

/-- **The private upper rows of the initial strip, with their band bounds**, through the first `J`
periods.  A row `jb + x` with `0 < x < b` of the individual kernel has no input from its band end
on, and on its band it carries the entries of the row `x`. -/
structure PrivateUpperRows {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (b ρ J : ℕ) : Prop where
  bound : ∀ j < J, ∀ x, 0 < x → x < b → ∀ k, periodBandEnd b ρ (j * b + x) ≤ k → k ≤ N →
    kernelEntry hA hN (j * b + x) k = 0
  initial : ∀ j < J, ∀ x, 0 < x → x < b → ∀ y, x ≤ y →
    j * b + y < periodBandEnd b ρ (j * b + x) →
    kernelEntry hA hN (j * b + x) (j * b + y) = kernelEntry hA hN x y

/-- **The band bounds follow from the cuts** at the end of the head and before the end of the
period. -/
theorem privateUpper_bound_of_cuts {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : span A = N) {b ρ j x k : ℕ} (hρ : ρ < b) (hx : x < b)
    (head : IsCut A (j * b + ρ)) (slab : IsCut A ((j + 1) * b - 1))
    (hk : periodBandEnd b ρ (j * b + x) ≤ k) (hkN : k ≤ N) :
    kernelEntry hA hN (j * b + x) k = 0 := by
  have b0 : 0 < b := by omega
  have e1 : (j * b + x) % b = x := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hx]
  have e2 : (j * b + x) / b = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ b0, Nat.div_eq_of_lt hx, zero_add]
  rw [periodBandEnd, e1, e2] at hk
  unfold kernelEntry
  split_ifs at hk with h
  · exact cM_eq_zero_of_cut hA hN head (by omega) (by omega) hkN
  · have : (j + 1) * b = j * b + b := by ring
    exact cM_eq_zero_of_cut hA hN slab (by omega) (by omega) hkN

/-- A coequal pair of span `N` with a period `b` and the remainder `ρ = N mod b`. -/
structure WindowData where
  F : Diagram
  G : Diagram
  N : ℕ
  b : ℕ
  ρ : ℕ
  pair : Coequal F G N
  two_le : 2 ≤ b
  room : 2 * b ≤ N
  rem : ρ = N % b

/-- The four words of the headings. -/
def WindowData.IsHeading (W : WindowData) (A : Diagram) : Prop :=
  A = W.F ∨ A = W.G ∨ A = SkewGluing.rotate W.F ∨ A = SkewGluing.rotate W.G

/-- **The conclusion of `lem:physical-window`**: on each heading the first two periods have the
private upper rows of the initial strip, and there is a stationary transition between identical
weak slabs. -/
def WindowData.Conclusion (W : WindowData) : Prop :=
  ∀ A, W.IsHeading A → ∀ (hA : IsConnectedSkew A) (hN : span A = W.N),
    PrivateUpperRows hA hN W.b W.ρ 2 ∧ CellsSec.StationaryTransition A W.b W.ρ 0

/-- **`lem:physical-window`**, for the data satisfying `Window`, which stands for the setting of
`sec:cells` together with one of the three alternatives. -/
def PhysicalWindowStatement (Window : WindowData → Prop) : Prop :=
  ∀ W, Window W → W.Conclusion

/-- **`prop:successive-periods`**, for the data satisfying `Measured`, which stands for the
stopped or the signed measurements: the ordered mark at `b` on the original words. -/
def SuccessivePeriodsStatement (Measured : WindowData → Prop) : Prop :=
  ∀ W, Measured W → ∃ B, (B = W.G ∨ B = SkewGluing.rotate W.G) ∧ CommonTemplate W.b W.F B

/-- The measurements supply the local hypotheses of `lem:physical-window`
(`subsec:natural-references` to `subsec:broad-reference`). -/
def WindowEntranceStatement (Measured Window : WindowData → Prop) : Prop :=
  ∀ W, Measured W → Window W

/-- The comparisons of `subsec:cell-exterior` to `subsec:cell-completion`: from the private rows
and the stationary transition, the two words obey the same ordered masks of period `b`, differing
in at most two labeled positions. -/
def CellCompletionStatement (Measured : WindowData → Prop) : Prop :=
  ∀ W, Measured W → W.Conclusion → ∃ lo up : Label → ℕ → ℤ,
    CellsSec.TwoFree W.b lo up ∧ CellsSec.Obeys W.b lo up W.F ∧ CellsSec.Obeys W.b lo up W.G

/-- **`prop:successive-periods` from `lem:physical-window` and the later cell subsections.** -/
theorem successive_periods {Measured Window : WindowData → Prop}
    (entrance : WindowEntranceStatement Measured Window)
    (window : PhysicalWindowStatement Window)
    (completion : CellCompletionStatement Measured) :
    SuccessivePeriodsStatement Measured := by
  intro W hW
  obtain ⟨lo, up, free, hF, hG⟩ := completion W hW (window W (entrance W hW))
  refine ⟨W.G, Or.inl rfl, CellsSec.commonTemplate_of_obeys ?_ free hF hG⟩
  exact W.pair.span_left.trans W.pair.span_right.symm

/-- A word with no positive input has a vanishing individual kernel. -/
theorem kernelEntry_eq_zero_of_boundaryY {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ}
    (hN : span A = N) (hY : ∀ k ∈ boundaryY A, k = 0) (i j : ℕ) :
    kernelEntry hA hN i j = 0 := by
  have hL : lM hA hN = 0 := by
    ext y x
    by_contra h
    have := ((isProperInv_lM hA hN).support y x h).1
    exact this.2 (hY _ this.1)
  have hC : cM hA hN = 0 := by
    rw [cM_eq hA hN, hL, Matrix.mul_zero, Matrix.zero_mul]
    ext
    simp
  rw [kernelEntry, hC]
  unfold ent
  split_ifs <;> simp

namespace PeriodWitness

/-- The row of four cells. -/
def rowFour : Diagram := (range 4).image fun j : ℕ => ((0 : ℤ), (j : ℤ))

theorem connected : IsConnectedSkew rowFour := by decide +kernel

theorem span_rowFour : span rowFour = 4 := by decide +kernel

/-- The row of four cells against itself, `b = 2`, `ρ = 0`. -/
def data : WindowData where
  F := rowFour
  G := rowFour
  N := 4
  b := 2
  ρ := 0
  pair := ⟨connected, connected, rfl, span_rowFour⟩
  two_le := le_rfl
  room := le_rfl
  rem := rfl

private theorem heading {A : Diagram} (h : data.IsHeading A) :
    A = rowFour ∨ A = SkewGluing.rotate rowFour := by
  rcases h with h | h | h | h
  exacts [Or.inl h, Or.inl h, Or.inr h, Or.inr h]

/-- The conclusion of `lem:physical-window` holds on the instance. -/
theorem conclusion : data.Conclusion := by
  intro A head hA hN
  have facts : (∀ k ∈ boundaryY A, k = 0) ∧ (diagramVariesSet A 2).card ≤ 2 := by
    rcases heading head with rfl | rfl
    · exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨by decide +kernel, by decide +kernel⟩
  have zero := kernelEntry_eq_zero_of_boundaryY hA hN facts.1
  refine ⟨⟨fun _ _ _ _ _ _ _ _ => zero _ _, fun _ _ _ _ _ _ _ _ => by rw [zero, zero]⟩, ?_⟩
  exact CellsSec.stationary_of_marked hA (M := 2) le_rfl le_rfl two_pos hN facts.2 le_rfl

/-- The three statements used by `successive_periods` hold together on the instance, so the
hypotheses are consistent. -/
theorem statements :
    WindowEntranceStatement (· = data) (· = data) ∧ PhysicalWindowStatement (· = data) ∧
      CellCompletionStatement (· = data) := by
  refine ⟨fun _ h => h, fun W h => h ▸ conclusion, fun W h _ => ?_⟩
  subst h
  refine ⟨fun ℓ r => if r = 0 then 0 else support (wordX rowFour) (wordY rowFour) ℓ 1,
    fun ℓ r => if r = 0 then 1 else support (wordX rowFour) (wordY rowFour) ℓ 1,
    ⟨{(.X, 0), (.Y, 0)}, Finset.card_le_two, fun ℓ r _ h => ?_⟩, ?_⟩
  · have : r ≠ 0 := by
      rintro rfl
      cases ℓ <;> simp at h
    simp [this]
  have obeys : CellsSec.Obeys 2
      (fun ℓ r => if r = 0 then 0 else support (wordX rowFour) (wordY rowFour) ℓ 1)
      (fun ℓ r => if r = 0 then 1 else support (wordX rowFour) (wordY rowFour) ℓ 1) rowFour := by
    unfold CellsSec.Obeys
    decide +kernel
  exact ⟨obeys, obeys⟩

end PeriodWitness

end SkewExistenceAyb
