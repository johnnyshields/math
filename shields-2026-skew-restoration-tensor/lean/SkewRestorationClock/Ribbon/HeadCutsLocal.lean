/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/HeadCutsLocal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# Cuts of the four boards at one head window, from the heights at that head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "The calculation uses only these cut squares in both reads".

`head_cuts_of_heights` takes the heights `H_B(jp + w) = H_B((j + 1) p - 1) = 1` at every head `j <
M`.
The eight cuts at the head window `i` use only four of them: `H_B(ip - 1)` and `H_B(ip + w)`, and
their
reflections `H_B((M - i)p + w)` and `H_B((M - i)p - 1)`.  `head_cuts_of_local_heights` states the
same
eight cuts from these four heights alone (`H_B(ip - 1)` and `H_B((M - i)p + w)` only for `i > 0`),
so it
applies at a head of an outer whose other heads are not cut.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

variable {r : ℕ}

/-- **The four source cuts of one head window, from the four heights at that head.** -/
theorem head_cuts_source_local (P : Profile (r + 1)) {M p w : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span P = M * p + w) {i : ℕ} (hi : i < M)
    (h2i : 0 < i → heightB P.cells (i * p - 1) = 1) (h1i : heightB P.cells (i * p + w) = 1)
    (h1m : 0 < i → heightB P.cells ((M - i) * p + w) = 1)
    (h2m : heightB P.cells ((M - i) * p - 1) = 1) :
    IsCut (Prof.properPaddedInverse P) (i * p) ∧
      IsCut (Prof.properPaddedInverse P) (i * p + w + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (i * p) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (i * p + w + 1) := by
  have hiM : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hMi : M * p = i * p + (M - i) * p := by
    rw [← add_mul]; congr 1; omega
  have hpos : 1 ≤ (M - i) * p := Nat.mul_pos (by omega) hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro k l hk; omega
    · exact isCut_properPadded P (Nat.mul_pos hi0 hp) (by omega) (h2i hi0)
  · exact isCut_properPadded P (by omega) (by omega) (by simpa using h1i)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro k l hk; omega
    · refine isCut_antiT_of _ (by omega) ?_
      have e : Prof.span P + 1 - i * p = (M - i) * p + w + 1 := by omega
      rw [e]
      exact isCut_properPadded P (by omega) (by have := Nat.mul_pos hi0 hp; omega)
        (by simpa using h1m hi0)
  · refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span P + 1 - (i * p + w + 1) = (M - i) * p := by omega
    rw [e]
    exact isCut_properPadded P hpos (by omega) h2m

/-- **The eight cuts at one head window, from the four heights at that head.** -/
theorem head_cuts_of_local_heights {r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    {i : ℕ} (hi : i < M)
    (h2i : 0 < i → heightB PF.cells (i * p - 1) = 1) (h1i : heightB PF.cells (i * p + w) = 1)
    (h1m : 0 < i → heightB PF.cells ((M - i) * p + w) = 1)
    (h2m : heightB PF.cells ((M - i) * p - 1) = 1) :
    ∃ hm : Prof.span PH = Prof.span PF,
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + w + 1)) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + w + 1) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + w + 1)) := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hm : Prof.span PH = Prof.span PF := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  obtain ⟨c1, c2, c3, c4⟩ := head_cuts_source_local PF hp hspan hi h2i h1i h1m h2m
  obtain ⟨t1, t2⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c1 c3
  obtain ⟨t3, t4⟩ := isCut_transfer hF hH h0F h0H hlF hlH hχ c2 c4
  exact ⟨hm, ⟨c1, c2, c3, c4⟩, ⟨t1, t3, t2, t4⟩⟩

end SkewRestorationClock.Ribbon
