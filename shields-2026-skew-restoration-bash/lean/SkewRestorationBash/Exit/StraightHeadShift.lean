/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadReflection

/-!
# Translation invariance of the sorted flag-set determinant

The physical raw matrix is Toeplitz, so the gap determinant on flag sets inside a window
`[a, a + m)` equals the gap determinant on the same flags translated to `Fin m`.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The translation `i ↦ a + i` of `Fin m` into `Fin N` inside a window. -/
def shiftFin {m N : ℕ} (a : ℕ) (h : a + m ≤ N) : Fin m → Fin N := fun i => ⟨a + i.val, by omega⟩

theorem shiftFin_strictMono {m N : ℕ} (a : ℕ) (h : a + m ≤ N) : StrictMono (shiftFin a h) := by
  intro i j hij
  show a + i.val < a + j.val
  have : i.val < j.val := hij
  omega

theorem setDetK_shift {m N : ℕ} (a : ℕ) (h : a + m ≤ N) (R' C' : Finset (Fin m)) {k : ℕ}
    (hR' : R'.card = k) (hC' : C'.card = k)
    (hR : (R'.image (shiftFin a h)).card = k) (hC : (C'.image (shiftFin a h)).card = k) :
    setDetK (R'.image (shiftFin a h)) (C'.image (shiftFin a h)) k hR hC = setDetK R' C' k hR' hC' := by
  have hs := shiftFin_strictMono a h
  have eR : (fun x : Fin k => shiftFin a h (R'.orderEmbOfFin hR' x)) =
      (R'.image (shiftFin a h)).orderEmbOfFin hR := by
    apply Finset.orderEmbOfFin_unique hR
    · intro x
      exact Finset.mem_image.mpr ⟨_, R'.orderEmbOfFin_mem hR' x, rfl⟩
    · exact hs.comp (R'.orderEmbOfFin hR').strictMono
  have eC : (fun x : Fin k => shiftFin a h (C'.orderEmbOfFin hC' x)) =
      (C'.image (shiftFin a h)).orderEmbOfFin hC := by
    apply Finset.orderEmbOfFin_unique hC
    · intro x
      exact Finset.mem_image.mpr ⟨_, C'.orderEmbOfFin_mem hC' x, rfl⟩
    · exact hs.comp (C'.orderEmbOfFin hC').strictMono
  unfold setDetK
  have hm : ((physicalRawMatrix N).submatrix
      (fun a_1 => ((R'.image (shiftFin a h)).orderEmbOfFin hR a_1 : Fin N))
      (fun a_1 => ((C'.image (shiftFin a h)).orderEmbOfFin hC a_1 : Fin N))) =
      (physicalRawMatrix m).submatrix (fun a_1 => (R'.orderEmbOfFin hR' a_1 : Fin m))
        (fun a_1 => (C'.orderEmbOfFin hC' a_1 : Fin m)) := by
    ext i j
    rw [← eR, ← eC]
    simp only [Matrix.submatrix_apply, physical_raw_matrix_apply, shiftFin]
    push_cast
    congr 1
    ring
  rw [hm]
