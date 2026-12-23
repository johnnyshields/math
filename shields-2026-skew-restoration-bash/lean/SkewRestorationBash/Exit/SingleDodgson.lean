/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Shields.LinearAlgebra.Matrix.DesnanotJacobi
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# Desnanot--Jacobi condensation for boards

The corner form of Desnanot--Jacobi from `_lean_shared/Shields`, read on the board of enumerations
`(r, c)`: deleting the first and last rows and columns, and the four corner minors, are boards of
the composed enumerations.
-/

namespace SkewRestorationBash

namespace PeriodBand

open Matrix

variable {R : Type*} [CommRing R]

theorem desnanot_jacobi_board (h : ℤ → R) {m : ℕ} (r c : Fin (m + 2) → ℤ) :
    (rawMatrix h r c).det *
        (rawMatrix h (fun i : Fin m => r i.castSucc.succ) (fun j : Fin m => c j.castSucc.succ)).det =
      (rawMatrix h (fun i => r i.succ) (fun j => c j.succ)).det *
          (rawMatrix h (fun i => r i.castSucc) (fun j => c j.castSucc)).det -
        (rawMatrix h (fun i => r i.succ) (fun j => c j.castSucc)).det *
          (rawMatrix h (fun i => r i.castSucc) (fun j => c j.succ)).det :=
  Shields.desnanot_jacobi (rawMatrix h r c)

end PeriodBand

end SkewRestorationBash
