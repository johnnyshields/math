/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic
import EdreiClass.Base.Andreief

/-!
# Matrices all of whose minors are nonnegative

The content of this module now lives in `Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (rootFactor rootFactor_diag det_rootFactor rootFactor_two_minor_nonneg
  rootFactor_entry_nonneg MinorsNonneg MinorsNonneg.mul strictMono_eq_of_image_eq
  minorsNonneg_one perm_eq_one_of_strictMono rootFactor_minor_nonneg minorsNonneg_rootFactor)

end EdreiClass
