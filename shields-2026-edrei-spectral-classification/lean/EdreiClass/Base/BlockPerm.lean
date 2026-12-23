/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.BlockMono

/-!
# Block-monotone permutations and their sign

The content of this module now lives in `Shields.LinearAlgebra.Matrix.BlockMono`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace EdreiClass

export Shields (BlockMono BlockMono.card_filter_lt BlockMono.lt_of_apply_lt
  BlockMono.card_filter_lower BlockMono.card_filter_upper BlockMono.le_apply BlockMono.sign
  exists_blockMono)

end EdreiClass
