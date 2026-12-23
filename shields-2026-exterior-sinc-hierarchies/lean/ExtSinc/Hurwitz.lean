/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib
import ExtSinc.ArgumentPrinciple
import Shields.Analysis.Complex.Hurwitz

/-!
# Hurwitz's theorem, from Rouché

The content of this module now lives in `Shields.Analysis.Complex.Hurwitz`, shared across the papers
in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.  The blanket `import Mathlib` is
kept so that the module graph is unchanged for consumers that reached Mathlib through it.
-/

namespace ExtSinc

export Shields (FactoredOn.congr eventually_existsUnique_zero_natCast_shift
  eventually_existsUnique_zero_of_simple_zero eventually_existsUnique_zero_sub_const
  eventually_factoredOn_of_tendstoUniformlyOn eventually_factoredOn_sub_const
  eventually_norm_sub_lt_of_tendstoUniformlyOn eventually_zero_count
  eventually_zero_free_of_tendstoUniformlyOn exists_pos_forall_le_norm factoredOn_id
  factoredOn_of_dist_lt_of_const factoredOn_of_norm_sub_lt factoredOn_one_of_simple_zero
  tendstoUniformlyOn_sub_const tendsto_natCast_add_one_inv)

end ExtSinc
