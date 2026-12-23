/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteExitUnconditional
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLowerHHExit
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailAsymmetricExit

/-!
# The empty-interior topology exit, reduced to the two-tail balanced and the mixed exits

The one-tail asymmetric exit (`ordinary_one_tail_lowerHH_exit`), the one-tail nonasymmetric exit
(`ribbonOrdinaryOneTailLiveSiteExit_unconditional` with the all-east exit) and the two-tail
asymmetric exit (`ribbonOrdinaryTwoTailAsymmetricExit`) carry no premise.  What remains of
`TopologyChartExitAt n .empty` is the two-tail balanced exit and the mixed exit.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The empty-interior topology exit, from the two-tail balanced exit and the mixed exit.** -/
theorem topologyChartExitAt_empty_of_balanced_mixed (n : ℕ)
    (htb : RibbonOrdinaryTwoTailBalancedExit) (hmix : RibbonMixedChartExit) :
    TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_oneTail_nonasymmetric n ordinary_one_tail_lowerHH_exit
    ribbonOrdinaryTwoTailAsymmetricExit htb hmix

end SkewRestorationBash
