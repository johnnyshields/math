/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastFlagMovesLower
import SkewRestorationBash.Exit.AllEastInteriorWords
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.AllEastPrivateInputFinal
import SkewRestorationBash.Exit.AllEastInstanceFour

/-!
# The all-east words, from the compensated trace, for every start

The flag moves of the all-east mate hold at every entrance (`all_east_flag_moves_of_lower`, from
`all_east_E_strictly_lower`), whatever the position of the terminal start `c` against the terminal
span `d = w - c` and whatever the grid count `M ≥ 2`.  So `AllEastFlagsAt cond` holds for every
`cond`, and `AllEastWordsOfStationary cond` with it: items 2, 3 and 4 of the all-east exit
(`AllEastWordsInput`) follow from the private stationarity and the interior marked stationarity,
which `AllEastWordsOfStationary` takes as hypotheses.

The paper (`rs:uniform-entering-edge`): "the exact compensated trace of `rs:two-cap-traces` proves
the complete `rs:interior-cap-separation` flag moves and unchanged strict original chart for every
all-east one-tail inventory."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- **The flag moves hold at every all-east entrance.** -/
theorem allEastFlagsAt_unconditional (cond : ℕ → ℕ → ℕ → Prop) : AllEastFlagsAt cond := by
  intro H χ s₀ N hEnt hH hNH c hcR _hc
  have hEnt' := hEnt
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hAE⟩ := hEnt'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop := (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hM, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  refine all_east_flag_moves_of_lower hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM ?_
  intro σ i j hi hij
  have h := all_east_E_strictly_lower hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c hcR
    σ i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) (Or.inr (by exact_mod_cast hij))
  simpa only [oneTailBand, Nat.zero_mul, Nat.one_mul] using h

/-- **The words of the all-east mate at every entrance**, from the private stationarity and the
stationarity of the interior marked windows. -/
theorem allEastWordsOfStationary_all (cond : ℕ → ℕ → ℕ → Prop) : AllEastWordsOfStationary cond :=
  allEastWordsOfStationary_of_flags (allEastFlagsAt_unconditional cond)

/-- **Item 3, the large start `d < c`, with no premise.** -/
theorem allEastWordsOfStationary_largeStart_unconditional :
    AllEastWordsOfStationary AllEastLargeStart :=
  allEastWordsOfStationary_largeStart (allEastFlagsAt_unconditional AllEastLargeStart)

/-- **Item 2, `c ≤ d` and `M ≥ 3`, with no premise.** -/
theorem allEastWordsOfStationary_interior_unconditional :
    AllEastWordsOfStationary AllEastInterior :=
  allEastWordsOfStationary_all AllEastInterior

/-- **Item 4, two grids, with no premise.** -/
theorem allEastWordsOfStationary_twoGrids_unconditional :
    AllEastWordsOfStationary AllEastTwoGrids :=
  allEastWordsOfStationary_all AllEastTwoGrids

/-- **The lower-only HH all-east exit, with no premise.**  Item 1 is `all_east_private_input`,
the stationarity of the interior marked windows is `allEastMarkedStationary_unconditional`, and the
three word items are `allEastWordsOfStationary_all`. -/
theorem allEast_lowerHH_exit_unconditional : RibbonOrdinaryOneTailAllEastLowerHHExit :=
  allEast_lowerHH_exit_of_stationary all_east_private_input allEastMarkedStationary_unconditional
    (allEastWordsOfStationary_all AllEastInterior) (allEastWordsOfStationary_all AllEastLargeStart)
    (allEastWordsOfStationary_all AllEastTwoGrids)

/-- **The one-tail all-east exit, with no premise** (case (a) with the tail on either side, and
case (b) through the antitransposed frame). -/
theorem ribbonOrdinaryOneTailAllEastExit_unconditional : RibbonOrdinaryOneTailAllEastExit :=
  ribbonOrdinaryOneTailAllEastExit_of_lowerHH allEast_lowerHH_exit_unconditional

/-- **The nonasymmetric one-tail exit from the live-site exit alone.**  The all-east half is
`ribbonOrdinaryOneTailAllEastExit_unconditional`; what remains is the live-site exit, which is
conditional on the exclusion of the cap log-gradient. -/
theorem ribbonOrdinaryOneTailNonAsymmetricExit_of_liveSite
    (hl : RibbonOrdinaryOneTailLiveSiteExit) : RibbonOrdinaryOneTailNonAsymmetricExit :=
  ribbonOrdinaryOneTailNonAsymmetricExit_of_cases hl ribbonOrdinaryOneTailAllEastExit_unconditional

/-- **The empty-interior topology exit, with the all-east half of the one-tail nonasymmetric exit
discharged.**  Remaining inputs: the one-tail asymmetric exit (lower-only HH form), the one-tail
live-site exit, the two-tail asymmetric and balanced exits, and the mixed exit. -/
theorem topologyChartExitAt_empty_of_liveSite_cases (n : ℕ)
    (hlow : RibbonOrdinaryOneTailLowerHHExit) (hl : RibbonOrdinaryOneTailLiveSiteExit)
    (hta : RibbonOrdinaryTwoTailAsymmetricExit) (htb : RibbonOrdinaryTwoTailBalancedExit)
    (hmix : RibbonMixedChartExit) : TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_split_cases n hlow
    (ribbonOrdinaryOneTailNonAsymmetricExit_of_liveSite hl) hta htb hmix

/-- **The words theorem applied to the concrete chart** (`M = 3`, the parent as its own mate): the
private stationarity and the interior marked stationarity are the proved ones, and the chart words
of the entrance follow. -/
theorem allEast_chart_words_witness : True := by
  obtain ⟨s₀, hE⟩ := allEast_entrance
  have hE' := hE
  obtain ⟨hχ, hH, hs, hI, hW, hHH, hph, hshort, hNF, hNH, -, hAE⟩ := hE'
  have hF : IsConnectedSkew (allEastChart.ω.compose allEastChart.D) :=
    isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (allEastChart.ω.compose allEastChart.D) hF hNF false).top
  obtain ⟨c, hcR, -⟩ := source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have _ := allEastWordsOfStationary_all (fun _ _ _ => True) allEastF allEastChart s₀ 10 hE c hcR
    trivial (all_east_private_input allEastF allEastChart s₀ 10 hE)
    (fun hH hNH => allEastMarkedStationary_unconditional allEastF allEastChart s₀ 10 hE hH hNH)
  trivial

/-- The same for the four-cell chart (`M = 4`). -/
theorem allEast4_chart_words_witness : True := by
  obtain ⟨s₀, hE⟩ := allEast4_entrance
  have hE' := hE
  obtain ⟨hχ, hH, hs, hI, hW, hHH, hph, hshort, hNF, hNH, -, hAE⟩ := hE'
  have hF : IsConnectedSkew (allEastChart4.ω.compose allEastChart4.D) :=
    isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (allEastChart4.ω.compose allEastChart4.D) hF hNF false).top
  obtain ⟨c, hcR, -⟩ := source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have _ := allEastWordsOfStationary_all (fun _ _ _ => True) allEastF4 allEastChart4 s₀ 13 hE c hcR
    trivial (all_east_private_input allEastF4 allEastChart4 s₀ 13 hE)
    (fun hH hNH => allEastMarkedStationary_unconditional allEastF4 allEastChart4 s₀ 13 hE hH hNH)
  trivial

end SkewRestorationBash
