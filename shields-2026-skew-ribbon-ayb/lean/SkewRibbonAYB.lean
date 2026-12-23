/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonAYB.Assembly
import SkewRibbonAYB.AxiomCheck
import SkewRibbonAYB.Bridges
import SkewRibbonAYB.Canonical
import SkewRibbonAYB.CanonicalChains
import SkewRibbonAYB.CanonicalDefs
import SkewRibbonAYB.CanonicalExist
import SkewRibbonAYB.CanonicalLattice
import SkewRibbonAYB.Cuts
import SkewRibbonAYB.Descent
import SkewRibbonAYB.Excursions
import SkewRibbonAYB.ExcursionsBase
import SkewRibbonAYB.ExcursionsBlock
import SkewRibbonAYB.ExcursionsCoefficient
import SkewRibbonAYB.ExcursionsConst
import SkewRibbonAYB.ExcursionsCore
import SkewRibbonAYB.ExcursionsCubic
import SkewRibbonAYB.ExcursionsExtend
import SkewRibbonAYB.ExcursionsInner
import SkewRibbonAYB.ExcursionsLengths
import SkewRibbonAYB.ExcursionsLists
import SkewRibbonAYB.ExcursionsPeriod
import SkewRibbonAYB.ExcursionsPrim
import SkewRibbonAYB.ExcursionsShift
import SkewRibbonAYB.ExcursionsStep
import SkewRibbonAYB.MatrixBorder
import SkewRibbonAYB.MatrixProper
import SkewRibbonAYB.MatrixRibbon
import SkewRibbonAYB.MatrixRiccati
import SkewRibbonAYB.MatrixSeries
import SkewRibbonAYB.Origin
import SkewRibbonAYB.OriginTau
import SkewRibbonAYB.OriginValues
import SkewRibbonAYB.Polarized
import SkewRibbonAYB.PrivatePeriod
import SkewRibbonAYB.PrivatePeriodCore
import SkewRibbonAYB.PrivatePeriodDefs
import SkewRibbonAYB.PrivatePeriodGraph
import SkewRibbonAYB.PrivatePeriodNat
import SkewRibbonAYB.RibbonWeight
import SkewRibbonAYB.Riccati
import SkewRibbonAYB.Subgroup

/-!
# A common-factor proof of ribbon Schur equivalence

Formalizes `shields-2026-skew-ribbon-ayb.tex`.  This file re-exports every module of the
development.
-/
