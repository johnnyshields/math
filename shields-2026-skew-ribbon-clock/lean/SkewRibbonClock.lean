/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Assembly
import SkewRibbonClock.AxiomCheck
import SkewRibbonClock.Bridge.Boundary
import SkewRibbonClock.Bridge.BoundaryProduct
import SkewRibbonClock.Bridge.Eval
import SkewRibbonClock.Bridge.Independence
import SkewRibbonClock.Bridge.Series
import SkewRibbonClock.Bridge.Terminal
import SkewRibbonClock.CanonicalSuffix
import SkewRibbonClock.CommonInner
import SkewRibbonClock.Core.DerivativeOrder
import SkewRibbonClock.Core.DescentStruct
import SkewRibbonClock.Core.FirstPeriod
import SkewRibbonClock.Core.GenericOrders
import SkewRibbonClock.Core.GridDescent
import SkewRibbonClock.Core.Mcoef
import SkewRibbonClock.Core.Mixed
import SkewRibbonClock.Core.Profile
import SkewRibbonClock.Core.ProfileExists
import SkewRibbonClock.Core.Propagation
import SkewRibbonClock.Core.Repetition
import SkewRibbonClock.Core.RepetitionConds
import SkewRibbonClock.Core.RepetitionDescent
import SkewRibbonClock.Core.RepetitionLayer
import SkewRibbonClock.Core.RepetitionPeriod
import SkewRibbonClock.Core.Setting
import SkewRibbonClock.Core.SignedSupport
import SkewRibbonClock.Core.SpecializedColumn
import SkewRibbonClock.Core.Support
import SkewRibbonClock.Core.SupportRemark
import SkewRibbonClock.Core.ZModSubgroup
import SkewRibbonClock.GenericFactor
import SkewRibbonClock.GenericSuffix
import SkewRibbonClock.PairedLists
import SkewRibbonClock.SharedFactor
import SkewRibbonClock.StrictExample

/-! # Ribbon Schur equivalence by mixed derivatives

Root re-export of `SkewRibbonClock`: formalizes `shields-2026-skew-ribbon-clock.tex`. -/
