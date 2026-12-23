/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Action
import SkewRibbonCuts.ActionDefs
import SkewRibbonCuts.ActionExample
import SkewRibbonCuts.ActionGlue
import SkewRibbonCuts.ActionLayer
import SkewRibbonCuts.Assembly
import SkewRibbonCuts.AxiomCheck
import SkewRibbonCuts.Bridge
import SkewRibbonCuts.Buffer
import SkewRibbonCuts.ClassAction
import SkewRibbonCuts.Clips
import SkewRibbonCuts.CommonInner
import SkewRibbonCuts.CommonInnerAux
import SkewRibbonCuts.Contacts
import SkewRibbonCuts.ContactsWindow
import SkewRibbonCuts.Defs
import SkewRibbonCuts.DivisorSampling
import SkewRibbonCuts.Examples
import SkewRibbonCuts.ExamplesCompute
import SkewRibbonCuts.ExamplesObstruction
import SkewRibbonCuts.ExamplesPitch
import SkewRibbonCuts.ExceptionalPairs
import SkewRibbonCuts.Exchange
import SkewRibbonCuts.ExchangeW
import SkewRibbonCuts.Finest
import SkewRibbonCuts.Fold
import SkewRibbonCuts.FoldCore
import SkewRibbonCuts.FoldCount
import SkewRibbonCuts.FoldFull
import SkewRibbonCuts.Graph
import SkewRibbonCuts.InsertionCollapse
import SkewRibbonCuts.InsertionCount
import SkewRibbonCuts.InsertionDefs
import SkewRibbonCuts.InsertionGaps
import SkewRibbonCuts.JointLabels
import SkewRibbonCuts.Layer
import SkewRibbonCuts.LayerCanon
import SkewRibbonCuts.Lift
import SkewRibbonCuts.LiftInner
import SkewRibbonCuts.NodeTransport
import SkewRibbonCuts.Obstruction
import SkewRibbonCuts.ObstructionFitted
import SkewRibbonCuts.ObstructionPeriod
import SkewRibbonCuts.ObstructionWord
import SkewRibbonCuts.OneCrossing
import SkewRibbonCuts.Ordinal
import SkewRibbonCuts.Ordinary
import SkewRibbonCuts.PairInventory
import SkewRibbonCuts.Positions
import SkewRibbonCuts.Prefix
import SkewRibbonCuts.PrescribedImage
import SkewRibbonCuts.PuncturedBuffer
import SkewRibbonCuts.RecursiveBuffer
import SkewRibbonCuts.RecursiveExchange
import SkewRibbonCuts.ResidueCopies
import SkewRibbonCuts.Residues
import SkewRibbonCuts.ResiduesAux
import SkewRibbonCuts.ResiduesReq
import SkewRibbonCuts.ReturnPath
import SkewRibbonCuts.RunFibers
import SkewRibbonCuts.RunTree
import SkewRibbonCuts.ShortTest
import SkewRibbonCuts.Transport
import SkewRibbonCuts.TransportHybrid
import SkewRibbonCuts.TransportLabels
import SkewRibbonCuts.TransportMarked
import SkewRibbonCuts.TreeAction
import SkewRibbonCuts.TripleStep
import SkewRibbonCuts.Unit
import SkewRibbonCuts.UnitMark
import SkewRibbonCuts.UnitSums

/-!
# Gap positions in coarsenings of Schur-equivalent ribbons

Root re-export of the formalization of `shields-2026-skew-ribbon-cuts.tex`.
-/
