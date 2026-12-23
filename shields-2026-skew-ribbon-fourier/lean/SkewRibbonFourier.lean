/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Assembly
import SkewRibbonFourier.AxiomCheck
import SkewRibbonFourier.Conductor
import SkewRibbonFourier.Counting
import SkewRibbonFourier.Grid.ColumnComparison
import SkewRibbonFourier.Grid.ColumnDiff
import SkewRibbonFourier.Grid.ColumnOps
import SkewRibbonFourier.Grid.ColumnPeriod
import SkewRibbonFourier.Grid.ColumnResponse
import SkewRibbonFourier.Grid.Data
import SkewRibbonFourier.Grid.Defs
import SkewRibbonFourier.Grid.Fourier
import SkewRibbonFourier.Grid.GridDivisors
import SkewRibbonFourier.Grid.GridLemma
import SkewRibbonFourier.Grid.Joins
import SkewRibbonFourier.Grid.MarkedSeries
import SkewRibbonFourier.Grid.RowGrid
import SkewRibbonFourier.Grid.RowSeries
import SkewRibbonFourier.Homometry
import SkewRibbonFourier.Nonpalindromic
import SkewRibbonFourier.Orientation
import SkewRibbonFourier.OrientationFinal
import SkewRibbonFourier.Period
import SkewRibbonFourier.Setting
import SkewRibbonFourier.SpectralSupport
import SkewRibbonFourier.Spectrum

/-! # A Fourier proof of ribbon Schur equivalence

Root re-export of `SkewRibbonFourier`: formalizes `shields-2026-skew-ribbon-fourier.tex`. -/
