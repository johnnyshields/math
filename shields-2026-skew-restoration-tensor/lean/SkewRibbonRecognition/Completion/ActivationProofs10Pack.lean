-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pack.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pack.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Pack.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Delta
import SkewRibbonRecognition.Completion.ActivationProofs10Pattern

/-!
# The compound identity of the actual mixed source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).
`MxPack μ s t` collects the equivalences of the block matrix of the mixed source `μ.E` with the
sorted Jacobi--Trudi matrices of `μ.E` and of its two-copy diagram, and with the low and high mark
blocks.  `MxPack.identity` is the compound identity of the source over `Λ`, with its three sorting
signs, and `MxPack.exists` shows a pack exists for every legal mixed mark.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

/-- The sorting data of the block matrix of a mixed source. -/
structure MxPack (μ : MarkedInner) (s t : ℤ) where
  up : mxB μ ≃ mxG μ ⊕ Unit
  cm : mxG μ ⊕ Unit ≃ mxB μ
  vals : MxVals (letterOf fracLetters) up cm μ.period (mxRho μ) (mxColV μ s t)
  hs : mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s
  er : MxI (mxG μ) (mxK μ) (mxB μ) ≃ Fin ((cellProfile μ.E).1 + 1)
  ec : MxI (mxG μ) (mxK μ) (mxB μ) ≃ Fin ((cellProfile μ.E).1 + 1)
  her : ∀ x, (cellProfile μ.E).2.xi (er x) = mxRho μ x
  hec : ∀ y, (cellProfile μ.E).2.zeta (ec y) = mxColV μ s t y
  erZ : (MxI (mxG μ) (mxK μ) (mxB μ) ⊕ MxA (mxG μ) (mxK μ)) ≃
    Fin ((cellProfile (twoCopy μ)).1 + 1)
  ecZ : (MxI (mxG μ) (mxK μ) (mxB μ) ⊕ MxA (mxG μ) (mxK μ)) ≃
    Fin ((cellProfile (twoCopy μ)).1 + 1)
  herZ : ∀ x, (cellProfile (twoCopy μ)).2.xi (erZ x) = zRho μ.period (mxRho μ) x
  hecZ : ∀ y, (cellProfile (twoCopy μ)).2.zeta (ecZ y) = zCol μ.period cm (mxColV μ s t) y

namespace MxPack

variable {μ : MarkedInner} {s t : ℤ}

/-- The sorting sign of the block matrix. -/
noncomputable def sM (P : MxPack μ s t) : ℤ := permSign (P.ec.trans P.er.symm)

/-- The sign of the low block `G_t`. -/
noncomputable def sG (P : MxPack μ s t) : ℤ := permSign (P.cm.trans P.up)

/-- The sign of the two-copy block matrix. -/
noncomputable def sZ (P : MxPack μ s t) : ℤ := permSign (P.ecZ.trans P.erZ.symm)

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

theorem nonempty : Nonempty (MxPack μ s t) := by
  obtain ⟨up, cm, hV, hs⟩ := mxVals_exists' hl hc hph (letterOf fracLetters)
    (fun n hn => letterOf_of_neg _ hn)
  obtain ⟨er, ec, her, hec⟩ := mxSource_reindex hl hc hph
  have hF : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨erZ, herZ⟩ := exists_equiv_of_values (zRho μ.period (mxRho μ))
    (cellProfile (twoCopy μ)).2.xi (zRho_inj hl hc hph)
    (cellProfile (twoCopy μ)).2.xi_strictAnti.injective
    fun v => by rw [zRho_range hl hc hph, Endpoints.mem_betaX_iff]
  obtain ⟨ecZ, hecZ⟩ := exists_equiv_of_values (zCol μ.period cm (mxColV μ s t))
    (cellProfile (twoCopy μ)).2.zeta (zCol_inj hl hc hph cm hs)
    (cellProfile (twoCopy μ)).2.zeta_strictAnti.injective
    fun v => by rw [zCol_range hl hc hph cm hs, Endpoints.mem_betaY_iff]
  exact ⟨⟨up, cm, hV, hs, er, ec, her, hec, erZ, ecZ, herZ, hecZ⟩⟩

/-- **The compound identity of the actual mixed source**, over `Λ`, with its sorting signs. -/
theorem identity (P : MxPack μ s t) :
    lamKt (mxRho μ) (mxColV μ s t) * raisedTrace (cellProfile μ.E).2 μ.period -
        cellSchur μ.E * lamAt μ.period (mxRho μ) (mxColV μ s t) =
      ((-(P.sM * P.sG * P.sZ) : ℤ) : Lambda) * (lamH (mxRho μ) (mxColV μ s t)).det *
        cellSchur (twoCopy μ) := by
  obtain ⟨hY, hZ⟩ := mxZ_conditions hl hc hph P.cm P.hs P.up
  obtain ⟨hH, hN, hG⟩ := mxBlocks_ne_zero hl hc hph
  exact mixed_compound_lambda P.vals hY hZ hH hN hG hl.1.1 (hl.isConnectedSkew_compose row2_connected)
    P.er P.ec P.erZ P.ecZ P.her P.hec P.herZ P.hecZ

end MxPack

end SkewRibbonRecognition.Comparison
