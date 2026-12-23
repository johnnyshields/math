/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.PosAssembleFinal
import SkewRibbonRecognition.Completion.PosReaderFinal
import SkewRibbonRecognition.Completion.PosPhaseSum
import SkewRibbonRecognition.Completion.PosCap
import SkewRibbonRecognition.Completion.PosCapStep
import SkewRibbonRecognition.Completion.PosSeed
import SkewRibbonRecognition.Completion.PosRotSpecial
import SkewRibbonRecognition.Completion.PosThetaRot
import SkewRibbonRecognition.Completion.PosRotSchur
import SkewRibbonRecognition.Completion.PosRotDet
import SkewRibbonRecognition.Completion.PosRotBridgeEZ
import SkewRibbonRecognition.Completion.PosRotFromFormula
import SkewRibbonRecognition.Completion.PosReaderDone

/-!
# Axiom footprint: the positive reader from the record identity
-/

#print axioms SkewRibbonRecognition.algebraicIndependent_smul_unit
#print axioms SkewRibbonRecognition.pos_sub_independent
#print axioms SkewRibbonRecognition.pos_free_independent'
#print axioms SkewRibbonRecognition.pos_transfer
#print axioms SkewRibbonRecognition.pos_L0
#print axioms SkewRibbonRecognition.pos_pole_step
#print axioms SkewRibbonRecognition.pos_core
#print axioms SkewRibbonRecognition.cellSchur_mem_lowLetters
#print axioms SkewRibbonRecognition.posQ_fixed_mem
#print axioms SkewRibbonRecognition.selfInnerReaderPositive_of_records
#print axioms SkewRibbonRecognition.posLow_core
#print axioms SkewRibbonRecognition.posLowValues
#print axioms SkewRibbonRecognition.selfInnerReaderPositive_of_recordIdentity
#print axioms SkewRibbonRecognition.pos_s_add_t
#print axioms SkewRibbonRecognition.pos_cap_exists
#print axioms SkewRibbonRecognition.qSz_chart
#print axioms SkewRibbonRecognition.posHPn_chart
#print axioms SkewRibbonRecognition.pos_cap_step
#print axioms SkewRibbonRecognition.relP_sub
#print axioms SkewRibbonRecognition.pos_relP_delta
#print axioms SkewRibbonRecognition.posRecordIdentity_of_unit
#print axioms SkewRibbonRecognition.selfInnerReaderPositive_of_unit
#print axioms SkewRibbonRecognition.pos_adj_symm
#print axioms SkewRibbonRecognition.pos_theta_cofactor
#print axioms SkewRibbonRecognition.pos_pi_theta
#print axioms SkewRibbonRecognition.pos_schur_entry
#print axioms SkewRibbonRecognition.qSz_lattice
#print axioms SkewRibbonRecognition.pos_schur_chart
#print axioms SkewRibbonRecognition.posZmat_det
#print axioms SkewRibbonRecognition.posZmat_adjugate
#print axioms SkewRibbonRecognition.posZmat_apply
#print axioms SkewRibbonRecognition.mem_native_window
#print axioms SkewRibbonRecognition.mem_eIM_pos
#print axioms SkewRibbonRecognition.mem_eCM_pos
#print axioms SkewRibbonRecognition.posZ_eq_qSz
#print axioms SkewRibbonRecognition.pos_hBC
#print axioms SkewRibbonRecognition.pos_hCB
#print axioms SkewRibbonRecognition.posEZ_eq_psi
#print axioms SkewRibbonRecognition.posRecordIdentityUnit_of_formula
#print axioms SkewRibbonRecognition.selfInnerReaderPositive_of_formula
#print axioms SkewRibbonRecognition.posRecordIdentity
#print axioms SkewRibbonRecognition.selfInnerReaderPositive
#print axioms SkewRibbonRecognition.selfInnerReader
