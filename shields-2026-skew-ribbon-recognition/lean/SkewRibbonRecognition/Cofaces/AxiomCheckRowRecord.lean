/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.RowRecordOrder
import SkewRibbonRecognition.Cofaces.RowRecordCoframe
import SkewRibbonRecognition.Cofaces.RowRecordFlags
import SkewRibbonRecognition.Cofaces.RowRecordOrdinary
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF
import SkewRibbonRecognition.Cofaces.RowRecordBlock
import SkewRibbonRecognition.Cofaces.RowRecordGen
import SkewRibbonRecognition.Cofaces.RightRecordOrder

/-!
# Axiom check: the first two orders of the left record

Sorry-free.
-/

#print axioms SkewRibbonRecognition.Comparison.fixedBlock_det_isUnit
#print axioms SkewRibbonRecognition.Comparison.leftRecord_order_zero
#print axioms SkewRibbonRecognition.Comparison.leftRecord_order_one
#print axioms SkewRibbonRecognition.Comparison.leftRecord_order_zero_eq
#print axioms SkewRibbonRecognition.Comparison.leftRecord_private_eq_coframe
#print axioms SkewRibbonRecognition.Comparison.leftRecord_private_of_flags
#print axioms SkewRibbonRecognition.ordinary_row_flag
#print axioms SkewRibbonRecognition.ordinary_col_flag
#print axioms SkewRibbonRecognition.ordinary_private_count
#print axioms SkewRibbonRecognition.Comparison.mem_image_listOf
#print axioms SkewRibbonRecognition.cfF_relation
#print axioms SkewRibbonRecognition.cfF_ne_zero
#print axioms SkewRibbonRecognition.ordinary_blockZero_det_ne_zero
#print axioms SkewRibbonRecognition.leftRecord_private_ordinary
#print axioms SkewRibbonRecognition.cfK_relation
#print axioms SkewRibbonRecognition.ordinary_blockZero_det_ne_zero_gen
#print axioms SkewRibbonRecognition.leftRecord_private_ordinary_gen
#print axioms SkewRibbonRecognition.Comparison.solveBlock_spec
#print axioms SkewRibbonRecognition.Comparison.solveBlock_unique
#print axioms SkewRibbonRecognition.Comparison.fixedBlock_inv_mulVec_coeff
#print axioms SkewRibbonRecognition.cfK_relation_det
#print axioms SkewRibbonRecognition.leftRecord_private_ordinary_det
