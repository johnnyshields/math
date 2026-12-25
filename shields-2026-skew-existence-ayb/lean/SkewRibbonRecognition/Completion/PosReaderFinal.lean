/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosReaderFinal.lean (cited clock)
import SkewRibbonRecognition.Completion.PosAssembleFinal
import SkewRibbonRecognition.Completion.PosLowValues

/-!
# The positive reader from the record identity alone

`SelfInnerReaderPositive` follows from `PosRecordIdentity` (the records in chart language): the
low values (`posLowValues`) are proved, by Cramer's rule on the level-zero system.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem selfInnerReaderPositive_of_recordIdentity (hRec : PosRecordIdentity) :
    SelfInnerReaderPositive :=
  selfInnerReaderPositive_of_records hRec posLowValues

end SkewRibbonRecognition
