/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.PosRecordFinal
import SkewRibbonRecognition.Completion.PosReaderFinal

/-!
# `SelfInnerReaderPositive`, unconditionally

The reader case of `rt:self-inner` at a positive case-(a) finer with `v < w`: the record identity
(`posRecordIdentity`) and the level-zero Cramer values (`posLowValues`) give it.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem selfInnerReaderPositive : SelfInnerReaderPositive :=
  selfInnerReaderPositive_of_recordIdentity posRecordIdentity

theorem selfInnerReader : SelfInnerReader :=
  selfInnerReader_of_positive selfInnerReaderPositive

end SkewRibbonRecognition
