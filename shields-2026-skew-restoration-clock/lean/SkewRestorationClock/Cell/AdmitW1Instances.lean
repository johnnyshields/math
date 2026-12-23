/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.Admission

/-!
# Explicit legal marks of width one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`).

Three connected skew diagrams `K` of span `p + 1` with `H_K(1) = H_K(p - 1) = 1`, found by an
enumeration of all such diagrams (`p = 3, 4, 5`: every one carries exactly one legal mark of width
one, and every diagram of span `p + 1` with `H_K(1) ≠ 1` or `H_K(p - 1) ≠ 1` carries none), and the
legal mark `(K, {sw K}, ne K - sw K, case)` of each, decided in the kernel:

* `p = 3`, case (c) (mixed): `K = {(0,1), (1,1), (2,0), (2,1)}`;
* `p = 3`, case (a): `K = {(0,1), (0,2), (1,0), (1,1)}`;
* `p = 5`, case (c), eight cells.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words

/-- A mixed width-one mark of pitch `3`. -/
theorem admits_w1_p3_c :
    AdmitsLegalMark 3 1 ({(0, 1), (1, 1), (2, 0), (2, 1)} : Diagram) :=
  ⟨⟨({(0, 1), (1, 1), (2, 0), (2, 1)} : Diagram), {(2, 0)}, (-2, 1), .c⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, 0, by decide +kernel⟩

/-- An ordinary width-one mark of pitch `3`. -/
theorem admits_w1_p3_a :
    AdmitsLegalMark 3 1 ({(0, 1), (0, 2), (1, 0), (1, 1)} : Diagram) :=
  ⟨⟨({(0, 1), (0, 2), (1, 0), (1, 1)} : Diagram), {(1, 0)}, (-1, 2), .a⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, 0, by decide +kernel⟩

/-- A mixed width-one mark of pitch `5`. -/
theorem admits_w1_p5_c :
    AdmitsLegalMark 5 1
      ({(0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)} : Diagram) :=
  ⟨⟨({(0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)} : Diagram), {(3, 0)},
    (-3, 2), .c⟩, by decide +kernel, by decide +kernel, by decide +kernel, 0,
    by decide +kernel⟩

end SkewRestorationClock.Cell
