-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/Flags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/Flags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/Flags.lean (dependency closure of the cell admission)
import SkewGluing.Coding.Words
import SkewRibbonPeriod.Response.CapModel

/-!
# Full flags and the return and cap lists of a diagram

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames: the lists `I_R`, `C_R`, `I_L`,
`C_L`, `I_±`, `C_±`, `U_cap`, `V_cap`, `eq:cap-polynomials`).

The full flags `X = {N} ∪ I`, `Y = C ∪ {0}` of a connected diagram of span `N` are read off its
two boundary words: `I` is the set of positions `1 ≤ k < N` with `B_k = 1` (the last rows) and `C` the set with
`A_k = 1` (the first rows).  The relative index universe is `K = {0, …, c}`, and each list is the window of the
flag listed in the paper, translated into `K`.

Sorry-free.

**Differs from the paper's route.**  The paper takes the beta lists as primary; here they are
defined from the boundary words, which is how the coding of a composed chart reads them.  The
boundary height `H_k - H_{k-1} = A_k - B_k` is the step of the column flag minus the row flag.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

/-- The proper row flag `I = X ∖ {N}`: the positions `1 ≤ k < N` with `B_k = 1`. -/
def flagI (S : Diagram) : Finset ℤ :=
  (Finset.Ico 1 (span S : ℤ)).filter fun k => wordB S k = 1

/-- The proper column flag `C = Y ∖ {0}`: the positions `1 ≤ k < N` with `A_k = 1`. -/
def flagC (S : Diagram) : Finset ℤ :=
  (Finset.Ico 1 (span S : ℤ)).filter fun k => wordA S k = 1

/-- The window of a list in `[lo, hi]`, translated down by `off`. -/
def window (L : Finset ℤ) (lo hi off : ℤ) : Finset ℤ :=
  ((L.filter fun x => lo ≤ x ∧ x ≤ hi).image fun x => x - off)

theorem mem_window {L : Finset ℤ} {lo hi off y : ℤ} :
    y ∈ window L lo hi off ↔ off + y ∈ L ∧ lo ≤ off + y ∧ off + y ≤ hi := by
  unfold window
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simpa using ‹_›
  · rintro ⟨h, h1, h2⟩
    exact ⟨off + y, ⟨h, h1, h2⟩, by ring⟩

/-- The right return rows `I_R = (I ∩ [a, m]) - a`, `a = N - q - c`, `m = a + c`. -/
def IR (S : Diagram) (q c : ℤ) : Finset ℤ :=
  window (flagI S) ((span S : ℤ) - q - c) ((span S : ℤ) - q) ((span S : ℤ) - q - c)

/-- The right return columns `C_R`. -/
def CR (S : Diagram) (q c : ℤ) : Finset ℤ :=
  window (flagC S) ((span S : ℤ) - q - c) ((span S : ℤ) - q) ((span S : ℤ) - q - c)

/-- The left return rows `I_L = (I ∩ [q, q + c]) - q`. -/
def IL (S : Diagram) (q c : ℤ) : Finset ℤ := window (flagI S) q (q + c) q

/-- The left return columns `C_L`. -/
def CL (S : Diagram) (q c : ℤ) : Finset ℤ := window (flagC S) q (q + c) q

/-- The upper cap rows `I_+ = (I ∩ [N - c, N)) - (N - c)`. -/
def Iplus (S : Diagram) (c : ℤ) : Finset ℤ :=
  window (flagI S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c)

/-- The upper cap columns `C_+`. -/
def Cplus (S : Diagram) (c : ℤ) : Finset ℤ :=
  window (flagC S) ((span S : ℤ) - c) ((span S : ℤ) - 1) ((span S : ℤ) - c)

/-- The lower cap rows `I_- = I ∩ [1, c]`. -/
def Iminus (S : Diagram) (c : ℤ) : Finset ℤ := window (flagI S) 1 c 0

/-- The lower cap columns `C_- = C ∩ [1, c]`. -/
def Cminus (S : Diagram) (c : ℤ) : Finset ℤ := window (flagC S) 1 c 0

/-- The upper cap rows `U_cap = {c} ∪ I_+`. -/
def Ucap (S : Diagram) (c : ℤ) : Finset ℤ := insert c (Iplus S c)

/-- The lower cap columns `V_cap = {0} ∪ C_-`. -/
def Vcap (S : Diagram) (c : ℤ) : Finset ℤ := insert 0 (Cminus S c)

theorem mem_flagI {S : Diagram} {k : ℤ} :
    k ∈ flagI S ↔ 1 ≤ k ∧ k < (span S : ℤ) ∧ wordB S k = 1 := by
  simp [flagI, Finset.mem_filter, Finset.mem_Ico, and_assoc]

theorem mem_flagC {S : Diagram} {k : ℤ} :
    k ∈ flagC S ↔ 1 ≤ k ∧ k < (span S : ℤ) ∧ wordA S k = 1 := by
  simp [flagC, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- `I_+ ⊆ [0, c)`. -/
theorem Iplus_range {S : Diagram} {c y : ℤ} (hc : c ≤ span S) (h : y ∈ Iplus S c) :
    0 ≤ y ∧ y < c := by
  obtain ⟨h1, h2, h3⟩ := mem_window.mp h
  obtain ⟨-, h4, -⟩ := mem_flagI.mp h1
  omega

/-- `C_+ ⊆ [0, c)`. -/
theorem Cplus_range {S : Diagram} {c y : ℤ} (hc : c ≤ span S) (h : y ∈ Cplus S c) :
    0 ≤ y ∧ y < c := by
  obtain ⟨h1, h2, h3⟩ := mem_window.mp h
  obtain ⟨-, h4, -⟩ := mem_flagC.mp h1
  omega

/-- `I_- ⊆ [1, c]`. -/
theorem Iminus_range {S : Diagram} {c y : ℤ} (h : y ∈ Iminus S c) : 1 ≤ y ∧ y ≤ c := by
  obtain ⟨h1, h2, h3⟩ := mem_window.mp h
  omega

/-- `C_- ⊆ [1, c]`. -/
theorem Cminus_range {S : Diagram} {c y : ℤ} (h : y ∈ Cminus S c) : 1 ≤ y ∧ y ≤ c := by
  obtain ⟨h1, h2, h3⟩ := mem_window.mp h
  omega

/-- `c ∈ U_cap`, and every other member lies in `[0, c)`. -/
theorem Ucap_max {S : Diagram} {c : ℤ} (hc : c ≤ span S) :
    c ∈ Ucap S c ∧ ∀ y ∈ Ucap S c, y ≠ c → 0 ≤ y ∧ y < c := by
  refine ⟨Finset.mem_insert_self _ _, fun y hy hne => ?_⟩
  rcases Finset.mem_insert.mp hy with h | h
  · exact absurd h hne
  · exact Iplus_range hc h

/-- Every column of the upper cap lies below `c`, so `c ∉ C_+`. -/
theorem c_notMem_Cplus {S : Diagram} {c : ℤ} (hc : c ≤ span S) : c ∉ Cplus S c := fun h =>
  absurd (Cplus_range hc h).2 (lt_irrefl _)

end SkewRibbonPeriod.Response
