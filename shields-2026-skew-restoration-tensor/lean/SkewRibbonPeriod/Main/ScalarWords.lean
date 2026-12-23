-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/ScalarWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/ScalarWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/ScalarWords.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeParent

/-!
# One synchronized word synchronizes both

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, the last step of the proof of `thm:scalar-synchronization`): "Since the private
core words agree, this is the first inclusion in `eq:unit-inclusion`."

In the hard domain the larger-period parent has `𝒫(g, c)` (`wholeParentP`), so the height increment
`A_k - B_k` of the boundary words is `g`-periodic on the open middle, hence `q`-periodic for
`q = B g` (`hasP_increment_shift`).  A one-directional comparison of one word under the `q`-shift
is then the same comparison of the other word (`words_sync_of_one`).  So `ScalarSynchronization`
follows from `OneWordSynchronization`, which asks for one word only
(`scalarSynchronization_of_oneWord`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- `thm:scalar-synchronization` on one boundary word: in the hard domain one of the two original
boundary words of `F` is monotone in one direction under the `q`-shift on the open middle. -/
def OneWordSynchronization : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    (∀ k, r < k → k + B * g < L * g → wordB F ((k + B * g : ℕ) : ℤ) ≤ wordB F (k : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g → wordB F (k : ℤ) ≤ wordB F ((k + B * g : ℕ) : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g → wordA F ((k + B * g : ℕ) : ℤ) ≤ wordA F (k : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g → wordA F (k : ℤ) ≤ wordA F ((k + B * g : ℕ) : ℤ))

/-- Under `𝒫(g, r)` the height increment is invariant under every shift by a multiple of `g` that
stays in the open middle. -/
theorem hasP_increment_shift {S : Diagram} {g r L : ℕ} (h : HasP S g r)
    (hspan : span S = L * g + r) (hrg : r < g) (m : ℕ) {k : ℕ} (hk : r < k)
    (hkm : k + m * g < L * g) :
    wordA S ((k + m * g : ℕ) : ℤ) - wordB S ((k + m * g : ℕ) : ℤ) =
      wordA S (k : ℤ) - wordB S (k : ℤ) := by
  obtain ⟨-, -, -, hper, -⟩ := h
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by nlinarith)
    have h2 := hper (k + m * g) (by nlinarith) (by rw [hdiv]; nlinarith)
    rw [show k + (m + 1) * g = k + m * g + g by ring, h2, h1]

/-- In the hard domain the height increment of `F` is `q`-periodic on the open middle. -/
theorem increment_q_periodic {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {A B g L r : ℕ} (hd1 : markKind χ.ω = .distinct) (hd2 : markKind χ'.ω = .distinct)
    (hDl : IsLine χ.D) (hCl : IsLine χ'.D) (hpA : c.p = A * g) (hqB : c.q = B * g)
    (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B) (hspan : span F = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) {k : ℕ} (hk : r < k) (hkq : k + B * g < L * g) :
    wordA F ((k + B * g : ℕ) : ℤ) - wordB F ((k + B * g : ℕ) : ℤ) =
      wordA F (k : ℤ) - wordB F (k : ℤ) := by
  have hP := (wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg).1
  obtain ⟨t, hF⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hP.1
  have hsp : span χ.parent = L * g + r := by rw [← hspan, hF, span_translate]
  have key := hasP_increment_shift hP hsp hrg B hk hkq
  have hlt : ∀ j : ℕ, j ≤ k + B * g → (j : ℤ) < (span χ.parent : ℤ) := by
    intro j hj; rw [hsp]; push_cast; omega
  have tr : ∀ j : ℕ, r < j → j ≤ k + B * g →
      wordA F (j : ℤ) = wordA χ.parent j ∧ wordB F (j : ℤ) = wordB χ.parent j := by
    intro j hj hj'
    rw [hF]
    exact ⟨wordA_translate hS t (by omega) (hlt j hj'), wordB_translate hS t (by omega) (hlt j hj')⟩
  rw [(tr _ (by omega) le_rfl).1, (tr _ (by omega) le_rfl).2, (tr k hk (by omega)).1,
    (tr k hk (by omega)).2]
  exact key

/-- **One word synchronizes both.** -/
theorem scalarSynchronization_of_oneWord (h : OneWordSynchronization) : ScalarSynchronization := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hI := fun {k : ℕ} (hk : r < k) (hkq : k + B * g < L * g) =>
    increment_q_periodic c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg hk hkq
  rcases h c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg with hX | hX | hY | hY
  · exact ⟨Or.inl fun k hk hkq => by have := hI hk hkq; have := hX k hk hkq; linarith,
      Or.inl hX⟩
  · exact ⟨Or.inr fun k hk hkq => by have := hI hk hkq; have := hX k hk hkq; linarith,
      Or.inr hX⟩
  · exact ⟨Or.inl hY, Or.inl fun k hk hkq => by have := hI hk hkq; have := hY k hk hkq; linarith⟩
  · exact ⟨Or.inr hY, Or.inr fun k hk hkq => by have := hI hk hkq; have := hY k hk hkq; linarith⟩

/-- **`thm:main`**, with the scalar synchronization reduced to one boundary word. -/
theorem period_rigidity_oneWord (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hOW : OneWordSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_lift hRC hNL hEmp hZ1 hZ2 hTwo hOne hSync (scalarSynchronization_of_oneWord hOW)
    hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
