/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Final
import SkewRibbonPeriod.Main.UnconditionalWrappers
import SkewRibbonPeriod.Main.PeriodRigidityUnconditional
import SkewRibbonPeriod.Coincident.Clock.PrivateProof

/-!
# What the alternative scalar delivers: the private `q`-comparison and the minimum contradiction

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, last sentence): "In all cases the full
private `q`-comparison and the original minimum contradiction follow."  The proof of the
proposition reads: "The cap modifications preserve every position `c < k < a`.  Hence these
conclusions give all the original private comparisons used in `lem:cycles`.  That lemma and
`thm:fold` construct the legal same-parent gcd chart before its improved score is compared with
the original prescribed minimum."

The private `q`-comparison is the content of `thm:scalar-synchronization`, "these conclusions supply
every private comparison `c < k < a`": on the open middle `r < k`, `k + q < L g` of the source, the
boundary word `B` is monotone under the shift by `q` in one direction, or the word `A` is
(`OneWordAt`, the single-comparison form of `OneWordSynchronization`).  The set-level conclusions
of `alternative_scalar` give it, with the private core words agreeing because the boundary
increments are `q`-periodic (`increment_q_periodic`):

* ordinary: `Ê = F̂` makes the row membership of `k` and of `k + q` coincide (`ordinary_words`);
* mixed `10`: `Z_F̂ ⊆ Z_Ê` gives `1_{k+q ∈ X} ≤ 1_{k ∈ X}` (`mixed10_words`);
* mixed `01`: `Z_Ê ⊆ Z_F̂` gives `1_{k ∈ X} ≤ 1_{k+q ∈ X}` (`mixed01_words`).

`oneWordAt_of_alternative` is that implication on an actual comparison, `oneWordSynchronization_alt`
the resulting `OneWordSynchronization`, and `period_rigidity_alternative` the original minimum
contradiction: `lem:cycles` and `thm:fold` are consumed through `period_rigidity_oneWord`, so the
cap-sign route and the alternative route end in the same statement.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate Finset

/-- **The private `q`-comparison of one comparison** (`thm:scalar-synchronization`): the body of
`OneWordSynchronization` at fixed data `F, B, g, L, r`. -/
def OneWordAt (F : Diagram) (B g L r : ℕ) : Prop :=
  (∀ k, r < k → k + B * g < L * g →
      wordB F ((k + B * g : ℕ) : ℤ) ≤ wordB F (k : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g →
      wordB F (k : ℤ) ≤ wordB F ((k + B * g : ℕ) : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g →
      wordA F ((k + B * g : ℕ) : ℤ) ≤ wordA F (k : ℤ)) ∨
    (∀ k, r < k → k + B * g < L * g →
      wordA F (k : ℤ) ≤ wordA F ((k + B * g : ℕ) : ℤ))

section Words

variable {S : Diagram} {q r M : ℕ} {σ τ : ℤ}

theorem bits10 (X Y : Finset ℤ) (k q : ℤ)
    (key : Alt.bit Y (k + q) - Alt.bit X (k + q) = Alt.bit Y k - Alt.bit X k)
    (hZ : k + q ∈ X → k + q ∈ Y → k ∈ X) : Alt.bit X (k + q) ≤ Alt.bit X k := by
  unfold Alt.bit at key ⊢
  by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y <;> by_cases hx' : k + q ∈ X <;>
    by_cases hy' : k + q ∈ Y <;> simp [hx, hy, hx', hy'] at key ⊢
  exact hx (hZ hx' hy')

theorem bits01 (X Y : Finset ℤ) (k q : ℤ)
    (key : Alt.bit Y (k + q) - Alt.bit X (k + q) = Alt.bit Y k - Alt.bit X k)
    (hZ : k ∈ X → k ∈ Y → k + q ∈ X) : Alt.bit X k ≤ Alt.bit X (k + q) := by
  unfold Alt.bit at key ⊢
  by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y <;> by_cases hx' : k + q ∈ X <;>
    by_cases hy' : k + q ∈ Y <;> simp [hx, hy, hx', hy'] at key ⊢
  exact hx' (hZ hx hy)

/-- Ordinary case: `Ê = F̂` makes the row membership of `k` and of `k + q` coincide. -/
theorem ordinary_words (hS : IsConnectedSkew S) (hspan : span S = M + r)
    (h : AltOrdStmt S q r σ τ) (hσ : 0 ≤ σ) {k : ℕ} (hk : r < k) (hkq : k + q < M) :
    wordB S ((k + q : ℕ) : ℤ) = wordB S (k : ℤ) := by
  obtain ⟨h1, -⟩ := h
  have hN : (span S : ℤ) = (cellProfile S).2.xi 0 := span_eq_xi_zero hS
  have hsZ : (span S : ℤ) = M + r := by rw [hspan]; push_cast; ring
  have hmem := Finset.ext_iff.mp h1 (k : ℤ)
  rw [mem_rowsEg, mem_rowsF'] at hmem
  have hne : (k : ℤ) ≠ (cellProfile S).2.xi 0 - (q : ℤ) - r + σ := by omega
  have e : ((k + q : ℕ) : ℤ) = (k : ℤ) + q := by push_cast; ring
  rw [e, ← bit_xi hS (by omega) (by omega), ← bit_xi hS (by omega) (by omega)]
  unfold Alt.bit
  by_cases hx : (k : ℤ) ∈ univ.image (cellProfile S).2.xi
  · have : (k : ℤ) + q ∈ univ.image (cellProfile S).2.xi :=
      (hmem.mp (Or.inr ⟨hx, by omega⟩)).2
    simp [hx, this]
  · have hx' : (k : ℤ) + q ∉ univ.image (cellProfile S).2.xi := fun hh =>
      hx ((hmem.mpr ⟨by omega, hh⟩).resolve_left hne).1
    simp [hx, hx']

/-- Mixed state `10`: `Z_F̂ ⊆ Z_Ê` and `q`-periodic increments give `B_{k+q} ≤ B_k`. -/
theorem mixed10_words (hS : IsConnectedSkew S) (hspan : span S = M + r)
    (hper : ∀ k : ℕ, r < k → k + q < M →
      wordA S ((k + q : ℕ) : ℤ) - wordB S ((k + q : ℕ) : ℤ) = wordA S (k : ℤ) - wordB S (k : ℤ))
    (h : AltMix10Stmt S q r σ τ) {k : ℕ} (hk : r < k) (hkq : k + q < M) :
    wordB S ((k + q : ℕ) : ℤ) ≤ wordB S (k : ℤ) := by
  have hN : (span S : ℤ) = (cellProfile S).2.xi 0 := span_eq_xi_zero hS
  have hsZ : (span S : ℤ) = M + r := by rw [hspan]; push_cast; ring
  have key := hper k hk hkq
  have e : ((k + q : ℕ) : ℤ) = (k : ℤ) + q := by push_cast; ring
  rw [e] at key ⊢
  rw [← bit_xi hS (by omega) (by omega), ← bit_xi hS (by omega) (by omega)]
  rw [← bit_zeta hS (by omega) (by omega), ← bit_zeta hS (by omega) (by omega),
    ← bit_xi hS (by omega) (by omega), ← bit_xi hS (by omega) (by omega)] at key
  unfold AltMix10Stmt at h
  refine bits10 _ _ _ _ key fun hx hy => ?_
  have := h (x := (k : ℤ)) (mem_inter.mpr ⟨mem_rowsF'.mpr ⟨by omega, hx⟩,
    mem_colsFg'.mpr (Or.inr ⟨by omega, hy⟩)⟩)
  exact (Alt.mem_rowsE10.mp (mem_inter.mp this).1).1

/-- Mixed state `01`: `Z_Ê ⊆ Z_F̂` and `q`-periodic increments give `B_k ≤ B_{k+q}`. -/
theorem mixed01_words (hS : IsConnectedSkew S) (hspan : span S = M + r)
    (hper : ∀ k : ℕ, r < k → k + q < M →
      wordA S ((k + q : ℕ) : ℤ) - wordB S ((k + q : ℕ) : ℤ) = wordA S (k : ℤ) - wordB S (k : ℤ))
    (h : AltMix01Stmt S q r σ τ) {k : ℕ} (hk : r < k) (hkq : k + q < M) :
    wordB S (k : ℤ) ≤ wordB S ((k + q : ℕ) : ℤ) := by
  have hN : (span S : ℤ) = (cellProfile S).2.xi 0 := span_eq_xi_zero hS
  have hsZ : (span S : ℤ) = M + r := by rw [hspan]; push_cast; ring
  have key := hper k hk hkq
  have e : ((k + q : ℕ) : ℤ) = (k : ℤ) + q := by push_cast; ring
  rw [e] at key ⊢
  rw [← bit_xi hS (by omega) (by omega), ← bit_xi hS (by omega) (by omega)]
  rw [← bit_zeta hS (by omega) (by omega), ← bit_zeta hS (by omega) (by omega),
    ← bit_xi hS (by omega) (by omega), ← bit_xi hS (by omega) (by omega)] at key
  unfold AltMix01Stmt at h
  refine bits01 _ _ _ _ key fun hx hy => ?_
  have := h (x := (k : ℤ)) (mem_inter.mpr ⟨mem_rowsEg.mpr (Or.inr ⟨hx, by omega⟩),
    mem_colsE.mpr ⟨hy, by omega⟩⟩)
  exact (Alt.mem_rowsF01.mp (mem_inter.mp this).1).2.2

end Words

section Comparison

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **`prop:alternative-scalar`, last sentence, private `q`-comparison.**  The conclusions of
`alternative_scalar` imply the private `q`-comparison of `thm:scalar-synchronization` on the open
middle of the source. -/
theorem oneWordAt_of_alternative (x : CapCtx c A B g L r σ τ) : OneWordAt F B g L r := by
  have hFc := connected_source x
  have hg : 0 < g := by have := x.hrg; omega
  have hq : 0 < B * g := Nat.mul_pos (by have := x.hB2; omega) hg
  have hper : ∀ k : ℕ, r < k → k + B * g < L * g →
      wordA F ((k + B * g : ℕ) : ℤ) - wordB F ((k + B * g : ℕ) : ℤ) =
        wordA F (k : ℤ) - wordB F (k : ℤ) := fun k hk hkq =>
    increment_q_periodic c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hB2 x.hcop x.hspan x.hr0 x.hrg
      hk hkq
  obtain ⟨hO, hM⟩ := alternative_scalar x
  by_cases hm : χ'.ω.case.IsMixed
  · rcases hM hm with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inl fun k hk hkq => mixed10_words hFc x.hspan hper h hk hkq
    · exact Or.inr (Or.inl fun k hk hkq =>
        mixed01_words hFc x.hspan hper h hk hkq)
  · obtain ⟨S, hS, -, h⟩ := hO hm
    rcases hS with rfl | rfl
    · exact Or.inl fun k hk hkq =>
        (ordinary_words hFc x.hspan h x.hσ0 hk hkq).le
    · have hAc := isConnectedSkew_antitranspose hFc
      have hsA : span (antitranspose F) = L * g + r := by
        rw [span_antitranspose]; exact x.hspan
      have hsZ : (span F : ℤ) = ((L * g : ℕ) : ℤ) + r := by rw [x.hspan]; push_cast; ring
      refine Or.inr (Or.inr (Or.inl fun k hk hkq => ?_))
      have h1 := ordinary_words hAc hsA h x.hσ0 hk hkq
      have hkq' : ((k + B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by exact_mod_cast hkq
      have hk' : (r : ℤ) < k := by exact_mod_cast hk
      rw [wordB_antitranspose hFc (by omega) (by omega),
        wordB_antitranspose hFc (by omega) (by omega)] at h1
      omega

end Comparison

/-- **`OneWordSynchronization` from the alternative scalar.**  Every comparison in the hard domain
carries the cap profile of its source (`capProfileStatement`), which with the data of the
comparison is the context of `alternative_scalar`; the private `q`-comparison follows. -/
theorem oneWordSynchronization_alt : OneWordSynchronization := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  obtain ⟨σ, τ, h1, h2, h3, h4, hpr⟩ := capProfileStatement c hd1 hd2 hDl hCl hpA hqB hBA hB2
    hcop hspan hr0 hrg
  exact oneWordAt_of_alternative
    (c := c) (σ := σ) (τ := τ) ⟨hd1, hd2, hDl, hCl, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg,
      h1, h2, h3, h4, hpr⟩

/-- **`prop:alternative-scalar`, last sentence: the original minimum contradiction.**  The
private `q`-comparison supplied by the alternative scalar feeds `lem:cycles` and `thm:fold`
(`period_rigidity_oneWord`), whose conclusion contradicts a strictly smaller period for the same
Schur function: `thm:main`. -/
theorem period_rigidity_alternative
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_oneWord ribbonClassification noncellCoreLift (emptyExit ribbonClassification)
    zeroRemainderOneEmpty_unconditional zeroRemainderLines_unconditional
    twoCoincidentEntry_unconditional coincidentEntryOfRibbon_unconditional clockSynchronization
    oneWordSynchronization_alt hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
