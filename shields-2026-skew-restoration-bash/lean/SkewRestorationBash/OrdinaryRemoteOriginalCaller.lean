/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteRationalLift

/-!
# ELOOP on the original marked grid after EZZ

The actual specialized remote equations and the specialized weak-board
receipts produce the full rational period. The support of the source signs
is transported by the complete binary count, not by matching the two
ordered readings. ELOOP then uses the original marked rectangles.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {L : Type*} [Field L] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S

/-- Signed allocation in the lower field of the actual remote pole. -/
noncomputable def remoteSignedAllocation (b : Bool → ℕ → Bool) (j : ℕ) : L :=
  (if b false j then 1 else 0) - (if b true j then 1 else 0)

private theorem remote_signed_map (e : L →+* CohField) (b : Bool → ℕ → Bool) (j : ℕ) :
    e (remoteSignedAllocation (L := L) b j) = eloopSignedBit b j := by
  rw [remoteSignedAllocation, eloopSignedBit, map_sub]
  cases b false j <;> cases b true j <;> simp [eloopBit]

private theorem remote_source_balanced (a b c d : Bool)
    (h : eloopBit a + eloopBit b = eloopBit c + eloopBit d)
    (hb : eloopBit a - eloopBit b = 0) : eloopBit c - eloopBit d = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [eloopBit] at *

/-- Pay the complete rational period, actual asymmetric support, and seed
used by ELOOP, from the specialized EZZ equation and the exact rational
weak-board lift. There is no separate period assumed here. -/
theorem ordinary_remote_EZZ_eloop_inputs {M a : ℕ}
    (e : L →+* CohField) (b bF : Bool → ℕ → Bool) (X₀ : ℕ → Mat L) (X : ℕ → Mat CohField)
    (P V : Mat L) (ha : 0 < a) (haM : a < M) (hAs : eloopSignedBit b a ≠ 0)
    (hReflect : ∀ t, 0 < t → t < M → eloopSignedBit b (M - t) = -eloopSignedBit b t)
    (hKnown : ∀ t, 0 < t → t < M → eloopSignedBit b t ≠ 0 → X₀ t = 0 ∧ X t = 0)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k))
    (hCorner : ∀ j, 0 < j → j < M → P * X₀ j * V = 0)
    (hEZZ : ∀ i j, 0 < i → i < j → j < M → eloopSignedBit b (j - i) ≠ 0 →
      remoteSignedAllocation (L := L) b (j - i) • (X₀ j - X₀ i) +
        remoteSignedAllocation (L := L) b j • (P * X₀ i) +
        remoteSignedAllocation (L := L) b i • (X₀ j * V) = 0)
    (hLift : ∀ i j, 0 < i → i < M → 0 < j → j < M → X₀ i = X₀ j → X i = X j) :
    ∃ g, 0 < g ∧ g ∣ M ∧ X a = 0 ∧
      (∀ k, 0 < k → k < M → ¬ g ∣ k → eloopSignedBit b k = 0 ∧ eloopSignedBit bF k = 0) ∧
      ∀ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → X i = X j := by
  let δ (k : ℕ) := remoteSignedAllocation (L := L) b k
  have hSame (k : ℕ) : e (δ k) = eloopSignedBit b k := remote_signed_map e b k
  have hAs' (k : ℕ) : δ k ≠ 0 ↔ eloopSignedBit b k ≠ 0 := by
    rw [← hSame]
    exact (map_ne_zero_iff e e.injective).symm
  have hReflect' (t : ℕ) (ht : 0 < t) (htM : t < M) : δ (M - t) = -δ t := by
    apply e.injective
    rw [map_neg, hSame, hSame]
    exact hReflect t ht htM
  obtain ⟨g, hg, hgM, hSupport, hSeed, hPeriod⟩ := ordinary_remote_full_rational_period δ X₀ X P V
    ha haM ((hAs' a).mpr hAs) hReflect' (fun k hk hkM hnk => hKnown k hk hkM ((hAs' k).mp hnk))
    hCorner (fun i j hi hj hjM ht => hEZZ i j hi hj hjM ((hAs' (j - i)).mp ht)) hLift
  refine ⟨g, hg, hgM, hSeed, ?_, hPeriod⟩
  intro k hk hkM hng
  have hz := hSupport k hk hkM hng
  have hB : eloopSignedBit b k = 0 := by rw [← hSame, hz, map_zero]
  exact ⟨hB, remote_source_balanced _ _ _ _ (hCount k hk hkM) hB⟩

/-- Retained original and pole weak boards of the unknown zero heads.
Both inverse laws are part of each board. The same true cap gauges are
used at all sites within one reading. -/
structure RemoteOriginalWeakLift (M : ℕ) (known : ℕ → Prop)
    (X₀ : ℕ → Mat L) (X : ℕ → Mat CohField) where
  raw : Mat CohField
  rawAt : Mat L
  head : ℕ → OrdinaryGapBoard raw
  headAt : ℕ → OrdinaryGapBoard rawAt
  zero : OrdinaryGapBoard raw
  zeroAt : OrdinaryGapBoard rawAt
  gauge : (Mat CohField)ˣ
  gaugeAt : (Mat L)ˣ
  known_zero : ∀ k, 0 < k → k < M → known k → X k = 0 ∧ X₀ k = 0
  head_flags : ∀ k, 0 < k → k < M → ¬ known k →
    (head k).rows = (headAt k).rows ∧ (head k).cols = (headAt k).cols
  zero_flags : zero.rows = zeroAt.rows ∧ zero.cols = zeroAt.cols
  original_defect : ∀ k, 0 < k → k < M → ¬ known k →
    X k = normalizedInverse gauge (head k).physicalInverse -
      normalizedInverse gauge zero.physicalInverse
  specialized_defect : ∀ k, 0 < k → k < M → ¬ known k →
    X₀ k = normalizedInverse gaugeAt (headAt k).physicalInverse -
      normalizedInverse gaugeAt zeroAt.physicalInverse

/-- Exact original rational lifting from the two actual weak flag lists. -/
theorem RemoteOriginalWeakLift.lift {M : ℕ} {known : ℕ → Prop}
    {X₀ : ℕ → Mat L} {X : ℕ → Mat CohField}
    (A : RemoteOriginalWeakLift (w := w) M known X₀ X) :
    ∀ i j, 0 < i → i < M → 0 < j → j < M → X₀ i = X₀ j → X i = X j :=
  ordinary_remote_rational_lift_of_weak_flags A.head A.headAt A.zero A.zeroAt
    A.gauge A.gaugeAt known X X₀ A.known_zero A.head_flags A.zero_flags
    A.original_defect A.specialized_defect

private theorem eloop_asym_has_live {b : Bool → ℕ → Bool} {j : ℕ}
    (h : eloopSignedBit b j ≠ 0) : b false j = true ∨ b true j = true := by
  unfold eloopSignedBit at h
  cases hf : b false j <;> cases ht : b true j <;> simp_all [eloopBit]

/-- The original calibrated marked reads have zero northeast defect at all
actual interior indices. The remote equation is read at the actual affine
pole. Its period comes from the graph and the exact whole weak-flag lift,
not from a presumed periodicity of the mate or any wrapped derivative. -/
theorem ordinary_original_eloop_after_remote_EZZ {F H : Diagram} {N M p a : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (e : L →+* CohField) (b bF : Bool → ℕ → Bool) (X₀ : ℕ → Mat L) (X : ℕ → Mat CohField)
    (U : Mat CohField) (Z ZF : Bool → Mat CohField) (P V : Mat L)
    (ha : 0 < a) (haM : a < M) (hAs : eloopSignedBit b a ≠ 0)
    (hReflect : ∀ t, 0 < t → t < M → eloopSignedBit b (M - t) = -eloopSignedBit b t)
    (hCount : ∀ k, 0 < k → k < M →
      eloopBit (b false k) + eloopBit (b true k) =
        eloopBit (bF false k) + eloopBit (bF true k))
    (hCorner : ∀ j, 0 < j → j < M → P * X₀ j * V = 0)
    (hEZZ : ∀ i j, 0 < i → i < j → j < M → eloopSignedBit b (j - i) ≠ 0 →
      remoteSignedAllocation (L := L) b (j - i) • (X₀ j - X₀ i) +
        remoteSignedAllocation (L := L) b j • (P * X₀ i) +
        remoteSignedAllocation (L := L) b i • (X₀ j * V) = 0)
    (hWeak : RemoteOriginalWeakLift (w := w) M
      (fun j => b false j = true ∨ b true j = true) X₀ X) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (∀ σ k, 0 < k → k < M → oneTailBand (h σ) p w k =
      Z σ - eloopBit (b σ k) • U + (if σ then -X k else X k)) →
    (∀ σ k, 0 < k → k < M → oneTailBand (f σ) p w k = ZF σ - eloopBit (bF σ k) • U) →
    ∀ j, 0 < j → j < M → ∀ i k : Seat, i ≤ k → X j i k = 0 := by
  intro f h hDec hDecF
  have hKnown (j : ℕ) (hj : 0 < j) (hjM : j < M) (he : eloopSignedBit b j ≠ 0) :
      X₀ j = 0 ∧ X j = 0 := (hWeak.known_zero j hj hjM (eloop_asym_has_live he)).symm
  obtain ⟨g, hg, hgM, hSeed, hSupport, hPeriod⟩ := ordinary_remote_EZZ_eloop_inputs e b bF X₀ X P V
    ha haM hAs hReflect hKnown hCount hCorner hEZZ hWeak.lift
  exact ordinary_original_eloop_upper hF hH hWhole hNF hNH hN hp cF cFr cH cHr
    X U Z ZF b bF hg hgM ha haM hAs (hReflect a ha haM) hSupport hPeriod hSeed hCount hDec hDecF

end SkewRestorationBash
