/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TurnRelation.lean (neutral strip)
import SkewRestorationClock.Domino.PeriodSumWrapper
import SkewRestorationClock.Domino.AdjointStrip
import SkewRestorationClock.Domino.TurnedStrip
import SkewRestorationClock.Words.Transform

/-!
# The neutral lists of the turned strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, end of the proof of `lem:period-sum`: "under turn the neutral selected lists are
reflected and interchanged by `i ↦ w - i mod p`").

For `B` as in `prop:two-slots` the varying labeled residues are `≤ w` (`varies_le`).  The neutral
phases of the half-turn `B*` (read from block `1` of its words, `X*(k) = Y(m - k)`,
`Y*(k) = X(m - k)`, `m = 2p + w`) are the reflected, swapped neutral phases of `B`:
`neutralC B* = σ (neutralI B)`, `neutralI B* = σ (neutralC B)` (`neutralC_rotate`,
`neutralI_rotate`), with `σ = reflect`.  Consequently the cyclic padded inverse of the turned strip
is the adjoint of that of the source strip (`turnedStrip_L_eq_dag`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem varies_le {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∀ ℓ r, r < p → Varies (span B) p (wordX B) (wordY B) ℓ r → r ≤ w := by
  obtain ⟨-, χ, -, -, -, -, -, -, -, -, -, -, -, -, s, t, -, hs, ht, hset, -⟩ :=
    prop_two_slots hB hp le_rfl hw hN hV
  intro ℓ r hr hv
  have hmem : (ℓ, r) ∈ diagramVariesSet B p := mem_variesSet.mpr ⟨hr, hv⟩
  rw [hset] at hmem
  cases hc : χ.ω.case <;> rw [hc] at hmem <;>
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem <;>
    omega

/-- A private residue (above `w`) has the same word value in blocks `0` and `1`. -/
theorem word_private {B : Diagram} {p w : ℕ} (hN : span B = 2 * p + w)
    (hle : ∀ ℓ r, r < p → Varies (span B) p (wordX B) (wordY B) ℓ r → r ≤ w) (ℓ : Label)
    {r : ℕ} (hr : r < p) (hrw : w < r) :
    word (wordX B) (wordY B) ℓ r = word (wordX B) (wordY B) ℓ (p + r) := by
  have hnv : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv => by
    have := hle ℓ r hr hv; omega
  refine not_varies_iff.mp hnv r (p + r) (by omega) (by omega) ?_ ?_
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem neutralC_rotate {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w)
    (hle : ∀ ℓ r, r < p → Varies (span B) p (wordX B) (wordY B) ℓ r → r ≤ w) :
    neutralC (cellProfile (rotate B)).2 p =
      (neutralI (cellProfile B).2 p).map (reflect p w hw).toEmbedding := by
  ext i
  rw [Finset.mem_map_equiv]
  simp only [neutralC, neutralI, Finset.mem_filter, Finset.mem_univ, true_and]
  have hspR : span (rotate B) = 2 * p + w := by rw [span_rotate]; exact hN
  rw [← wordY_cellProfile (isConnectedSkew_rotate hB), ← wordX_cellProfile hB,
    wordY_rotate hB (by omega)]
  have hi := i.2
  have hsw : ((reflect p w hw).symm i : ℕ) = reflectFun p w i := rfl
  rw [hsw]
  unfold reflectFun
  by_cases h : (i : ℕ) ≤ w
  · simp only [h, ↓reduceIte]
    rw [show span B - (p + (i : ℕ)) = p + (w - i) by omega]
  · simp only [h, ↓reduceIte]
    have hpr := word_private (B := B) hN hle Label.X
      (r := w + p - i) (by omega) (by omega)
    simp only [word] at hpr
    rw [show span B - (p + (i : ℕ)) = w + p - i by omega, hpr]

theorem neutralI_rotate {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w)
    (hle : ∀ ℓ r, r < p → Varies (span B) p (wordX B) (wordY B) ℓ r → r ≤ w) :
    neutralI (cellProfile (rotate B)).2 p =
      (neutralC (cellProfile B).2 p).map (reflect p w hw).toEmbedding := by
  ext i
  rw [Finset.mem_map_equiv]
  simp only [neutralC, neutralI, Finset.mem_filter, Finset.mem_univ, true_and]
  have hspR : span (rotate B) = 2 * p + w := by rw [span_rotate]; exact hN
  rw [← wordX_cellProfile (isConnectedSkew_rotate hB), ← wordY_cellProfile hB,
    wordX_rotate hB (by omega)]
  have hi := i.2
  have hsw : ((reflect p w hw).symm i : ℕ) = reflectFun p w i := rfl
  rw [hsw]
  unfold reflectFun
  by_cases h : (i : ℕ) ≤ w
  · simp only [h, ↓reduceIte]
    rw [show span B - (p + (i : ℕ)) = p + (w - i) by omega]
  · simp only [h, ↓reduceIte]
    have hpr := word_private (B := B) hN hle Label.Y
      (r := w + p - i) (by omega) (by omega)
    simp only [word] at hpr
    rw [show span B - (p + (i : ℕ)) = w + p - i by omega, hpr]

/-- **The cyclic padded inverse of the turned strip is the adjoint of the source strip's**, over
any field `F` receiving `K⟦t⟧` with `t ≠ 0`. -/
theorem turnedStrip_L_eq_dag {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2)
    {S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (h₁ : IsPaddedInverse (phaseMat p jtSeries) S₁.L (neutralC (cellProfile B).2 p)
      (neutralI (cellProfile B).2 p))
    (h₂ : IsPaddedInverse (phaseMat p jtSeries) S₂.L (neutralC (cellProfile (rotate B)).2 p)
      (neutralI (cellProfile (rotate B)).2 p))
    {F : Type*} [Field F] (ι : LambdaField⟦X⟧ →+* F) (hX : ι X ≠ 0) :
    dag (reflect p w hw) (fun i => Units.mk0 (ι X ^ carry w i) (pow_ne_zero _ hX))
      (S₁.L.map ι) = S₂.L.map ι := by
  have hle := varies_le hB hp hw hN hV
  have hC := neutralC_rotate hB hp hw hN hle
  have hI := neutralI_rotate hB hp hw hN hle
  rw [hC, hI] at h₂
  exact dag_eq_of_selection ι hX hw h₁ (isPaddedInverse_map ι h₂)

end SkewRestorationClock.Domino
