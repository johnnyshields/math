/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteOriginalCaller

/-!
# Constant residue classes of the remote zero graph

For an arbitrary set of asymmetric strides, `ordinary_remote_EZZ_eloop_inputs` returns a common
period `g` dividing the grid length `M` and every asymmetric stride, with the defect equal at
indices of one residue class modulo `g`.  `ordinary_remote_class_bands` reads this on the actual
bands: two sites of one residue class with the same reflected source bits in each reading carry
the same band in each reading.  A pure-zero class (every site with both bits zero) is therefore
literally constant, and a class whose sites all have two live bits is constant likewise.  The
statement uses the band decomposition of the paper's graph argument and no fixed stride.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {L : Type*} [Field L] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S

/-- **The bands of one residue class of the remote zero graph.**  With the inputs of
`ordinary_remote_EZZ_eloop_inputs` and the decomposition of the bands into the reference, the
bit multiple of the tensor and the signed defect, two sites of one residue class modulo the
graph period with the same bit in a reading carry the same band in that reading. -/
theorem ordinary_remote_class_bands {M a : ℕ}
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
    (hLift : ∀ i j, 0 < i → i < M → 0 < j → j < M → X₀ i = X₀ j → X i = X j)
    (band : Bool → ℕ → Mat CohField) (Z : Bool → Mat CohField) (U : Mat CohField)
    (hDec : ∀ σ k, 0 < k → k < M →
      band σ k = Z σ - eloopBit (b σ k) • U + (if σ then -X k else X k)) :
    ∃ g, 0 < g ∧ g ∣ M ∧
      (∀ k, 0 < k → k < M → ¬ g ∣ k → eloopSignedBit b k = 0 ∧ eloopSignedBit bF k = 0) ∧
      ∀ σ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → b σ i = b σ j →
        band σ i = band σ j := by
  obtain ⟨g, hg, hgM, -, hSupport, hPeriod⟩ := ordinary_remote_EZZ_eloop_inputs e b bF X₀ X P V
    ha haM hAs hReflect hKnown hCount hCorner hEZZ hLift
  refine ⟨g, hg, hgM, hSupport, fun σ i j hi hiM hj hjM hij hb => ?_⟩
  rw [hDec σ i hi hiM, hDec σ j hj hjM, hb, hPeriod i j hi hiM hj hjM hij]

/-- **The hypotheses of `ordinary_remote_class_bands` are jointly satisfiable with a pure-zero
class.**  Six grids, the width-zero board, the asymmetric strides two and four (bits `(1, 0)` and
`(0, 1)`) and zero defect: the odd sites are a pure-zero class, and the graph period divides the
asymmetric stride two. -/
theorem ordinary_remote_class_bands_instance :
    ∃ g : ℕ, 0 < g ∧ g ∣ 6 ∧ g ∣ 2 := by
  classical
  let b : Bool → ℕ → Bool := fun σ k => if k = 2 then !σ else if k = 4 then σ else false
  have hb2 : eloopSignedBit b 2 = 1 := by
    simp [eloopSignedBit, eloopBit, b]
  have hb4 : eloopSignedBit b 4 = -1 := by
    simp [eloopSignedBit, eloopBit, b]
  have h := ordinary_remote_class_bands (L := CohField) (w := 0) (M := 6) (a := 2)
    (RingHom.id CohField) b b (fun _ => 0) (fun _ => 0) 0 0 (by norm_num) (by norm_num)
    (by rw [hb2]; exact one_ne_zero)
    (by
      intro t ht htM
      interval_cases t
      · simp [eloopSignedBit, eloopBit, b]
      · rw [show 6 - 2 = 4 from rfl, hb4, hb2]
      · simp [eloopSignedBit, eloopBit, b]
      · rw [show 6 - 4 = 2 from rfl, hb4, hb2]; ring
      · simp [eloopSignedBit, eloopBit, b])
    (fun t _ _ _ => ⟨rfl, rfl⟩)
    (fun k _ _ => rfl)
    (fun j _ _ => by simp)
    (fun i j _ _ _ _ => by simp)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun σ k => 0) (fun _ => 0) 0
    (fun σ k _ _ => by cases σ <;> simp)
  obtain ⟨g, hg, hgM, hSupport, -⟩ := h
  refine ⟨g, hg, hgM, ?_⟩
  by_contra hn
  have := hSupport 2 (by norm_num) (by norm_num) hn
  exact absurd this.1 (by rw [hb2]; exact one_ne_zero)

end SkewRestorationBash
