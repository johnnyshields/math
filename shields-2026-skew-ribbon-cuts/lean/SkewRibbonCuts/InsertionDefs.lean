/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.LiftInner
import SkewRibbonCuts.Unit
import SkewRibbonCuts.Fold

/-!
# Insertion into a marked gap: definitions

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `sec:insertion`: the definitions shared by
`lem:insertion`, `lem:contacts` and `prop:obstruction`.

Setting: `LiftHyp d n F H` (ribbons of weight `d n` agreeing off the `d`-grid, samples with equal
inventories) and `t` the first birth of the samples at which the endpoint windows differ
(`FirstDiffBirth`).  With `m = d (n - t)`, the window `X` is the cut set `{i : F_i = 1}` and `Y` is
`{i : F_{d t + i} = 1}`, on `0 < i < m`; `I_X(B)`, `I_Y(B)` are their multiplicities `mult m _ B`.
`M_t, ε_t` are `birthData` of the samples.  The multiset `B` has total `m` and all its nonempty
proper sub-multisets have total off the `d`-grid (`OffGridSub`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `t` is the first birth of the samples at which the endpoint windows differ: `Z_b ≠ Z_{b+t}` for
some `b < n - t`, while `Z_b = Z_{b+t'}` for `b < n - t'` at every earlier birth `t'`. -/
def FirstDiffBirth (d n : ℕ) (F H : Finset ℕ) (t : ℕ) : Prop :=
  t ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1) ∧
    (∃ b < n - t, internalWord d F b ≠ internalWord d F (b + t)) ∧
    ∀ t' ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1), t' < t →
      ∀ b < n - t', internalWord d F b = internalWord d F (b + t')

/-- The multiset `B` has total `m` and every nonempty proper sub-multiset has total off the
`d`-grid. -/
def OffGridSub (d m : ℕ) (B : Multiset ℕ) : Prop :=
  B.sum = m ∧ ∀ N' : Multiset ℕ, N' ≤ B → N' ≠ 0 → N' ≠ B → ¬ d ∣ N'.sum

/-- The cut set of the window `X = W_t(0)`: `{i : 0 < i < m, F_i = 1}`. -/
def windowX (m : ℕ) (F : Finset ℕ) : Finset ℕ := (Finset.Ioo 0 m).filter fun i => i ∈ F

/-- The cut set of the window `Y = W_t(t)`: `{i : 0 < i < m, F_{d t + i} = 1}`. -/
def windowY (d t m : ℕ) (F : Finset ℕ) : Finset ℕ := (Finset.Ioo 0 m).filter fun i => d * t + i ∈ F

/-- The multiset `d M_t ⊔ B` of `lem:insertion`, `M_t` the exterior of the birth `t` of the
samples. -/
noncomputable def insertionLengths (d n : ℕ) (F H : Finset ℕ) (t : ℕ) (B : Multiset ℕ) :
    Multiset ℕ :=
  ((birthData (sampleCuts d n F) (sampleCuts d n H) t).1).map (d * ·) + B

/-- The odd word `γ` of least period `d`, `γ_0 = 0`, with `F_i - F_{N-i} = γ_{i mod d}` off the
`d`-grid (`eq:contacts`). -/
structure ProfileWord (d N : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ) : Prop where
  odd : ∀ r, γ (-r) = - γ r
  zero : γ 0 = 0
  least : ∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r
  prof : ∀ i, 0 < i → i < N → ¬ d ∣ i → bit F i - bit F (N - i) = γ (i : ZMod d)

/-- The odd word of `prop:lift`'s closing remark exists. -/
def HasProfile (d N : ℕ) (F : Finset ℕ) : Prop :=
  ∃ γ : ZMod d → ℤ, ProfileWord d N F γ

/-- If the windows are not equal at every birth, there is a first birth at which they differ. -/
lemma exists_firstDiffBirth {d n : ℕ} {F H : Finset ℕ} (h : ¬ LiftII d n F H) :
    ∃ t, FirstDiffBirth d n F H t := by
  classical
  unfold LiftII at h
  push Not at h
  have hex : ∃ t, t ∈ births (sampleCuts d n F) (sampleCuts d n H) (n - 1) ∧
      ∃ b < n - t, internalWord d F b ≠ internalWord d F (b + t) := by
    obtain ⟨t, ht, b, hb, hne⟩ := h
    exact ⟨t, ht, b, hb, hne⟩
  obtain ⟨hmem, hdiff⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hmem, hdiff, fun t' ht' hlt b hb => ?_⟩
  by_contra hne
  exact Nat.find_min hex hlt ⟨ht', b, hb, hne⟩

lemma windowX_isCutSet (m : ℕ) (F : Finset ℕ) : IsCutSet m (windowX m F) :=
  fun _ hx => (Finset.mem_filter.1 hx).1

lemma windowY_isCutSet (d t m : ℕ) (F : Finset ℕ) : IsCutSet m (windowY d t m F) :=
  fun _ hx => (Finset.mem_filter.1 hx).1

end SkewRibbonCuts
