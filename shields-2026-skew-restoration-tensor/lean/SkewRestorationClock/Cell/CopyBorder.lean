/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyBorder.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyHeadAction

/-!
# The two head terms of a border board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`): on the shifted head the logarithmic derivative of
the product of the near parent input and the turned incident cell input is
`-(B_1^σ u + T_{-σ} u)`.

Two boards with a cut at `t` and the same selection within `[0, t]` have the same `P` on `[0, t]²`
(`bigP_prefix_eq`, from the uniqueness of the padded inverse of a selection and `bigP_prefix`).
For a border board `Z` of span `m` (with the first column and the last row absent) with a cut before
`a` and whose turn has a cut after `s`:

* the forward half `P_Z` has on the head `p + [0, w] ⊆ [0, a)` the action of the head block of any
  mate board with the cut and the selection of `Z` below `a`;
* the turned half `P_{Z^*}` has on the head `p + [0, w] ⊆ [0, s]` the action of the head block of
  any board of span `s` with the selection of the prefix of `Z^*` (the child board);

`border_head_sum`: the sum of the two coefficient actions is `(B_mate + B_child) u`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K]

/-- **Two boards with the same prefix selection and a cut there agree on `P` below the cut.** -/
theorem bigP_prefix_eq {n n' t : ℕ} [NeZero n] [NeZero n'] {H : K⟦X⟧}
    {L : Matrix (Fin n) (Fin n) K} {L' : Matrix (Fin n') (Fin n') K}
    {C I : Finset (Fin n)} {C' I' : Finset (Fin n')}
    (hL : IsPaddedInverse (toep n H) L C I) (hL' : IsPaddedInverse (toep n' H) L' C' I')
    (h0 : (0 : Fin n) ∉ C) (h0' : (0 : Fin n') ∉ C') (ht : t < n) (ht' : t < n')
    (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0)
    (hcut' : ∀ x z : Fin n', (x : ℕ) ≤ t → t < (z : ℕ) → L' x z = 0)
    (hC : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ n) x ∈ C ↔
      Fin.castLE (by omega : t + 1 ≤ n') x ∈ C')
    (hI : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ n) x ∈ I ↔
      Fin.castLE (by omega : t + 1 ≤ n') x ∈ I')
    (x z : Fin (t + 1)) :
    bigP H L (Fin.castLE (by omega) x) (Fin.castLE (by omega) z) =
      bigP H L' (Fin.castLE (by omega) x) (Fin.castLE (by omega) z) := by
  have h1 := prefix_inv hL ht hcut
  have h2 := prefix_inv hL' ht' hcut'
  have eC : prefC C ht = prefC C' ht' := by
    ext c; rw [mem_prefC, mem_prefC]; exact hC c
  have eI : prefC I ht = prefC I' ht' := by
    ext c; rw [mem_prefC, mem_prefC]; exact hI c
  rw [← eC, ← eI] at h2
  have e : prefL L ht = prefL L' ht' := h1.unique h2
  rw [bigP_prefix hL h0 ht hcut, bigP_prefix hL' h0' ht' hcut', e]

theorem blk_eq_of_prefix {n n' t p w : ℕ} {P : Matrix (Fin n) (Fin n) K}
    {P' : Matrix (Fin n') (Fin n') K} (ht : t < n) (ht' : t < n') (hpw : p + w ≤ t)
    (h : ∀ x z : Fin (t + 1), P (Fin.castLE (by omega) x) (Fin.castLE (by omega) z) =
      P' (Fin.castLE (by omega) x) (Fin.castLE (by omega) z)) :
    blk (w := w) P p (by omega) = blk (w := w) P' p (by omega) := by
  ext a b
  simp only [blk, Matrix.of_apply]
  have ha : (a : ℕ) < w + 1 := a.2
  have hb : (b : ℕ) < w + 1 := b.2
  exact h (⟨p + a, by omega⟩ : Fin (t + 1)) (⟨p + b, by omega⟩ : Fin (t + 1))

/-- **The two head terms of a border board.**  `Z` is a border board of span `m` (padded inverse of
a selection of `toep (m+1) H`, first column and last row absent) with a cut at `t` and with a cut at
`s` of its turn `antiT Z`; `L` is a board with the cut at `t` and the selection of `Z` within `[0, t]`
(the mate), `Y` a board of span `s` with the selection of the prefix `[0, s]` of `antiT Z` (the child).
For the driver `φ = z^p u`, `p + w ≤ min t s`, the head coefficients of `P_Z φ + P_{Z^*} φ` are
`(B_L + B_Y) u`, `B_L`, `B_Y` the head blocks at `p` of the projections of `L`, `Y`. -/
theorem border_head_sum {m n t s p w : ℕ} [NeZero n] {H : K⟦X⟧}
    {Z : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (toep (m + 1) H) Z CZ IZ) (h0Z : (0 : Fin (m + 1)) ∉ CZ)
    (hlZ : Fin.last m ∉ IZ)
    {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (hL : IsPaddedInverse (toep n H) L C I) (h0 : (0 : Fin n) ∉ C)
    (ht : t < m + 1) (htn : t < n)
    (hcutZ : ∀ x z : Fin (m + 1), (x : ℕ) ≤ t → t < (z : ℕ) → Z x z = 0)
    (hcutL : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0)
    (hC : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ m + 1) x ∈ CZ ↔
      Fin.castLE (by omega : t + 1 ≤ n) x ∈ C)
    (hI : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ m + 1) x ∈ IZ ↔
      Fin.castLE (by omega : t + 1 ≤ n) x ∈ I)
    {Y : Matrix (Fin (s + 1)) (Fin (s + 1)) K} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (toep (s + 1) H) Y CY IY) (h0Y : (0 : Fin (s + 1)) ∉ CY)
    (hs : s < m + 1)
    (hcutT : ∀ x z : Fin (m + 1), (x : ℕ) ≤ s → s < (z : ℕ) → antiT Z x z = 0)
    (hCY : ∀ x : Fin (s + 1), Fin.castLE (by omega : s + 1 ≤ m + 1) x ∈
        IZ.map Fin.revPerm.toEmbedding ↔ x ∈ CY)
    (hIY : ∀ x : Fin (s + 1), Fin.castLE (by omega : s + 1 ≤ m + 1) x ∈
        CZ.map Fin.revPerm.toEmbedding ↔ x ∈ IY)
    (hpt : p + w ≤ t) (hps : p + w ≤ s) (u : Fin (w + 1) → K) (i : Fin (w + 1)) :
    coeff (p + i) (projSeries m Z H (X ^ p * ofVec w u) +
        projSeries m (antiT Z) H (X ^ p * ofVec w u)) =
      ((blk (w := w) (bigP H L) p (by omega) + blk (w := w) (bigP H Y) p (by omega)) *ᵥ u) i := by
  have hZ' : IsPaddedInverse (toep (m + 1) H) (antiT Z) (IZ.map Fin.revPerm.toEmbedding)
      (CZ.map Fin.revPerm.toEmbedding) := by
    have := hZ.antiT
    rwa [antiT_toep] at this
  have h0Z' : (0 : Fin (m + 1)) ∉ IZ.map Fin.revPerm.toEmbedding := by
    intro hm
    obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
    apply hlZ
    have : a = Fin.last m := by
      have := congrArg Fin.rev hav
      simpa [Fin.revPerm, Fin.rev_zero] using this
    rwa [this] at ha
  have hF : blk (w := w) (bigP H Z) p (by omega) = blk (w := w) (bigP H L) p (by omega) :=
    blk_eq_of_prefix ht htn hpt (bigP_prefix_eq hZ hL h0Z h0 ht htn hcutZ hcutL hC hI)
  have hT : blk (w := w) (bigP H (antiT Z)) p (by omega) = blk (w := w) (bigP H Y) p (by omega) :=
    blk_eq_of_prefix hs (by omega : s < s + 1) hps
      (bigP_prefix_eq hZ' hY h0Z' h0Y hs (by omega) hcutT (fun x z hx hz => by
        have := z.2; omega) hCY hIY)
  have e1 := coeff_projSeries_head Z H (by omega : p + w ≤ m) u i
  have e2 := coeff_projSeries_head (antiT Z) H (by omega : p + w ≤ m) u i
  rw [map_add, e1, e2, ← bigP_eq_projOp, ← bigP_eq_projOp, hF, hT, Matrix.add_mulVec,
    Pi.add_apply]

end SkewRestorationClock.Cell
