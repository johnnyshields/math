/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Bounds
import SkewExistenceAyb.Boundary.Oriented

/-!
# Periods, heads, slabs and stationary transitions

The word-level vocabulary of `sec:cells`: the head `[ib, ib + ρ]` and the open slab
`(ib + ρ, (i + 1) b)` of the `i`-th period, weak intervals (`sec:composition`), and the
stationary transition between identical weak slabs.  The matrix statements of the section
(private upper rows) are not defined here.

Proved: two cuts make a slab weak; a word marked at `b` has a stationary transition at every
period; two words under the same masks have a common template, the ordered mark of
`prop:successive-periods`.
-/

namespace SkewExistenceAyb.CellsSec

open Finset SkewGluing SkewRestorationClock.Words

/-- The positions of the head of the `i`-th period. -/
def head (b ρ i : ℕ) : Finset ℕ := Icc (i * b) (i * b + ρ)

/-- The positions of the open slab of the `i`-th period. -/
def slab (b ρ i : ℕ) : Finset ℕ := Ioo (i * b + ρ) ((i + 1) * b)

/-- A period is its head followed by its slab. -/
theorem head_union_slab {b ρ i : ℕ} (hρ : ρ < b) :
    head b ρ i ∪ slab b ρ i = Ico (i * b) ((i + 1) * b) := by
  have e : (i + 1) * b = i * b + b := by ring
  ext k
  simp only [head, slab, mem_union, mem_Icc, mem_Ioo, mem_Ico]
  omega

theorem disjoint_head_slab (b ρ i : ℕ) : Disjoint (head b ρ i) (slab b ρ i) := by
  rw [disjoint_left]
  intro k h1 h2
  simp only [head, slab, mem_Icc, mem_Ioo] at h1 h2
  omega

/-- The last fragment of a word of span `M b + ρ` is a head. -/
theorem head_last (b ρ M : ℕ) : head b ρ M = Icc (M * b) (M * b + ρ) := rfl

/-- **Weak interval** `(l, r)`, open: the height returns at its end to the value before it and
does not go below that value inside. -/
def WeakOn (F : Diagram) (l r : ℕ) : Prop :=
  heightB F (r - 1) = heightB F l ∧ ∀ k, l < k → k < r → heightB F l ≤ heightB F k

/-- **Cuts make a slab weak**: a cut after `l` (height one at `l`) and a cut before `r`. -/
theorem weakOn_of_cuts {F : Diagram} (hF : IsConnectedSkew F) {l r : ℕ} (hr : r ≤ span F)
    (hl : heightB F l = 1) (hc : heightB F (r - 1) = 1) : WeakOn F l r := by
  refine ⟨hc.trans hl.symm, fun k _ hk => ?_⟩
  have h := (closedWord_wordX_wordY hF).height_pos k (by omega)
  rw [hl]
  change 0 < heightB F k at h
  omega

/-- The slabs of the periods `i` and `j` carry the same support labels. -/
def SameSlab (F : Diagram) (b ρ i j : ℕ) : Prop :=
  ∀ ℓ k, ρ < k → k < b →
    support (wordX F) (wordY F) ℓ (i * b + k) = support (wordX F) (wordY F) ℓ (j * b + k)

/-- **Stationary transition** across the head of period `i + 1`: the slabs on its two sides are
identical and weak. -/
structure StationaryTransition (F : Diagram) (b ρ i : ℕ) : Prop where
  same : SameSlab F b ρ i (i + 1)
  weak_left : WeakOn F (i * b + ρ) ((i + 1) * b)
  weak_right : WeakOn F ((i + 1) * b + ρ) ((i + 2) * b)

/-- **A marked word is stationary.**  If `F`, of span `M b + ρ`, varies in at most two labeled
positions modulo `b`, the transition across every internal head is stationary. -/
theorem stationary_of_marked {F : Diagram} (hF : IsConnectedSkew F) {b ρ M : ℕ} (hb : 2 ≤ b)
    (hM : 2 ≤ M) (hρ : ρ < b) (hN : span F = M * b + ρ)
    (hV : (diagramVariesSet F b).card ≤ 2) {i : ℕ} (hi : i + 2 ≤ M) :
    StationaryTransition F b ρ i := by
  obtain ⟨⟨-, hports, -⟩, χ, hχ, hch, hper, hwid, -⟩ := two_positions hF hb hM hρ hN hV
  obtain ⟨-, -, -, -, hh⟩ :=
    chart_facts hF hχ hch (p := b) (M := M) (w := ρ) hper hwid hb hM hρ hN
  -- the labels in the slabs do not vary
  have const : ∀ ℓ k, ρ < k → k < b → ∀ j < M,
      support (wordX F) (wordY F) ℓ (j * b + k) = support (wordX F) (wordY F) ℓ k := by
    intro ℓ k hk hkb j hj
    have hv : (ℓ, k) ∉ diagramVariesSet F b := fun h => by
      have := (hports _ h).1
      dsimp only at this
      omega
    have hjb : (j + 1) * b ≤ M * b := Nat.mul_le_mul_right b hj
    rw [add_mul, one_mul] at hjb
    have hmb : b ≤ M * b := Nat.le_mul_of_pos_left b (by omega)
    by_contra hne
    refine hv (mem_variesSet.mpr ⟨hkb, j * b + k, Finset.mem_range.mpr (by omega), k,
      Finset.mem_range.mpr (by omega), by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hkb],
      Nat.mod_eq_of_lt hkb, fun e => hne ?_⟩)
    cases ℓ
    · simp only [word] at e
      simp only [support, e]
    · exact e
  have weak : ∀ j < M, WeakOn F (j * b + ρ) ((j + 1) * b) := by
    intro j hj
    obtain ⟨h1, h2, -⟩ := hh j hj
    refine ⟨by rw [← h2], fun k hk hkr => ?_⟩
    -- the heights inside the slab are those of the first slab, raised by the outer height
    have hjb : (j + 1) * b = j * b + b := by ring
    have step : ∀ t, ρ + t < b →
        heightB F (j * b + ρ + t) - heightB F (j * b + ρ) = heightB F (ρ + t) - heightB F ρ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have inc : ∀ n, heightB F (n + 1) - heightB F n
            = support (wordX F) (wordY F) .X (n + 1)
              + support (wordX F) (wordY F) .Y (n + 1) - 1 := by
          intro n
          rw [support_sum_sub_one]
          unfold heightB
          rw [wordHeight_succ]
          ring
        have a := inc (j * b + ρ + t)
        have c := inc (ρ + t)
        have e : j * b + ρ + t + 1 = j * b + (ρ + t + 1) := by ring
        rw [e, const .X _ (by omega) (by omega) j hj, const .Y _ (by omega) (by omega) j hj] at a
        rw [← e] at a
        have := ih (by omega)
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        rw [e] at a ⊢
        omega
    have h0 : heightB F ρ = 1 := by
      have hw := (hh 0 (by omega)).1
      rw [zero_mul, zero_add] at hw
      rw [← hw]
      simp [heightB, wordHeight, wordX_zero, wordY_zero]
    have hk' := step (k - (j * b + ρ)) (by omega)
    rw [show j * b + ρ + (k - (j * b + ρ)) = k by omega] at hk'
    have hpos := (closedWord_wordX_wordY hF).height_pos (ρ + (k - (j * b + ρ))) (by
      have : b ≤ M * b := Nat.le_mul_of_pos_left b (by omega)
      omega)
    change 0 < heightB F (ρ + (k - (j * b + ρ))) at hpos
    omega
  refine ⟨fun ℓ k hk hkb => ?_, weak i (by omega), ?_⟩
  · rw [const ℓ k hk hkb i (by omega), const ℓ k hk hkb (i + 1) (by omega)]
  · have := weak (i + 1) (by omega)
    rwa [show i + 1 + 1 = i + 2 from rfl] at this

/-- **The ordered mark on both words.**  Two words of one span obeying the same masks of period
`b`, differing in at most two labeled positions, have a common template at `b`. -/
theorem commonTemplate_of_obeys {F G : Diagram} (hspan : span F = span G) {b : ℕ}
    {lo up : Label → ℕ → ℤ} (hfree : TwoFree b lo up) (hF : Obeys b lo up F)
    (hG : Obeys b lo up G) : CommonTemplate b F G := by
  obtain ⟨S, hS, heq⟩ := hfree
  refine ⟨hspan, S, hS, fun ℓ r hr hv => ?_⟩
  have key : ∀ H : Diagram, Obeys b lo up H → ∀ i ≤ span H, i % b = r →
      word (wordX H) (wordY H) ℓ i = (match ℓ with | .X => 1 - lo .X r | .Y => lo .Y r) := by
    intro H hH i hi hir
    have h := hH ℓ i hi
    rw [hir, ← heq ℓ r hr hv] at h
    have e := le_antisymm h.2 h.1
    cases ℓ
    · simp only [support] at e
      simp only [word]
      omega
    · exact e
  exact ⟨_, fun i hi hir => ⟨key F hF i hi hir, key G hG i (hspan ▸ hi) hir⟩⟩

end SkewExistenceAyb.CellsSec
