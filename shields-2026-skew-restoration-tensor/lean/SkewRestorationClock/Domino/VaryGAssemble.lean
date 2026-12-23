/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGAssemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Words.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# At most two labeled residues vary: an initial and a terminal block at every residue

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`): "Thus the initial \(g\) sites bound both actual labels from above by repetition.
Turning the other upper bound into a lower bound exchanges and complements the labels and reflects
the phases about \(2p+w\equiv w\pmod g\).  The two populations are \(g+1,g-1\).  The bounds are
ordered at every labeled phase since all phases occur.  At most two labeled classes vary."

`HalfResultsAll p q X Y`: the one-strip results of a 0/1 word pair `(X, Y)` on `[0, 2p)`: the bound
of every position by the initial block, the shift by `p`, and `q + 1` occupied bits in the first `q`
sites.

`varyBandsAll_of_halves`: for words of span `N = 2p + w` (`q ∣ p`, `q < p`, `w < p`) whose pair and
half-turn pair `X' j = Y (N - j)`, `Y' j = X (N - j)` both satisfy the one-strip results, every
position is bounded above by the initial block and below by the terminal block `[N - q + 1, N]`, of
populations `q + 1` and `q - 1`.

`card_varies_le_two_all`: then at most two labeled residues vary.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Words Finset

/-- The one-strip results for a word pair `(X, Y)` on `[0, 2p)`, with the whole first block. -/
structure HalfResultsAll (p q : ℕ) (X Y : ℕ → ℤ) : Prop where
  up : ∀ i, i < 2 * p → (Y i = 1 → Y (i % q) = 1) ∧ (X (i % q) = 1 → X i = 1)
  link : ∀ k, k < p → (Y (p + k) = 1 → Y k = 1) ∧ (X k = 1 → X (p + k) = 1)
  count : ∑ r ∈ range q, (Y r + (1 - X r)) = (q : ℤ) + 1

/-- The position of residue `i % q` in the terminal block `[N - q + 1, N]`. -/
def termPos (N q i : ℕ) : ℕ := N - (N - i) % q

/-- The word-level inputs: every position lies between the terminal and the initial block. -/
structure VaryBandsAll (N q : ℕ) (X Y : ℕ → ℤ) : Prop where
  hq : 0 < q
  hqN : q ≤ N
  Y01 : ∀ i, i ≤ N → Y i = 0 ∨ Y i = 1
  X01 : ∀ i, i ≤ N → X i = 0 ∨ X i = 1
  upY : ∀ i, i ≤ N → Y i ≤ Y (i % q)
  upX : ∀ i, i ≤ N → X (i % q) ≤ X i
  dnY : ∀ i, i ≤ N → Y (termPos N q i) ≤ Y i
  dnX : ∀ i, i ≤ N → X i ≤ X (termPos N q i)
  cnt0 : ∑ r ∈ range q, (Y r + (1 - X r)) = (q : ℤ) + 1
  cntT : ∑ s ∈ range q, (Y (N - s) + (1 - X (N - s))) = (q : ℤ) - 1

section Arith

variable {N q : ℕ}

theorem sub_mod_eq (hq : 0 < q) {i : ℕ} (hi : i ≤ N) : (N - i) % q = (N - i % q) % q := by
  have h1 : q * (i / q) + i % q = i := Nat.div_add_mod i q
  have h2 : N - i % q = (N - i) + q * (i / q) := by omega
  rw [h2, Nat.add_mul_mod_self_left]

theorem termPos_le {i : ℕ} : termPos N q i ≤ N := Nat.sub_le _ _

theorem termPos_mod (hq : 0 < q) {i : ℕ} (hi : i ≤ N) : termPos N q i = termPos N q (i % q) := by
  unfold termPos
  rw [sub_mod_eq hq hi]

theorem termPos_add {p : ℕ} (hqp : q ∣ p) {i : ℕ} (hi : p + i ≤ N) :
    termPos N q (p + i) = termPos N q i := by
  obtain ⟨c, hc⟩ := hqp
  unfold termPos
  have h1 : N - i = (N - (p + i)) + q * c := by omega
  have e : (N - i) % q = (N - (p + i)) % q := by
    rw [h1, Nat.add_mul_mod_self_left]
  rw [e]

/-- **The terminal block is a rearrangement of the last `q` sites.** -/
theorem sum_termPos (hq : 0 < q) (hqN : q ≤ N) (F : ℕ → ℤ) :
    ∑ r ∈ range q, F (termPos N q r) = ∑ s ∈ range q, F (N - s) := by
  have key : ∀ r, r < q → (N - (N - r) % q) % q = r := by
    intro r hr
    have h1 : q * ((N - r) / q) + (N - r) % q = N - r := Nat.div_add_mod (N - r) q
    have h2 : N - (N - r) % q = r + q * ((N - r) / q) := by omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  unfold termPos
  refine Finset.sum_nbij' (fun r => (N - r) % q) (fun s => (N - s) % q) ?_ ?_ ?_ ?_ ?_
  · intro r _
    simp only [mem_range]
    exact Nat.mod_lt _ hq
  · intro s _
    simp only [mem_range]
    exact Nat.mod_lt _ hq
  · intro r hr
    exact key r (mem_range.mp hr)
  · intro s hs
    exact key s (mem_range.mp hs)
  · intro r _
    rfl

end Arith

/-- **At most two labeled residues vary.** -/
theorem card_varies_le_two_all {N q : ℕ} {X Y : ℕ → ℤ} (h : VaryBandsAll N q X Y) :
    (variesSet N q X Y).card ≤ 2 := by
  classical
  set DY : Finset ℕ := (range q).filter (fun r => Y r = 1 ∧ Y (termPos N q r) = 0) with hDY
  set DX : Finset ℕ := (range q).filter (fun r => X r = 0 ∧ X (termPos N q r) = 1) with hDX
  have hsub : variesSet N q X Y ⊆
      (DY.image (fun r => (Label.Y, r))) ∪ (DX.image (fun r => (Label.X, r))) := by
    intro ⟨ℓ, r⟩ hmem
    have hm := mem_variesSet.mp hmem
    unfold Varies at hm
    obtain ⟨hr, i, hi, j, hj, hir, hjr, hne⟩ := hm
    dsimp only at hr hir hjr hne
    simp only [Finset.mem_range] at hi hj
    have hiN : i ≤ N := by omega
    have hjN : j ≤ N := by omega
    have hrN : r ≤ N := by have := h.hqN; omega
    have hTi : termPos N q i = termPos N q r := by
      rw [termPos_mod h.hq hiN, hir]
    have hTj : termPos N q j = termPos N q r := by
      rw [termPos_mod h.hq hjN, hjr]
    have hTN : termPos N q r ≤ N := termPos_le
    simp only [Finset.mem_union, Finset.mem_image]
    cases ℓ
    · right
      refine ⟨r, ?_, rfl⟩
      have a1 := h.upX i hiN
      have a2 := h.dnX i hiN
      have b1 := h.upX j hjN
      have b2 := h.dnX j hjN
      rw [hir] at a1
      rw [hTi] at a2
      rw [hjr] at b1
      rw [hTj] at b2
      have x1 := h.X01 r hrN
      have x2 := h.X01 (termPos N q r) hTN
      have x3 := h.X01 i hiN
      have x4 := h.X01 j hjN
      simp only [word] at hne
      simp only [hDX, Finset.mem_filter, Finset.mem_range]
      refine ⟨hr, by omega, by omega⟩
    · left
      refine ⟨r, ?_, rfl⟩
      have a1 := h.upY i hiN
      have a2 := h.dnY i hiN
      have b1 := h.upY j hjN
      have b2 := h.dnY j hjN
      rw [hir] at a1
      rw [hTi] at a2
      rw [hjr] at b1
      rw [hTj] at b2
      have y1 := h.Y01 r hrN
      have y2 := h.Y01 (termPos N q r) hTN
      have y3 := h.Y01 i hiN
      have y4 := h.Y01 j hjN
      simp only [word] at hne
      simp only [hDY, Finset.mem_filter, Finset.mem_range]
      refine ⟨hr, by omega, by omega⟩
  have hcardY : (DY.card : ℤ) = ∑ r ∈ range q, (Y r - Y (termPos N q r)) := by
    rw [hDY, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hrN : r ≤ N := by have := h.hqN; omega
    have c1 := h.dnY r hrN
    have hTN : termPos N q r ≤ N := termPos_le
    have y1 := h.Y01 r hrN
    have y2 := h.Y01 (termPos N q r) hTN
    split_ifs with hc <;> omega
  have hcardX : (DX.card : ℤ) = ∑ r ∈ range q, (X (termPos N q r) - X r) := by
    rw [hDX, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hrN : r ≤ N := by have := h.hqN; omega
    have c1 := h.dnX r hrN
    have hTN : termPos N q r ≤ N := termPos_le
    have x1 := h.X01 r hrN
    have x2 := h.X01 (termPos N q r) hTN
    split_ifs with hc <;> omega
  have hsum : (DY.card : ℤ) + DX.card = 2 := by
    rw [hcardY, hcardX, ← Finset.sum_add_distrib]
    have e : ∀ r ∈ range q, (Y r - Y (termPos N q r)) + (X (termPos N q r) - X r) =
        (Y r + (1 - X r)) - (Y (termPos N q r) + (1 - X (termPos N q r))) := fun r _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h.cnt0]
    have hT : ∑ r ∈ range q, (Y (termPos N q r) + (1 - X (termPos N q r))) =
        ∑ s ∈ range q, (Y (N - s) + (1 - X (N - s))) :=
      sum_termPos h.hq h.hqN (fun i => Y i + (1 - X i))
    rw [hT, h.cntT]
    ring
  calc (variesSet N q X Y).card
      ≤ ((DY.image (fun r => (Label.Y, r))) ∪ (DX.image (fun r => (Label.X, r)))).card :=
        Finset.card_le_card hsub
    _ ≤ (DY.image (fun r => (Label.Y, r))).card + (DX.image (fun r => (Label.X, r))).card :=
        Finset.card_union_le _ _
    _ ≤ DY.card + DX.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 := by omega

/-- **The word-level inputs from the two one-strip results.** -/
theorem varyBandsAll_of_halves {N p q w : ℕ} {X Y X' Y' : ℕ → ℤ} (hq : 0 < q) (hqp : q ∣ p)
    (hqlt : q < p) (hw : w < p) (hNw : N = 2 * p + w)
    (Y01 : ∀ i, i ≤ N → Y i = 0 ∨ Y i = 1) (X01 : ∀ i, i ≤ N → X i = 0 ∨ X i = 1)
    (hX' : ∀ j, j ≤ N → X' j = Y (N - j)) (hY' : ∀ j, j ≤ N → Y' j = X (N - j))
    (h₁ : HalfResultsAll p q X Y) (h₂ : HalfResultsAll p q X' Y') :
    VaryBandsAll N q X Y := by
  have hqN : q ≤ N := by omega
  have le_of : ∀ {a b : ℤ}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (a = 1 → b = 1) → a ≤ b := by
    intro a b ha hb h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  -- shifting by `p` lowers supports in the upper window
  have shift : ∀ v, w < v → v ≤ p + w →
      (Y (v + p) = 1 → Y v = 1) ∧ (X v = 1 → X (v + p) = 1) := by
    intro v hv1 hv2
    have hk : N - p - v < p := by omega
    have := h₂.link (N - p - v) hk
    rw [hY' _ (by omega), hY' _ (by omega), hX' _ (by omega), hX' _ (by omega)] at this
    have e1 : N - (p + (N - p - v)) = v := by omega
    have e2 : N - (N - p - v) = v + p := by omega
    rw [e1, e2] at this
    exact ⟨this.2, this.1⟩
  have hmodp : ∀ i, p ≤ i → (i - p) % q = i % q := by
    intro i hi
    obtain ⟨c, hc⟩ := hqp
    have : i = q * c + (i - p) := by omega
    conv_rhs => rw [this, Nat.mul_add_mod]
  -- the terminal block comparison above `w`
  have D : ∀ i', w < i' → i' ≤ N →
      (Y (termPos N q i') = 1 → Y i' = 1) ∧ (X i' = 1 → X (termPos N q i') = 1) := by
    intro i' hi1 hi2
    have hu2 : N - i' < 2 * p := by omega
    have := h₂.up (N - i') hu2
    have hs : (N - i') % q ≤ N := by have := Nat.mod_lt (N - i') hq; omega
    rw [hY' (N - i') (by omega), hY' ((N - i') % q) hs, hX' ((N - i') % q) hs,
      hX' (N - i') (by omega)] at this
    have f1 : N - (N - i') = i' := by omega
    rw [f1] at this
    exact ⟨this.2, this.1⟩
  refine ⟨hq, hqN, Y01, X01, ?_, ?_, ?_, ?_, h₁.count, ?_⟩
  · intro i hi
    by_cases hlt : i < 2 * p
    · exact le_of (Y01 i hi) (Y01 _ (by have := Nat.mod_le i q; omega)) (h₁.up i hlt).1
    · have hge : 2 * p ≤ i := not_lt.mp hlt
      have hv := shift (i - p) (by omega) (by omega)
      have hu := h₁.up (i - p) (by omega)
      rw [hmodp i (by omega)] at hu
      have ei : i - p + p = i := by omega
      rw [ei] at hv
      exact le_of (Y01 i hi) (Y01 _ (by have := Nat.mod_le i q; omega))
        (fun h => hu.1 (hv.1 h))
  · intro i hi
    by_cases hlt : i < 2 * p
    · exact le_of (X01 _ (by have := Nat.mod_le i q; omega)) (X01 i hi) (h₁.up i hlt).2
    · have hge : 2 * p ≤ i := not_lt.mp hlt
      have hv := shift (i - p) (by omega) (by omega)
      have hu := h₁.up (i - p) (by omega)
      rw [hmodp i (by omega)] at hu
      have ei : i - p + p = i := by omega
      rw [ei] at hv
      exact le_of (X01 _ (by have := Nat.mod_le i q; omega)) (X01 i hi)
        (fun h => hv.2 (hu.2 h))
  · intro i hi
    have hTN : termPos N q i ≤ N := termPos_le
    by_cases hgt : w < i
    · exact le_of (Y01 _ hTN) (Y01 i hi) (D i hgt hi).1
    · have hip : i < p := by omega
      have hl := h₁.link i hip
      have hT : termPos N q (p + i) = termPos N q i := termPos_add hqp (by omega)
      have hd := D (p + i) (by omega) (by omega)
      rw [hT] at hd
      exact le_of (Y01 _ hTN) (Y01 i hi) (fun h => hl.1 (hd.1 h))
  · intro i hi
    have hTN : termPos N q i ≤ N := termPos_le
    by_cases hgt : w < i
    · exact le_of (X01 i hi) (X01 _ hTN) (D i hgt hi).2
    · have hip : i < p := by omega
      have hl := h₁.link i hip
      have hT : termPos N q (p + i) = termPos N q i := termPos_add hqp (by omega)
      have hd := D (p + i) (by omega) (by omega)
      rw [hT] at hd
      exact le_of (X01 i hi) (X01 _ hTN) (fun h => hd.2 (hl.2 h))
  · have h1 : ∀ s ∈ range q, (Y (N - s) + (1 - X (N - s))) = 2 - (Y' s + (1 - X' s)) := by
      intro s hs
      have hs' := mem_range.mp hs
      rw [hX' s (by omega), hY' s (by omega)]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, h₂.count]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

end SkewRestorationClock.Domino
