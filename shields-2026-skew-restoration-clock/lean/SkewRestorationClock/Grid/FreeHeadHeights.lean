/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.HeadHeights
import SkewRestorationClock.Strip.WordsGridWitness

/-!
# The free heads of a composite have outer height `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): a head outside every large interval of the composite `ω ∘ A` lies
between two outer blocks of height `1`.

A block `j` of the outer with `h_j = heightB A j ≥ 2` lies in a maximal run `s ≤ k < u` of blocks of
height at least `2`.  By the head lemma (`two_le_heightB_head_of_max`) and the private heights
(`heightB_compose_private_phase`) the composite has height at least `2` on `[s p, u p + w)`, and
height `1` at `s p - 1` and at `u p + w` (`heightB_compose_private`, `heightB_compose_head`), so
`[s p, u p + w]` is a positive component (`isPosComp_of_heights`) of span at least `p + w`: the
large interval `(a, l) = (s, u - s)`, which covers the heads `j` and `j + 1`.

* `exists_large_of_two_le`: `h_j ≥ 2`, `j < M` gives a large interval covering `j` and `j + 1`;
* `heightB_eq_one_of_free`: a head `i` in no large interval has `h_i = 1` (`i < M`) and
  `h_{i-1} = 1` (`1 ≤ i`);
* `hQ_of_free`: the height condition of `sourceCrossZero_heads_of_strip` for the heads free in both
  readings.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Operators SkewRestorationClock.Domino

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- The last outer height is `1`. -/
theorem heightB_last_eq_one {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) :
    heightB A (M - 1) = 1 := by
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  have h0 := heightB_span hA
  rw [hspA] at h0
  have hs := heightB_succ A (M - 1)
  rw [Nat.sub_add_cancel hM] at hs
  have hbin := (closedWord_wordX_wordY hA).binary_le (le_of_eq hspA.symm)
  have hpos : 1 ≤ heightB A (M - 1) :=
    (closedWord_wordX_wordY hA).height_pos (M - 1) (by omega)
  omega

/-- **A block of outer height at least `2` lies in a large interval covering its two heads.** -/
theorem exists_large_of_two_le (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {large : ℕ → ℕ → Prop}
    (hlarge : ∀ a l, 1 ≤ l →
      IsPosComp (profRows (cellProfile (ω.compose A)).2, profCols (cellProfile (ω.compose A)).2)
        (a * p) ((a + l) * p + ω.width) → large a l)
    {j : ℕ} (hj : j < M) (h2 : 2 ≤ heightB A j) :
    ∃ a l, large a l ∧ a ≤ j ∧ j + 1 ≤ a + l := by
  classical
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hpos : ∀ k, k < M → 1 ≤ heightB A k := fun k hk =>
    (closedWord_wordX_wordY hA).height_pos k (by omega)
  have hlast := heightB_last_eq_one hA hspA
  -- the end of the run: the least `u > j` with height `< 2`
  have hjM : j < M - 1 := by
    by_contra hno
    have : j = M - 1 := by omega
    subst this
    omega
  have hex : ∃ u, j < u ∧ heightB A u < 2 := ⟨M - 1, hjM, by omega⟩
  obtain ⟨u, ⟨huj, hu2⟩, hmin, hule⟩ : ∃ u, (j < u ∧ heightB A u < 2) ∧
      (∀ k, k < u → ¬ (j < k ∧ heightB A k < 2)) ∧ u ≤ M - 1 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk,
      Nat.find_min' hex ⟨hjM, by omega⟩⟩
  have huM : u < M := by omega
  have hu1 : heightB A u = 1 := by have := hpos u huM; omega
  have hmid : ∀ k, j ≤ k → k < u → 2 ≤ heightB A k := by
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hjk
    · exact h2
    · by_contra hno
      exact hmin k hk2 ⟨hjk, by omega⟩
  -- the start of the run: the least `s` with all heights in `[s, j]` at least `2`
  have hexs : ∃ s, ∀ k, s ≤ k → k ≤ j → 2 ≤ heightB A k :=
    ⟨j, fun k hk1 hk2 => by
      have : k = j := by omega
      subst this; exact h2⟩
  obtain ⟨s, hsP, hsmin, hsj⟩ : ∃ s, (∀ k, s ≤ k → k ≤ j → 2 ≤ heightB A k) ∧
      (∀ m, m < s → ¬ ∀ k, m ≤ k → k ≤ j → 2 ≤ heightB A k) ∧ s ≤ j :=
    ⟨Nat.find hexs, Nat.find_spec hexs, fun m hm => Nat.find_min hexs hm,
      Nat.find_min' hexs (fun k hk1 hk2 => by
        have : k = j := by omega
        subst this; exact h2)⟩
  have hs1 : 1 ≤ s := by
    by_contra hno
    have h0 : s = 0 := by omega
    have := hsP 0 (by omega) (by omega)
    rw [heightB_zero] at this
    omega
  have hsm : heightB A (s - 1) = 1 := by
    have hlt : s - 1 < M := by omega
    have hp1 := hpos _ hlt
    by_contra hne
    have h2' : 2 ≤ heightB A (s - 1) := by omega
    exact hsmin (s - 1) (by omega) (fun k hk1 hk2 => by
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt'
      · exact h2'
      · exact hsP k (by omega) hk2)
  have hrun : ∀ k, s ≤ k → k < u → 2 ≤ heightB A k := fun k hk1 hk2 => by
    by_cases hkj : k ≤ j
    · exact hsP k hk1 hkj
    · exact hmid k (by omega) hk2
  -- the component `[s p, u p + w]`
  have hv := hC.exists_translate_cells
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile hC, hsp, hspA]
  have hcomp : IsPosComp (profRows (cellProfile (ω.compose A)).2,
      profCols (cellProfile (ω.compose A)).2) (s * p) ((s + (u - s)) * p + ω.width) := by
    rw [show s + (u - s) = u by omega]
    refine isPosComp_of_heights (cellProfile (ω.compose A)).2
      (B := ω.compose A) hv (Nat.mul_pos (by omega) hp0) ?_ ?_ ?_ ?_ ?_
    · have := Nat.mul_le_mul_right p (show s + 1 ≤ u by omega)
      rw [Nat.add_mul] at this
      omega
    · rw [hspan]
      have := Nat.mul_le_mul_right p (show u + 1 ≤ M by omega)
      rw [Nat.add_mul] at this
      omega
    · have e : s * p - 1 = ((s - 1) + 1) * p - 1 := by rw [Nat.sub_add_cancel hs1]
      rw [e, heightB_compose_private hω hp hf hA (by omega), hsm]
    · intro k hk1 hk2
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ k = q * p + r :=
        ⟨k / p, k % p, Nat.mod_lt _ hp0, by rw [Nat.mul_comm]; exact (Nat.div_add_mod k p).symm⟩
      have hqs : s ≤ q := by
        by_contra hno
        have : q + 1 ≤ s := by omega
        have := Nat.mul_le_mul_right p this
        rw [Nat.add_mul] at this
        omega
      have hqu : q ≤ u := by
        by_contra hno
        have : u + 1 ≤ q := by omega
        have := Nat.mul_le_mul_right p this
        rw [Nat.add_mul] at this
        omega
      by_cases hrw : r < ω.width
      · have hqM : q < M := by omega
        refine two_le_heightB_head_of_max hω hp hf hph hA (by omega) (by omega) ?_ hrw
        by_cases hqu' : q < u
        · exact Or.inr (hrun q hqs hqu')
        · have hq : q = u := by omega
          rw [hq]
          exact Or.inl (hrun (u - 1) (by omega) (by omega))
      · have hqu' : q < u := by
          by_contra hno
          have hq : q = u := by omega
          rw [hq] at hk2
          omega
        have hph' := heightB_compose_private_phase hω hp hf hph hA (j := q) (by omega)
          (r := r) (by omega) hr
        have hpos' : 1 ≤ heightB (ω.compose A) r :=
          (closedWord_wordX_wordY hC).height_pos r (by rw [hsp]; nlinarith [Words.span_pos hA])
        have := hrun q hqs hqu'
        omega
    · rw [heightB_compose_head hω hp hf hA (by omega : u < span A), hu1]
  refine ⟨s, u - s, hlarge s (u - s) (by omega) hcomp, hsj, by omega⟩

/-- **A head in no large interval has outer heights `1` on both sides.** -/
theorem heightB_eq_one_of_free (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {large : ℕ → ℕ → Prop}
    (hlarge : ∀ a l, 1 ≤ l →
      IsPosComp (profRows (cellProfile (ω.compose A)).2, profCols (cellProfile (ω.compose A)).2)
        (a * p) ((a + l) * p + ω.width) → large a l)
    {i : ℕ} (hfree : ¬ ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) :
    (i < M → heightB A i = 1) ∧ (1 ≤ i → i - 1 < M → heightB A (i - 1) = 1) := by
  have hpos : ∀ k, k < M → 1 ≤ heightB A k := fun k hk =>
    (closedWord_wordX_wordY hA).height_pos k (by omega)
  constructor
  · intro hi
    by_contra hne
    have h2 : 2 ≤ heightB A i := by have := hpos i hi; omega
    obtain ⟨a, l, hl, ha, hb⟩ :=
      exists_large_of_two_le hω hp hf hph hA hspA hlarge hi h2
    exact hfree ⟨a, l, hl, ha, by omega⟩
  · intro hi1 hi
    by_contra hne
    have h2 : 2 ≤ heightB A (i - 1) := by have := hpos (i - 1) hi; omega
    obtain ⟨a, l, hl, ha, hb⟩ :=
      exists_large_of_two_le hω hp hf hph hA hspA hlarge hi h2
    exact hfree ⟨a, l, hl, by omega, by omega⟩

/-- **The height condition `hQ` of `sourceCrossZero_heads_of_strip`** for the heads free in the
forward layout and in its reflection `(a, l) ↦ (M - a - l, l)`. -/
theorem hQ_of_free (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    {large : ℕ → ℕ → Prop}
    (hlarge : ∀ a l, 1 ≤ l →
      IsPosComp (profRows (cellProfile (ω.compose A)).2, profCols (cellProfile (ω.compose A)).2)
        (a * p) ((a + l) * p + ω.width) → large a l) :
    ∀ i, i < M →
      ((¬ ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) ∧
        (¬ ∃ a l, large a l ∧ a ≤ M - i ∧ M - i ≤ a + l)) →
      heightB A i = 1 ∧ heightB A (M - 1 - i) = 1 := by
  intro i hi ⟨h1, h2⟩
  refine ⟨(heightB_eq_one_of_free hω hp hf hph hA hspA hlarge h1).1 hi, ?_⟩
  have := (heightB_eq_one_of_free hω hp hf hph hA hspA hlarge h2).2 (by omega) (by omega)
  rwa [show M - i - 1 = M - 1 - i by omega] at this

end SkewRestorationClock.Grid
