/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Transform.lean (coherent two-slot recognition dependency)
import SkewGluing.OrdinaryFold.Antitranspose
import SkewRestorationClock.Words.Slots

/-!
# Closed words under antitransposition and rotation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`: "Antitransposition `(i, j) ↦ (-j, -i)` exchanges the two support labels at
fixed content", "turning the diagram reverses the order, swaps the support labels and
complements both").

For a connected skew diagram `B` of span `m` and every `0 ≤ k ≤ m`:

* antitransposition: `X_{AT B}(k) = 1 - Y_B(k)`, `Y_{AT B}(k) = 1 - X_B(k)`
  (`wordX_antitranspose`, `wordY_antitranspose`), so the varying labeled residues of `AT B` are
  those of `B` with the two labels exchanged (`diagramVariesSet_antitranspose`);
* half-turn: `X_{B*}(k) = Y_B(m - k)`, `Y_{B*}(k) = X_B(m - k)` (`wordX_rotate`, `wordY_rotate`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- Exchange of the two labels. -/
def Label.swap : Label → Label
  | .X => .Y
  | .Y => .X

theorem Label.swap_swap (ℓ : Label) : ℓ.swap.swap = ℓ := by cases ℓ <;> rfl

section Anti

variable {B : Diagram}

theorem wordX_antitranspose (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B) :
    wordX (antitranspose B) k = 1 - wordY B k := by
  have hsp := span_antitranspose (D := B)
  have hc := isConnectedSkew_antitranspose hB
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero, wordY_zero]; norm_num
  rcases hk.lt_or_eq with hlt | rfl
  · have h1 := ordFold_wordB_antitranspose hB (k := (k : ℤ)) (by omega) (by omega)
    rw [wordX_internal hk0 (by omega), wordY_internal hk0 hlt]
    simpa [wordB, wordA] using h1
  · have h1 := wordX_span hc
    rw [hsp] at h1
    rw [h1, wordY_span hB]; norm_num

theorem wordY_antitranspose (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B) :
    wordY (antitranspose B) k = 1 - wordX B k := by
  have hsp := span_antitranspose (D := B)
  have hc := isConnectedSkew_antitranspose hB
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero, wordY_zero]; norm_num
  rcases hk.lt_or_eq with hlt | rfl
  · have h1 := ordFold_wordA_antitranspose hB (k := (k : ℤ)) (by omega) (by omega)
    rw [wordY_internal hk0 (by omega), wordX_internal hk0 hlt]
    simpa [wordB, wordA] using h1
  · have h1 := wordY_span hc
    rw [hsp] at h1
    rw [h1, wordX_span hB]; norm_num

/-- The varying labeled residues of `AT B` are those of `B` with the labels exchanged. -/
theorem diagramVariesSet_antitranspose (hB : IsConnectedSkew B) (p : ℕ) :
    diagramVariesSet (antitranspose B) p =
      (diagramVariesSet B p).image fun a => (a.1.swap, a.2) := by
  have hsp := span_antitranspose (D := B)
  ext ⟨ℓ, r⟩
  simp only [diagramVariesSet, Finset.mem_image, mem_variesSet, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hr, hv⟩
    refine ⟨ℓ.swap, r, ⟨hr, ?_⟩, Label.swap_swap ℓ, rfl⟩
    obtain ⟨i, hi, j, hj, hii, hjj, hne⟩ := hv
    rw [hsp] at hi hj
    refine ⟨i, hi, j, hj, hii, hjj, ?_⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    intro heq
    apply hne
    cases ℓ <;> simp only [Label.swap, word] at heq ⊢ <;>
      simp only [wordX_antitranspose hB (by omega : i ≤ span B),
        wordX_antitranspose hB (by omega : j ≤ span B),
        wordY_antitranspose hB (by omega : i ≤ span B),
        wordY_antitranspose hB (by omega : j ≤ span B)] <;> omega
  · rintro ⟨ℓ', r', ⟨hr, hv⟩, hℓ, rfl⟩
    refine ⟨hr, ?_⟩
    obtain ⟨i, hi, j, hj, hii, hjj, hne⟩ := hv
    rw [← hsp] at hi hj
    refine ⟨i, hi, j, hj, hii, hjj, ?_⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [hsp] at hi' hj'
    subst hℓ
    intro heq
    apply hne
    cases ℓ' <;> simp only [Label.swap, word] at heq ⊢ <;>
      simp only [wordX_antitranspose hB (by omega : i ≤ span B),
        wordX_antitranspose hB (by omega : j ≤ span B),
        wordY_antitranspose hB (by omega : i ≤ span B),
        wordY_antitranspose hB (by omega : j ≤ span B)] at heq <;> omega

end Anti

section Rot

variable {B : Diagram}

theorem wordY_rotate (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B) :
    wordY (rotate B) k = wordX B (span B - k) := by
  have hne := hB.2.1
  have hc := isConnectedSkew_rotate hB
  have hsp := span_rotate (D := B)
  have hm := span_eq_of_isConnectedSkew hB
  have hcont : ∀ {j : ℤ}, j ∈ contents B ↔ minContent B ≤ j ∧ j ≤ maxContent B :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hB).mem_contents_iff (k := j)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordY_zero, Nat.sub_zero, wordX_span hB]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [wordY_internal hk0 (by omega), wordX_internal (by omega) (by omega)]
    unfold bitA bitB
    rw [minContent_rotate hne]
    have e1 : -maxContent B + (k : ℤ) = -(maxContent B - k) := by ring
    have e2 : -maxContent B + (k : ℤ) - 1 = -(maxContent B - k + 1) := by ring
    rw [e2, e1, diagLo_rotate, diagLo_rotate]
    have e3 : minContent B + ((span B - k : ℕ) : ℤ) - 1 = maxContent B - k := by
      push_cast [Nat.cast_sub hk]; omega
    have e4 : minContent B + ((span B - k : ℕ) : ℤ) = maxContent B - k + 1 := by
      push_cast [Nat.cast_sub hk]; omega
    rw [e3, e4]; ring
  · have h1 := wordY_span hc
    rw [hsp] at h1
    rw [Nat.sub_self, wordX_zero, h1]

theorem wordX_rotate (hB : IsConnectedSkew B) {k : ℕ} (hk : k ≤ span B) :
    wordX (rotate B) k = wordY B (span B - k) := by
  have hne := hB.2.1
  have hc := isConnectedSkew_rotate hB
  have hsp := span_rotate (D := B)
  have hm := span_eq_of_isConnectedSkew hB
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero, Nat.sub_zero, wordY_span hB]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [wordX_internal hk0 (by omega), wordY_internal (by omega) (by omega)]
    unfold bitA bitB
    rw [minContent_rotate hne]
    have e1 : -maxContent B + (k : ℤ) = -(maxContent B - k) := by ring
    have e2 : -maxContent B + (k : ℤ) - 1 = -(maxContent B - k + 1) := by ring
    rw [e2, e1, diagHi_rotate, diagHi_rotate, neg_neg, neg_neg]
    have e3 : minContent B + ((span B - k : ℕ) : ℤ) - 1 = maxContent B - k := by
      push_cast [Nat.cast_sub hk]; omega
    have e4 : minContent B + ((span B - k : ℕ) : ℤ) = maxContent B - k + 1 := by
      push_cast [Nat.cast_sub hk]; omega
    rw [e3, e4]; ring
  · have h1 := wordX_span hc
    rw [hsp] at h1
    rw [Nat.sub_self, wordY_zero, h1]

/-- Reflection `i ↦ m - i` preserves congruence modulo `p`. -/
theorem refl_mod {m p i r : ℕ} (hi : i ≤ m) (hr : r ≤ m) (h : i % p = r % p) :
    (m - i) % p = (m - r) % p := by
  have a : Nat.ModEq p (m - i + i) (m - r + r) := by
    change (m - i + i) % p = (m - r + r) % p
    rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hr]
  have b : Nat.ModEq p i r := h
  have c : Nat.ModEq p (m - r + i) (m - r + r) := Nat.ModEq.add_left _ b
  exact Nat.ModEq.add_right_cancel' i (a.trans c.symm)

/-- The residue of the reflected position: for `m = M p + w`, `r < p`, `w < p`, `M ≥ 1`,
`(m - r) % p` is `w - r` if `r ≤ w` and `p + w - r` otherwise. -/
theorem rot_residue {M p w r : ℕ} (hM : 1 ≤ M) (hw : w < p) (hr : r < p) :
    (M * p + w - r) % p = if r ≤ w then w - r else p + w - r := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have e : (m + 1) * p = m * p + p := by ring
  split_ifs with h
  · rw [show (m + 1) * p + w - r = (w - r) + (m + 1) * p by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show (m + 1) * p + w - r = (p + w - r) + m * p by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Rotation reverses the positions and exchanges the two labels, so a labeled residue of `B*`
varies iff the labeled residue with the other label and the reflected residue varies for `B`. -/
theorem varies_rotate (hB : IsConnectedSkew B) {p r : ℕ} (hr : r < p) (hp : p ≤ span B)
    (ℓ : Label) :
    Varies (span B) p (wordX (rotate B)) (wordY (rotate B)) ℓ r ↔
      Varies (span B) p (wordX B) (wordY B) ℓ.swap ((span B - r) % p) := by
  have hw : ∀ i, i ≤ span B → word (wordX (rotate B)) (wordY (rotate B)) ℓ i =
      word (wordX B) (wordY B) ℓ.swap (span B - i) := by
    intro i hi
    cases ℓ
    · exact wordX_rotate hB hi
    · exact wordY_rotate hB hi
  unfold Varies
  constructor
  · rintro ⟨i, hi, j, hj, hir, hjr, hne⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    refine ⟨span B - i, Finset.mem_range.mpr (by omega), span B - j,
      Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩
    · exact refl_mod (by omega) (by omega) (by rw [hir, Nat.mod_eq_of_lt hr])
    · exact refl_mod (by omega) (by omega) (by rw [hjr, Nat.mod_eq_of_lt hr])
    · rw [hw i (by omega), hw j (by omega)] at hne; exact hne
  · rintro ⟨i, hi, j, hj, hir, hjr, hne⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    refine ⟨span B - i, Finset.mem_range.mpr (by omega), span B - j,
      Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩
    · have := refl_mod (m := span B) (p := p) (by omega) (by omega) hir
      rw [Nat.sub_sub_self (by omega)] at this
      rw [this, Nat.mod_eq_of_lt hr]
    · have := refl_mod (m := span B) (p := p) (by omega) (by omega) hjr
      rw [Nat.sub_sub_self (by omega)] at this
      rw [this, Nat.mod_eq_of_lt hr]
    · rw [hw _ (by omega), hw _ (by omega), Nat.sub_sub_self (by omega),
        Nat.sub_sub_self (by omega)]
      exact hne

/-- **The half-turn of two `X` slots is two `Y` slots.**  If the varying labeled residues of `B`
are `(X, s)`, `(X, t)` with `s, t ≤ w`, those of `B*` are `(Y, w - s)`, `(Y, w - t)`. -/
theorem diagramVariesSet_rotate_xx (hB : IsConnectedSkew B) {M p w s t : ℕ} (hM : 1 ≤ M)
    (hw : w < p) (hN : span B = M * p + w) (hp : p ≤ span B) (hsw : s ≤ w) (htw : t ≤ w)
    (hset : diagramVariesSet B p = {(Label.X, s), (Label.X, t)}) :
    diagramVariesSet (rotate B) p = {(Label.Y, w - s), (Label.Y, w - t)} := by
  have hset' : variesSet (span B) p (wordX B) (wordY B) = {(Label.X, s), (Label.X, t)} := hset
  have hspR := span_rotate (D := B)
  ext ⟨ℓ, r⟩
  simp only [diagramVariesSet, hspR, mem_variesSet, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hr, hv⟩
    rw [varies_rotate hB hr hp] at hv
    have := (mem_variesSet (a := (ℓ.swap, (span B - r) % p))).mpr
      ⟨Nat.mod_lt _ (by omega), hv⟩
    rw [hset'] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rw [hN, rot_residue hM hw hr] at this
    cases ℓ
    · simp only [Label.swap] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · simp only [Label.swap, true_and] at this
      simp only [true_and]
      split_ifs at this <;> omega
  · intro h
    have h' : ℓ = Label.Y ∧ (r = w - s ∨ r = w - t) := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    obtain ⟨hℓ, hrr⟩ := h'
    have hr : r < p := by omega
    refine ⟨hr, ?_⟩
    rw [varies_rotate hB hr hp]
    apply (mem_variesSet (a := (ℓ.swap, (span B - r) % p))).mp ?_ |>.2
    rw [hset', hN, rot_residue hM hw hr]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    subst hℓ
    simp only [Label.swap, true_and]
    split_ifs <;> omega

end Rot
end SkewRestorationClock.Words
