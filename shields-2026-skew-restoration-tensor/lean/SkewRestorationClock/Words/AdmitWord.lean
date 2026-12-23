/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/AdmitWord.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The auxiliary word on an interval of span `2p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`, second paragraph): "On a new interval of span `2p + w` put these
end heads, the actual private interval twice, and in the middle head switch off either one of the
two descending labels from the initial head.  [...]  The word is connected and has just two
varying labeled residues."

Let `(X, Y)` be a closed word of span `p + w`, `0 < w < p`, with `H(w) = H(p - 1) = 1`, whose
terminal head support is contained in the initial head support:
`support ℓ (p + r) = 1 → support ℓ r = 1` for `r ≤ w`.  Then exactly two labeled residues
`(ℓ, r)`, `r ≤ w`, descend (`support ℓ r = 1`, `support ℓ (p + r) = 0`) (`slotSet_card`).  For
one of them, `a1`, the word `auxX`, `auxY` of span `2p + w` is `(X, Y)` at `base k` (the
position itself below `p`, shifted by `p` from `p` on), with the support of `a1` switched off at
the middle block.  It is a closed word (`closedWord_aux`) whose varying labeled residues are
exactly the two descending ones (`variesSet_aux`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

variable {p w : ℕ} {X Y : ℕ → ℤ}

/-- The set of descending labeled residues of the initial head: `support ℓ r = 1` and
`support ℓ (p + r) = 0`, `r ≤ w`. -/
def slotSet (p w : ℕ) (X Y : ℕ → ℤ) : Finset (Label × ℕ) :=
  (Finset.univ ×ˢ Finset.range (w + 1)).filter fun a =>
    support X Y a.1 a.2 = 1 ∧ support X Y a.1 (p + a.2) = 0

/-- **The two head populations differ by two.**  For a closed word of span `p + w`,
`0 < w < p`, `H(w) = H(p - 1) = 1`, with terminal support contained in initial support, exactly
two labeled residues descend. -/
theorem slotSet_card (h : ClosedWord (p + w) X Y) (hw : w < p)
    (hHw : wordHeight X Y w = 1) (hHp : wordHeight X Y (p - 1) = 1)
    (hincl : ∀ ℓ r, r ≤ w → support X Y ℓ (p + r) = 1 → support X Y ℓ r = 1) :
    (slotSet p w X Y).card = 2 := by
  have hsum := sum_pairDiff (X := X) (Y := Y) (w + 1) (fun i => p + i)
  have hterm : ∀ a ∈ Finset.univ ×ˢ Finset.range (w + 1),
      pairDiff X Y (fun i => p + i) a = if a ∈ slotSet p w X Y then 1 else 0 := by
    intro a ha
    obtain ⟨-, ha2⟩ := Finset.mem_product.mp ha
    have hr := Finset.mem_range.mp ha2
    have b1 := support_binary h a.1 (show a.2 ≤ p + w by omega)
    have b2 := support_binary h a.1 (show p + a.2 ≤ p + w by omega)
    have hi := hincl a.1 a.2 (by omega)
    unfold pairDiff
    simp only [slotSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    split_ifs with h1
    · omega
    · have : ¬ (support X Y a.1 a.2 = 1 ∧ support X Y a.1 (p + a.2) = 0) := fun hh =>
        h1 ⟨ha2 |> Finset.mem_range.mp, hh⟩ |> fun x => x
      omega
  rw [Finset.sum_congr rfl hterm] at hsum
  have e1 := sum_window X Y (p - 1) (w + 1)
  rw [show p - 1 + (w + 1) = p + w by omega, hHp, h.height_span] at e1
  have e2 : ∑ i ∈ Finset.range (w + 1), ((Y i - X i) - (Y (p + i) - X (p + i))) =
      wordHeight X Y w - ∑ i ∈ Finset.range (w + 1), (Y (p + i) - X (p + i)) := by
    rw [Finset.sum_sub_distrib]; rfl
  have e3 : ∑ i ∈ Finset.range (w + 1), (Y (p + i) - X (p + i)) =
      ∑ i ∈ Finset.range (w + 1), (Y (p - 1 + 1 + i) - X (p - 1 + 1 + i)) :=
    Finset.sum_congr rfl fun i _ => by rw [show p - 1 + 1 + i = p + i by omega]
  rw [e2, e3, e1, hHw] at hsum
  have hc : ∑ a ∈ Finset.univ ×ˢ Finset.range (w + 1),
      (if a ∈ slotSet p w X Y then (1 : ℤ) else 0) = ((slotSet p w X Y).card : ℤ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
      (Finset.filter_subset _ _ |> fun h => (by exact h : slotSet p w X Y ⊆ _))]
  rw [hc] at hsum
  omega

/-- The position of `(X, Y)` read at the position `k` of the auxiliary word. -/
def auxBase (p k : ℕ) : ℕ := if k < p then k else k - p

/-- The auxiliary word `Y`: `Y` at `auxBase`, with the support of `a1` switched off at the
middle block `[p, 2p)`. -/
def auxY (p : ℕ) (a1 : Label × ℕ) (Y : ℕ → ℤ) (k : ℕ) : ℤ :=
  if p ≤ k ∧ k < 2 * p ∧ a1 = (Label.Y, k - p) then 0 else Y (auxBase p k)

/-- The auxiliary word `X`. -/
def auxX (p : ℕ) (a1 : Label × ℕ) (X : ℕ → ℤ) (k : ℕ) : ℤ :=
  if p ≤ k ∧ k < 2 * p ∧ a1 = (Label.X, k - p) then 1 else X (auxBase p k)

variable {a1 : Label × ℕ}

theorem auxY_first {k : ℕ} (hk : k < p) : auxY p a1 Y k = Y k := by
  simp [auxY, auxBase, hk, not_le.mpr hk]

theorem auxX_first {k : ℕ} (hk : k < p) : auxX p a1 X k = X k := by
  simp [auxX, auxBase, hk, not_le.mpr hk]

theorem auxY_last {k : ℕ} (hk : 2 * p ≤ k) (hp : 0 < p) : auxY p a1 Y k = Y (k - p) := by
  have : ¬ k < p := by omega
  simp [auxY, auxBase, this, not_lt.mpr hk]

theorem auxX_last {k : ℕ} (hk : 2 * p ≤ k) (hp : 0 < p) : auxX p a1 X k = X (k - p) := by
  have : ¬ k < p := by omega
  simp [auxX, auxBase, this, not_lt.mpr hk]

/-- The middle block: the entries of `(X, Y)` with the support of `a1` switched off. -/
theorem aux_mid_term (ha : a1 ∈ slotSet p w X Y) {u : ℕ} (hu : u < p) :
    auxY p a1 Y (p + u) - auxX p a1 X (p + u) =
      (Y u - X u) - (if u = a1.2 then 1 else 0) := by
  obtain ⟨ℓ1, r1⟩ := a1
  obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp ha
  simp only [auxY, auxX, auxBase, Nat.add_sub_cancel_left, show ¬ (p + u < p) by omega,
    show p ≤ p + u by omega, show p + u < 2 * p by omega, true_and, ↓reduceIte]
  by_cases hu1 : u = r1
  · subst hu1
    cases ℓ1 <;> simp [support] at h1 <;> simp [h1]
  · cases ℓ1 <;> simp [hu1, Ne.symm hu1]

theorem aux_height_first {k : ℕ} (hk : k < p) :
    wordHeight (auxX p a1 X) (auxY p a1 Y) k = wordHeight X Y k := by
  unfold wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < p := by have := Finset.mem_range.mp hi; omega
  rw [auxY_first this, auxX_first this]

theorem aux_height_mid (ha : a1 ∈ slotSet p w X Y)
    (hHp : wordHeight X Y (p - 1) = 1) {r : ℕ} (hr : r < p) :
    wordHeight (auxX p a1 X) (auxY p a1 Y) (p + r) =
      1 + wordHeight X Y r - (if a1.2 ≤ r then 1 else 0) := by
  have e1 := sum_window (auxX p a1 X) (auxY p a1 Y) (p - 1) (r + 1)
  rw [show p - 1 + (r + 1) = p + r by omega, aux_height_first (by omega : p - 1 < p), hHp] at e1
  have e2 : ∑ u ∈ Finset.range (r + 1), (auxY p a1 Y (p - 1 + 1 + u) -
      auxX p a1 X (p - 1 + 1 + u)) = ∑ u ∈ Finset.range (r + 1),
        ((Y u - X u) - (if u = a1.2 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [show p - 1 + 1 + u = p + u by omega]
    exact aux_mid_term ha (by have := Finset.mem_range.mp hu; omega)
  rw [e2, Finset.sum_sub_distrib, Finset.sum_ite_eq'] at e1
  have e3 : ∑ u ∈ Finset.range (r + 1), (Y u - X u) = wordHeight X Y r := rfl
  rw [e3] at e1
  have : a1.2 ∈ Finset.range (r + 1) ↔ a1.2 ≤ r := by simp
  by_cases hc : a1.2 ≤ r
  · simp only [this.mpr hc, ↓reduceIte, hc] at e1 ⊢
    linarith
  · simp only [this.not.mpr hc, ↓reduceIte, hc] at e1 ⊢
    linarith

theorem aux_height_last (hw : w < p) (ha : a1 ∈ slotSet p w X Y)
    (hHp : wordHeight X Y (p - 1) = 1) (hp : 0 < p) {r : ℕ} :
    wordHeight (auxX p a1 X) (auxY p a1 Y) (2 * p + r) = wordHeight X Y (p + r) := by
  have ha2 : a1.2 ≤ w := by
    obtain ⟨hmem, -⟩ := Finset.mem_filter.mp ha
    have := Finset.mem_range.mp (Finset.mem_product.mp hmem).2
    omega
  have hm := aux_height_mid ha hHp (r := p - 1) (by omega)
  rw [show p + (p - 1) = 2 * p - 1 by omega] at hm
  simp only [show a1.2 ≤ p - 1 by omega, ↓reduceIte] at hm
  have e1 := sum_window (auxX p a1 X) (auxY p a1 Y) (2 * p - 1) (r + 1)
  rw [show 2 * p - 1 + (r + 1) = 2 * p + r by omega, hm, hHp] at e1
  have e2 : ∑ u ∈ Finset.range (r + 1), (auxY p a1 Y (2 * p - 1 + 1 + u) -
      auxX p a1 X (2 * p - 1 + 1 + u)) = ∑ u ∈ Finset.range (r + 1),
        (Y (p - 1 + 1 + u) - X (p - 1 + 1 + u)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [show 2 * p - 1 + 1 + u = 2 * p + u by omega, show p - 1 + 1 + u = p + u by omega,
      auxY_last (by omega) hp, auxX_last (by omega) hp, show 2 * p + u - p = p + u by omega]
  have e3 := sum_window X Y (p - 1) (r + 1)
  rw [show p - 1 + (r + 1) = p + r by omega, hHp] at e3
  rw [e2, e3] at e1
  linarith

/-- **The auxiliary word is closed.** -/
theorem closedWord_aux (h : ClosedWord (p + w) X Y) (hw : w < p) (hp : 0 < p)
    (hHp : wordHeight X Y (p - 1) = 1) (ha : a1 ∈ slotSet p w X Y) :
    ClosedWord (2 * p + w) (auxX p a1 X) (auxY p a1 Y) := by
  have hbase : ∀ k, k ≤ 2 * p + w → auxBase p k ≤ p + w := by
    intro k hk; unfold auxBase; split_ifs <;> omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [auxY_first hp, auxX_first hp]; exact h.cap_zero
  · rw [auxY_last (by omega) hp, auxX_last (by omega) hp, show 2 * p + w - p = p + w by omega]
    exact h.cap_span
  · intro k hk1 hk
    have hb := h.binary_le (hbase k (by omega))
    refine ⟨?_, ?_⟩
    · unfold auxX; split_ifs
      · right; rfl
      · exact hb.1
    · unfold auxY; split_ifs
      · left; rfl
      · exact hb.2
  · intro k hk
    by_cases hkp : k < p
    · rw [aux_height_first hkp]; exact h.height_pos k (by omega)
    · by_cases hk2 : k < 2 * p
      · obtain ⟨r, rfl⟩ : ∃ r, k = p + r := ⟨k - p, by omega⟩
        rw [aux_height_mid ha hHp (by omega)]
        have := h.height_pos r (by omega)
        split_ifs <;> omega
      · obtain ⟨r, rfl⟩ : ∃ r, k = 2 * p + r := ⟨k - 2 * p, by omega⟩
        rw [aux_height_last hw ha hHp hp]
        exact h.height_pos _ (by omega)
  · rw [show 2 * p + w = 2 * p + w from rfl, aux_height_last hw ha hHp hp]
    exact h.height_span

theorem aux_support_first {k : ℕ} (hk : k < p) (ℓ : Label) :
    support (auxX p a1 X) (auxY p a1 Y) ℓ k = support X Y ℓ k := by
  cases ℓ <;> simp [support, auxX_first hk, auxY_first hk]

theorem aux_support_mid {u : ℕ} (hu : u < p) (ℓ : Label) :
    support (auxX p a1 X) (auxY p a1 Y) ℓ (p + u) =
      if a1 = (ℓ, u) then 0 else support X Y ℓ u := by
  have h1 : ¬ (p + u < p) := by omega
  have h2 : p + u < 2 * p := by omega
  cases ℓ
  · by_cases hc : a1 = (Label.X, u)
    · simp [support, auxX, h2, hc]
    · simp [support, auxX, auxBase, h1, h2, hc]
  · by_cases hc : a1 = (Label.Y, u)
    · simp [support, auxY, h2, hc]
    · simp [support, auxY, auxBase, h1, h2, hc]

theorem aux_support_last (hp : 0 < p) {u : ℕ} (ℓ : Label) :
    support (auxX p a1 X) (auxY p a1 Y) ℓ (2 * p + u) = support X Y ℓ (p + u) := by
  cases ℓ <;> simp [support, auxX_last (by omega : 2 * p ≤ 2 * p + u) hp,
    auxY_last (by omega : 2 * p ≤ 2 * p + u) hp, show 2 * p + u - p = p + u by omega]

/-- **The auxiliary word has just the two descending labeled residues varying.** -/
theorem variesSet_aux (h : ClosedWord (p + w) X Y) (hw : w < p) (hp : 0 < p)
    (hincl : ∀ ℓ r, r ≤ w → support X Y ℓ (p + r) = 1 → support X Y ℓ r = 1)
    (ha : a1 ∈ slotSet p w X Y) :
    variesSet (2 * p + w) p (auxX p a1 X) (auxY p a1 Y) = slotSet p w X Y := by
  have hmod : ∀ u q : ℕ, (q * p + u) % p = u % p := fun u q => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  ext ⟨ℓ, r⟩
  rw [mem_variesSet, varies_iff_support]
  simp only [slotSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and]
  constructor
  · rintro ⟨hr, i, hi, j, hj, hii, hjj, hne⟩
    have hi' := hi
    have hj' := hj
    by_contra hns
    -- every position of the class of `r` has the support of the position `r`
    have key : ∀ i, i ≤ 2 * p + w → i % p = r →
        support (auxX p a1 X) (auxY p a1 Y) ℓ i = support (auxX p a1 X) (auxY p a1 Y) ℓ r := by
      intro i hi hir
      have hq : i = (i / p) * p + r := by
        have := Nat.div_add_mod i p
        rw [hir] at this; linarith [mul_comm p (i / p)]
      have hq2 : i / p ≤ 2 := by
        by_contra hc
        have : 3 * p ≤ (i / p) * p := Nat.mul_le_mul_right p (by omega)
        omega
      have hbin := support_binary h ℓ (show r ≤ p + w by omega)
      interval_cases hq' : i / p
      · rw [show i = r by omega]
      · rw [show i = p + r by omega, aux_support_mid hr ℓ, aux_support_first hr]
        have : ¬ a1 = (ℓ, r) := by
          rintro rfl; exact hns (by
            obtain ⟨hm, h1, h2⟩ := Finset.mem_filter.mp ha
            have := Finset.mem_range.mp (Finset.mem_product.mp hm).2
            exact ⟨by omega, h1, h2⟩)
        simp [this]
      · have hrw : r ≤ w := by omega
        rw [show i = 2 * p + r by omega, aux_support_last hp ℓ, aux_support_first hr]
        have b2 := support_binary h ℓ (show p + r ≤ p + w by omega)
        have hi2 := hincl ℓ r hrw
        by_contra hne2
        exact hns ⟨by omega, by omega, by omega⟩
    exact hne ((key i (by omega) hii).trans (key j (by omega) hjj).symm)
  · rintro ⟨hr, h1, h2⟩
    refine ⟨by omega, r, by omega, 2 * p + r, by omega, Nat.mod_eq_of_lt (by omega), ?_, ?_⟩
    · rw [hmod r 2, Nat.mod_eq_of_lt (by omega)]
    · rw [aux_support_first (by omega), aux_support_last hp]; omega

end SkewRestorationClock.Words
