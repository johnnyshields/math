/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/SlotWordsHH.lean (coherent two-slot recognition dependency)
import SkewGluing.OrdinaryFold.Realize
import SkewRestorationClock.Words.NativeWords
import SkewRestorationClock.Words.Slots

/-!
# The slot form of the words at two horizontal slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, the construction of the mark for the type HH).

A closed word of span `N = M p + w`, `p, M ≥ 2`, `0 < w < p`, whose varying labeled residues are
`(X, s)` and `(Y, t)` with `1 ≤ s ≤ w`, `t < w`, `t ≤ s` is in the slot form `SlotWords` of the
gluing development (`slotWords_of_hh`), with the generic bits `A⁰`, `B⁰` the first block of the
words with the slots set to `0`.  The word `Y` plays the role of `A` and `X` that of `B`.  This is
the input of `SkewGluing.OrdinaryFold.SlotWords.exists_root`, which builds the inner, its legal
mark and the outer.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift

variable {N p M w s t : ℕ} {X Y : ℕ → ℤ}

/-- The identity `H(M p + r) = H(r) + 1 - [t ≤ r] - [s ≤ r]` for `r ≤ w` at the slots `Y_t`, `X_s`:
the variable slots are the only places where the first and last blocks differ. -/
theorem shift_height (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p)
    (hN : N = M * p + w)
    (hnvY : ∀ r < p, r ≠ t → ∀ x ≤ N, x % p = r → Y x = Y r)
    (hnvX : ∀ r < p, r ≠ s → ∀ x ≤ N, x % p = r → X x = X r)
    (hYt : Y t = 1) (hYt' : Y (M * p + t) = 0) (hXs : X s = 0) (hXs' : X (M * p + s) = 1)
    (hHMp : wordHeight X Y (M * p - 1) = 1) {r : ℕ} (hr : r ≤ w) :
    wordHeight X Y (M * p + r) =
      wordHeight X Y r + 1 - (if t ≤ r then 1 else 0) - (if s ≤ r then 1 else 0) := by
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hterm : ∀ i ≤ w, (Y (M * p + i) - X (M * p + i)) =
      (Y i - X i) - (if i = t then 1 else 0) - (if i = s then 1 else 0) := by
    intro i hi
    have hip : i < p := by omega
    have hmod : (M * p + i) % p = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hip]
    have hle : M * p + i ≤ N := by omega
    have hY : Y (M * p + i) = Y i - (if i = t then 1 else 0) := by
      by_cases hit : i = t
      · subst hit; simp [hYt, hYt']
      · simp [hit, hnvY i hip hit _ hle hmod]
    have hX : X (M * p + i) = X i + (if i = s then 1 else 0) := by
      by_cases his : i = s
      · subst his; simp [hXs, hXs']
      · simp [his, hnvX i hip his _ hle hmod]
    rw [hY, hX]; ring
  have e1 := sum_window X Y (M * p - 1) (r + 1)
  rw [show M * p - 1 + (r + 1) = M * p + r by omega, hHMp] at e1
  have e2 : ∑ u ∈ Finset.range (r + 1), (Y (M * p - 1 + 1 + u) - X (M * p - 1 + 1 + u)) =
      ∑ u ∈ Finset.range (r + 1), ((Y u - X u) - (if u = t then 1 else 0) -
        (if u = s then 1 else 0)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [show M * p - 1 + 1 + u = M * p + u by omega]
    exact hterm u (by have := Finset.mem_range.mp hu; omega)
  rw [e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at e1
  have e3 : ∑ u ∈ Finset.range (r + 1), (Y u - X u) = wordHeight X Y r := rfl
  rw [e3] at e1
  simp only [Finset.mem_range, Nat.lt_succ_iff] at e1
  linarith

/-- **The words at two horizontal slots are in slot form.**  Let `(X, Y)` be a closed word of
span `N = M p + w`, `p, M ≥ 2`, `0 < w < p`, with varying labeled residues `(X, s)` and `(Y, t)`,
`1 ≤ s ≤ w`, `t < w`, `t ≤ s`.  Then the pair `(A, B) = (Y, X)` is in the slot form
`SlotWords` with the generic bits `A⁰ j = Y j`, `B⁰ j = X j` off the slots and `0` on them. -/
theorem slotWords_of_hh (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M) (hw0 : 0 < w)
    (hw : w < p) (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2)
    (hset : variesSet N p X Y = portSlots .a s t) (hs1 : 1 ≤ s) (hsw : s ≤ w) (htw : t < w)
    (hts : t ≤ s) :
    SlotWords Y X (fun j => if j = t then 0 else Y j) (fun j => if j = s then 0 else X j)
      N p M w t s := by
  obtain ⟨-, hdesc, hHw, hHMp, hHp, hHNp, -⟩ := two_slots_count h hp hM hw hN hV
  have hmemX : ((Label.X, s) : Label × ℕ) ∈ variesSet N p X Y := by rw [hset]; simp [portSlots]
  have hmemY : ((Label.Y, t) : Label × ℕ) ∈ variesSet N p X Y := by rw [hset]; simp [portSlots]
  obtain ⟨-, hXs, hXs'⟩ : s ≤ w ∧ X s = 0 ∧ X (M * p + s) = 1 := by
    obtain ⟨a, b, c⟩ := hdesc _ hmemX
    simp only [support] at b c
    exact ⟨a, by omega, by omega⟩
  obtain ⟨-, hYt, hYt'⟩ : t ≤ w ∧ Y t = 1 ∧ Y (M * p + t) = 0 := by
    obtain ⟨a, b, c⟩ := hdesc _ hmemY
    simp only [support] at b c
    exact ⟨a, b, c⟩
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hnv : ∀ (ℓ : Label) (r : ℕ), r < p → (ℓ = .X → r ≠ s) → (ℓ = .Y → r ≠ t) →
      ∀ x ≤ N, x % p = r → word X Y ℓ x = word X Y ℓ r := by
    intro ℓ r hr hX hY x hx hxr
    refine not_varies_iff.mp (fun hv => ?_) x r hx (by omega) hxr (Nat.mod_eq_of_lt hr)
    have := (mem_variesSet (a := (ℓ, r))).mpr ⟨hr, hv⟩
    rw [hset] at this
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hX h1 h2
    · exact hY h1 h2
  have hnvY : ∀ r < p, r ≠ t → ∀ x ≤ N, x % p = r → Y x = Y r := fun r hr hrt x hx hxr =>
    hnv .Y r hr (fun e => by cases e) (fun _ => hrt) x hx hxr
  have hnvX : ∀ r < p, r ≠ s → ∀ x ≤ N, x % p = r → X x = X r := fun r hr hrs x hx hxr =>
    hnv .X r hr (fun _ => hrs) (fun e => by cases e) x hx hxr
  have hH : ∀ k, heightWord Y X k = wordHeight X Y k := fun k =>
    (wordHeight_eq_heightWord h.cap_zero.1 h.cap_zero.2 k).symm
  have hcap0 := h.cap_zero
  have hcapN := h.cap_span
  have hbin : ∀ k, k ≤ N → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1) := fun k hk => h.binary_le hk
  refine
    { N_eq := hN, M_ge := hM, wg_pos := hw0, wg_lt := hw, τ_lt := htw, σ_pos := hs1,
      σ_le := hsw, words := ⟨?_, ?_, ?_⟩, A0_bit := ?_, B0_bit := ?_, delta := ?_, rho := ?_,
      genA := ?_, genB := ?_, capA_init := fun _ => hYt, capB_init := hXs,
      capA_term := ?_, capB_term := ?_, pinch_wg := ?_, pinch_g := ?_, pinch_Ng := ?_,
      pinch_Nwg := ?_, pos := ?_, A_wg := ?_, B_zero := ?_, A_zero := ?_ }
  · intro k hk1 hk
    obtain ⟨a, b⟩ := h.binary k hk1 hk
    exact ⟨b, a⟩
  · intro k hk; rw [hH]; exact h.height_pos k hk
  · rw [hH]; exact h.height_pred
  · intro j hj
    by_cases hjt : j = t
    · simp [hjt]
    · simp only [hjt, ↓reduceIte]; exact (hbin j (by omega)).2
  · intro j hj
    by_cases hjs : j = s
    · simp [hjs]
    · simp only [hjs, ↓reduceIte]; exact (hbin j (by omega)).1
  · have hA : ∀ j, (if j = t then (0 : ℤ) else Y j) = Y j - (if j = t then Y j else 0) := by
      intro j; split_ifs <;> simp
    have hB : ∀ j, (if j = s then (0 : ℤ) else X j) = X j - (if j = s then X j else 0) := by
      intro j; split_ifs <;> simp
    simp only [hA, hB, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range,
      show t < p by omega, show s < p by omega, ↓reduceIte, hYt, hXs]
    have e : ∑ j ∈ Finset.range p, (Y j - X j) = wordHeight X Y (p - 1) := by
      have : p - 1 + 1 = p := by omega
      simp only [wordHeight, this]
    rw [Finset.sum_sub_distrib] at e
    rw [hHp] at e
    linarith
  · simp
  · intro x hx1 hxN hxt
    have hr : x % p ≠ t := hxt
    simp only [hr, ↓reduceIte]
    exact hnvY _ (Nat.mod_lt _ (by omega)) hr x hxN.le rfl
  · intro x hx1 hxN hxs
    have hr : x % p ≠ s := hxs
    simp only [hr, ↓reduceIte]
    exact hnvX _ (Nat.mod_lt _ (by omega)) hr x hxN.le rfl
  · rw [show N - w + t = M * p + t by omega]; exact hYt'
  · intro _; rw [show N - w + s = M * p + s by omega]; exact hXs'
  · rw [hH]; exact hHw
  · rw [hH]; exact hHp
  · rw [hH]; exact hHNp
  · rw [hH, show N - 1 - w = M * p - 1 by omega]; exact hHMp
  · intro r hr
    rw [hH]
    have h1 : 1 ≤ wordHeight X Y r := h.height_pos r (by omega)
    have h2 : 1 ≤ wordHeight X Y (M * p + r) := h.height_pos _ (by omega)
    have h3 := shift_height hp hM hw hN hnvY hnvX hYt hYt' hXs hXs' hHMp hr.le
    by_cases hsr : s ≤ r
    · simp only [hsr, ↓reduceIte, show t ≤ r by omega] at h3 ⊢
      omega
    · simp only [hsr, ↓reduceIte]
      omega
  · have : w ≠ t := by omega
    simp only [this, ↓reduceIte]
    have := hnvY w hw this N (by omega) (by rw [hN, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hw])
    rw [← this]; exact hcapN.1
  · simp only [show (0 : ℕ) ≠ s by omega, ↓reduceIte]; exact hcap0.2
  · intro ht1
    simp only [show (0 : ℕ) ≠ t by omega, ↓reduceIte]; exact hcap0.1

/-- **A proper legal chart of type HH from two horizontal slots** (`prop:two-slots`, HH).  For a
connected `B` of span `M p + w`, `p, M ≥ 2`, `0 < w < p`, whose varying labeled residues are
`(X, s)`, `(Y, t)` with `1 ≤ s ≤ w`, `t < w`, `t ≤ s`, there is a proper legal chart of `B` of
pitch `p`, case (a), with a nonempty mark of width `w`. -/
theorem exists_chart_hh {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw0 : 0 < w) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2)
    (hset : diagramVariesSet B p = portSlots .a s t) (hs1 : 1 ≤ s) (hsw : s ≤ w) (htw : t < w)
    (hts : t ≤ s) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.case = .a ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = w := by
  have hcw := closedWord_wordX_wordY hB
  have hsw' := slotWords_of_hh hcw hp hM hw0 hw hN hV hset hs1 hsw htw hts
  refine hsw'.exists_root hB rfl ?_ ?_
  · intro k hk1 hk
    exact (wordY_internal hk1 hk).symm
  · intro k hk1 hk
    exact (wordX_internal hk1 hk).symm

end SkewRestorationClock.Words
