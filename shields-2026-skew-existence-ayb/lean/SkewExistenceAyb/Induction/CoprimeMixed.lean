/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CommonOuter

/-!
# `subsec:relocation`: `g = 1` with a mixed mark

With a mixed mark the label without variable slots is periodic, and not constant since the word
starts at `1` and ends at `0` on it.  This excludes coprime pitches when both marks are mixed on
one label, and when one mark is ordinary and the fixed label of the mixed one carries at most one
disagreement.

**Differs from the paper's route.**  The second exclusion is the one-subslot lemma: it forces the
ordinary pitch to be two.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev sq (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

/-- A label without variable residues is periodic. -/
private theorem periodic_label {C : Diagram} {f : ℕ} (hf : 0 < f) {l : Label}
    (h : ∀ r, (l, r) ∉ diagramVariesSet C f) : ∀ k ≤ span C, sq C l k = sq C l (k % f) := by
  intro k hk
  have const := not_varies_iff.mp fun hc => h (k % f)
    (mem_variesSet.mpr ⟨Nat.mod_lt _ hf, hc⟩)
  have := const k (k % f) hk ((Nat.mod_le _ _).trans hk) rfl (Nat.mod_mod _ _)
  cases l <;> simp only [word] at this <;> simp only [sq, SkewRestorationClock.Words.support, this]

private theorem sq_head (C : Diagram) (l : Label) : sq C l 0 = 1 := by
  cases l <;> simp [sq, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]

private theorem sq_cap {C : Diagram} (hC : IsConnectedSkew C) (l : Label) :
    sq C l (span C) = 0 := by
  have c := (closedWord_wordX_wordY hC).cap_span
  cases l <;> simp [sq, SkewRestorationClock.Words.support, c.1, c.2]

/-- **Both marks mixed on one label**: the pitches are not coprime. -/
theorem not_coprime_of_same_label {C C' : Diagram} (hC : IsConnectedSkew C)
    (hC' : IsConnectedSkew C') (hs : span C' = span C) {f e : ℕ} (hf : 2 ≤ f) (he : 2 ≤ e)
    (h3f : 3 * f ≤ span C) (h3e : 3 * e ≤ span C) {l : Label}
    (nv : ∀ r, (l, r) ∉ diagramVariesSet C f) (nv' : ∀ r, (l, r) ∉ diagramVariesSet C' e)
    {x y : Label × ℕ} (h1 : losses C C' ⊆ {x}) (h2 : losses C' C ⊆ {y}) :
    ¬ Nat.Coprime f e := by
  intro hco
  set a : ℕ → ℤ := fun k => sq C l (k % f) with ha
  set b : ℕ → ℤ := fun k => sq C' l (k % e) with hb
  have ea : ∀ k ≤ span C, a k = sq C l k := fun k hk =>
    (periodic_label (by omega) nv k hk).symm
  have eb : ∀ k ≤ span C, b k = sq C' l k := fun k hk =>
    (periodic_label (by omega) nv' k (hs ▸ hk)).symm
  have ba : ∀ k, a k = 0 ∨ a k = 1 := fun k =>
    support_binary (closedWord_wordX_wordY hC) l (by
      have := Nat.mod_lt k (show 0 < f by omega); omega)
  have bb : ∀ k, b k = 0 ∨ b k = 1 := fun k =>
    support_binary (closedWord_wordX_wordY hC') l (by
      have := Nat.mod_lt k (show 0 < e by omega); omega)
  have pa : Function.Periodic a f := fun k => by rw [ha]; simp only [Nat.add_mod_right]
  have pb : Function.Periodic b e := fun k => by rw [hb]; simp only [Nat.add_mod_right]
  obtain ⟨c, hc⟩ := eq_const_of_two_periods (l := span C + 1) hf he hco (by omega) (by omega)
    ba bb pa pb (p := x.2) (q := y.2)
    (fun k hk e1 e2 => by
      have hk' : k ≤ span C := by omega
      rw [ea k hk'] at e1
      rw [eb k hk'] at e2
      have : (l, k) ∈ losses C C' := mem_losses.mpr ⟨by omega, e1, e2⟩
      exact congrArg Prod.snd (mem_singleton.mp (h1 this)))
    (fun k hk e1 e2 => by
      have hk' : k ≤ span C := by omega
      rw [ea k hk'] at e1
      rw [eb k hk'] at e2
      have : (l, k) ∈ losses C' C := mem_losses.mpr ⟨by omega, e2, e1⟩
      exact congrArg Prod.snd (mem_singleton.mp (h2 this)))
  have c0 := (hc 0 (by omega)).1
  have cN := (hc (span C) (by omega)).1
  rw [ea 0 (Nat.zero_le _), sq_head] at c0
  rw [ea _ le_rfl, sq_cap hC] at cN
  omega

/-- **One mark ordinary, one mixed**, with at most one disagreement on the fixed label of the
mixed one: the pitches are not coprime. -/
theorem not_coprime_of_ordinary_mixed {E C : Diagram} (_hE : IsConnectedSkew E)
    (hC : IsConnectedSkew C) (hs : span C = span E) {s t : ℕ} (hs3 : 3 ≤ s) (ht : 2 ≤ t)
    {v1 v2 : Label × ℕ} (d : PitchData E s v1 v2) (h3t : 3 * t ≤ span E) {l : Label} {r : ℕ}
    (hr : ∀ v, v = v1 ∨ v = v2 → v.1 = l → v = (l, r)) (hrv : (l, r) = v1 ∨ (l, r) = v2)
    (nv : ∀ r', (l, r') ∉ diagramVariesSet C t) {z : ℕ}
    (herr : ∀ k ≤ span E, sq E l k ≠ sq C l k → k = z) : ¬ Nat.Coprime s t := by
  intro hco
  have h3s := d.three
  have rs : r < s := by
    rcases hrv with h | h
    · have := d.lt1; rw [← h] at this; exact this
    · have := d.lt2; rw [← h] at this; exact this
  set a : ℕ → ℤ := fun k => sq E l k with ha
  set b : ℕ → ℤ := fun k => sq C l (k % t) with hb
  have eb : ∀ k ≤ span E, b k = sq C l k := fun k hk =>
    (periodic_label (by omega) nv k (hs ▸ hk)).symm
  have bb : ∀ k, b k = 0 ∨ b k = 1 := fun k =>
    support_binary (closedWord_wordX_wordY hC) l (by
      have := Nat.mod_lt k (show 0 < t by omega); omega)
  have pb : Function.Periodic b t := fun k => by rw [hb]; simp only [Nat.add_mod_right]
  have pa : ∀ k < span E + 1, k % s ≠ r → a k = a (k % s) := by
    intro k hk hne
    have hk' : k ≤ span E := by omega
    have n1 : (l, k % s) ≠ v1 := fun e => by
      have := hr v1 (Or.inl rfl) (by rw [← e])
      exact hne (congrArg Prod.snd (e.trans this))
    have n2 : (l, k % s) ≠ v2 := fun e => by
      have := hr v2 (Or.inr rfl) (by rw [← e])
      exact hne (congrArg Prod.snd (e.trans this))
    exact d.const l k hk' (k % s) ((Nat.mod_le _ _).trans hk') (Nat.mod_mod _ _).symm n1 n2
  have var : ∀ w : ℤ, w = 0 ∨ w = 1 → ∃ i < span E + 1, ∃ j < span E + 1, i ≠ j ∧ i % s = r ∧
      j % s = r ∧ a i = w ∧ a j = w := by
    intro w hw
    obtain ⟨i, hi, j, hj, hij, mi, mj, ei, ej⟩ := d.two (l, r) hrv w hw
    exact ⟨i, by omega, j, by omega, hij, mi, mj, ei, ej⟩
  obtain ⟨s2, -⟩ := one_subslot (l := span E + 1) (e := z) (by omega) ht hco (by omega)
    (by omega) bb pa var pb (fun k hk hne => herr k (by omega) (by
      change a k ≠ b k at hne
      rwa [eb k (by omega)] at hne))
  omega

end SkewExistenceAyb.Induction
