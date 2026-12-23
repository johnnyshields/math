-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyCycleWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyCycleWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyCycleWords.lean (dependency closure of the cell admission)
import SkewGluing.Decoder
import SkewRibbonRecognition.Completion.EmptyCycleClasses

/-!
# The native words of an empty inner with two shift-closed sets

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section `sec:completion`
(`rt:empty-cycles`), the word-level half of the proof.

`EmptyCyclesData J r w` records a connected diagram `J` of span `r` whose boundary words satisfy
the two shift conditions of `rt:empty-cycles` at `0 < w < r`: a row position of `J` shifted down
by `w`, and a column position shifted up by `w`, either returns to the zero residue or stays in the
same word.  With `g = gcd r w`, both words are constant on each nonzero residue class modulo `g`
(`EmptyCyclesData.wordB_class`, `EmptyCyclesData.wordA_class`), and the word sums over the first
`g` positions agree (`EmptyCyclesData.sum_first_strip`).

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

open SkewGluing

/-- The hypotheses of `rt:empty-cycles` on the boundary words of a connected diagram `J` of
span `r`: `I = {k : B_k = 1}` satisfies `(I - w) mod r ⊆ I ∪ {0}` and `C = {k : A_k = 1}` satisfies
`(C + w) mod r ⊆ C ∪ {0}`. -/
structure EmptyCyclesData (J : Diagram) (r w : ℕ) : Prop where
  conn : IsConnectedSkew J
  span_eq : span J = r
  w_pos : 0 < w
  w_lt : w < r
  rows : ∀ k : ℕ, 0 < k → k < r → wordB J k = 1 →
    (k + r - w) % r = 0 ∨ wordB J (((k + r - w) % r : ℕ) : ℤ) = 1 ∧ 0 < (k + r - w) % r
  cols : ∀ k : ℕ, 0 < k → k < r → wordA J k = 1 →
    (k + w) % r = 0 ∨ wordA J (((k + w) % r : ℕ) : ℤ) = 1 ∧ 0 < (k + w) % r

namespace EmptyCyclesData

variable {J : Diagram} {r w : ℕ}

theorem wordA_bit' (h : EmptyCyclesData J r w) {k : ℕ} (hk0 : 0 < k) (hk : k < r) :
    wordA J k = 0 ∨ wordA J k = 1 :=
  Lines.wordA_bit h.conn (by omega) (by rw [h.span_eq]; exact_mod_cast hk)

theorem wordB_bit' (h : EmptyCyclesData J r w) {k : ℕ} (hk0 : 0 < k) (hk : k < r) :
    wordB J k = 0 ∨ wordB J k = 1 :=
  Lines.wordB_bit h.conn (by omega) (by rw [h.span_eq]; exact_mod_cast hk)

theorem step_class {r u g k : ℕ} (hgr : g ∣ r) (hgu : g ∣ u) :
    (k + u) % r % g = k % g := by
  rw [Nat.mod_mod_of_dvd _ hgr, Nat.add_mod, Nat.mod_eq_zero_of_dvd hgu, add_zero, Nat.mod_mod]

theorem gcd_sub (hw : w < r) : Nat.gcd r (r - w) = Nat.gcd r w := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd r (r - w) ∣ r := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd r (r - w) ∣ r - w := Nat.gcd_dvd_right _ _
    refine Nat.dvd_gcd h1 ?_
    have := Nat.dvd_sub h1 h2
    rwa [Nat.sub_sub_self hw.le] at this
  · have h1 : Nat.gcd r w ∣ r := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd r w ∣ w := Nat.gcd_dvd_right _ _
    exact Nat.dvd_gcd h1 (Nat.dvd_sub h1 h2)

/-- The row word is constant on each nonzero residue class modulo `gcd r w`. -/
theorem wordB_class (h : EmptyCyclesData J r w) {k k' : ℕ} (hk0 : 0 < k) (hk : k < r)
    (hk0' : 0 < k') (hk' : k' < r) (hcls : k % Nat.gcd r w = k' % Nat.gcd r w)
    (hnz : k % Nat.gcd r w ≠ 0) : wordB J k = wordB J k' := by
  have hgr : Nat.gcd r w ∣ r := Nat.gcd_dvd_left r w
  have hgw : Nat.gcd r w ∣ w := Nat.gcd_dvd_right r w
  have hgu : Nat.gcd r w ∣ r - w := Nat.dvd_sub hgr hgw
  have key : ∀ a b : ℕ, 0 < a → a < r → 0 < b → b < r → a % Nat.gcd r w = b % Nat.gcd r w →
      a % Nat.gcd r w ≠ 0 → wordB J a = 1 → wordB J b = 1 := by
    intro a b ha0 ha hb0 hb hab hanz hP
    refine constant_on_class (r := r) (u := r - w) (P := fun k => wordB J k = 1)
      (by have := h.w_lt; omega) (by have := h.w_pos; omega) ?_ ha0 ha hb ?_ ?_ hP
    · intro k hk0 hk hnz' hPk
      rw [gcd_sub h.w_lt] at hnz'
      have hrow := h.rows k hk0 hk hPk
      have e : (k + (r - w)) % r = (k + r - w) % r := by
        congr 1; have := h.w_lt; omega
      rw [e]
      rcases hrow with h0 | h1
      · exfalso; apply hnz'
        have := step_class (k := k) (u := r - w) hgr hgu
        rw [e, h0] at this
        simpa using this.symm
      · exact h1.1
    · rw [gcd_sub h.w_lt]; exact hab
    · rw [gcd_sub h.w_lt]; exact hanz
  rcases h.wordB_bit' hk0 hk with h0 | h1
  · rcases h.wordB_bit' hk0' hk' with h0' | h1'
    · rw [h0, h0']
    · exfalso
      have := key k' k hk0' hk' hk0 hk hcls.symm (by rw [← hcls]; exact hnz) h1'
      rw [h0] at this; omega
  · rw [h1]; exact (key k k' hk0 hk hk0' hk' hcls hnz h1).symm

/-- The column word is constant on each nonzero residue class modulo `gcd r w`. -/
theorem wordA_class (h : EmptyCyclesData J r w) {k k' : ℕ} (hk0 : 0 < k) (hk : k < r)
    (hk0' : 0 < k') (hk' : k' < r) (hcls : k % Nat.gcd r w = k' % Nat.gcd r w)
    (hnz : k % Nat.gcd r w ≠ 0) : wordA J k = wordA J k' := by
  have hgr : Nat.gcd r w ∣ r := Nat.gcd_dvd_left r w
  have hgw : Nat.gcd r w ∣ w := Nat.gcd_dvd_right r w
  have key : ∀ a b : ℕ, 0 < a → a < r → 0 < b → b < r → a % Nat.gcd r w = b % Nat.gcd r w →
      a % Nat.gcd r w ≠ 0 → wordA J a = 1 → wordA J b = 1 := by
    intro a b ha0 ha hb0 hb hab hanz hP
    refine constant_on_class (r := r) (u := w) (P := fun k => wordA J k = 1)
      h.w_pos h.w_lt ?_ ha0 ha hb hab hanz hP
    intro k hk0 hk hnz' hPk
    have hcol := h.cols k hk0 hk hPk
    rcases hcol with h0 | h1
    · exfalso; apply hnz'
      have := step_class (k := k) (u := w) hgr hgw
      rw [h0] at this
      simpa using this.symm
    · exact h1.1
  rcases h.wordA_bit' hk0 hk with h0 | h1
  · rcases h.wordA_bit' hk0' hk' with h0' | h1'
    · rw [h0, h0']
    · exfalso
      have := key k' k hk0' hk' hk0 hk hcls.symm (by rw [← hcls]; exact hnz) h1'
      rw [h0] at this; omega
  · rw [h1]; exact (key k k' hk0 hk hk0' hk' hcls hnz h1).symm

end EmptyCyclesData

end EmptyCycles

end SkewRibbonRecognition
