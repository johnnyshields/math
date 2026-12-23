-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/CoprimeCycle.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/CoprimeCycle.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/CoprimeCycle.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.ResidueCycles

/-!
# The punctured addition-by-`Q` cycle at coprime periods

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, the ordinary coprime case): "If the inner is not a line, both punctured
addition-by-\(Q\) cycles are nonconstant binary monotone paths."

At `gcd (r, Q) = 1` the map `ρ ↦ ρ + Q (mod r)` is one cycle.  Removing the hole `h` leaves the path
`node h 1, …, node h (r - 1)`, `node h k = (h + k Q) mod r`, which visits every other residue
(`node_surj`).  A word of period `r` off `h` whose upper comparisons `f (i + Q) ≤ f i` hold is
nonincreasing along the path (`path_step`), and a nonincreasing nonconstant sequence of bits has a
descent (`exists_descent`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

namespace ResidueCycles

/-- The `k`-th node of the cycle punctured at `h`. -/
def node (r : ℕ) (Q h : ℤ) (k : ℕ) : ℤ := (h + k * Q) % r

variable {r : ℕ} {Q h : ℤ}

theorem node_bounds (hr : 0 < r) (k : ℕ) : 0 ≤ node r Q h k ∧ node r Q h k < r :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem node_succ (k : ℕ) : (node r Q h k + Q) % r = node r Q h (k + 1) := by
  unfold node
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
  push_cast; ring_nf

theorem node_ne (hr : 0 < r) (hcop : Int.gcd r Q = 1) (h0 : 0 ≤ h) (h1 : h < r) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < r) : node r Q h k ≠ h := by
  intro he
  unfold node at he
  have hd : (r : ℤ) ∣ (k : ℤ) * Q := by
    have h2 : (h + k * Q) % r = h % r := by rw [he, Int.emod_eq_of_lt h0 h1]
    have := Int.ModEq.dvd h2.symm
    simpa using this
  have : (r : ℤ) ∣ (k : ℤ) := Int.dvd_of_dvd_mul_left_of_gcd_one hd hcop
  have := Int.le_of_dvd (by omega) this
  omega

theorem node_surj (hr : 0 < r) (hcop : Int.gcd r Q = 1) (h0 : 0 ≤ h) (h1 : h < r) {ρ : ℤ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < r) (hρh : ρ ≠ h) :
    ∃ k : ℕ, 1 ≤ k ∧ k < r ∧ node r Q h k = ρ := by
  obtain ⟨k, hk⟩ := exists_steps (Q := Q) (ρ := h) hr hρ0 hρ1 (by rw [hcop]; simp)
  refine ⟨k % r, ?_, Nat.mod_lt _ hr, ?_⟩
  · by_contra h0'
    have hk0 : k % r = 0 := by omega
    apply hρh
    rw [← hk]
    have : (r : ℤ) ∣ (k : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hk0
    obtain ⟨m, hm⟩ := this
    rw [hm, show h + r * m * Q = h + r * (m * Q) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt h0 h1]
  · unfold node
    rw [← hk]
    apply Int.ModEq.eq
    apply Int.ModEq.add_left
    apply Int.ModEq.mul_right
    have : ((k % r : ℕ) : ℤ) = (k : ℤ) % r := by push_cast; rfl
    rw [this]
    exact Int.mod_modEq _ _

variable {f : ℤ → ℤ} {L : ℕ}

/-- **A step of the punctured path.**  Along the path the word is nonincreasing, provided the
position of the node in `[1, r]` is a comparison position (`r < w`, or the node is not zero). -/
theorem path_step {w : ℤ} (hr : 0 < r) (hcop : Int.gcd r Q = 1) (hrw : (r : ℤ) ≤ w)
    (hQ : 0 < Q) (hQw : Q + w - 1 ≤ L) (h0 : 0 ≤ h) (h1 : h < r)
    (hp : PeriodWords.PeriodExcept L r {h} f)
    (hup : ∀ i, 1 ≤ i → i ≤ w - 1 → i % r ≠ h → (i + Q) % r ≠ h → f (i + Q) ≤ f i)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < r) (hw : (r : ℤ) < w ∨ node r Q h k ≠ 0) :
    f (rep r (node r Q h (k + 1))) ≤ f (rep r (node r Q h k)) := by
  have hrL : r ≤ L := by omega
  have gen := eq_generic hr hrL hp
  obtain ⟨n0, n1⟩ := node_bounds (Q := Q) (h := h) hr k
  obtain ⟨b1, b2⟩ := rep_bounds hr n0 n1
  have hm := rep_mod hr n0 n1
  have hne := node_ne hr hcop h0 h1 hk1 (by omega)
  have hne' := node_ne (Q := Q) hr hcop h0 h1 (k := k + 1) (by omega) hk2
  have hb : rep r (node r Q h k) ≤ w - 1 := by
    rcases hw with hw | hw
    · omega
    · unfold rep; rw [if_neg hw]; omega
  have hs : (rep r (node r Q h k) + Q) % r = node r Q h (k + 1) := by
    rw [Int.add_emod, hm, ← node_succ, Int.add_emod (node r Q h k) Q,
      Int.emod_eq_of_lt n0 n1]
  have hu := hup _ b1 hb (by rw [hm]; exact hne) (by rw [hs]; exact hne')
  rw [gen (rep r (node r Q h k) + Q) (by omega) (by omega)
    (by rw [hs]; simpa using hne')] at hu
  rw [hs] at hu
  exact hu

/-- **A descent.**  A nonincreasing sequence of bits on `[1, n]` that is not constant steps down
from one to zero somewhere. -/
theorem exists_descent {α : ℕ → ℤ} {n : ℕ} (hbit : ∀ k, 1 ≤ k → k ≤ n → α k = 0 ∨ α k = 1)
    (hmono : ∀ k, 1 ≤ k → k + 1 ≤ n → α (k + 1) ≤ α k) {k₁ k₂ : ℕ} (h₁ : 1 ≤ k₁) (h₁' : k₁ ≤ n)
    (h₂ : 1 ≤ k₂) (h₂' : k₂ ≤ n) (hne : α k₁ ≠ α k₂) :
    ∃ k, 1 ≤ k ∧ k + 1 ≤ n ∧ α k = 1 ∧ α (k + 1) = 0 := by
  classical
  have mono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → α b ≤ α a := by
    intro a b ha hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact le_trans (hmono b (by omega) hb) (ih (by omega))
  -- a one before a zero
  obtain ⟨a, b, ha, hab, hb, hα1, hα0⟩ : ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ α a = 1 ∧ α b = 0 := by
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · have := mono k₁ k₂ h₁ h.le h₂'
      rcases hbit k₁ h₁ h₁' with e1 | e1 <;> rcases hbit k₂ h₂ h₂' with e2 | e2 <;>
        first | exact absurd (e1.trans e2.symm) hne | omega | exact ⟨k₁, k₂, h₁, h, h₂', e1, e2⟩
    · exact absurd (congrArg α h) hne
    · have := mono k₂ k₁ h₂ h.le h₁'
      rcases hbit k₁ h₁ h₁' with e1 | e1 <;> rcases hbit k₂ h₂ h₂' with e2 | e2 <;>
        first | exact absurd (e1.trans e2.symm) hne | omega | exact ⟨k₂, k₁, h₂, h, h₁', e2, e1⟩
  have hex : ∃ m, a ≤ m ∧ α (m + 1) = 0 := ⟨b - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hα0⟩
  set m := Nat.find hex with hmdef
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmb : m + 1 ≤ b := by
    have := Nat.find_min' hex (m := b - 1) ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hα0⟩
    omega
  refine ⟨m, by omega, by omega, ?_, hm2⟩
  rcases Nat.eq_or_lt_of_le hm1 with he | hlt
  · rw [hmdef, ← he]; exact hα1
  · have hmin := Nat.find_min hex (m := m - 1) (by omega)
    have e : m - 1 + 1 = m := by omega
    rw [e] at hmin
    rcases hbit m (by omega) (by omega) with h0 | h0
    · exact absurd ⟨by omega, h0⟩ hmin
    · exact h0

end ResidueCycles

end SkewRibbonRecognition
