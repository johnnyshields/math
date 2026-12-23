/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/CapSuffix.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.CapTable
import SkewRestorationClock.Ribbon.Components

/-!
# The neutral heads against the initial head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`, `eq:suffix`): "From `I` to either neutral head one
restores column 0 and either adds a row at `a` or removes a column at `a`."

`Alt I N a` is the hypothesis `(hh, hflag)` of `Components.suffix_sets`: the weak height of `N`
exceeds that of `I` by one exactly on `[1, a]`, and the flags agree beyond `a`.  For each of the
four attachment types and both neutral heads of `eq:cap-table` there is a position `a` with
`Alt I N a`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing

/-- The neutral head `N` is the initial head `I` with column `0` restored and one row added or one
column removed at `a`. -/
def Alt (I N : Flags) (a : ℕ) : Prop :=
  (∀ k, hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0)) ∧
    ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2)

theorem alt_of_step {I N : Flags} {a : ℕ}
    (hstep : ∀ j, step N j = step I j + (if j = 0 then 1 else 0) - (if j = a then 1 else 0))
    (hflag : ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2)) : Alt I N a :=
  ⟨hAt_alteration hstep, hflag⟩

section Table

variable {R C : Finset ℕ} {s t : ℕ}

theorem alt_HH_Z1 (hs : s ∈ R) (h0 : 0 ∈ C) :
    Alt (R.erase s, C.erase 0) (R, C) s := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = s <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_HH_Z0 (hs : s ∈ R) (ht : t ∈ C) (h0 : 0 ∈ C) :
    Alt (R.erase s, C.erase 0) (R.erase s, C.erase t) t := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = t <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_VV_Z0 (ht : t ∉ R) (hs : s ∉ C) (h0 : 0 ∈ insert s C) :
    Alt (R, (insert s C).erase 0) (insert t R, insert s C) t := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = t <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_VV_Z1 (ht : t ∉ R) (hs : s ∉ C) (h0 : 0 ∈ insert s C) :
    Alt (R, (insert s C).erase 0) (R, C) s := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = s <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_HV_Z0 (hs : s ∈ R) (ht : t ∉ R) (h0 : 0 ∈ C) :
    Alt (R.erase s, C.erase 0) (insert t (R.erase s), C) t := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = t <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_HV_Z1 (hs : s ∈ R) (ht : t ∉ R) (h0 : 0 ∈ C) :
    Alt (R.erase s, C.erase 0) (R, C) s := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = s <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_VH_Z0 (ht : t ∈ C) (hs : s ∉ C) (h0 : 0 ∈ insert s C) :
    Alt (R, (insert s C).erase 0) (R, insert s (C.erase t)) t := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = t <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem alt_VH_Z1 (ht : t ∈ C) (hs : s ∉ C) (h0 : 0 ∈ insert s C) :
    Alt (R, (insert s C).erase 0) (R, C) s := by
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = s <;> simp [hj0, hja, *] <;> grind
  · simp only [Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

/-- **Column `0` of the base lists.**  If column `0` is in the head lists, it is in the base columns
`C` of the cases HH, HV, and in `insert s C` for VV, VH: the hypotheses `h0` of the `alt_*`. -/
theorem zero_mem_base {cs : AttachCase} {s t : ℕ} {R₀ C₀ : Finset ℕ} (hst : s ≠ t ∨ ¬ cs.IsMixed)
    (h0 : 0 ∈ C₀) :
    ((cs = .a ∨ cs = .c) → 0 ∈ (slotHead cs s t R₀ C₀ 1 1).2) ∧
      ((cs = .b ∨ cs = .d) → 0 ∈ insert s (slotHead cs s t R₀ C₀ 1 1).2) := by
  have hst' : cs.IsMixed → s ≠ t := fun h => hst.resolve_right (by simpa using h)
  constructor
  · rintro (rfl | rfl)
    · simp only [slotHead, colSlots, colSlotVal]
      by_cases h : (0 : ℕ) = t
      · subst h; simp
      · simp [Finset.mem_filter, h0, Ne.symm h]; tauto
    · simp [slotHead, colSlots, h0]
  · rintro (rfl | rfl)
    · simp only [slotHead, colSlots, colSlotVal]
      by_cases h : (0 : ℕ) = s
      · subst h; simp
      · simp [Finset.mem_filter, h0, Ne.symm h]; tauto
    · have hne := hst' (Or.inr rfl)
      simp only [slotHead, colSlots, colSlotVal]
      by_cases h : (0 : ℕ) = s
      · subst h; simp
      · by_cases h' : (0 : ℕ) = t
        · subst h'; simp
        · simp [Finset.mem_filter, h0, Ne.symm h, Ne.symm h']; tauto

end Table

end SkewRestorationClock.Ribbon
