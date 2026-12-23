/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Example/OfLists.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import SkewParityWord.Basic

/-!
# Flag pairs from explicit lists

Support for `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), where flag pairs are written as explicit lists.  `FlagPair.x` and `FlagPair.y`
read the increasing enumerations through `Finset.orderEmbOfFin`, which does not reduce by
computation, so the smart constructor `FlagPair.ofLists` takes the two increasing lists and comes
with the characterization lemmas `FlagPair.ofLists_x` and `FlagPair.ofLists_y`, after which `x`,
`y`, `s`, `height` and `target` of a concrete pair unfold by `simp` and `decide`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The `i`-th entry of an increasing list is its `i`-th smallest element. -/
theorem orderEmbOfFin_toFinset {l : List ℕ} {k : ℕ} (hl : l.SortedLT)
    (h : l.toFinset.card = k) (hk : l.length = k) (i : Fin k) :
    l.toFinset.orderEmbOfFin h i = l[i.val]'(hk ▸ i.2) := by
  subst hk
  have hf := Finset.orderEmbOfFin_unique (s := l.toFinset) h
    (f := fun i : Fin l.length ↦ l[i])
    (fun i ↦ List.mem_toFinset.mpr (List.getElem_mem i.2)) hl.strictMono_get
  exact (congrFun hf i).symm

/-- Checkable data making two lists the row ends and row starts of a weak flag pair in the frame
`[0, N]`: both lists strictly increasing and inside the frame, of equal length, with
`ys[i] ≤ xs[i]`. -/
structure FlagPair.ListData (N : ℕ) (xs ys : List ℕ) : Prop where
  /-- the row ends increase strictly -/
  xs_lt : xs.SortedLT
  /-- the row starts increase strictly -/
  ys_lt : ys.SortedLT
  /-- the row ends lie in the frame -/
  xs_le : ∀ a ∈ xs, a ≤ N
  /-- the row starts lie in the frame -/
  ys_le : ∀ a ∈ ys, a ≤ N
  /-- the weak inequalities, entry by entry -/
  weak : List.Forall₂ (· ≤ ·) ys xs

theorem FlagPair.ListData.length_eq {N : ℕ} {xs ys : List ℕ} (h : FlagPair.ListData N xs ys) :
    ys.length = xs.length :=
  h.weak.length_eq

/-- The weak flag pair with row ends `xs` and row starts `ys`, given as increasing lists. -/
def FlagPair.ofLists (N : ℕ) (xs ys : List ℕ) (h : FlagPair.ListData N xs ys) :
    FlagPair N xs.length where
  X := xs.toFinset
  Y := ys.toFinset
  hXI := fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (h.xs_le a (List.mem_toFinset.mp ha)))
  hYI := fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (h.ys_le a (List.mem_toFinset.mp ha)))
  hX := List.toFinset_card_of_nodup h.xs_lt.nodup
  hY := (List.toFinset_card_of_nodup h.ys_lt.nodup).trans h.length_eq
  weak := fun i ↦ by
    have hlen : i.val < ys.length := by have := h.length_eq; omega
    have hx := orderEmbOfFin_toFinset h.xs_lt (List.toFinset_card_of_nodup h.xs_lt.nodup) rfl i
    have hy := orderEmbOfFin_toFinset h.ys_lt
      ((List.toFinset_card_of_nodup h.ys_lt.nodup).trans h.length_eq) h.length_eq i
    have h2 := (List.forall₂_iff_get.mp h.weak).2 i.val hlen i.2
    rw [hx, hy]
    simpa using h2

/-- The `i`-th row end of `ofLists` is the `i`-th entry of the list. -/
theorem FlagPair.ofLists_x {N : ℕ} {xs ys : List ℕ} (h : FlagPair.ListData N xs ys)
    (i : Fin xs.length) : (FlagPair.ofLists N xs ys h).x i = xs[i] :=
  orderEmbOfFin_toFinset h.xs_lt _ rfl i

/-- The `i`-th row start of `ofLists` is the `i`-th entry of the list. -/
theorem FlagPair.ofLists_y {N : ℕ} {xs ys : List ℕ} (h : FlagPair.ListData N xs ys)
    (i : Fin xs.length) :
    (FlagPair.ofLists N xs ys h).y i = ys[i.val]'(by have := h.length_eq; omega) :=
  orderEmbOfFin_toFinset h.ys_lt _ h.length_eq i

end SkewParityWord
