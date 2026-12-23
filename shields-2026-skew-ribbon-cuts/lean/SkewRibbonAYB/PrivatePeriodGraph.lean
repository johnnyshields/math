/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/PrivatePeriodGraph.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import Mathlib

/-!
# Private period: the Cayley graph argument

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`
(`prop:private-period`, the Cayley-graph step following `eq:edge-difference`).

Let `E` be a symmetric generating set of `ℤ/m` not containing `0`.  A function on
`{0, …, m-2}` that is invariant under every step `j ↦ j + k` with `k ∈ E` and `j + k ≤ m - 2`
is constant.  The proof follows the paper: the Cayley graph is connected, some vertex can be
deleted keeping it connected (a leaf of a spanning tree), and translation moves that vertex to
the vertex `m - 1`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SimpleGraph

section CayleyConstant

variable {m : ℕ}

/-- Translation by `c` is an automorphism of a circulant graph. -/
def translHom (E : Set (ZMod m)) (c : ZMod m) : circulantGraph E →g circulantGraph E where
  toFun x := x + c
  map_rel' := fun {_ _} h => circulantGraph_adj_translate.mpr h

theorem circulantGraph_adj_add {E : Set (ZMod m)} (h0 : (0 : ZMod m) ∉ E) {x g : ZMod m}
    (hg : g ∈ E) : (circulantGraph E).Adj x (x + g) := by
  rw [circulantGraph_adj]
  refine ⟨fun h => h0 ?_, Or.inr (by simpa using hg)⟩
  have : g = 0 := by
    have := congrArg (fun y => y - x) h
    simpa using this.symm
  rwa [this] at hg

/-- A generating set `E ∌ 0` gives a connected circulant graph. -/
theorem circulantGraph_connected (E : Set (ZMod m)) (h0 : (0 : ZMod m) ∉ E)
    (hgen : AddSubgroup.closure E = ⊤) :
    (circulantGraph E).Connected := by
  have hreach : ∀ z : ZMod m, (circulantGraph E).Reachable 0 z := by
    intro z
    have hz : z ∈ AddSubgroup.closure E := hgen ▸ AddSubgroup.mem_top z
    induction hz using AddSubgroup.closure_induction with
    | mem g hg => simpa using (circulantGraph_adj_add (x := 0) h0 hg).reachable
    | zero => exact Reachable.refl _
    | add x y _ _ hx hy =>
      have h := hy.map (translHom E x)
      have h' : (circulantGraph E).Reachable x (x + y) := by
        simpa [translHom, add_comm] using h
      exact hx.trans h'
    | neg x _ hx =>
      have h := hx.map (translHom E (-x))
      have h' : (circulantGraph E).Reachable (-x) 0 := by
        simpa [translHom] using h
      exact h'.symm
  have : Nonempty (ZMod m) := ⟨0⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

/-- A function on `{0, …, m-2}` invariant under the steps `k ∈ E` (a symmetric generating set of
`ℤ/m` avoiding `0`) is constant. -/
theorem cayley_const [NeZero m] (hm : 2 ≤ m) (E : Set (ZMod m)) (hsymm : ∀ g ∈ E, -g ∈ E)
    (h0 : (0 : ZMod m) ∉ E) (hgen : AddSubgroup.closure E = ⊤) (u : ℕ → ℤ)
    (hu : ∀ j k : ℕ, 0 < k → (k : ZMod m) ∈ E → j + k ≤ m - 2 → u (j + k) = u j)
    (j : ℕ) (hj : j ≤ m - 2) : u j = u 0 := by
  have : Fact (1 < m) := ⟨by omega⟩
  set G := circulantGraph E with hG
  have hconn : G.Connected := circulantGraph_connected E h0 hgen
  obtain ⟨v, hv⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  set w : ZMod m := ((m - 1 : ℕ) : ZMod m) with hw
  have hwval : w.val = m - 1 := ZMod.val_natCast_of_lt (by omega)
  have hconn' : (G.induce ({w}ᶜ : Set (ZMod m))).Connected := by
    refine Connected.map (G := G.induce ({v}ᶜ : Set (ZMod m))) ?_ ?_ hv
    · exact
        { toFun := fun x => ⟨x.1 + (w - v), by
            intro h
            have : x.1 = v := by
              have h' : x.1 + (w - v) = w := h
              have := congrArg (fun y => y - (w - v)) h'
              simpa using this
            exact x.2 this⟩
          map_rel' := fun {x y} h => by
            have h' : G.Adj x.1 y.1 := h
            exact circulantGraph_adj_translate.mpr h' }
    · intro y
      refine ⟨⟨y.1 - (w - v), ?_⟩, ?_⟩
      · intro h
        have h' : y.1 - (w - v) = v := h
        apply y.2
        have := congrArg (fun z => z + (w - v)) h'
        simpa using this
      · apply Subtype.ext
        change y.1 - (w - v) + (w - v) = y.1
        ring
  have hadj : ∀ x y : ↥({w}ᶜ : Set (ZMod m)), (G.induce ({w}ᶜ : Set (ZMod m))).Adj x y →
      u x.1.val = u y.1.val := by
    intro x y hxy
    have hxy' : G.Adj x.1 y.1 := hxy
    rw [hG, circulantGraph_adj] at hxy'
    obtain ⟨hne, hmem⟩ := hxy'
    have hyx : y.1 - x.1 ∈ E := by
      rcases hmem with h | h
      · simpa using hsymm _ h
      · exact h
    have hxy : x.1 - y.1 ∈ E := by simpa using hsymm _ hyx
    have hxm : x.1.val ≤ m - 2 := by
      have := ZMod.val_lt x.1
      by_contra hcon
      apply x.2
      have : x.1.val = m - 1 := by omega
      change x.1 = w
      rw [← ZMod.val_injective m |>.eq_iff, hwval, this]
    have hym : y.1.val ≤ m - 2 := by
      have := ZMod.val_lt y.1
      by_contra hcon
      apply y.2
      have : y.1.val = m - 1 := by omega
      change y.1 = w
      rw [← ZMod.val_injective m |>.eq_iff, hwval, this]
    have hne' : x.1.val ≠ y.1.val := fun h => hne (ZMod.val_injective m h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have hk : ((y.1.val - x.1.val : ℕ) : ZMod m) = y.1 - x.1 := by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have := hu x.1.val (y.1.val - x.1.val) (by omega) (by rw [hk]; exact hyx) (by omega)
      rw [show x.1.val + (y.1.val - x.1.val) = y.1.val by omega] at this
      exact this.symm
    · have hk : ((x.1.val - y.1.val : ℕ) : ZMod m) = x.1 - y.1 := by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have := hu y.1.val (x.1.val - y.1.val) (by omega) (by rw [hk]; exact hxy) (by omega)
      rw [show y.1.val + (x.1.val - y.1.val) = x.1.val by omega] at this
      exact this
  have hall : ∀ x y : ↥({w}ᶜ : Set (ZMod m)), u x.1.val = u y.1.val := by
    intro x y
    have hr := hconn'.preconnected x y
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hadj _ _ h)
  have hjw : (j : ZMod m) ≠ w := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), hwval] at this
    omega
  have h0w : (0 : ZMod m) ≠ w := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, hwval] at this
    omega
  have := hall ⟨(j : ZMod m), hjw⟩ ⟨0, h0w⟩
  simpa [ZMod.val_natCast_of_lt (show j < m by omega)] using this

end CayleyConstant

end SkewRibbonAYB
