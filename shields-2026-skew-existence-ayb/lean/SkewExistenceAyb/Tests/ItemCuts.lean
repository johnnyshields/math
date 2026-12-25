/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.ChildCuts
import SkewExistenceAyb.Boxes.CutIdem
import SkewExistenceAyb.Boxes.CutChild
import SkewExistenceAyb.Boxes.CutLeaf
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# The level argument of `lem:two-cuts` inside a childless matched item

The item word of a matched item has its own comparison, with the lower facts of the outer one and
its cuts at `b - 1` and `l - b`.  If it has no item wider than `b + c`, its individual entries of
reach larger than `b + c` vanish.  With the vanishing of the entries of reach in `[b, b + c]`
given, the level argument applies to an item of span at least `5 b + c`.

* `largeZero_of_childless`: `LargeZero` from the reaches in `[b, b + c]`.
* `item_cut_differences`: the translation by `b` of the entries of reach below `b` with both
  endpoints private.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes SkewGluing
  SkewRestorationClock.Words Function

variable {N a l b c : ℕ} {F G D D' : Diagram} {B : ZMod b → HField}

/-- **In a childless domain** the entries of reach larger than `b + c` vanish, so `LargeZero`
asks only for the reaches from `b` to `b + c`. -/
theorem largeZero_of_childless {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (narrow : ∀ s w, IsPositiveItem (wordX F) (wordY F) s (s + w) → s + w < N → w ≤ b + c)
    (mid : ∀ x r : ℕ, b ≤ r → r ≤ b + c → x + r ≤ N →
      (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + r ≠ c → (h.board 0 hreach).ent x (x + r : ℕ) = 0) :
    LargeZero (h.board 0 hreach) b c := by
  intro x r br le private_
  change x + r ≤ N at le
  rcases le_or_gt r (b + c) with small | big
  · exact mid x r br small le private_
  have e : (h.board 0 hreach).ent x (x + r : ℕ)
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - (x + r)) := by
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((N : ℤ) - _) = _
    unfold cint
    rw [ite_eq_left (by omega), Int.toNat_natCast,
      show ((N : ℤ) - ((x + r : ℕ) : ℤ)).toNat = N - (x + r) by omega]
  have root : domEntry (b + c) F h.left x (x + r)
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - (x + r)) :=
    domEntry_root h.left h.span_left fun s w W => by
      have := narrow s w W.1 (h.span_left ▸ W.2.1)
      have := W.2.2.1
      omega
  rw [e, ← root]
  exact domEntry_large h.left (by rw [h.span_left]; exact le) (by omega)

/-- **The translation by `b` inside a childless matched item**, at reaches below `b` with both
endpoints private.  The item must have span at least `5 b + c` (`4 b` at `c = 0`), and its
entries of reach in `[b, b + c]` with a private endpoint must vanish. -/
theorem item_cut_differences {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (N2 : 2 * b ≤ N)
    (least : ∀ p, Periodic B p → p = 0) (M : Matched (D := D) (D' := D') h a l) (ha : b ∣ a)
    (hlc : (l : ZMod b) = c) (long : if c = 0 then 4 * b ≤ l else 5 * b + c ≤ l)
    (ν1 : ∀ s, 0 < s → s < b → PowerSeries.coeff s (M.left.nu h.left) = 0)
    (μ1 : ∀ s, 0 < s → s < b → PowerSeries.coeff s (M.left.mu h.left) = 0)
    (cut : IsCut F (b - 1)) (rcut : IsCut (rotate F) (b - 1))
    (narrow : ∀ s w, IsPositiveItem (wordX D) (wordY D) s (s + w) → s + w < l → w ≤ b + c)
    (mid : ∀ x r : ℕ, b ≤ r → r ≤ b + c → x + r ≤ l →
      (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + r ≠ c →
      (M.coequal.board 0 (item_reach hreach M)).ent x (x + r : ℕ) = 0) :
    ∀ T < b, ∀ x, cutDiff (M.coequal.board 0 (item_reach hreach M)) b c T x = 0 := by
  have b0 : 0 < b := by omega
  have gl : 2 * b ≤ l := by split_ifs at long <;> omega
  have bl : b + c ≤ l := by omega
  have lN : l < N := by
    have := M.lt_top
    omega
  have facts : LowerFacts (M.coequal.board 0 (item_reach hreach M)) b c B := by
    obtain ⟨-, W⟩ := child_lists hreach (listsAt_of_facts L cb N2) cb M ha gl ν1 μ1
    exact facts_of_listsAt W cb (funext fun z => ite_eq_left rfl) L.odd hlc
  have cutD : IsCut D (b - 1) := isCut_child h.left M.left.connected h.span_left
    M.left.span_eq lN b0 (by omega) (uA_eq_of_nu M ν1) cut
  have rcutD : IsCut (rotate D) (b - 1) := isCut_child (isConnectedSkew_rotate h.left)
    (isConnectedSkew_rotate M.left.connected) (span_rotate.trans h.span_left)
    (span_rotate.trans M.left.span_eq) lN b0 (by omega) (uA_rotate_eq_of_mu M μ1) rcut
  -- the cut of the turned word at `b - 1` is the cut of the word at `l - b`
  have farD : heightB D (l - b) = 1 := by
    have h1 := rcutD.2
    rw [Induction.heightB_rotate M.left.connected (by rw [M.left.span_eq]; omega),
      M.left.span_eq] at h1
    rwa [show l - 1 - (b - 1) = l - b by omega] at h1
  have div : b ∣ l - c := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub (by omega), hlc, sub_self]
  have divC : b ∣ l - (l - b) := by
    rw [show l - (l - b) = b by omega]
  exact lower_differences_vanish_of_reach (h := M.coequal) (hreach := item_reach hreach M)
    (A := b) (C := l - b) facts cb div (by omega) long least le_rfl (by omega) dvd_rfl
    (by omega) le_rfl divC cutD.2 farD (largeZero_of_childless narrow mid)

end SkewExistenceAyb.Tests
