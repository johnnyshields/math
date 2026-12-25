/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.HeadCuts

/-!
# The end items of a confined comparison are not narrow

An item of width at least `b` at a multiple of `b` contains the position after a head.  Under the
confinement such an item is at least `b + c` wide.  Hence `Short.confined_of_end_items` applies to
no word whose items are all narrower than the aligned leaf, in particular not to the word of a
slab domain without wider items: its confinement has to come from elsewhere.

* `end_item_wide`, `Short.end_items_wide`.
* `Short.not_narrow_of_end_items`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **An aligned item of width at least `b`** in a confined comparison, cut at both ends, has
width at least `b + c`. -/
theorem end_item_wide [NeZero b] (h : Coequal F₀ G l) (conf : Confined h b c) (hcb : c < b)
    (hlc : (l : ZMod b) = c)
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + b + c ≤ l)
    (hsum' : A' + b + c ≤ l)
    {a K : ℕ} {E : Diagram} (hE : ItemOf F₀ a K E) (da : b ∣ a) (bK : b ≤ K) : b + c ≤ K := by
  by_contra short
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have cross := (item_no_crossing h hcb hlc cutA cutA' hA hA' hbA hbA' hsum hsum' hE
    (by omega) (by omega) (conf.at (by omega)) (fun _ => by omega)).2
  obtain ⟨m, hm⟩ := da
  have e : m * b = a := by rw [Nat.mul_comm]; omega
  exact cross m (by omega) (by omega)

/-- **The end items** of `Short.confined_of_end_items` have width at least `b + c`. -/
theorem Short.end_items_wide [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b) : b + c ≤ K := by
  have conf := Short.confined_of_end_items L hdb' hcb h hreach hlc periodic hI hn hU hUt width
    hI' hn' hU' hUt' width' hA hA' hbA hbA' hsum hDb
  exact end_item_wide h conf hcb hlc hI.cut_left hI'.cut_left hA hA' hbA hbA' (by omega)
    (by omega) hI hA hn

/-- **The two sets of hypotheses are inconsistent**: the end items of
`Short.confined_of_end_items` contradict the narrowness asked by `headCuts_of_confined`. -/
theorem Short.not_narrow_of_end_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b)
    (narrow : ∀ a w, IsPositiveItem (wordX F₀) (wordY F₀) a (a + w) → a + w < l →
      w ≤ b + c ∧ (b ∣ a → w ≠ b + c))
    (pos : IsPositiveItem (wordX F₀) (wordY F₀) A (A + K)) : False := by
  have wide := Short.end_items_wide L hdb' hcb h hreach hlc periodic hI hn hU hUt width hI' hn'
    hU' hUt' width' hA hA' hbA hbA' hsum hDb
  have n := narrow A K pos (h.span_left ▸ hI.lt_span)
  exact n.2 hA (by omega)

end SkewExistenceAyb.Tests
