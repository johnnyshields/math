/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Chain
import SkewExistenceAyb.Slab.RowJoin

/-!
# Complete slabs agree, from the confinement

The confinement of `prop:upper-chain` at the step `b` leaves no difference of reach larger than
`c` at a start off `b`.  Hence two complete slabs of the comparison have the same entries of
reach larger than `c`, the field `slabs` of the domains of `lem:short-slab`.

* `slabsAgree_of_confined`, `slabsAgree_of_end_items`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **Complete slabs agree** when a difference of translated entries of reach larger than `c`
needs a start on `b`. -/
theorem slabsAgree_of_confined (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (confined : ∀ y T : ℕ, 0 < y → y + b + T < l → c < T →
      cI h y (y + T) ≠ cI h (y + b) (y + b + T) → (y : ZMod b) = 0) :
    SlabsAgree (h.board 0 hreach) (h.board 0 hreach) b c := by
  intro j j' x y hj hj' hx hy hxy
  change (j + 1) * b + c ≤ l at hj
  change (j' + 1) * b + c ≤ l at hj'
  -- every complete slab has the entry of the first one
  have first : ∀ k, (k + 1) * b + c ≤ l → cI h (k * b + x) (k * b + y) = cI h x y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have e1 : (k + 1) * b = k * b + b := Nat.succ_mul k b
      have e2 : (k + 1 + 1) * b = k * b + b + b := by rw [Nat.succ_mul, e1]
      rw [← ih (by omega)]
      by_contra hne
      have h0 := confined (k * b + x) (y - x) (by omega) (by omega) (by omega) (by
        rw [show k * b + x + (y - x) = k * b + y by omega,
          show k * b + x + b = (k + 1) * b + x by omega,
          show (k + 1) * b + x + (y - x) = (k + 1) * b + y by omega]
        exact Ne.symm hne)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  have entry : ∀ k, (k + 1) * b + c ≤ l →
      (h.board 0 hreach).ent ((k * b + x : ℕ) : ℤ) ((k * b + y : ℕ) : ℤ) = cI h x y := by
    intro k hk
    have e1 : (k + 1) * b = k * b + b := Nat.succ_mul k b
    rw [← first k hk]
    exact board_ent_eq h hreach rfl rfl (by omega)
  rw [entry j hj, entry j' hj']

/-- **Complete slabs agree** for a pair with a positive item at each end and a grid chain reaching
`b`. -/
theorem Short.slabsAgree_of_end_items [NeZero d] [NeZero b] {hdb : d ∣ b}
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
    (hDb : Grid c d F b) :
    SlabsAgree (h.board 0 hreach) (h.board 0 hreach) b c := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  refine slabsAgree_of_confined h hreach fun y T hy hyl hT hne => ?_
  have hρ := Nat.mod_le c d
  rcases Short.upper_chain_of_end_items_all L hdb' hcb h hreach hlc periodic hI hn hU hUt width
      hI' hn' hU' hUt' width' hA hA' hbA hbA' hsum hDb hDb y T hy hyl (by omega) hne with
    ⟨D', -, -, -, hTD, -⟩ | ⟨-, -, h0, -⟩
  · have := Nat.mod_le c D'
    omega
  · exact h0

end SkewExistenceAyb.Tests
