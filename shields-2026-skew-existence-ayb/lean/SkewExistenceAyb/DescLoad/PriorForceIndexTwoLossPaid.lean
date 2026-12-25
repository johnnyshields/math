/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForcePostIndexTwo
import SkewExistenceAyb.Slab.WindowCopy

/-! # An independent physical cut-block comparison at an index-two loss

The block starts at the actual incoming input `A-(l-e)` and ends at the actual
output `A+(v-l)`. Its counterpart is at `B`, on each word separately. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N : ℕ}

/-- One actual word: two cut-off literal blocks containing the incoming column
and the output give the exact fitted comparison, including the first/last columns. -/
theorem independent_cut_block_loss_read (hX : IsConnectedSkew X) (hN : span X = N)
    {A B p k : ℕ} (pA : p < A) (pB : p < B)
    (beforeA : IsCut X (A - p - 1)) (beforeB : IsCut X (B - p - 1))
    (afterA : IsCut X (A + k)) (afterB : IsCut X (B + k))
    (words : ∀ r ≤ p + k, wordX X (A - p + r) = wordX X (B - p + r) ∧
      wordY X (A - p + r) = wordY X (B - p + r)) :
    kernelEntry hX hN (A + k) (A - p) = kernelEntry hX hN (B + k) (B - p) := by
  have a0 : 0 < A - p := by omega
  have b0 : 0 < B - p := by omega
  have acut : IsCut X ((A - p - 1) + (p + k + 1)) := by
    simpa only [show A - p - 1 + (p + k + 1) = A + k by omega] using afterA
  have bcut : IsCut X ((B - p - 1) + (p + k + 1)) := by
    simpa only [show B - p - 1 + (p + k + 1) = B + k by omega] using afterB
  have common : ∀ r, 0 < r → r ≤ p + k + 1 →
      wordX X (A - p - 1 + r) = wordX X (B - p - 1 + r) ∧
      wordY X (A - p - 1 + r) = wordY X (B - p - 1 + r) := by
    intro r r0 rfit
    have e := words (r - 1) (by omega)
    simpa only [show A - p - 1 + r = A - p + (r - 1) by omega,
      show B - p - 1 + r = B - p + (r - 1) by omega] using e
  have eq := Slab.ent_eq_of_cut_words (hF := hX) (hN := hN)
    (p := A - p - 1) (q := B - p - 1) (n := p + k + 1) (i := p + k) (j := 0)
    (Or.inr beforeA) (Or.inr beforeB) acut bcut common (by omega) (by omega)
  unfold kernelEntry
  have a : A - p - 1 + 1 + (p + k) = A + k := by omega
  have b : B - p - 1 + 1 + (p + k) = B + k := by omega
  have c : A - p - 1 + 1 + 0 = A - p := by omega
  have d : B - p - 1 + 1 + 0 = B - p := by omega
  rw [a, b, c, d] at eq
  exact eq

/-- Two independently copied physical blocks on the two actual coequal words
pay the index-two lost address, with no row or negative solution assumed equal. -/
theorem paired_cut_blocks_pay_lost_address {F G : Diagram} {B d c e v l : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (beforeGA : IsCut G (c - c % d - (l - e) - 1))
    (beforeGB : IsCut G (B - (l - e) - 1))
    (afterGA : IsCut G (c - c % d + (v - l)))
    (afterGB : IsCut G (B + (v - l)))
    (wordG : ∀ r ≤ (l - e) + (v - l),
      wordX G (c - c % d - (l - e) + r) = wordX G (B - (l - e) + r) ∧
      wordY G (c - c % d - (l - e) + r) = wordY G (B - (l - e) + r))
    (beforeFA : IsCut F (c - c % d - (l - e) - 1))
    (beforeFB : IsCut F (B - (l - e) - 1))
    (afterFA : IsCut F (c - c % d + (v - l)))
    (afterFB : IsCut F (B + (v - l)))
    (wordF : ∀ r ≤ (l - e) + (v - l),
      wordX F (c - c % d - (l - e) + r) = wordX F (B - (l - e) + r) ∧
      wordY F (c - c % d - (l - e) + r) = wordY F (B - (l - e) + r)) :
    columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) =
        columnProfile (facingY H) B e v (-(l : ZMod B)) := by
  have g := independent_cut_block_loss_read H.right H.span_right (p := l - e) (k := v - l)
    (by omega) (by omega) beforeGA beforeGB afterGA afterGB wordG
  have f := independent_cut_block_loss_read H.left H.span_left (p := l - e) (k := v - l)
    (by omega) (by omega) beforeFA beforeFB afterFA afterFB wordF
  have read := index_two_bottom_physical_reads H per ec cb eb long vB el lv room
  rw [g, f, sub_self, sub_eq_zero] at read
  exact read

/-- The copied blocks on both actual words exclude an actually moved lost address.
No `LossPaid` certificate is assumed and no same-weight equation is divided. -/
theorem independent_cut_blocks_exclude_moved {F G : Diagram} {B d c e v l : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (el : e < l) (lv : l < v) (room : l < c - c % d)
    (moved : columnProfile (facingY H) B e v
      (-(l : ZMod B) + ((c - c % d : ℕ) : ZMod B)) ≠
        columnProfile (facingY H) B e v (-(l : ZMod B)))
    (beforeGA : IsCut G (c - c % d - (l - e) - 1))
    (beforeGB : IsCut G (B - (l - e) - 1))
    (afterGA : IsCut G (c - c % d + (v - l)))
    (afterGB : IsCut G (B + (v - l)))
    (wordG : ∀ r ≤ (l - e) + (v - l),
      wordX G (c - c % d - (l - e) + r) = wordX G (B - (l - e) + r) ∧
      wordY G (c - c % d - (l - e) + r) = wordY G (B - (l - e) + r))
    (beforeFA : IsCut F (c - c % d - (l - e) - 1))
    (beforeFB : IsCut F (B - (l - e) - 1))
    (afterFA : IsCut F (c - c % d + (v - l)))
    (afterFB : IsCut F (B + (v - l)))
    (wordF : ∀ r ≤ (l - e) + (v - l),
      wordX F (c - c % d - (l - e) + r) = wordX F (B - (l - e) + r) ∧
      wordY F (c - c % d - (l - e) + r) = wordY F (B - (l - e) + r)) : False := by
  apply moved
  exact paired_cut_blocks_pay_lost_address H per ec cb eb long vB el lv room
    beforeGA beforeGB afterGA afterGB wordG beforeFA beforeFB afterFA afterFB wordF

/-- On either physical heading, the independently copied cut block gives the
exact one-side kernel equality. The other heading is not assumed or hidden. -/
theorem one_heading_index_two_loss_read (hX : IsConnectedSkew X) (hN : span X = N)
    {B d c e v l : ℕ} (el : e < l)
    (roomA : l < c - c % d) (roomB : l < B)
    (beforeA : IsCut X (c - c % d - (l - e) - 1))
    (beforeB : IsCut X (B - (l - e) - 1))
    (afterA : IsCut X (c - c % d + (v - l)))
    (afterB : IsCut X (B + (v - l)))
    (words : ∀ r ≤ (l - e) + (v - l),
      wordX X (c - c % d - (l - e) + r) = wordX X (B - (l - e) + r) ∧
      wordY X (c - c % d - (l - e) + r) = wordY X (B - (l - e) + r)) :
    kernelEntry hX hN (c - c % d + (v - l)) (c - c % d - (l - e)) =
      kernelEntry hX hN (B + (v - l)) (B - (l - e)) :=
  independent_cut_block_loss_read hX hN (p := l - e) (k := v - l)
    (by omega) (by omega) beforeA beforeB afterA afterB words

end SkewExistenceAyb.DescLoad
