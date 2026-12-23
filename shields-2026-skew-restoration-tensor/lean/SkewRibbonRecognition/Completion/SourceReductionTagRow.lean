-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagDet
import SkewRibbonRecognition.Completion.SourceReductionTagCost
import SkewRibbonRecognition.Completion.SourceReductionWeightRow

/-!
# The tag derivative of the row probe

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`, second bound), at the level of the row probe `G_k`: the derivative along
a letter `h_n`, `n = r L_0 + e`, `v < e < 2 r`, of the row-`k` bordered determinant has pivot weight
at most `2 k - 2 L_0 - 1` (`rowMat_dh_tag_zdeg`), hence at most `2 k - 2 L_0 - 2` since every weight
is even (`insG_dh_tag_zdeg`).  Both bordered vertices are marked, so the private blocks of the native
lists are balanced (`odd_potential_balance`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing Matrix SkewRibbonRecognition.Comparison

section tagrow

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

/-- The sum of any function of the potential over the native rows equals that over the native
columns: the block `a` has the same size in both. -/
theorem sum_chain_pot_fn (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (n : ℕ) (g : ℤ → ℤ) :
    ∑ x ∈ chainUnion (nativeBlock r Bp Bm) n, g (pot r v x) =
      ∑ x ∈ chainUnion (nativeBlock r Cp Cm) n, g (pot r v x) := by
  have key : ∀ {Sp Sm : Finset ℤ}, (∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) → (∀ x ∈ Sm, v < x ∧ x ≤ r - 1) →
      (∀ a b : ℕ, a < b → ∀ x ∈ nativeBlock r Sp Sm a, ∀ y ∈ nativeBlock r Sp Sm b, x < y) →
      ∑ x ∈ chainUnion (nativeBlock r Sp Sm) n, g (pot r v x) =
        ∑ a ∈ Finset.range n, g (a : ℤ) * (nativeBlock r Sp Sm a).card := by
    intro Sp Sm hp hm hR
    unfold chainUnion
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl (fun x hx => by rw [pot_nativeBlock hr d.hv d.hv0 hp hm a x hx])]
      simp [mul_comm]
    · intro a _ b _ hab
      rcases lt_trichotomy a b with h | h | h
      · exact Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hR a b h x hx x hx')
      · exact absurd h hab
      · exact Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hR b a h x hx' x hx)
  rw [key d.hp d.hm (fun a b hab => d.rr hab), key d.hp' d.hm' (fun a b hab => d.cc hab)]
  exact Finset.sum_congr rfl fun a _ => by rw [d.card_block a]

/-- The row labels of the bordered matrix: the native rows, then the inserted row `r k + s`. -/
def rowLr (r : ℤ) (Bp Bm : Finset ℤ) (s : ℤ) (k : ℕ) :
    Fin (rowI r Bp Bm k).card ⊕ Unit → ℤ :=
  Sum.elim ((rowI r Bp Bm k).orderEmbOfFin rfl) (fun _ => r * (k : ℤ) + s)

/-- The column labels of the bordered matrix: the native columns, then the inserted column `t`. -/
def rowLc (d : NativeData r v Bp Bm Cp Cm) (t : ℤ) (k : ℕ) :
    Fin (rowI r Bp Bm k).card ⊕ Unit → ℤ :=
  Sum.elim ((rowI r Cp Cm k).orderEmbOfFin (chain_card_eq d _).symm) (fun _ => t)

variable (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)

include d hs0 hs ht0 ht

theorem rowMat_eq_labels (k : ℕ) :
    rowMat d s t k = Matrix.of fun a b => hh (rowLr r Bp Bm s k a - rowLc d t k b) := by
  unfold rowMat
  rw [jtBorder_eq_of]
  rfl

theorem pot_border_row (k : ℕ) : pot r v (r * (k : ℤ) + s) = 2 * k := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := r * (k : ℤ) + s) (b := r) (r := s) (q := k) hr).2
    ⟨by ring, hs0, by have := d.hv; omega⟩
  rw [e1, e2, if_pos hs]; ring

theorem pot_border_col : pot r v t = 0 := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  unfold pot
  obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := t) (b := r) (r := t) (q := 0) hr).2
    ⟨by ring, ht0, by have := d.hv; omega⟩
  rw [e1, e2, if_pos ht]; ring

theorem rowMat_pot_total (k : ℕ) :
    ∑ a, pot r v (rowLr r Bp Bm s k a) - ∑ b, pot r v (rowLc d t k b) = 2 * k := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  unfold rowLr rowLc
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul, Function.comp]
  rw [sum_fin_orderEmb _ rfl (pot r v), sum_fin_orderEmb _ (chain_card_eq d _).symm (pot r v),
    show rowI r Bp Bm k = chainUnion (nativeBlock r Bp Bm) (2 * k + 1) from rfl,
    sum_chain_pot d hr, pot_border_row d hs0 hs ht0 ht, pot_border_col d hs0 hs ht0 ht]
  push_cast; ring

/-- The odd part of a potential. -/
def oddPart (z : ℤ) : ℤ := if z % 2 = 1 then z else 0

/-- **The odd potentials of the bordered matrix balance**: both bordered vertices are marked. -/
theorem odd_potential_balance (k : ℕ) :
    ∑ a, oddPart (pot r v (rowLr r Bp Bm s k a)) = ∑ b, oddPart (pot r v (rowLc d t k b)) := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  unfold rowLr rowLc
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]
  rw [sum_fin_orderEmb _ rfl (fun x => oddPart (pot r v x)),
    sum_fin_orderEmb _ (chain_card_eq d _).symm (fun x => oddPart (pot r v x)),
    show rowI r Bp Bm k = chainUnion (nativeBlock r Bp Bm) (2 * k + 1) from rfl,
    sum_chain_pot_fn d hr _ (fun z => oddPart z),
    pot_border_row d hs0 hs ht0 ht, pot_border_col d hs0 hs ht0 ht]
  simp [oddPart]

/-- **The tag derivative of the row probe, weight `2 k - 2 L_0 - 1`.** -/
theorem rowMat_dh_tag_zdeg (k : ℕ) {L0 e : ℤ} (hL : 0 < L0) (he1 : v < e) (n : ℕ+)
    (hn : (n : ℤ) = r * L0 + e) :
    ZDeg (pivW r v) (2 * k - 2 * L0 - 1) (dh n (rowMat d s t k).det) := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  rw [rowMat_eq_labels d hs0 hs ht0 ht]
  have := dh_det_zdeg_tag (pivW r v) n (rowLr r Bp Bm s k) (rowLc d t k)
    (fun a => pot r v (rowLr r Bp Bm s k a)) (fun b => pot r v (rowLc d t k b)) (2 * L0)
    (by omega) (fun a b => entry_zdeg hr d.hv0 d.hv _ _)
    (fun a b h => topEntry_odd r v _ _ h) (odd_potential_balance d hs0 hs ht0 ht k)
    (fun a b hab => by
      have := tag_cost hr d.hv0 d.hv he1 (x := rowLr r Bp Bm s k a) (y := rowLc d t k b)
        (L0 := L0) (e := e) (by omega)
      exact this)
  rwa [rowMat_pot_total d hs0 hs ht0 ht k] at this

end tagrow

end SkewRibbonRecognition
