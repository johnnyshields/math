-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightPot

/-!
# The row probe `G_k` has pivot weight at most `2 k`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "the row-`k` source adds one marked row of potential `k` and one marked column of
potential zero.  Every determinant allocation thus has total available potential `k`."  Here, with
the doubled potentials of `pot` and the pivot weight `pivW r v` (`2 j` on `h_{r j + v}`):

* `pot_nativeBlock`: every label of the native block `a` has potential `a`;
* `sum_pot_row`: the rows and columns of the native lists carry the same total potential;
* `rowMat_zdeg`: the determinant of the row-`k` bordered matrix has weight at most `2 k`;
* `insG_zdeg`: so does `G_k` itself, and therefore (`insG_wdeg`) it lies in the span of monomials
  whose pivot letters `h_{r j + v}` have total `∑ j ≤ k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing Matrix Finset SkewRibbonRecognition.Comparison

section row

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ}

theorem pot_nativeBlock (hr : 0 < r) (hv : v < r) (hv0 : 0 ≤ v)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) (a : ℕ) :
    ∀ x ∈ nativeBlock r Bp Bm a, pot r v x = a := by
  intro x hx
  have hb := nativeBlock_bounds hv hp hm a x hx
  have hq : ((a / 2 : ℕ) : ℤ) = (a : ℤ) / 2 := by omega
  have hdm : x / r = ((a / 2 : ℕ) : ℤ) ∧ x % r = x - r * ((a / 2 : ℕ) : ℤ) := by
    have := Int.ediv_emod_unique (a := x) (b := r) (r := x - r * ((a / 2 : ℕ) : ℤ))
      (q := ((a / 2 : ℕ) : ℤ)) hr
    refine this.2 ⟨by ring, ?_, ?_⟩
    · split_ifs at hb <;> omega
    · split_ifs at hb <;> omega
  unfold pot
  rw [hdm.1, hdm.2]
  by_cases he : a % 2 = 0
  · rw [if_pos he] at hb
    rw [if_pos (by omega)]; omega
  · rw [if_neg he] at hb
    rw [if_neg (by omega)]; omega

theorem sum_chain_pot (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (n : ℕ) :
    ∑ x ∈ chainUnion (nativeBlock r Bp Bm) n, pot r v x =
      ∑ x ∈ chainUnion (nativeBlock r Cp Cm) n, pot r v x := by
  have key : ∀ {Sp Sm : Finset ℤ}, (∀ x ∈ Sp, 0 ≤ x ∧ x ≤ v) → (∀ x ∈ Sm, v < x ∧ x ≤ r - 1) →
      (∀ a b : ℕ, a < b → ∀ x ∈ nativeBlock r Sp Sm a, ∀ y ∈ nativeBlock r Sp Sm b, x < y) →
      ∑ x ∈ chainUnion (nativeBlock r Sp Sm) n, pot r v x =
        ∑ a ∈ Finset.range n, (a : ℤ) * (nativeBlock r Sp Sm a).card := by
    intro Sp Sm hp hm hR
    unfold chainUnion
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl (pot_nativeBlock hr d.hv d.hv0 hp hm a)]
      simp [mul_comm]
    · intro a _ b _ hab
      rcases lt_trichotomy a b with h | h | h
      · exact Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hR a b h x hx x hx')
      · exact absurd h hab
      · exact Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hR b a h x hx' x hx)
  rw [key d.hp d.hm (fun a b hab => d.rr hab), key d.hp' d.hm' (fun a b hab => d.cc hab)]
  exact Finset.sum_congr rfl fun a _ => by rw [d.card_block a]

theorem sum_fin_orderEmb (s : Finset ℤ) {k : ℕ} (hs : s.card = k) (f : ℤ → ℤ) :
    ∑ i : Fin k, f (s.orderEmbOfFin hs i) = ∑ x ∈ s, f x := by
  subst hs
  rw [← Finset.sum_coe_sort s f]
  exact Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun x : s => f x)

variable (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)

include d hs0 hs ht0 ht

/-- **The row-`k` bordered determinant has pivot weight at most `2 k`.** -/
theorem rowMat_zdeg (hsp : s ∉ Bp) (htp : t ∉ Cp) (k : ℕ) :
    ZDeg (pivW r v) (2 * k) (rowMat d s t k).det := by
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  unfold rowMat
  rw [jtBorder_eq_of]
  have hdet := ZDeg.det (w := pivW r v) (n := Fin (rowI r Bp Bm k).card ⊕ Unit)
    (Matrix.of fun a b => hh (Sum.elim ((rowI r Bp Bm k).orderEmbOfFin rfl) (fun _ => r * (k : ℤ) + s) a -
        Sum.elim ((rowI r Cp Cm k).orderEmbOfFin (chain_card_eq d _).symm) (fun _ => t) b))
    (fun a => pot r v (Sum.elim ((rowI r Bp Bm k).orderEmbOfFin rfl) (fun _ => r * (k : ℤ) + s) a))
    (fun b => pot r v (Sum.elim ((rowI r Cp Cm k).orderEmbOfFin (chain_card_eq d _).symm)
      (fun _ => t) b))
    (fun a b => entry_zdeg hr d.hv0 d.hv _ _)
  refine ZDeg.mono (le_of_eq ?_) hdet
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]
  rw [sum_fin_orderEmb _ rfl (pot r v), sum_fin_orderEmb _ (chain_card_eq d _).symm (pot r v),
    show rowI r Bp Bm k = chainUnion (nativeBlock r Bp Bm) (2 * k + 1) from rfl,
    sum_chain_pot d hr]
  have h1 : pot r v (r * (k : ℤ) + s) = 2 * k := by
    unfold pot
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := r * (k : ℤ) + s) (b := r) (r := s) (q := k) hr).2
      ⟨by ring, hs0, by have := d.hv; omega⟩
    rw [e1, e2, if_pos hs]; ring
  have h2 : pot r v t = 0 := by
    unfold pot
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := t) (b := r) (r := t) (q := 0) hr).2
      ⟨by ring, ht0, by have := d.hv; omega⟩
    rw [e1, e2, if_pos ht]; ring
  rw [h1, h2]; push_cast; ring

/-- **`G_k` has pivot weight at most `2 k`**: the pivot letters `h_{r j + v}` occurring in any
monomial of `G_k` have `∑ j ≤ k`. -/
theorem insG_zdeg (hsp : s ∉ Bp) (htp : t ∉ Cp) (k : ℕ) :
    ZDeg (pivW r v) (2 * k) (insG hh r Bp Bm Cp Cm s t k) := by
  classical
  have hdet := rowk_det d hs0 hs hsp ht0 ht htp k
  set sg : Lambda := (-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) with hsg
  have hsq : sg * sg = 1 := by rw [hsg, ← mul_pow]; simp
  have hG : insG hh r Bp Bm Cp Cm s t k = sg * (rowMat d s t k).det := by
    rw [hdet, ← mul_assoc, hsq, one_mul]
  rw [hG]
  have hz : ZDeg (pivW r v) 0 sg := by
    have : sg = 1 ∨ sg = -1 := by rw [hsg]; exact neg_one_pow_eq_or _ _
    rcases this with h | h <;> rw [h]
    · exact ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1)
    · exact ZDeg.neg (ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1))
  have := hz.mul (rowMat_zdeg d hs0 hs ht0 ht hsp htp k)
  simpa using this

end row

end SkewRibbonRecognition
