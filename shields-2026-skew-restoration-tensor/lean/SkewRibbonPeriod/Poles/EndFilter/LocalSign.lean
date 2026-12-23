-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/LocalSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/LocalSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/LocalSign.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Sign
import SkewRibbonPeriod.Contacts.Leading.Feasible
import SkewRibbonPeriod.Contacts.Leading.Numerator
import SkewRibbonPeriod.Contacts.Leading.Sets

/-!
# The endpoint products `P_z = f_z g_z` of a connected component are positive

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, the sign assertion; `eq:local-pole-data`).

For a component with row labels `I` and column labels `C`, both inside `[1, s-1]`, the numerators
of `f_z` and `g_z` are the boards `(I ∪ {z}) / (C ∪ {0})` and `(I ∪ {s}) / (C ∪ {z})`.  The
count of positive entries, the two insertion positions and the two triangular numbers add up to
`|I| + |C|` modulo two (`local_parity`); with `|I| = |C|` the sign of `f_z g_z` is `+1`.
`local_product_pos` states this for any `f`, `g` whose numerators are the signed sorted boards
over the denominators `det K`.

**Differs from the paper's route.**  The paper counts positive entries of the two boards and the
insertion permutations; here the same counts are the `Pc`, `cG`, `cL` of `Counts.lean`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset

theorem cL_eq_card {S : Finset ℤ} {a : ℤ} (h : ∀ s ∈ S, a < s) : cL S a = 0 := by
  unfold cL
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have := h x hx
  omega

theorem cG_eq_card {S : Finset ℤ} {a : ℤ} (h : ∀ s ∈ S, a < s) : cG S a = S.card := by
  unfold cG
  rw [Finset.filter_true_of_mem h]

theorem cG_eq_zero {S : Finset ℤ} {a : ℤ} (h : ∀ s ∈ S, s < a) : cG S a = 0 := by
  unfold cG
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have := h x hx
  omega

theorem cL_eq_all {S : Finset ℤ} {a : ℤ} (h : ∀ s ∈ S, s < a) : cL S a = S.card := by
  unfold cL
  rw [Finset.filter_true_of_mem h]

theorem insert_sdiff_single {S : Finset ℤ} {a : ℤ} (h : a ∉ S) :
    ((insert a S) \ {a}) \ (∅ : Finset ℤ) = S := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton, Finset.notMem_empty, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1
  · intro hx
    exact ⟨Or.inr hx, fun e => h (e ▸ hx)⟩

/-- The exponent of `-1` in the sign of `f_z g_z` is even. -/
theorem local_parity {I C : Finset ℤ} {s z : ℤ} (hI : ∀ x ∈ I, 1 ≤ x ∧ x < s)
    (hC : ∀ x ∈ C, 1 ≤ x ∧ x < s) (hcard : I.card = C.card) (hz0 : 0 < z) (hzs : z < s)
    (hzI : z ∉ I) (hzC : z ∉ C) (hfA : Feas (numA I C 0 z).1 (numA I C 0 z).2)
    (hfG : Feas (numG I C s z).1 (numG I C s z).2) :
    (pA I C 0 z + pG I C s z + seta (numA I C 0 z).1 (numA I C 0 z).2 +
      seta (numG I C s z).1 (numG I C s z).2) % 2 = 0 := by
  have h0I : (0 : ℤ) ∉ I := fun h => by have := (hI 0 h).1; omega
  have hsC : s ∉ C := fun h => by have := (hC s h).2; omega
  have h0C : (0 : ℤ) ∉ C := fun h => by have := (hC 0 h).1; omega
  have hsI : s ∉ I := fun h => by have := (hI s h).2; omega
  have eA := seta_add_tri (R := (numA I C 0 z).1) (C := (numA I C 0 z).2) rfl hfA.1 hfA.2
  have eG := seta_add_tri (R := (numG I C s z).1) (C := (numG I C s z).2) rfl hfG.1 hfG.2
  have cA : (numA I C 0 z).1.card = I.card + 1 := by
    rw [card_numA_fst hzI]; simp [h0I]
  have cG' : (numG I C s z).1.card = I.card + 1 := by
    rw [card_numG_fst (I0 := I) (C0 := C) hsI]; simp [hsC]
  rw [cA] at eA
  rw [cG'] at eG
  have hnA : numA I C 0 z = (insert z I, insert 0 C) := by simp [numA, h0I]
  have hnG : numG I C s z = (insert s I, insert z C) := by simp [numG, hsC]
  rw [hnA] at eA ⊢
  rw [hnG] at eG ⊢
  simp only at eA eG ⊢
  have p1 := Pc_insert_left hzI (insert 0 C)
  have p2 := Pc_insert_right I h0C
  have p3 := Pc_insert_left hsI (insert z C)
  have p4 := Pc_insert_right I hzC
  have l1 := cL_insert h0C z
  have l2 := cL_insert hzC s
  have g1 : cG I 0 = I.card := cG_eq_card fun x hx => by have := (hI x hx).1; omega
  have g2 : cG I s = 0 := cG_eq_zero fun x hx => (hI x hx).2
  have g3 : cL C s = C.card := cL_eq_all fun x hx => (hC x hx).2
  have g4 : cG C 0 = C.card := cG_eq_card fun x hx => by have := (hC x hx).1; omega
  have g5 := cL_add_cG hzC
  have pa : pA I C 0 z = cG I z + cG C 0 := by simp [pA, h0I]
  have pg : pG I C s z = cG I s + cG C z := by simp [pG, hsC]
  rw [pa, pg]
  simp only [show (0 : ℤ) < z from hz0, show z < s from hzs, if_true] at l1 l2
  omega

theorem local_product_pos {I C : Finset ℤ} {s z : ℤ} (hI : ∀ x ∈ I, 1 ≤ x ∧ x < s)
    (hC : ∀ x ∈ C, 1 ≤ x ∧ x < s) (hcard : I.card = C.card) (hz0 : 0 < z) (hzs : z < s)
    (hzI : z ∉ I) (hzC : z ∉ C) (hr : ℤ → ℝ) (d f g : ℝ)
    (hd : 0 < (-1 : ℝ) ^ seta I C * d) (hd' : d ≠ 0)
    (hfA : Feas (numA I C 0 z).1 (numA I C 0 z).2)
    (hfG : Feas (numG I C s z).1 (numG I C s z).2)
    (hf : f * d = (-1) ^ pA I C 0 z * sdet hr (numA I C 0 z).1 (numA I C 0 z).2)
    (hg : g * d = (-1) ^ pG I C s z * sdet hr (numG I C s z).1 (numG I C s z).2)
    (hpA : 0 < (-1 : ℝ) ^ seta (numA I C 0 z).1 (numA I C 0 z).2 *
      sdet hr (numA I C 0 z).1 (numA I C 0 z).2)
    (hpG : 0 < (-1 : ℝ) ^ seta (numG I C s z).1 (numG I C s z).2 *
      sdet hr (numG I C s z).1 (numG I C s z).2) :
    0 < f * g := by
  obtain ⟨h1, -, -⟩ := sign_core hf hg hpA hpG hd'
  have ev := local_parity hI hC hcard hz0 hzs hzI hzC hfA hfG
  rw [neg_one_pow_eq_pow_mod_two, ev] at h1
  simpa using h1


theorem feas_numA_of_feas {I C : Finset ℤ} {z : ℤ} (hF : Feas I C) (h0C : (0 : ℤ) ∉ C)
    (hz : z ∉ I) (hz0 : 0 ≤ z) : Feas (numA I C 0 z).1 (numA I C 0 z).2 := by
  have c := card_diff_numA h0C hz
  refine ⟨by have := hF.1; omega, fun x => ?_⟩
  have e := cnt_diff_numA h0C hz x
  have h := hF.2 x
  change cnt (numA I C 0 z).2 x ≤ cnt (numA I C 0 z).1 x
  change cnt C x ≤ cnt I x at h
  split_ifs at e <;> omega

theorem feas_numG_of_feas {I C : Finset ℤ} {s z : ℤ} (hF : Feas I C) (hsI : s ∉ I)
    (hz : z ∉ C) (hzs : z ≤ s) : Feas (numG I C s z).1 (numG I C s z).2 := by
  have c := card_diff_numG hsI hz
  refine ⟨by have := hF.1; omega, fun x => ?_⟩
  have e := cnt_diff_numG hsI hz x
  have h := hF.2 x
  change cnt (numG I C s z).2 x ≤ cnt (numG I C s z).1 x
  change cnt C x ≤ cnt I x at h
  split_ifs at e <;> omega

/-- The Schur-complement forcing coefficients `f_z`, `g_z` of a component, as the forcing of the
label systems with contacts `(s, 0)`, are positive on the sign specialization. -/
theorem local_forcing_pos {I C : Finset ℤ} {s z : ℤ} (hI : ∀ x ∈ I, 1 ≤ x ∧ x < s)
    (hC : ∀ x ∈ C, 1 ≤ x ∧ x < s) (hdisj : Disjoint I C) (hcard : I.card = C.card)
    (hz0 : 0 < z) (hzs : z < s) (hzI : z ∉ I) (hzC : z ∉ C) (hr : ℤ → ℝ)
    (hF : Feas I C)
    (hd : 0 < (-1 : ℝ) ^ seta I C * sdet hr I C)
    (hpA : 0 < (-1 : ℝ) ^ seta (numA I C 0 z).1 (numA I C 0 z).2 *
      sdet hr (numA I C 0 z).1 (numA I C 0 z).2)
    (hpG : 0 < (-1 : ℝ) ^ seta (numG I C s z).1 (numG I C s z).2 *
      sdet hr (numG I C s z).1 (numG I C s z).2)
    (hdT : sdet hr I C ≠ 0) :
    ∃ (hA : (anchorRows (insert s I) (insert 0 C) s 0).card = I.card)
      (hB : (anchorCols (insert s I) (insert 0 C) s 0).card = I.card)
      (hA' : (anchorRows (insert 0 C) (insert s I) 0 s).card = I.card)
      (hB' : (anchorCols (insert 0 C) (insert s I) 0 s).card = I.card),
      0 < labelForcing (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0
          (anchorDinv (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB) z *
        labelForcing (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s
          (anchorDinv (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s hA' hB') z := by
  have h0I : (0 : ℤ) ∉ I := fun h => by have := (hI 0 h).1; omega
  have hsC : s ∉ C := fun h => by have := (hC s h).2; omega
  have hsI : s ∉ I := fun h => by have := (hI s h).2; omega
  have h0C : (0 : ℤ) ∉ C := fun h => by have := (hC 0 h).1; omega
  have hs0 : s ≠ 0 := by have := hz0; omega
  have hfA := feas_numA_of_feas hF h0C hzI hz0.le
  have hfG := feas_numG_of_feas hF hsI hzC hzs.le
  have hs : 0 < s := by omega
  have non1 : nonanchor (insert s I) (insert 0 C) s 0 = ∅ := by
    ext a
    simp only [mem_nonanchor, mem_insert, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2 h3 h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h3 h1
    · exact h3 h1
    · exact h4 h2
    · exact Finset.disjoint_left.mp hdisj h1 h2
  have non2 : nonanchor (insert 0 C) (insert s I) 0 s = ∅ := by
    ext a
    simp only [mem_nonanchor, mem_insert, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2 h3 h4
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h3 h1
    · exact h3 h1
    · exact h4 h2
    · exact Finset.disjoint_left.mp hdisj h2 h1
  have r1 : anchorRows (insert s I) (insert 0 C) s 0 = I := by
    unfold anchorRows; rw [non1]; exact insert_sdiff_single hsI
  have c1 : anchorCols (insert s I) (insert 0 C) s 0 = C := by
    unfold anchorCols; rw [non1]; exact insert_sdiff_single h0C
  have r2 : anchorRows (insert 0 C) (insert s I) 0 s = C := by
    unfold anchorRows; rw [non2]; exact insert_sdiff_single h0C
  have c2 : anchorCols (insert 0 C) (insert s I) 0 s = I := by
    unfold anchorCols; rw [non2]; exact insert_sdiff_single hsI
  have hA : (anchorRows (insert s I) (insert 0 C) s 0).card = I.card := by rw [r1]
  have hB : (anchorCols (insert s I) (insert 0 C) s 0).card = I.card := by rw [c1, hcard]
  have hA' : (anchorRows (insert 0 C) (insert s I) 0 s).card = I.card := by rw [r2, hcard]
  have hB' : (anchorCols (insert 0 C) (insert s I) 0 s).card = I.card := by rw [c2]
  have det1 : (anchorFin (fun a b => hr (a - b)) (insert s I) (insert 0 C) s 0 hA hB).det =
      sdet hr I C := anchorFin_det_eq r1 c1
  have det2 : (anchorFin (fun a b => hr (b - a)) (insert 0 C) (insert s I) 0 s hA' hB').det =
      sdet hr I C := anchorFin_det_eq_T c2 r2
  refine ⟨hA, hB, hA', hB', ?_⟩
  have e1 := forcing_mul_det' (hr := hr) (hA := hA) (hB := hB) r1 c1 (by rw [det1]; exact hdT)
    hzI
  have e2 := forcing_mul_det_T' (hr := hr) (hA := hA') (hB := hB') c2 r2
    (by rw [det2]; exact hdT) hzC
  rw [det1] at e1
  rw [det2] at e2
  exact local_product_pos hI hC hcard hz0 hzs hzI hzC hr _ _ _ hd hdT hfA hfG e1 e2 hpA hpG

end Contacts

end SkewRibbonPeriod
