-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptySum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptySum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptySum.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyPsi

/-!
# Sums over the coarse ports

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": a sum over
the ports of `V` is a sum over the levels `i < M = span V` (rows `x = M - i`) and `j < M`
(columns `y = j`) of any summand that vanishes off the beta lists, as `diagramAdj` does.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section ports

variable {V : Diagram} (hV : IsConnectedSkew V)

include hV in
theorem portXs_pos (x : Fin (betaX V).card) : 1 ≤ portXs V x := by
  have hx := portXs_eq_xi hV x
  have h1 := (EndpointRec.adm (cellProfile V).2).lt (portPerm V x)
  have h2 : (0 : ℤ) ≤ (cellProfile V).2.zeta (portPerm V x) := by
    have := (cellProfile V).2.zeta_strictAnti.antitone (Fin.le_last (portPerm V x))
    rw [(cellProfile V).2.zeta_last] at this; exact this
  omega

include hV in
theorem portYs_lt (y : Fin (betaX V).card) : portYs V y < span V := by
  have hy := portYs_eq_zeta hV y
  have hspan : (span V : ℤ) = (cellProfile V).2.xi 0 := EndpointRec.span_eq hV
  have h1 := (EndpointRec.adm (cellProfile V).2).lt (portPerm V y)
  have h3 : (cellProfile V).2.xi (portPerm V y) ≤ (cellProfile V).2.xi 0 :=
    (cellProfile V).2.xi_strictAnti.antitone (Fin.zero_le _)
  omega

include hV in
theorem exists_port_y0 : ∃ y0 : Fin (betaX V).card, portYs V y0 = 0 := by
  refine ⟨(portEquiv V).symm (Fin.last _), ?_⟩
  have := portYs_eq_zeta hV ((portEquiv V).symm (Fin.last _))
  have h2 : portEquiv V ((portEquiv V).symm (Fin.last _)) = Fin.last _ := Equiv.apply_symm_apply _ _
  rw [show portPerm V ((portEquiv V).symm (Fin.last _)) = Fin.last _ from h2,
    (cellProfile V).2.zeta_last] at this
  exact_mod_cast this

include hV in
theorem exists_port_x0 : ∃ x0 : Fin (betaX V).card, portXs V x0 = span V := by
  refine ⟨(portEquiv V).symm 0, ?_⟩
  have := portXs_eq_xi hV ((portEquiv V).symm 0)
  have h2 : portEquiv V ((portEquiv V).symm 0) = 0 := Equiv.apply_symm_apply _ _
  rw [show portPerm V ((portEquiv V).symm 0) = 0 from h2,
    ← EndpointRec.span_eq hV] at this
  exact_mod_cast this

include hV in
theorem sum_portsX {M' : Type*} [AddCommMonoid M'] (g : ℕ → M')
    (hg : ∀ e : ℕ, (e : ℤ) ∉ betaX V → g e = 0) :
    ∑ x : Fin (betaX V).card, g (portXs V x) = ∑ i ∈ range (span V), g (span V - i) := by
  have h1 : ∑ x : Fin (betaX V).card, g (portXs V x) =
      ∑ e ∈ betaX V, g e.toNat := by
    rw [← sum_orderEmb (betaX V) rfl (fun e => g e.toNat)]
    rfl
  rw [h1]
  have hspan : (span V : ℤ) = (cellProfile V).2.xi 0 := EndpointRec.span_eq hV
  have hmem : ∀ e ∈ betaX V, 1 ≤ e ∧ e ≤ span V := by
    intro e he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
    have h1 := (EndpointRec.adm (cellProfile V).2).lt a
    have h2 : (0 : ℤ) ≤ (cellProfile V).2.zeta a := by
      have := (cellProfile V).2.zeta_strictAnti.antitone (Fin.le_last a)
      rw [(cellProfile V).2.zeta_last] at this; exact this
    have h3 : (cellProfile V).2.xi a ≤ (cellProfile V).2.xi 0 :=
      (cellProfile V).2.xi_strictAnti.antitone (Fin.zero_le _)
    omega
  rw [← Finset.sum_image (f := g) (s := betaX V) (g := Int.toNat) (fun a ha b hb hab => by
    have := hmem a ha; have := hmem b hb; omega)]
  have himg : (range (span V)).image (fun i => span V - i) =
      (Finset.Icc 1 (span V)) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro h; exact ⟨span V - n, by omega, by omega⟩
  rw [← Finset.sum_image (f := g) (s := range (span V)) (g := fun i => span V - i)
    (fun a ha b hb hab => by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; simp at hab; omega), himg]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => hg n ?_)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    have := hmem e he
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hmemX
    apply hn'
    exact Finset.mem_image.mpr ⟨(n : ℤ), hmemX, by simp⟩

include hV in
theorem sum_portsY {M' : Type*} [AddCommMonoid M'] (g : ℕ → M')
    (hg : ∀ e : ℕ, (e : ℤ) ∉ betaY V → g e = 0) :
    ∑ y : Fin (betaX V).card, g (portYs V y) = ∑ j ∈ range (span V), g j := by
  have h1 : ∑ y : Fin (betaX V).card, g (portYs V y) =
      ∑ e ∈ betaY V, g e.toNat := by
    rw [← sum_orderEmb (betaY V) (card_betaX_eq_betaY V).symm (fun e => g e.toNat)]
    rfl
  rw [h1]
  have hspan : (span V : ℤ) = (cellProfile V).2.xi 0 := EndpointRec.span_eq hV
  have hmem : ∀ e ∈ betaY V, 0 ≤ e ∧ e < span V := by
    intro e he
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp he
    have h1 := (EndpointRec.adm (cellProfile V).2).lt a
    have h2 : (0 : ℤ) ≤ (cellProfile V).2.zeta a := by
      have := (cellProfile V).2.zeta_strictAnti.antitone (Fin.le_last a)
      rw [(cellProfile V).2.zeta_last] at this; exact this
    have h3 : (cellProfile V).2.xi a ≤ (cellProfile V).2.xi 0 :=
      (cellProfile V).2.xi_strictAnti.antitone (Fin.zero_le _)
    omega
  rw [← Finset.sum_image (f := g) (s := betaY V) (g := Int.toNat) (fun a ha b hb hab => by
    have := hmem a ha; have := hmem b hb; omega)]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => hg n ?_)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
    have := hmem e he
    exact Finset.mem_range.mpr (by omega)
  · intro hmemY
    apply hn'
    exact Finset.mem_image.mpr ⟨(n : ℤ), hmemY, by simp⟩

end ports

end SkewRibbonRecognition
