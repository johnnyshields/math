-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/LiveWindow.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutFinal
import SkewRibbonPeriod.CellCut.Saturation.Core.StripRecords
import SkewRibbonPeriod.CellCut.StripDifference
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportCutTop

/-!
# The live window of the physical cuts

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument preceding `eq:physical-unit-transport`.

Where the strip jumps vanish at every `e ≠ f, g`, the physical cuts vanish for `t ≤ f` and for
`g < t ≤ R + 1` (the telescoping from `N_0 = 0` and from `N_{R+1} = 0`), so the divisibility of
`∑_{t=1}^R N_t` by `m` transfers to the live window `f < t ≤ g`.  With `CutTopSigned` on the live
cuts, the window row count is then constant on the window.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem physCut_succ_sub_nat {s : ℕ} (L : ℕ) (X Y : Fin s → ℤ) (e : ℕ) :
    physCut L X Y ((e : ℤ) + 1) - physCut L X Y (e : ℤ) = stripJump L X Y e :=
  physCut_succ_sub L X Y (e : ℤ)

theorem physCut_zero_outside {s : ℕ} {L R f g : ℕ} (X Y : Fin s → ℤ) (hY : ∀ j, 0 ≤ Y j)
    (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R)
    (hper : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → stripJump L X Y e = 0) :
    ∀ t : ℤ, ((0 ≤ t ∧ t ≤ f) ∨ (g < t ∧ t ≤ R + 1)) → physCut L X Y t = 0 := by
  have h0 : physCut L X Y 0 = 0 := by
    unfold physCut
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [if_neg]
    have := hY j
    omega
  have hR : physCut L X Y ((R : ℤ) + 1) = 0 := by
    unfold physCut
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [if_neg]
    have := hX i
    omega
  have lower : ∀ n : ℕ, n ≤ f → physCut L X Y (n : ℤ) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have h1 := physCut_succ_sub_nat L X Y n
      rw [hper n (by omega) (by omega) (by omega), ih (by omega)] at h1
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this]
      simpa using h1
  have upper : ∀ k : ℕ, k ≤ R - g → physCut L X Y (((R + 1 - k : ℕ) : ℤ)) = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hR
    | succ k ih =>
      intro hk
      have h1 := physCut_succ_sub_nat L X Y (R - k)
      rw [hper (R - k) (by omega) (by omega) (by omega)] at h1
      have e1 : ((R - k : ℕ) : ℤ) + 1 = ((R + 1 - k : ℕ) : ℤ) := by omega
      rw [e1, ih (by omega)] at h1
      have e2 : ((R + 1 - (k + 1) : ℕ) : ℤ) = ((R - k : ℕ) : ℤ) := by omega
      rw [e2]
      simpa using h1
  intro t ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    exact lower n (by omega)
  · have : t = ((R + 1 - (R + 1 - t.toNat) : ℕ) : ℤ) := by omega
    rw [this]
    exact upper _ (by omega)

/-- The divisibility of the full cut sum transfers to the live window. -/
theorem hdiv_live {s : ℕ} {L R f g m : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R)
    (hper : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → stripJump L X Y e = 0)
    {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀) :
    ∀ e, ∃ z : ℤ, (∑ t ∈ Finset.Ioc (f : ℤ) g, physCut L X Y t).coeff e = (m : ℚ) * z := by
  intro e
  obtain ⟨z, hz⟩ := hdiv_of_weight hL X Y hY hX hQ₀ hV e
  refine ⟨z, ?_⟩
  have hs : ∑ t ∈ Finset.Ioc (f : ℤ) g, physCut L X Y t =
      ∑ t ∈ Finset.Icc (1 : ℤ) R, physCut L X Y t := by
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢
      omega
    · intro t ht hn
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht hn
      exact physCut_zero_outside X Y hY hX hfg hgR hper t (by omega)
  rw [hs]
  exact hz

/-- **Constancy of the window row count on the live window** from `CutTopSigned`. -/
theorem windowRows_const {s : ℕ} {L R f g : ℕ} (hL : 2 ≤ L) (X Y : Fin s → ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R)
    (hper : ∀ e : ℕ, e ≤ R → e ≠ f → e ≠ g → stripJump L X Y e = 0)
    {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀)
    (r' : ℕ) (hsigned : ∀ t : ℤ, (f : ℤ) < t → t ≤ g → CutTopSigned L X Y t r') :
    ∀ t : ℤ, (f : ℤ) < t → t ≤ g →
      s - (windowRows L X Y t).card = s - (windowRows L X Y ((f : ℤ) + 1)).card := by
  have hne : (Finset.Ioc (f : ℤ) g).Nonempty := ⟨(f : ℤ) + 1, by simp; omega⟩
  have hcard : (Finset.Ioc (f : ℤ) g).card = g - f := by
    rw [Int.card_Ioc]; omega
  have key := unit_transport_cut_top X Y (Finset.Ioc (f : ℤ) g) hcard hne
    (fun t _ => physCut_ordDegLe (by omega) X Y t hXa hYa hH hgap) r'
    (fun t ht => hsigned t (Finset.mem_Ioc.mp ht).1 (Finset.mem_Ioc.mp ht).2)
    (hdiv_live (by omega) X Y hY hX hfg hgR hper hQ₀ hV)
  intro t h1 h2
  rw [key t (Finset.mem_Ioc.mpr ⟨h1, h2⟩),
    key ((f : ℤ) + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)]

end SkewRibbonPeriod
