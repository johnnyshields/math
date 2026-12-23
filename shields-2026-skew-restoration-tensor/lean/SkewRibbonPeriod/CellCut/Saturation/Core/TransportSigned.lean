-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportSigned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportSigned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/TransportSigned.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutFinal
import SkewRibbonPeriod.CellCut.Saturation.Core.ProfileChild
import SkewRibbonPeriod.CellCut.Saturation.Transport.LiveWindow
import SkewRibbonPeriod.CellCut.Saturation.Transport.CutTopSigned
import SkewRibbonPeriod.CellCut.Saturation.Transport.TransportCutTop

/-!
# The constant-degree input of unit transport from the signed top statement

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the argument ending in `eq:physical-unit-transport`.

On the live cuts `f < t ≤ g` the signed top-degree statement `CutTopSigned` (unique least-cost
monomial of the degree-`D_t` part, coefficient `(-1)^(c_t + r')`) and divisibility of the cut sum
by `m = g - f` force every live cut to attain the maximal degree, so the degrees `s - c_t` are
constant on the window (`hconst` of `thm_cell_cut`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The summed physical cuts over `1 ≤ t ≤ R` are the sum over the live cuts `f < t ≤ g` when the
other cuts vanish. -/
theorem sum_cuts_live {s : ℕ} {L R f g : ℕ} (hfg : f < g) (hgR : g ≤ R) (X Y : Fin s → ℤ)
    (hdead : ∀ t ∈ Finset.Icc (1 : ℤ) R, t ∉ Finset.Ioc (f : ℤ) g → physCut L X Y t = 0) :
    ∑ t ∈ Finset.Icc (1 : ℤ) R, physCut L X Y t = ∑ t ∈ Finset.Ioc (f : ℤ) g, physCut L X Y t := by
  symm
  apply Finset.sum_subset
  · intro t ht
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢
    omega
  · intro t ht hn
    exact hdead t ht hn

/-- **Constant degrees on the live window.** -/
theorem hconst_of_signed {s : ℕ} {L R f g : ℕ} (hL : 1 ≤ L) (hfg : f < g) (hgR : g ≤ R)
    (X Y : Fin s → ℤ) (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L)
    (hY : ∀ j, 0 ≤ Y j) (hX : ∀ i, X i - L ≤ R) {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = ((g - f : ℕ) : ℚ) • Q₀)
    (hdead : ∀ t ∈ Finset.Icc (1 : ℤ) R, t ∉ Finset.Ioc (f : ℤ) g → physCut L X Y t = 0)
    (r' : ℕ) (hsigned : ∀ t ∈ Finset.Ioc (f : ℤ) g, CutTopSigned L X Y t r') :
    ∀ t : ℤ, (f : ℤ) < t → t ≤ g →
      s - (windowRows L X Y t).card = s - (windowRows L X Y ((f : ℤ) + 1)).card := by
  have hne : (Finset.Ioc (f : ℤ) g).Nonempty := ⟨(g : ℤ), by simp; omega⟩
  have hcard : (Finset.Ioc (f : ℤ) g).card = g - f := by simp
  have hdiv := hdiv_of_weight hL X Y hY hX hQ₀ hV
  rw [sum_cuts_live hfg hgR X Y hdead] at hdiv
  have key := unit_transport_cut_top (L := L) X Y (Finset.Ioc (f : ℤ) g) hcard hne
    (fun t _ => physCut_ordDegLe hL X Y t hXa hYa hH hgap) r' hsigned hdiv
  intro t h1 h2
  have a := key t (by simp; omega)
  have b := key ((f : ℤ) + 1) (by simp; omega)
  rw [a, b]

/-- The cuts vanish outside `(f, g]` when the strip jumps vanish outside `[f, g]`.  Same
telescoping as the full-jump version, using only the outside jumps. -/
theorem physCut_zero_outside_of_out {s : ℕ} {L R f g : ℕ} (X Y : Fin s → ℤ) (hY : ∀ j, 0 ≤ Y j)
    (hX : ∀ i, X i - L ≤ R) (hfg : f < g) (hgR : g ≤ R)
    (hper : ∀ e : ℕ, e ≤ R → (e < f ∨ g < e) → stripJump L X Y e = 0) :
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
      rw [hper n (by omega) (Or.inl (by omega)), ih (by omega)] at h1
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
      rw [hper (R - k) (by omega) (Or.inr (by omega))] at h1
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


open Classical in
/-- **`thm:cell-cut` on a board, with the signed top statement as its one analytic input.**  The
live cuts `f < t ≤ g` carry `CutTopSigned` (`hsigned`) and the cuts outside vanish (`hdead`). -/
theorem thm_cell_cut_signed {m' : ℕ} {X Y : Fin (m' + 1) → ℤ} (hX : StrictAnti X)
    (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
    (hH : ∀ i j : Fin (m' + 1), j.val + 1 < i.val → X i < Y j)
    (hg : ∀ j k : Fin (m' + 1), k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    (hY0 : Y ⟨m', Nat.lt_succ_self m'⟩ = 0)
    (hspan : X ⟨0, Nat.succ_pos m'⟩ - Y ⟨(m' + 1) - 1, by omega⟩ = L + d + 1)
    (hlast : m' + 1 = 1 → ∀ i : Fin (m' + 1), Y i + 2 ≤ X i)
    {m : ℕ} (hm : 0 < m) {α : ℤ} {Q₀ : CompleteRing} (hQ₀ : IsInt Q₀)
    (hV : weightDer L (boardQ X Y) = (m : ℚ) • Q₀)
    (hδ : hallDer L (boardQ X Y) = (α : ℚ) • Q₀)
    (hder : MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) Q₀ =
      (MvPolynomial.X 1 : CompleteRing) ^ (gapOne X Y).card)
    (r' : ℕ) (hsigned : ∀ t ∈ Finset.Ioc (endF (RetVal X Y (Nat.succ_pos m')) L : ℤ)
        (endG (RetVal X Y (Nat.succ_pos m')) d : ℤ), CutTopSigned L X Y t r')
    (hvars : ∀ k : ℕ+, (d + 1) < (k : ℕ) → MvPolynomial.degreeOf k Q₀ = 0)
    (r : ℕ) (hval1 : (MvPolynomial.X 1 : Lam) ^ r ∣ Q₀)
    (hval2 : ¬ (MvPolynomial.X 1 : Lam) ^ (r + 1) ∣ Q₀) :
    ∃ (n : ℕ) (J : SkewGluing.Profile n),
      Q₀ = (MvPolynomial.X 1 : Lam) ^ r * ((-1) ^ n * J.schur) ∧
      MvPolynomial.pderiv (Nat.toPNat (d + 1) (by omega)) ((-1) ^ n * J.schur) =
        (MvPolynomial.X 1 : Lam) ^ ((gapOne X Y).card - r) ∧ r ≤ (gapOne X Y).card ∧
      J.xi 0 - J.zeta (Fin.last n) = ((Nat.toPNat (d + 1) (by omega) : ℕ+) : ℕ) := by
  have hs : 1 ≤ m' + 1 := Nat.succ_pos m'
  have hY0' : Y ⟨(m' + 1) - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0 := by simpa using hY0
  obtain ⟨-, hfg, hgR, hgf⟩ := board_live hs hX hY hr hH hg hL hd hY0' hspan hlast hm hQ₀
    hV hδ hder
  obtain ⟨-, -, -, -, hbits⟩ := board_bead_sets hs hX hY hr hH hg hL hd hY0' hspan hlast hm hQ₀
    hV hδ hder
  have hX0 : X ⟨0, hs⟩ = L + d + 1 := by omega
  have hY' : ∀ j, 0 ≤ Y j := by
    intro j
    have : Y ⟨m', Nat.lt_succ_self m'⟩ ≤ Y j :=
      hY.antitone (by rw [Fin.le_def]; simp only; have := j.2; omega)
    omega
  have hXL : ∀ i, X i - L ≤ ((d + 1 : ℕ) : ℤ) := by
    intro i
    have : X i ≤ X ⟨0, hs⟩ := hX.antitone (by rw [Fin.le_def]; simp only; omega)
    push_cast; omega
  have hVg : weightDer L (boardQ X Y) =
      (((endG (RetVal X Y hs) d - endF (RetVal X Y hs) L : ℕ)) : ℚ) • Q₀ := by
    rw [hgf]; exact hV
  have hgap : ∀ r k : Fin (m' + 1), (k : ℕ) + 1 = r → X r - Y k < L := by
    intro a b hab
    rcases hg b a hab.symm with h | h <;> omega
  have hout : ∀ e : ℕ, e ≤ d + 1 → (e < endF (RetVal X Y hs) L ∨ endG (RetVal X Y hs) d < e) →
      stripJump L X Y e = 0 := by
    intro e he hor
    have hb := hbits e he (by omega) (by omega) (fun h1 h2 => by omega)
    exact jump_zero_of_bits (by omega) X Y e (by simpa using hb.1) (by
      rw [add_comm] at *; simpa [add_comm] using hb.2)
  have hdead : ∀ t ∈ Finset.Icc (1 : ℤ) ((d + 1 : ℕ) : ℤ),
      t ∉ Finset.Ioc (endF (RetVal X Y hs) L : ℤ) (endG (RetVal X Y hs) d : ℤ) →
        physCut L X Y t = 0 := by
    intro t ht hn
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht hn
    exact physCut_zero_outside_of_out X Y hY' hXL hfg hgR hout t (by omega)
  refine thm_cell_cut hX hY hr hH hg hL hd hY0 hspan hlast hm hQ₀ hV hδ hder ?_ hvars r hval1 hval2
  exact hconst_of_signed (R := d + 1) (by omega) hfg hgR X Y hX.antitone hY.antitone hH hgap hY' hXL
    hQ₀ hVg hdead r' hsigned

end SkewRibbonPeriod
