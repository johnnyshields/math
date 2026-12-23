-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TerminalSigned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TerminalSigned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TerminalSigned.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.CarriedFold
import SkewRibbonRecognition.Children.CutChildren

/-!
# The signed terminal comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The original terminal coface and its
genuine endpoint exits" (`app:boundary`, `ge:terminal-signed`), the rotated-children exit, the
shift identities of literal children, and the ordinary and EMPTY lower roots below the shift `L`.

Let `J` be connected of span `N`, with cut children `S`, `T` of span `h` (`ge:eq:signed-cuts`,
`SignedCuts J h L j ℓ S T`), `L ≤ j`, `ℓ ≤ h` and `L ≤ h`.

* `rotated_children`: if `T = S*`, then `J = J*` (the two cut windows and their rotations cover
  `J`).
* `literal_children`: if `T = S`, then `X_J(x + L) - X_J(x) = [x = ℓ - L]` and
  `Y_J(x + L) - Y_J(x) = -[x = j]` on `0 ≤ x ≤ N - L`.
* `terminal_root`: with the two signed comparisons in one of their physical orders and a lower
  chart of `S` through an ordinary or EMPTY inner `K` of period `g ≤ L`, with `T` carried
  or crossed: `J = J*`, or `T = S`, or `J` has an actual proper legal chart of period
  `d = gcd(g, L, D) ≥ 2` dividing `r = L + D` with `d < r`, or the gcd-one cap tests: `p = V`,
  `q = 0`, or `ℓ = L`, `j = h` with constant native words.  The crossed case is
  `ge:crossed-cover`; the carried one `ge:carried-signed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

variable {J S T : Diagram} {h L j ℓ : ℕ}

/-- **Rotated children rotate the parent.**  If `T` is a translate of `S*`, the cut identities
make the two closed words of `J` reverses of one another, so `J*` is a translate of `J`. -/
theorem rotated_children (hJ : IsConnectedSkew J) (hc : SignedCuts J h L j ℓ S T)
    (hLj : L ≤ j) (hℓh : ℓ ≤ h) (hLh : L ≤ h)
    (hrot : ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) :
    ∃ t, SkewGluing.rotate J = SkewGluing.translate t J := by
  obtain ⟨u, hu⟩ := hrot
  have hSc := hc.connS
  have hNS := hc.spanS
  have hN := hc.span_L
  have hpos : 0 < span S := by have := span_pos hSc; omega
  have hRc : IsConnectedSkew (SkewGluing.rotate S) := isConnectedSkew_rotate hSc
  have hXT : ∀ x ≤ h, closedX T x = closedY S (h - x) := by
    intro x hx
    rw [hu, closedX_translate hRc u (by rw [span_rotate]; omega),
      closedX_rotate hSc hpos (by omega), hNS]
  have hYT : ∀ x ≤ h, closedY T x = closedX S (h - x) := by
    intro x hx
    rw [hu, closedY_translate hRc u (by rw [span_rotate]; omega),
      closedY_rotate hSc hpos (by omega), hNS]
  -- `Y_J(y) = X_J(N - y)` for every `y ≤ N`
  have key : ∀ y ≤ span J, closedY J y = closedX J (span J - y) := by
    intro y hy
    rcases Nat.lt_or_ge y L with hyL | hyL
    · have e1 := hc.cutXT (h - y) (by omega)
      rw [hXT (h - y) (by omega), show h - (h - y) = y by omega, hc.cutYS y (by omega),
        show h - y + L = span J - y by omega, ite_eq_right (show y ≠ j by omega),
        ite_eq_right (show span J - y ≠ ℓ by omega)] at e1
      linarith
    · have e1 := hc.cutYT (y - L) (by omega)
      rw [hYT (y - L) (by omega), hc.cutXS (h - (y - L)) (by omega),
        show y - L + L = y by omega, show h - (y - L) = span J - y by omega] at e1
      exact e1.symm
  have hpJ : 0 < span J := by have := span_pos hJ; omega
  have hRJ : IsConnectedSkew (SkewGluing.rotate J) := isConnectedSkew_rotate hJ
  refine eq_translate_of_bits hJ hRJ span_rotate.symm (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · change wordA J k = wordA (SkewGluing.rotate J) k
    rw [← closedY_interior (P := J) (by omega) h2,
      ← closedY_interior (P := SkewGluing.rotate J) (by omega) (by rw [span_rotate]; exact h2),
      closedY_rotate hJ hpJ h2.le, key k h2.le]
  · change wordB J k = wordB (SkewGluing.rotate J) k
    rw [← closedX_interior (P := J) (by omega) h2,
      ← closedX_interior (P := SkewGluing.rotate J) (by omega) (by rw [span_rotate]; exact h2),
      closedX_rotate hJ hpJ h2.le, key (span J - k) (by omega), show span J - (span J - k) = k
        by omega]

/-- **Literal children give the `L`-comparison of `J`.** -/
theorem literal_children (hc : SignedCuts J h L j ℓ S T)
    (hlit : ∃ u, T = SkewGluing.translate u S) :
    ∀ x ≤ h, closedX J (x + L) - closedX J x = (if x + L = ℓ then 1 else 0) ∧
      closedY J (x + L) - closedY J x = -(if x = j then 1 else 0) := by
  obtain ⟨u, hu⟩ := hlit
  have hSc := hc.connS
  have hNS := hc.spanS
  intro x hx
  have eX : closedX T x = closedX S x := by
    rw [hu]; exact closedX_translate hSc u (by omega)
  have eY : closedY T x = closedY S x := by
    rw [hu]; exact closedY_translate hSc u (by omega)
  rw [hc.cutXT x hx, hc.cutXS x hx] at eX
  rw [hc.cutYT x hx, hc.cutYS x hx] at eY
  constructor <;> linarith

/-- **`ge:terminal-signed`, an ordinary or EMPTY lower root of period at most `L`.** -/
theorem terminal_root (hJ : IsConnectedSkew J) {r V D p q e₁ e₂ α β : ℕ}
    (hc : SignedCuts J h L j ℓ S T) (hr : r = L + D) (hRV : h + L = r + V) (hDpos : 0 < D)
    (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V) (hrj : r ≤ j) (hjh : j ≤ h)
    (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p))
    (hG₁ : (α = ℓ ∧ β = j) ∨ (α = j ∧ β = ℓ))
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = e₁ then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = β then 1 else 0)
    {K : MarkedInner} {A B : Diagram} (hχ : (Chart.mk A K).IsProperLegal)
    (hS : (Chart.mk A K).IsChartOf S)
    (hTch : ((Chart.mk B K).IsProperLegal ∧ (Chart.mk B K).IsChartOf T) ∨
      ((Chart.mk B K.rotate).IsProperLegal ∧ (Chart.mk B K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) (hgL : K.period.toNat ≤ L) :
    (∃ t, SkewGluing.rotate J = SkewGluing.translate t J) ∨ (∃ u, T = SkewGluing.translate u S) ∨
      (∃ (M : MarkedInner) (AJ : Diagram), (Chart.mk AJ M).IsProperLegal ∧
        (Chart.mk AJ M).IsChartOf J ∧ M.period ∣ (r : ℤ) ∧ M.period < r ∧ 2 ≤ M.period ∧
        ¬ M.case.IsMixed) ∨
      (K.period.toNat ∣ L ∧ p = V ∧ q = 0) ∨
      (ℓ = L ∧ j = h ∧ ¬ K.period.toNat ∣ L ∧
        (α = ℓ → ∀ x ≤ h, (x % K.period.toNat ≠ 0 → closedX S x = 1 ∧ closedX T x = 1) ∧
          (x % K.period.toNat ≠ K.width → closedY S x = 1 ∧ closedY T x = 1)) ∧
        (α = j → ∀ x ≤ h, x % K.period.toNat ≠ 0 → closedY S x = 0 ∧ closedY T x = 0)) := by
  have hNS := hc.spanS
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  have hD : D = r - L := by omega
  -- the carried chart of `T`
  have hcar : ((Chart.mk B K).IsProperLegal ∧ (Chart.mk B K).IsChartOf T) ∨
      ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S) := by
    rcases hTch with h1 | ⟨hχ', hT'⟩
    · exact Or.inl h1
    rcases crossed_cover hχ hχ' hmix hS hT' hST (R := r) (V := V) (L := L) (D := D) (by omega)
      hD hDpos hgL hLp hpq hLℓ hℓV hrj (by omega) hW₁ hG₁ hW (fun x h1 h2 => hG x h1 (by omega))
      with hrot | ⟨hrotS, -⟩
    · exact Or.inl (chart_of_rotate_equiv hrot.symm hχ' hT')
    · exact Or.inr hrotS
  rcases hcar with ⟨hχ', hT⟩ | hrotS
  swap
  · exact Or.inl (rotated_children hJ hc (by omega) (by omega) (by omega) hrotS)
  rcases carried_signed_fold hχ hχ' hmix hS hT hJ (R := r) (V := V) (D := D) (by rw [hNS]; exact hc)
    (by omega) hD hDpos hgL hLp hpq hLℓ hℓV hrj (by omega) hW₁ hG₁ hW
    (fun x h1 h2 => hG x h1 (by omega)) with hlit | ⟨M, AJ, h1, h2, h3, h4, h5⟩ | h1 | h1
  · exact Or.inr (Or.inl hlit)
  · refine Or.inr (Or.inr (Or.inl ⟨M, AJ, h1, h2, ?_, ?_, ?_, h5⟩))
    · rw [h3, hr]
      exact_mod_cast Nat.dvd_add ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    · rw [h3]
      have : Nat.gcd K.period.toNat (Nat.gcd L D) ≤ K.period.toNat :=
        Nat.le_of_dvd (by
          have hω : K.IsLegal := hχ.2.2.2
          have := hω.period_pos; have := hω.period_toNat_cast; omega)
          (Nat.gcd_dvd_left _ _)
      omega
    · rw [h3]; exact_mod_cast h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h1
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by rw [← hNS]; exact h2, h3, ?_, ?_⟩)))
    · intro hα x hx; exact h4 hα x (by rw [hNS]; exact hx)
    · intro hα x hx hxg; exact h5 hα x (by rw [hNS]; exact hx) hxg

end SkewRibbonRecognition
