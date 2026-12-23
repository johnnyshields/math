-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/InnerCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.Conormal.CapCut
import SkewRibbonPeriod.Aligned.Statements
import SkewRibbonPeriod.Core.LastWindow
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Reduction.NonlineExit

/-!
# The coarse inner has the two singleton cuts

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the
paragraph after the residue argument: "Thus `eq:height-beta` gives `H_F(q-1) = 1`.  The reflected
upper count gives `H_F(N_F - q) = 1`", and the final paragraph: "`q < p`, and the first and last
`p` windows of `F` are the actual windows of `E`."

In the setting of `prop:full-image`, the whole parent `F` has the coarse chart `D ∘_ω E` of period
`p = k q`, `k ≥ 2`, and is Schur-equal to the fine parent `C ∘_η U`, whose mark `η` is legal of
period `q ≥ 2`.  By `whole_parent_cuts'` (which uses the legality of `η`), `F` has label height
one at `q - 1` and at `N_F - q`.  Both positions lie in the first and last `p` windows of `F`,
which are translated windows of `E` (`compose_first_window`, `diag_compose_last`), so `E` has
label height one at `q - 1` and at `N_E - q` (`inner_cuts`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- A window at the bottom: if `Y` and `X` agree up to the translation `o` on the contents `≤ c`,
then their diagonals agree there. -/
theorem diag_of_window_le {X Y : Diagram} {o : ℤ × ℤ} {c : ℤ}
    (h : ∀ y : ℤ × ℤ, content y ≤ c → (y ∈ Y ↔ y - o ∈ X)) {k : ℤ} (hk : k ≤ c)
    (hkX : k - content o ∈ contents X) :
    diagLo Y k = diagLo X (k - content o) + o.1 ∧ diagHi Y k = diagHi X (k - content o) + o.1 := by
  have hc : content o = o.2 - o.1 := rfl
  have key : ∀ i : ℤ, (i, i + k) ∈ Y ↔ (i - o.1, (i - o.1) + (k - content o)) ∈ X := by
    intro i
    have e : ((i, i + k) : ℤ × ℤ) - o = (i - o.1, (i - o.1) + (k - content o)) := by
      ext
      · simp
      · simp only [Prod.snd_sub]; omega
    rw [← e]
    exact h _ (by simp only [content]; omega)
  constructor
  · apply diagLo_eq_of
    · rw [key]
      have := diagLo_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := diagLo_le (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega
  · apply diagHi_eq_of
    · rw [key]
      have := diagHi_mem hkX
      convert this using 2 <;> ring
    · intro i hi
      have := le_diagHi (D := X) (k := k - content o) ((key i).mp hi) (by ring)
      omega

section

open SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

/-- The diagonal heights of a composite on its first window are those of the inner. -/
theorem height_compose_first (hω : ω.IsLegal) (hD : IsConnectedSkew D) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j ≤ ω.period - 1) :
    SkewGluing.height (ω.compose D) (minContent (ω.compose D) + j) =
      SkewGluing.height ω.E (minContent ω.E + j) := by
  have hco : content (ω.origin D (sw D)) = minContent D * ω.period := by
    rw [content_origin, content_sw hD.2.1]
  have hcE := hω.1.contents_eq
  have hkX : minContent ω.E + j ∈ contents ω.E := by
    rw [hcE, Finset.mem_Icc]
    have := hω.2.2.1.2
    omega
  have hwin := hω.compose_first_window hD
  have hmem : ∀ y : ℤ × ℤ,
      content y ≤ minContent ω.E + minContent D * ω.period + ω.period - 1 →
        (y ∈ ω.compose D ↔ y - ω.origin D (sw D) ∈ ω.E) := by
    intro y hy
    have := Finset.ext_iff.mp hwin y
    simp only [Finset.mem_filter, mem_translate] at this
    constructor
    · intro hy'
      exact (this.mp ⟨hy', hy⟩).1
    · intro hy'
      refine (this.mpr ⟨hy', ?_⟩).1
      rw [content_sub, hco]
      omega
  have hmin := hω.minContent_compose hD
  have := diag_of_window_le (X := ω.E) (Y := ω.compose D) (o := ω.origin D (sw D))
    (c := minContent ω.E + minContent D * ω.period + ω.period - 1) hmem
    (k := minContent (ω.compose D) + j) (by rw [hmin]; omega)
    (by rw [hco, hmin]; convert hkX using 1; ring)
  have e : minContent (ω.compose D) + j - content (ω.origin D (sw D)) = minContent ω.E + j := by
    rw [hco, hmin]; ring
  rw [e] at this
  unfold SkewGluing.height
  rw [this.1, this.2]
  ring

/-- The diagonal heights of a composite on its last window are those of the inner. -/
theorem height_compose_last (hω : ω.IsLegal) (hD : IsConnectedSkew D) {j : ℤ}
    (hj0 : ω.width ≤ j) (hj : j ≤ ω.period + ω.width - 1) :
    SkewGluing.height (ω.compose D)
        (minContent (ω.compose D) + (((span D : ℤ) - 1) * ω.period + j)) =
      SkewGluing.height ω.E (minContent ω.E + j) := by
  have h := diag_compose_last hω hD hj0 hj
  have hmin := hω.minContent_compose hD
  have hsp := span_eq_of_isConnectedSkew hD
  have e : minContent (ω.compose D) + (((span D : ℤ) - 1) * ω.period + j) =
      minContent ω.E + maxContent D * ω.period + j := by
    rw [hmin, hsp]; ring
  unfold SkewGluing.height
  rw [e, h.1, h.2]
  ring

end

/-- Label heights of a connected diagram read off any translate. -/
theorem label_height_translate {S : Diagram} (hS : IsConnectedSkew S) (t : ℤ × ℤ) {n : ℕ}
    (hn : n < span S) :
    height (Finset.univ.image (cellProfile (translate t S)).2.xi)
        (Finset.univ.image (cellProfile (translate t S)).2.zeta) n =
      height (Finset.univ.image (cellProfile S).2.xi) (Finset.univ.image (cellProfile S).2.zeta)
        n := by
  have hT : IsConnectedSkew (translate t S) := isConnectedSkew_translate t hS
  have hnT : n < span (translate t S) := by rwa [span_translate]
  rw [← height_eq_labels hS hn, ← height_eq_labels hT hnT, height_translate_at hS t hn]

/-- **The coarse inner has singleton cuts at `q - 1` and `N_E - q`.**  In the setting of
`prop:full-image`, with the fine mark of period `q ≥ 2`, the inner `E` of the coarse chart has
label height one at `q - 1` and at `N_E - q`. -/
theorem inner_cuts {F H : Diagram} {χ χ' : Chart} {k b u : ℕ}
    (hyp : FullImageHyp F H χ χ' k b u) (hq : 2 ≤ χ'.period) :
    height (Finset.univ.image (cellProfile χ.ω.E).2.xi)
        (Finset.univ.image (cellProfile χ.ω.E).2.zeta) (χ'.period - 1) = 1 ∧
      height (Finset.univ.image (cellProfile χ.ω.E).2.xi)
        (Finset.univ.image (cellProfile χ.ω.E).2.zeta)
        ((cellProfile χ.ω.E).2.xi 0 - χ'.period) = 1 := by
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, -, -, -, -⟩ := hyp
  set η := χ'.ω with hηdef
  set ω := χ.ω with hωdef
  have hηl : η.IsLegal := hχ'.2.2.2
  have hωl : ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hE : IsConnectedSkew ω.E := hωl.1.1
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hC2 : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  have hFs : cellSchur F = cellSchur (η.compose χ'.D) := by
    obtain ⟨t, rfl⟩ := hH
    rw [hs, cellSchur_translate]; rfl
  obtain ⟨c1, c2⟩ := whole_parent_cuts' hηl hq hχ'.1 hC2 hFc hFs
  obtain ⟨t, htF⟩ := hF
  have hpar : IsConnectedSkew χ.parent := hωl.isConnectedSkew_compose hD
  -- the periods
  have hpq : ω.period = k * η.period := hp
  have hq' : (2 : ℤ) ≤ η.period := hq
  have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hqp : 2 * η.period ≤ ω.period := by rw [hpq]; nlinarith
  have hw0 : (0 : ℤ) ≤ ω.width := Int.natCast_nonneg _
  have hNp : (span χ.parent : ℤ) = (span χ.D : ℤ) * ω.period + ω.width :=
    MarkedInner.span_compose hD hωl
  have hD1 : (1 : ℤ) ≤ span χ.D := by
    have := two_le_span_of_two_le_card hχ.1 hχ.2.1; omega
  have hNE : (span ω.E : ℤ) = ω.period + ω.width := by
    have h1 := hωl.1.contents_eq
    have h2 := span_eq_of_isConnectedSkew hE
    unfold span at h2 ⊢
    rw [h1, Int.card_Icc]
    omega
  have hxiF : (cellProfile F).2.xi 0 = (span χ.D : ℤ) * ω.period + ω.width := by
    rw [← span_eq_xi_zero hFc, htF, span_translate, hNp]
  have hxiE : (cellProfile ω.E).2.xi 0 = ω.period + ω.width := by
    rw [← span_eq_xi_zero hE, hNE]
  -- natural-number positions
  set a : ℕ := (η.period - 1).toNat with ha
  have hav : (a : ℤ) = η.period - 1 := by rw [ha]; omega
  set b' : ℕ := ((span χ.D : ℤ) * ω.period + ω.width - η.period).toNat with hb'
  have hbv : (b' : ℤ) = (span χ.D : ℤ) * ω.period + ω.width - η.period := by
    rw [hb']; have : ω.period ≤ (span χ.D : ℤ) * ω.period := by nlinarith
    omega
  have haF : a < span χ.parent := by
    have : (a : ℤ) < span χ.parent := by rw [hav, hNp]; nlinarith
    exact_mod_cast this
  have hbF : b' < span χ.parent := by
    have : (b' : ℤ) < span χ.parent := by rw [hbv, hNp]; omega
    exact_mod_cast this
  have haE : a < span ω.E := by
    have : (a : ℤ) < span ω.E := by rw [hav, hNE]; omega
    exact_mod_cast this
  set j : ℤ := ω.period + ω.width - η.period with hj
  have hjE : j.toNat < span ω.E := by
    have : (j.toNat : ℤ) < span ω.E := by rw [hNE]; omega
    exact_mod_cast this
  -- the lower cut
  have hlow : SkewGluing.height χ.parent (minContent χ.parent + a) =
      SkewGluing.height ω.E (minContent ω.E + a) :=
    height_compose_first hωl hD (by omega) (by rw [hav]; omega)
  have hup : SkewGluing.height χ.parent (minContent χ.parent + b') =
      SkewGluing.height ω.E (minContent ω.E + j.toNat) := by
    have e1 : (b' : ℤ) = ((span χ.D : ℤ) - 1) * ω.period + j := by rw [hbv, hj]; ring
    have e2 : ((j.toNat : ℕ) : ℤ) = j := by omega
    rw [e1, e2]
    exact height_compose_last hωl hD (by omega) (by omega)
  have lF : ∀ n : ℕ, n < span χ.parent →
      height (Finset.univ.image (cellProfile F).2.xi) (Finset.univ.image (cellProfile F).2.zeta)
        n = SkewGluing.height χ.parent (minContent χ.parent + n) := by
    intro n hn
    rw [htF, label_height_translate hpar t hn, height_eq_labels hpar hn]
  show height _ _ (η.period - 1) = 1 ∧ height _ _ ((cellProfile ω.E).2.xi 0 - η.period) = 1
  constructor
  · have e : (η.period - 1 : ℤ) = ((a : ℕ) : ℤ) := hav.symm
    rw [e, ← height_eq_labels hE haE, ← hlow, ← lF a haF]
    rw [← hav] at c1; exact c1
  · have e : (cellProfile ω.E).2.xi 0 - η.period = ((j.toNat : ℕ) : ℤ) := by
      rw [hxiE]; omega
    rw [e, ← height_eq_labels hE hjE, ← hup, ← lF b' hbF]
    have e2 : (cellProfile F).2.xi 0 - η.period = ((b' : ℕ) : ℤ) := by rw [hxiF, hbv]
    rw [← e2]; exact c2

end SkewRibbonPeriod
