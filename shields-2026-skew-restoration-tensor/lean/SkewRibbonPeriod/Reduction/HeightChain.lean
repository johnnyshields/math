-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/HeightChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/HeightChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/HeightChain.lean (heights along a chain of zero-offset factors)
import SkewRibbonPeriod.Reduction.HeightCompose
import SkewRibbonPeriod.Reduction.RibbonComposite
import SkewRibbonPeriod.Coincident.Chart.BetaWindow
import SkewRibbonPeriod.Main.WholeStructure

/-!
# `𝒫(g, u)` along a chain of zero-offset factors

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "At the terminal empty-line native its whole parent is a
ribbon ... Both have height identically one.  The preceding height propagation gives `𝒫(g, u)` for
both whole cores.  Restoring original units preserves height."

`ZeroOffsetChain S D v` says that `S` is reached from a connected ribbon by legal zero-offset
ordinary factors (`ZeroOffsetOrd`) of periods at least two, up to translation, rotation and
antitransposition, the period `D`
being the product of the stripped periods and `v` the digit sum of the widths.
`hasPHeights_of_chain` is the height clause: such an `S` has `𝒫(D, v)`.  A ribbon has `𝒫(1, 0)`
(`hasPHeights_ribbon`); each factor is `hasP_propagation`; and `𝒫` depends only on the heights, so
it passes to a translate, a rotation and an antitransposition (`lem:propagation`), and from the
core to the diagram (`hasPHeights_of_core`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- `S` is a chain of zero-offset ordinary factors over a connected ribbon. -/
inductive ZeroOffsetChain : Diagram → ℕ → ℕ → Prop
  | ribbon {S : Diagram} : IsConnectedSkew S → interior S = ∅ → ZeroOffsetChain S 1 0
  | step {A : Diagram} {D v : ℕ} (ω : MarkedInner) (t : ℤ × ℤ) : ZeroOffsetChain A D v →
      ω.IsLegal → 2 ≤ ω.period → ZeroOffsetOrd ω →
      ZeroOffsetChain (SkewGluing.translate t (ω.compose A)) (ω.period.toNat * D)
        (ω.period.toNat * v + ω.width)
  | rotate {S : Diagram} {D v : ℕ} : ZeroOffsetChain S D v → ZeroOffsetChain (rotate S) D v
  | antitranspose {S : Diagram} {D v : ℕ} : ZeroOffsetChain S D v →
      ZeroOffsetChain (antitranspose S) D v

theorem mem_contents_of_lt {S : Diagram} (hS : IsConnectedSkew S) {n : ℕ} (hn : n < span S) :
    minContent S + n ∈ contents S := by
  have hsp := span_eq_of_isConnectedSkew hS
  rw [(isConnectedSkew_iff_diagonal.mp hS).mem_contents_iff]
  constructor <;> omega

/-- `𝒫(D, v)` reads only the heights: it passes between connected diagrams of one span with equal
heights. -/
theorem HasPHeights.of_heights {S S' : Diagram} {D v : ℕ} (h : HasPHeights S D v)
    (hS' : IsConnectedSkew S') (hsp : span S' = span S)
    (hH : ∀ n : ℕ, n < span S →
      SkewGluing.height S' (minContent S' + n) = SkewGluing.height S (minContent S + n)) :
    HasPHeights S' D v := by
  obtain ⟨-, hvD, hN, hper, hsing⟩ := h
  have hD : 0 < D := by omega
  refine ⟨hS', hvD, by rw [hsp]; exact hN, fun k hk1 hk2 => ?_, fun j hj => ?_⟩
  · rw [hsp] at hk2
    have hlt : (span S / D) * D ≤ span S := Nat.div_mul_le_self _ _
    have e1 := hH (k + D) (by omega)
    have e2 := hH k (by omega)
    push_cast at e1 e2 ⊢
    rw [e1, e2]
    exact hper k hk1 hk2
  · rw [hsp] at hj
    have hlt : (span S / D) * D ≤ span S := Nat.div_mul_le_self _ _
    have hj1 : (j + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hj
    obtain ⟨s1, s2⟩ := hsing j hj
    rw [isSingletonAt_iff_height] at s1 s2 ⊢
    rw [isSingletonAt_iff_height]
    have e1 : v + j * D < span S := by nlinarith
    have e2 : (j + 1) * D - 1 < span S := by
      have : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
      omega
    exact ⟨by rw [hH _ e1]; exact s1, by rw [hH _ e2]; exact s2⟩

theorem height_translate_at {S : Diagram} (hS : IsConnectedSkew S) (t : ℤ × ℤ) {n : ℕ}
    (hn : n < span S) :
    SkewGluing.height (SkewGluing.translate t S) (minContent (SkewGluing.translate t S) + n) =
      SkewGluing.height S (minContent S + n) := by
  rw [minContent_translate hS.2.1, show minContent S + content t + n = (minContent S + n) +
    content t by ring]
  exact height_translate_eq S t (mem_contents_of_lt hS hn)

theorem HasPHeights.translate_of {S : Diagram} {D v : ℕ} (h : HasPHeights S D v) (t : ℤ × ℤ) :
    HasPHeights (SkewGluing.translate t S) D v :=
  h.of_heights (isConnectedSkew_translate t h.1) (span_translate t)
    (fun _ hn => height_translate_at h.1 t hn)

/-- **Restoring units** (`lem:coincident-width`): `𝒫` passes from the core to the diagram. -/
theorem hasPHeights_of_core {S : Diagram} (hS : IsConnectedSkew S) {D v : ℕ}
    (h : HasPHeights (coreDiagram S) D v) : HasPHeights S D v :=
  h.of_heights hS (span_coreDiagram hS).symm (fun n hn => by
    rw [span_coreDiagram hS] at hn
    exact (height_coreDiagram hS hn).symm)

/-- A connected ribbon has `𝒫(1, 0)`: every diagonal is a singleton. -/
theorem hasPHeights_ribbon {S : Diagram} (hS : IsConnectedSkew S) (hI : interior S = ∅) :
    HasPHeights S 1 0 := by
  have hsp := span_eq_of_isConnectedSkew hS
  have h1 : ∀ n : ℕ, n < span S → SkewGluing.height S (minContent S + n) = 1 := by
    intro n hn
    have := diag_singleton_of_ribbon' hS hI (k := minContent S + n) (by omega) (by omega)
    unfold SkewGluing.height; omega
  refine ⟨hS, one_pos, by simp, fun k _ hk2 => ?_, fun j hj => ?_⟩
  · simp only [Nat.div_one, mul_one] at hk2
    rw [h1 _ (by omega), h1 _ (by omega)]
  · simp only [Nat.div_one] at hj
    rw [isSingletonAt_iff_height, isSingletonAt_iff_height]
    simp only [mul_one, zero_add, Nat.add_sub_cancel]
    exact ⟨h1 j hj, h1 j hj⟩

/-- The height of `𝒫(D, v)` repeats from every index `j ≥ v` in range, the index `v` included
(both `v` and `v + D` are singletons). -/
theorem HasPHeights.period_from {S : Diagram} {D v : ℕ} (h : HasPHeights S D v) {j : ℕ}
    (hj : v ≤ j) (hjL : j + D < (span S / D) * D) :
    SkewGluing.height S (minContent S + ((j + D : ℕ) : ℤ)) =
      SkewGluing.height S (minContent S + (j : ℤ)) := by
  obtain ⟨-, hvD, -, hper, hsing⟩ := h
  rcases Nat.eq_or_lt_of_le hj with rfl | hj'
  · have hL2 : 1 < span S / D := by
      by_contra hc
      have : span S / D ≤ 1 := by omega
      have : (span S / D) * D ≤ D := by nlinarith
      omega
    have s0 := (hsing 0 (by omega)).1
    have s1 := (hsing 1 hL2).1
    simp only [zero_mul, add_zero, one_mul] at s0 s1
    rw [isSingletonAt_iff_height.mp s0, isSingletonAt_iff_height.mp s1]
  · exact hper j hj' hjL

theorem height_antitranspose_at {S : Diagram} (hS : IsConnectedSkew S) {n : ℕ} (hn : n < span S) :
    SkewGluing.height (antitranspose S) (minContent (antitranspose S) + n) =
      SkewGluing.height S (minContent S + n) := by
  have hm : minContent (antitranspose S) = minContent S := by
    unfold minContent; rw [contents_antitranspose]
  have hk := mem_contents_of_lt hS hn
  unfold SkewGluing.height
  rw [hm, diagLo_antitranspose hk, diagHi_antitranspose hk]
  ring

theorem height_rotate_at {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} :
    SkewGluing.height (rotate S) (minContent (rotate S) + k) =
      SkewGluing.height S (minContent S + ((span S : ℤ) - 1 - k)) := by
  have hsp := span_eq_of_isConnectedSkew hS
  unfold SkewGluing.height
  rw [minContent_rotate hS.2.1]
  have e : -maxContent S + k = -(minContent S + ((span S : ℤ) - 1 - k)) := by omega
  rw [e, diagLo_rotate, diagHi_rotate, neg_neg]
  ring

theorem HasPHeights.antitranspose_of {S : Diagram} {D v : ℕ} (h : HasPHeights S D v) :
    HasPHeights (antitranspose S) D v :=
  h.of_heights (isConnectedSkew_antitranspose h.1) span_antitranspose
    (fun _ hn => height_antitranspose_at h.1 hn)

theorem HasPHeights.rotate_of {S : Diagram} {D v : ℕ} (h : HasPHeights S D v) :
    HasPHeights (rotate S) D v := by
  have hS := h.1
  have hP := h
  obtain ⟨-, hvD, hN, -, hsing⟩ := h
  have hspan : span (rotate S) = span S := span_rotate
  have hD : 0 < D := by omega
  set L := span S / D with hL
  refine ⟨isConnectedSkew_rotate hS, hvD, by rw [hspan]; exact hN, fun k hk1 hk2 => ?_,
    fun j hj => ?_⟩
  · rw [hspan] at hk2
    have hdL : span S / D * D = L * D := rfl
    have hNL : span S = L * D + v := hN
    rw [height_rotate_at hS, height_rotate_at hS]
    have := hP.period_from (j := L * D + v - 1 - k - D) (by omega) (by omega)
    have e1 : ((L * D + v - 1 - k - D + D : ℕ) : ℤ) = (span S : ℤ) - 1 - k := by
      have : L * D + v - 1 - k - D + D = span S - 1 - k := by omega
      rw [this]; omega
    have e2 : ((L * D + v - 1 - k - D : ℕ) : ℤ) = (span S : ℤ) - 1 - ((k + D : ℕ) : ℤ) := by
      push_cast; omega
    rw [e1, e2] at this
    exact this.symm
  · rw [hspan] at hj
    have hLD : L * D ≤ span S := by omega
    have hjD : (j + 1) * D ≤ L * D := Nat.mul_le_mul_right _ hj
    have hpos : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
    have hj' : L - 1 - j < L := by omega
    obtain ⟨s1, s2⟩ := hsing (L - 1 - j) hj'
    have hlt1 : ((v + j * D : ℕ) : ℤ) < span S := by push_cast; nlinarith
    have hlt2 : ((((j + 1) * D - 1 : ℕ)) : ℤ) < span S := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ (j + 1) * D)]; nlinarith
    constructor
    · rw [isSingletonAt_rotate hS hlt1]
      have : (span S : ℤ) - 1 - ((v + j * D : ℕ) : ℤ) = (((L - 1 - j + 1) * D - 1 : ℕ) : ℤ) := by
        have : (L - 1 - j + 1) * D = L * D - j * D := by
          rw [show L - 1 - j + 1 = L - j by omega, Nat.sub_mul]
        rw [this, Nat.cast_sub (by omega)]
        push_cast [Nat.cast_sub (by nlinarith : j * D ≤ L * D)]
        omega
      rw [this]; exact s2
    · rw [isSingletonAt_rotate hS hlt2]
      have : (span S : ℤ) - 1 - (((j + 1) * D - 1 : ℕ) : ℤ) = ((v + (L - 1 - j) * D : ℕ) : ℤ) := by
        have : (L - 1 - j) * D = L * D - (j + 1) * D := by
          rw [show L - 1 - j = L - (j + 1) by omega, Nat.sub_mul]
        rw [this]
        push_cast [Nat.cast_sub (by omega : 1 ≤ (j + 1) * D), Nat.cast_sub hjD]
        omega
      rw [this]; exact s1

/-- **Grouping** (`lem:propagation`, last clause, for heights): `𝒫(D, v)` gives `𝒫(h D, v)`. -/
theorem HasPHeights.group {S : Diagram} {D v h : ℕ} (hP : HasPHeights S D v) (hh : 0 < h)
    (hspan : span S % (h * D) = v) : HasPHeights S (h * D) v := by
  have hP' := hP
  obtain ⟨hS, hvD, hN, -, hsing⟩ := hP
  have hD : 0 < D := by omega
  have hhD : 0 < h * D := Nat.mul_pos hh hD
  set L := span S / D with hL
  set L' := span S / (h * D) with hL'
  have hN' : span S = L' * (h * D) + v := by
    have := Nat.div_add_mod (span S) (h * D); rw [hspan] at this; rw [hL']; linarith
  have hLL : L = L' * h := by
    have e : span S = (L' * h) * D + v := by rw [hN']; ring
    rw [hL, e, Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hvD, zero_add]
  have hvhD : v < h * D := by nlinarith
  refine ⟨hS, hvhD, hN', fun k hk1 hk2 => ?_, fun j hj => ?_⟩
  · -- iterate the period `D` `h` times
    have key : ∀ i : ℕ, i ≤ h → SkewGluing.height S (minContent S + ((k + i * D : ℕ) : ℤ)) =
        SkewGluing.height S (minContent S + (k : ℤ)) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← ih (by omega)]
        have e : k + (i + 1) * D = (k + i * D) + D := by ring
        rw [e]
        refine hP'.period_from (by omega) ?_
        have : (i + 1) * D ≤ h * D := Nat.mul_le_mul_right _ hi
        rw [← hL, hLL]
        have : k + h * D < L' * (h * D) := hk2
        nlinarith
    have := key h le_rfl
    rw [show k + h * D = k + h * D from rfl] at this
    exact this
  · have hjh : (j + 1) * h ≤ L := by rw [hLL]; nlinarith
    obtain ⟨s1, -⟩ := hsing (j * h) (by nlinarith)
    obtain ⟨-, s2⟩ := hsing ((j + 1) * h - 1) (by
      have : 0 < (j + 1) * h := Nat.mul_pos (by omega) hh
      omega)
    refine ⟨?_, ?_⟩
    · rw [show v + j * (h * D) = v + j * h * D by ring]; exact s1
    · have : 0 < (j + 1) * h := Nat.mul_pos (by omega) hh
      rw [show (j + 1) * (h * D) = ((j + 1) * h - 1 + 1) * D by
        rw [Nat.sub_add_cancel (by omega)]; ring]
      exact s2

/-- **The height clause of `lem:coincident-width`.**  A chain of zero-offset ordinary factors over a
ribbon has `𝒫` at the product of its periods and the digit sum of its widths. -/
theorem hasPHeights_of_chain {S : Diagram} {D v : ℕ} (h : ZeroOffsetChain S D v) :
    HasPHeights S D v := by
  induction h with
  | ribbon hS hI => exact hasPHeights_ribbon hS hI
  | step ω t _ hω hf hz ih => exact (hasP_propagation hω hf hz ih).translate_of t
  | rotate _ ih => exact ih.rotate_of
  | antitranspose _ ih => exact ih.antitranspose_of

/-- `𝒫(g, v)` for a diagram of span `L g + v` whose core is a zero-offset chain of period
product `D₀ ∣ g`: the chain gives `𝒫(D₀, v)`, and grouping gives `𝒫(g, v)`. -/
theorem hasPHeights_of_core_chain {S : Diagram} (hS : IsConnectedSkew S) {D₀ g v L : ℕ}
    (h : ZeroOffsetChain (coreDiagram S) D₀ v) (hdvd : D₀ ∣ g) (hg : 0 < g) (hvg : v < g)
    (hspan : span S = L * g + v) : HasPHeights S g v := by
  obtain ⟨e, rfl⟩ := hdvd
  have hP := hasPHeights_of_core hS (hasPHeights_of_chain h)
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hg)
  rw [show D₀ * e = e * D₀ from Nat.mul_comm _ _] at hspan ⊢
  refine hP.group he ?_
  rw [hspan, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hvg)]

end SkewRibbonPeriod
