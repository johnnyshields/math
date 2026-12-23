-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamWords.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.GenericWordsA
import SkewRibbonPeriod.CoreClass.HeightProfile
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Reduction.HeightCompose
import SkewRibbonPeriod.Response.Producers.Connectedness
import SkewClassInflation.InflateBridge
import SkewGluing.Aligned.CaseD.Empty

/-!
# Words, labels and grid heights of an empty composite

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`): the full flag law of an empty chart, read through the boundary words, and the band
structure used in the proof of `lem:empty-seams`.

* `wordA_compose_empty_off`, `wordA_compose_empty_join`: the words of `D ∘_∅ E` at a position off
  the multiples of `p` are those of `E` at the residue; at `j p` they are those of `D` at `j`.
* `mem_xi_iff_word`, `mem_zeta_iff_word`: the beta lists of a connected diagram of span `N` are
  `{N}` together with the positions of the upper word, and `{0}` together with the positions of
  the lower word.
* `GridFlat S g`: `g` divides the span, and on every band `[b g, b g + g)` the height never drops
  below its value at `b g` and returns to it at `b g + g - 1`.  `gridFlat_compose` gives it for an
  empty composite whose inner has `𝒫(g, 0)`, whatever the outer.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem period_toNat_pos_of_empty (h : ω.IsLegalEmpty) : 0 < ω.period.toNat := by
  have := h.period_pos; omega

/-- **The flag law off the joining steps.** -/
theorem wordA_compose_empty_off (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {x : ℕ}
    (h1 : 1 ≤ x) (h2 : x < span (ω.compose D)) (h0 : x % ω.period.toNat ≠ 0) :
    wordA (ω.compose D) x = wordA ω.E (x % ω.period.toNat : ℕ) := by
  obtain ⟨pA, -⟩ := h.periodExcept hD
  have hp0 := period_toNat_pos_of_empty h
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ ({0} : Finset ℤ) := by
    rw [Finset.mem_singleton]; exact_mod_cast h0
  rw [(reduce_period pA hp0 x h1 h2 hS).1 h0]
  have hm := Nat.mod_lt x hp0
  have hpc := h.1.period_toNat_cast
  exact h.1.wordA_compose_first hD (by have := Nat.pos_of_ne_zero h0; omega) (by omega)

theorem wordB_compose_empty_off (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {x : ℕ}
    (h1 : 1 ≤ x) (h2 : x < span (ω.compose D)) (h0 : x % ω.period.toNat ≠ 0) :
    wordB (ω.compose D) x = wordB ω.E (x % ω.period.toNat : ℕ) := by
  obtain ⟨-, pB⟩ := h.periodExcept hD
  have hp0 := period_toNat_pos_of_empty h
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ ({0} : Finset ℤ) := by
    rw [Finset.mem_singleton]; exact_mod_cast h0
  rw [(reduce_period pB hp0 x h1 h2 hS).1 h0]
  have hm := Nat.mod_lt x hp0
  have hpc := h.1.period_toNat_cast
  exact h.1.wordB_compose_first hD (by have := Nat.pos_of_ne_zero h0; omega) (by omega)

/-- **The flag law at the joining steps.** -/
theorem word_compose_empty_join (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < span D) :
    wordA (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = wordA D j ∧
      wordB (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = wordB D j := by
  have hpc := h.1.period_toNat_cast
  have e : ((j * ω.period.toNat : ℕ) : ℤ) = (j : ℤ) * ω.period := by push_cast; rw [hpc]
  rw [e]
  exact h.joining hD (by exact_mod_cast hj1) (by exact_mod_cast hj2)

theorem span_compose_empty (h : ω.IsLegalEmpty) (hD : IsConnectedSkew D) :
    span (ω.compose D) = span D * ω.period.toNat := by
  have h1 := h.span_compose_eq hD
  rw [← span_eq_of_isConnectedSkew hD] at h1
  have hpc := h.1.period_toNat_cast
  have : (span (ω.compose D) : ℤ) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
    rw [h1]; push_cast; rw [hpc]
  exact_mod_cast this

/-! ### The beta lists through the words -/

theorem wordB_cells_eq {n : ℕ} (P : Profile n) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < P.xi 0) :
    wordB P.cells k = if ∃ i, P.xi i = k then 1 else 0 := by
  have e := SkewClassInflation.Profile.bitB_profileCells (SkewClassInflation.ofGluingProfile P)
    h1 h2
  have hm := SkewClassInflation.Profile.minContent_profileCells
    (SkewClassInflation.ofGluingProfile P)
  unfold wordB
  change bitB (SkewClassInflation.profileCells (SkewClassInflation.ofGluingProfile P))
    (minContent (SkewClassInflation.profileCells (SkewClassInflation.ofGluingProfile P)) + k) = _
  rw [hm, zero_add, e]
  rfl

theorem wordA_cells_eq {n : ℕ} (P : Profile n) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < P.xi 0) :
    wordA P.cells k = if ∃ i, P.zeta i = k then 1 else 0 := by
  have e := SkewClassInflation.Profile.bitA_profileCells (SkewClassInflation.ofGluingProfile P)
    h1 h2
  have hm := SkewClassInflation.Profile.minContent_profileCells
    (SkewClassInflation.ofGluingProfile P)
  unfold wordA
  change bitA (SkewClassInflation.profileCells (SkewClassInflation.ofGluingProfile P))
    (minContent (SkewClassInflation.profileCells (SkewClassInflation.ofGluingProfile P)) + k) = _
  rw [hm, zero_add, e]
  rfl

theorem span_eq_xi_zero {S : Diagram} (hS : IsConnectedSkew S) :
    (span S : ℤ) = (cellProfile S).2.xi 0 := by
  obtain ⟨v, hv⟩ := hS.exists_translate_cells
  have e : span S = span (SkewGluing.translate v (cellProfile S).2.cells) := by rw [← hv]
  rw [e, span_translate]
  exact Profile.span_cells _

theorem word_eq_cells {S : Diagram} (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < span S) :
    wordA S k = wordA (cellProfile S).2.cells k ∧ wordB S k = wordB (cellProfile S).2.cells k := by
  obtain ⟨v, hv⟩ := hS.exists_translate_cells
  have hc : IsConnectedSkew (cellProfile S).2.cells := (cellProfile S).2.isConnectedSkew_cells
  have ef : ∀ {α : Type} (f : Diagram → α),
      f S = f (SkewGluing.translate v (cellProfile S).2.cells) :=
    fun f => by rw [← hv]
  have hsp : span (cellProfile S).2.cells = span S := by
    rw [ef span, span_translate]
  rw [ef (fun T => wordA T k), ef (fun T => wordB T k)]
  exact ⟨wordA_translate hc v h1 (by rw [hsp]; exact h2),
    wordB_translate hc v h1 (by rw [hsp]; exact h2)⟩

/-- **The row labels through the upper word.** -/
theorem mem_xi_iff_word {S : Diagram} (hS : IsConnectedSkew S) (x : ℤ) :
    x ∈ Finset.univ.image (cellProfile S).2.xi ↔
      x = span S ∨ (1 ≤ x ∧ x < span S ∧ wordB S x = 1) := by
  set P := (cellProfile S).2
  have hN := span_eq_xi_zero hS
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h0 : i = 0
    · left; rw [h0, hN]
    · right
      have hlt : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr h0)
      have hpos := P.xi_pos i
      refine ⟨hpos, by rw [hN]; exact hlt, ?_⟩
      rw [(word_eq_cells hS hpos (by rw [hN]; exact hlt)).2, wordB_cells_eq P hpos hlt]
      exact if_pos ⟨i, rfl⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨0, hN.symm⟩
    · rw [(word_eq_cells hS h1 h2).2, wordB_cells_eq P h1 (by rw [← hN]; exact h2)] at h3
      by_contra hc
      rw [if_neg hc] at h3
      exact absurd h3 (by norm_num)

/-- **The column labels through the lower word.** -/
theorem mem_zeta_iff_word {S : Diagram} (hS : IsConnectedSkew S) (y : ℤ) :
    y ∈ Finset.univ.image (cellProfile S).2.zeta ↔
      y = 0 ∨ (1 ≤ y ∧ y < span S ∧ wordA S y = 1) := by
  set P := (cellProfile S).2
  have hN := span_eq_xi_zero hS
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h0 : P.zeta i = 0
    · left; exact h0
    · right
      have hnn := P.zeta_nonneg i
      have hlt : P.zeta i < P.xi 0 := by
        have := P.xi_sub_zeta i; have := P.r_pos i
        have := P.xi_strictAnti.antitone (Fin.zero_le i)
        omega
      refine ⟨by omega, by rw [hN]; exact hlt, ?_⟩
      rw [(word_eq_cells hS (by omega) (by rw [hN]; exact hlt)).1,
        wordA_cells_eq P (by omega) hlt]
      exact if_pos ⟨i, rfl⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨Fin.last _, P.zeta_last⟩
    · rw [(word_eq_cells hS h1 h2).1, wordA_cells_eq P h1 (by rw [← hN]; exact h2)] at h3
      by_contra hc
      rw [if_neg hc] at h3
      exact absurd h3 (by norm_num)

/-- **The label height is the diagram height.** -/
theorem height_eq_labels {S : Diagram} (hS : IsConnectedSkew S) {k : ℕ} (hk : k < span S) :
    SkewGluing.height S (minContent S + k) =
      height (Finset.univ.image (cellProfile S).2.xi) (Finset.univ.image (cellProfile S).2.zeta)
        k := by
  obtain ⟨v, hv⟩ := hS.exists_translate_cells
  have hc : IsConnectedSkew (cellProfile S).2.cells := (cellProfile S).2.isConnectedSkew_cells
  have ef : ∀ {α : Type} (f : Diagram → α),
      f S = f (SkewGluing.translate v (cellProfile S).2.cells) :=
    fun f => by rw [← hv]
  have hsp : span (cellProfile S).2.cells = span S := by
    rw [ef span, span_translate]
  have hN := span_eq_xi_zero hS
  have h1 := height_translate_at hc v (n := k) (by rw [hsp]; exact hk)
  rw [ef (fun T => SkewGluing.height T (minContent T + k)), h1]
  have hm : minContent (cellProfile S).2.cells = 0 :=
    SkewClassInflation.Profile.minContent_profileCells (SkewClassInflation.ofGluingProfile _)
  rw [hm, zero_add]
  exact height_cells _ (by omega) (by rw [← hN]; exact_mod_cast hk)

/-! ### Flat bands -/

/-- **Flat bands.**  `g` divides the span, and on every band `[b g, b g + g)` the height never
drops below its value at `b g` and returns to it at `b g + g - 1`. -/
def GridFlat (S : Diagram) (g : ℕ) : Prop :=
  0 < g ∧ g ∣ span S ∧ ∀ b t : ℕ, b * g ≤ t → t < b * g + g → t < span S →
    SkewGluing.height S (minContent S + (b * g : ℕ)) ≤ SkewGluing.height S (minContent S + t) ∧
    SkewGluing.height S (minContent S + (b * g + g - 1 : ℕ)) =
      SkewGluing.height S (minContent S + (b * g : ℕ))

theorem GridFlat.translate {S : Diagram} {g : ℕ} (hS : IsConnectedSkew S) (h : GridFlat S g)
    (t : ℤ × ℤ) : GridFlat (SkewGluing.translate t S) g := by
  obtain ⟨hg, hd, hb⟩ := h
  refine ⟨hg, by rw [span_translate]; exact hd, fun b x h1 h2 h3 => ?_⟩
  rw [span_translate] at h3
  have hspan : b * g + g ≤ span S := by
    obtain ⟨m, hm⟩ := hd
    have : b < m := by
      by_contra hc
      have : m * g ≤ b * g := Nat.mul_le_mul_right _ (by omega)
      rw [hm] at h3; nlinarith
    rw [hm]; nlinarith
  rw [height_translate_at hS t (by omega), height_translate_at hS t h3,
    height_translate_at hS t (by omega)]
  exact hb b x h1 h2 h3

theorem height_compose_empty' (he : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {j a : ℕ}
    (ha : a < ω.period.toNat) (hj : j < span D) :
    SkewGluing.height (ω.compose D) (minContent (ω.compose D) + ((j * ω.period.toNat + a : ℕ)))
      = SkewGluing.height ω.E (minContent ω.E + a) - 1 +
          SkewGluing.height D (minContent D + j) := by
  have hpc := he.1.period_toNat_cast
  have e : (((j * ω.period.toNat + a : ℕ)) : ℤ) = (j : ℤ) * ω.period + a := by
    push_cast; rw [hpc]
  rw [e, height_compose_empty he hD (by omega) (by omega) (by omega) (by exact_mod_cast hj)]
  unfold SkewGluing.height MarkedInner.hi MarkedInner.lo
  ring

theorem IsSingletonAt.height_eq {S : Diagram} {k : ℤ} (h : IsSingletonAt S k) :
    SkewGluing.height S (minContent S + k) = 1 := by
  unfold IsSingletonAt at h; unfold SkewGluing.height; omega

/-- **Flat bands of an empty composite.**  If the inner has `𝒫(g, 0)`, every outer gives flat
bands. -/
theorem gridFlat_compose (he : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {g : ℕ} (hg : 0 < g)
    (hP : HasPHeights ω.E g 0) (hgp : g ∣ ω.period.toNat) : GridFlat (ω.compose D) g := by
  have hp0 := period_toNat_pos_of_empty he
  have hE : IsConnectedSkew ω.E := he.1.1.1
  have hspE : span ω.E = ω.period.toNat := by
    have := he.1.1.span_eq
    have hw := he.width_zero
    have hpc := he.1.period_toNat_cast
    unfold MarkedInner.widthZ at hw
    have : (span ω.E : ℤ) = ω.period.toNat := by rw [hpc]; omega
    exact_mod_cast this
  have hN := span_compose_empty he hD
  obtain ⟨e, he'⟩ := hgp
  refine ⟨hg, ⟨span D * e, by rw [hN, he']; ring⟩, fun b t h1 h2 h3 => ?_⟩
  set p := ω.period.toNat with hpdef
  -- the copy index and the residues
  set j := t / p
  have hjt : t = j * p + t % p := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t p).symm
  have hj : j < span D := by
    rw [hN] at h3
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h3)
  -- the band lies in one copy
  have hbg : b * g = j * p + (b * g - j * p) ∧ b * g - j * p < p ∧
      b * g + g - 1 = j * p + (b * g + g - 1 - j * p) ∧ b * g + g - 1 - j * p < p ∧
      g ∣ b * g - j * p := by
    have hjp : j * p ≤ t := by rw [hjt]; omega
    have hlt : t < j * p + p := by rw [hjt]; have := Nat.mod_lt t hp0; omega
    -- `b g` and `t` lie in the same copy because `g ∣ p`
    have hpg : p = g * e := he'
    have hj' : j * p ≤ b * g := by
      have : j * e ≤ b := by
        by_contra hc
        push Not at hc
        have : (b + 1) * g ≤ j * e * g := Nat.mul_le_mul_right _ hc
        have : j * p = j * e * g := by rw [hpg]; ring
        nlinarith
      have : j * p = j * e * g := by rw [hpg]; ring
      nlinarith
    have hj'' : b * g + g ≤ j * p + p := by
      have hjp' : j * p + p = (j * e + e) * g := by rw [hpg]; ring
      have hb : b < j * e + e := by
        by_contra hc
        push Not at hc
        have : (j * e + e) * g ≤ b * g := Nat.mul_le_mul_right _ hc
        omega
      have : (b + 1) * g ≤ (j * e + e) * g := Nat.mul_le_mul_right _ hb
      nlinarith
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have : b * g - j * p = (b - j * e) * g := by
      rw [Nat.sub_mul, hpg]; ring_nf
    rw [this]; exact dvd_mul_left _ _
  obtain ⟨e1, l1, e2, l2, dv⟩ := hbg
  have ht := height_compose_empty' he hD (Nat.mod_lt t hp0) hj
  rw [← hjt] at ht
  have hb1 := height_compose_empty' he hD l1 hj
  rw [← e1] at hb1
  have hb2 := height_compose_empty' he hD l2 hj
  rw [← e2] at hb2
  rw [ht, hb1, hb2]
  -- inner heights: singletons at the multiples of `g` and one before
  obtain ⟨-, -, hsp, -, hsing⟩ := hP
  obtain ⟨c, hc⟩ := dv
  have hcA : c < span ω.E / g := by
    rw [hspE, he', Nat.mul_div_cancel_left _ hg]
    have : c * g < e * g := by
      have : g * c < g * e := by rw [← hc, ← he']; exact l1
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨s1, s2⟩ := hsing c hcA
  have v1 : SkewGluing.height ω.E (minContent ω.E + ((b * g - j * p : ℕ) : ℤ)) = 1 := by
    have := s1.height_eq; rw [hc]; simpa [Nat.mul_comm] using this
  have v2 : SkewGluing.height ω.E (minContent ω.E + ((b * g + g - 1 - j * p : ℕ) : ℤ)) = 1 := by
    have hcg : b * g - j * p = g * c := hc
    have : b * g + g - 1 - j * p = (c + 1) * g - 1 := by
      have : g * c = c * g := Nat.mul_comm _ _
      rw [Nat.add_mul, one_mul]; omega
    rw [this]; simpa using s2.height_eq
  rw [v1, v2]
  refine ⟨?_, rfl⟩
  have := Response.height_pos_of_mem hE (k := ((t % p : ℕ) : ℤ)) (by positivity)
    (by rw [hspE]; exact_mod_cast Nat.mod_lt t hp0)
  push_cast at this ⊢
  linarith

end SkewRibbonPeriod
