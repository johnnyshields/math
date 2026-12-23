-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamSample.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamSample.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamSample.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamFloor
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewGluing.FoldSupplied.Basics

/-!
# The seam ribbons of an empty composite

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`): "`R_S` is the actual ribbon recording the selected
seams … `R_F = D ∘_∅ A_0`, `|A_0| = A`."

* `exists_samples`: a connected diagram with flat bands has a sample at the multiples of `g`
  (`fromBits` of its words at `g k`), whose heights are those of `S` at `g k`.
* `GridFlat.of_hasPHeights`, `sample_ribbon`: an inner with `𝒫(g, 0)` has flat bands, and its
  sample has every height one, so it is a ribbon `A_0`.
* `samples_compose`: the sample of `D ∘_∅ E` is `D ∘_∅ A_0` when `A_0` samples `E`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {S : Diagram} {g : ℕ}

/-- The height step is the difference of the two words. -/
theorem height_step_words (S : Diagram) (j : ℤ) :
    SkewGluing.height S (minContent S + j) - SkewGluing.height S (minContent S + (j - 1)) =
      wordA S j - wordB S j := by
  unfold SkewGluing.height wordA wordB bitA bitB
  have e : minContent S + j - 1 = minContent S + (j - 1) := by ring
  rw [e]; ring

theorem height_last {S : Diagram} (hS : IsConnectedSkew S) :
    SkewGluing.height S (minContent S + ((span S - 1 : ℕ) : ℤ)) = 1 := by
  have h' := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have hpos : 1 ≤ span S := by have := span_pos hS; omega
  have e : minContent S + ((span S - 1 : ℕ) : ℤ) = maxContent S := by
    push_cast [Nat.cast_sub hpos]; omega
  rw [e]
  have := h'.2.2.2.2 _ (maxContent_mem h'.1)
    (Or.inr (fun hm => by have := le_maxContent hm; omega))
  unfold SkewGluing.height; omega

/-- The sampled words. -/
def sampleA (S : Diagram) (g : ℕ) : ℕ → ℤ := fun k => wordA S ((g * k : ℕ) : ℤ)

def sampleB (S : Diagram) (g : ℕ) : ℕ → ℤ := fun k => wordB S ((g * k : ℕ) : ℤ)

theorem heightWord_sample (hS : IsConnectedSkew S) (hF : GridFlat S g) {k : ℕ}
    (hk : g * k < span S) :
    heightWord (sampleA S g) (sampleB S g) k =
      SkewGluing.height S (minContent S + ((g * k : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    have := Response.height_zero hS
    simp only [Int.add_zero] at this
    simp [heightWord, this]
  | succ k ih =>
    have hk' : g * k < span S := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hk
    rw [heightWord_succ, ih hk']
    have hg := hF.1
    have hflat := (hF.2.2 k (k * g + g - 1) (by omega) (by omega) (by
      have : g * (k + 1) = k * g + g := by ring
      omega)).2
    have hstep := height_step_words S ((g * (k + 1) : ℕ) : ℤ)
    have e1 : ((g * (k + 1) : ℕ) : ℤ) - 1 = ((k * g + g - 1 : ℕ) : ℤ) := by
      have : 1 ≤ k * g + g := by nlinarith
      push_cast [Nat.cast_sub this]; ring
    have e2 : ((k * g : ℕ) : ℤ) = ((g * k : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at hstep
    rw [e2] at hflat
    unfold sampleA sampleB
    linarith

theorem isBitData_sample (hS : IsConnectedSkew S) (hF : GridFlat S g) :
    IsBitData (span S / g) (sampleA S g) (sampleB S g) := by
  obtain ⟨hg, ⟨m, hm⟩, -⟩ := id hF
  have hM : span S / g = m := by rw [hm, Nat.mul_div_cancel_left _ hg]
  have hpos : 1 ≤ span S := by have := span_pos hS; omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  have hbits := isBitData_of_isConnectedSkew hS
  rw [hM]
  refine ⟨hm1, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
  · have := hbits.2.1 (g * k) (by nlinarith) (by rw [hm]; exact Nat.mul_lt_mul_of_pos_left h2 hg)
    exact this
  · rw [heightWord_sample hS hF (by rw [hm]; exact Nat.mul_lt_mul_of_pos_left hk hg)]
    exact Response.height_pos_of_mem hS (by positivity)
      (by rw [hm]; exact_mod_cast Nat.mul_lt_mul_of_pos_left hk hg)
  · rw [heightWord_sample hS hF (by rw [hm]; exact Nat.mul_lt_mul_of_pos_left (by omega) hg)]
    have hgm : g ≤ g * m := by nlinarith
    have hfl := (hF.2.2 (m - 1) ((m - 1) * g + g - 1) (by omega) (by omega) (by
      rw [hm]
      have : (m - 1) * g + g = g * m := by
        rw [Nat.sub_mul, one_mul]; have : g ≤ m * g := by nlinarith
        rw [Nat.mul_comm g m]; omega
      omega)).2
    have e1 : (m - 1) * g + g - 1 = span S - 1 := by
      rw [hm, Nat.sub_mul, one_mul]
      have : g ≤ m * g := by nlinarith
      rw [Nat.mul_comm g m]; omega
    rw [e1, height_last hS, Nat.mul_comm (m - 1) g] at hfl
    exact hfl.symm

/-- The sample of `S` at the multiples of `g`. -/
def sampleOf (S : Diagram) (g : ℕ) : Diagram := fromBits (span S / g) (sampleA S g) (sampleB S g)

theorem samples_sampleOf (hS : IsConnectedSkew S) (hF : GridFlat S g) :
    Samples S (sampleOf S g) g := by
  have hb := isBitData_sample hS hF
  have hsp : span (sampleOf S g) = span S / g := span_fromBits hb
  obtain ⟨hg, ⟨m, hm⟩, -⟩ := hF
  refine ⟨isConnectedSkew_fromBits hb, ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [hsp, hm, Nat.mul_div_cancel_left _ hg]
  · unfold wordA
    unfold sampleOf
    rw [bitA_fromBits hb h1 (by rw [← hsp]; exact h2)]
    rfl
  · unfold wordB
    unfold sampleOf
    rw [bitB_fromBits hb h1 (by rw [← hsp]; exact h2)]
    rfl

theorem height_sampleOf (hS : IsConnectedSkew S) (hF : GridFlat S g) {k : ℕ}
    (hk : k < span (sampleOf S g)) :
    SkewGluing.height (sampleOf S g) (minContent (sampleOf S g) + k) =
      SkewGluing.height S (minContent S + ((g * k : ℕ) : ℤ)) := by
  have hb := isBitData_sample hS hF
  have hsp : span (sampleOf S g) = span S / g := span_fromBits hb
  have hk' : g * k < span S := by
    obtain ⟨hg, ⟨m, hm⟩, -⟩ := hF
    rw [hsp, hm, Nat.mul_div_cancel_left _ hg] at hk
    rw [hm]; exact Nat.mul_lt_mul_of_pos_left hk hg
  rw [hsp] at hk
  rw [← heightWord_sample hS hF hk']
  unfold sampleOf
  rw [minContent_fromBits hb, zero_add]
  unfold SkewGluing.height
  rw [diagLo_fromBits hb hk, diagHi_fromBits hb hk]
  simp only [bitsLo, heightWord, Finset.sum_sub_distrib]
  ring

/-- **An inner with `𝒫(g, 0)` has flat bands.** -/
theorem GridFlat.of_hasPHeights {E : Diagram} (hP : HasPHeights E g 0) (hg : 0 < g) :
    GridFlat E g := by
  obtain ⟨hE, -, hsp, -, hsing⟩ := hP
  have hm : span E = g * (span E / g) := by rw [Nat.mul_comm]; simpa using hsp
  refine ⟨hg, ⟨_, hm⟩, fun b t h1 h2 h3 => ?_⟩
  have hb : b < span E / g := by
    by_contra hc; push Not at hc
    have : g * (span E / g) ≤ g * b := Nat.mul_le_mul_left _ hc
    nlinarith
  obtain ⟨s1, s2⟩ := hsing b hb
  have v1 := s1.height_eq
  have v2 := s2.height_eq
  simp only [zero_add] at v1
  have e2 : (((b + 1) * g - 1 : ℕ) : ℤ) = ((b * g + g - 1 : ℕ) : ℤ) := by
    congr 1; rw [Nat.add_mul, one_mul]
  rw [e2] at v2
  rw [v1, v2]
  refine ⟨Response.height_pos_of_mem hE (by positivity) (by exact_mod_cast h3), rfl⟩

/-- **The sample of an inner with `𝒫(g, 0)` is a ribbon** of `span E / g` cells. -/
theorem sample_ribbon {E : Diagram} (hP : HasPHeights E g 0) (hg : 0 < g) :
    interior (sampleOf E g) = ∅ ∧ span (sampleOf E g) = span E / g := by
  have hE := hP.1
  have hF := GridFlat.of_hasPHeights hP hg
  have hs := samples_sampleOf hE hF
  have hsp : span (sampleOf E g) = span E / g := by
    have := hs.span_eq; rw [this, Nat.mul_div_cancel_left _ hg]
  refine ⟨(interior_eq_empty_iff_card_eq_span hs.conn.1).2 ?_, hsp⟩
  have hc := FoldSupplied.card_eq_sum_heightWord hs.conn
  have hb := isBitData_of_isConnectedSkew hs.conn
  have h1 : ∀ k ∈ Finset.range (span (sampleOf E g)),
      heightWord (fun k : ℕ => wordA (sampleOf E g) k) (fun k : ℕ => wordB (sampleOf E g) k) k
        = 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hw : heightWord (fun k : ℕ => wordA (sampleOf E g) k)
        (fun k : ℕ => wordB (sampleOf E g) k) k =
        SkewGluing.height (sampleOf E g) (minContent (sampleOf E g) + k) := by
      induction k with
      | zero =>
        have := Response.height_zero hs.conn
        simp only [Int.add_zero] at this
        simp [heightWord, this]
      | succ k ih =>
        rw [heightWord_succ, ih (by omega)]
        have := height_step_words (sampleOf E g) ((k + 1 : ℕ) : ℤ)
        have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        rw [e] at this
        linarith
    rw [hw, height_sampleOf hE hF hk]
    obtain ⟨-, -, -, -, hsing⟩ := hP
    have hk' : k < span E / g := by rw [← hsp]; exact hk
    have := (hsing k hk').1.height_eq
    simpa [Nat.mul_comm] using this
  rw [Finset.sum_congr rfl h1] at hc
  simp at hc
  exact_mod_cast hc

end SkewRibbonPeriod
