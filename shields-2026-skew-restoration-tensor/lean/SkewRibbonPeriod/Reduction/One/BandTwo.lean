-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/BandTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/BandTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/BandTwo.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# Height at least two on the internal marked bands of a zero-offset composite

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "On the wide side strengthen the zero-offset height
induction in `lem:coincident-width` by requiring height at least two on internal marked bands ...
Under a lower `(d, v₀)` factor, private positions in the new marked band read an outer marked
height at least two and add a native height at least one minus one; marked positions read `Ω` plus
a positive outer height."

`BandTwo S D v` says every position `i D + a`, `a < v`, of an internal band `1 ≤ i < span S / D`
has height at least two.  `bandTwo_compose` propagates it through a zero-offset ordinary factor.
The native height `hi - lo + 1` is at least two on the marked residues `s ≤ a < w`
(`hi_sub_lo_marked`): the diagonal carries a cell of the lower copy and a middle cell.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- Height at least two on every position of every internal band of `𝒫(D, v)`. -/
def BandTwo (S : Diagram) (D v : ℕ) : Prop :=
  ∀ i a : ℕ, 1 ≤ i → i < span S / D → a < v →
    2 ≤ SkewGluing.height S (minContent S + ((i * D + a : ℕ) : ℤ))

/-- The native height on a marked residue at or above the first phase is at least two. -/
theorem hi_sub_lo_marked {ω : MarkedInner} (hl : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) {a : ℤ} (hs : s ≤ a) (hw : a ≤ ω.widthZ - 1) :
    ω.lo a + 1 ≤ ω.hi a := by
  have hq := hl.width_lt_period
  have hs1 : 1 ≤ s := hph.1
  have ht0 : 0 ≤ t := hph.2.2.1
  have hmid : minContent ω.E + a ∈ contents ω.middle := by
    rw [hl.contents_middle hph, Finset.mem_Icc]; omega
  obtain ⟨r, hr⟩ := mem_contents_iff.mp hmid
  have hcell : (r, r + (minContent ω.E + a)) = ω.cell a r := by
    simp only [cell]
  obtain ⟨r', hr'⟩ := hl.exists_W (a := a) (by omega) hw
  rw [hcell] at hr
  have h1 := (hl.mem_middle_lt (by omega)).mp hr
  have h2 := (hl.mem_E).mp h1.1
  have h3 := (hl.mem_W).mp hr'
  have hne : r ≠ r' := by
    rintro rfl; exact h1.2 hr'
  omega

theorem one_le_height_at {S : Diagram} (hS : IsConnectedSkew S) {n : ℕ} (hn : n < span S) :
    1 ≤ SkewGluing.height S (minContent S + (n : ℤ)) := by
  have := diagLo_le_diagHi (mem_contents_of_lt hS hn)
  unfold SkewGluing.height; omega

set_option maxHeartbeats 1600000 in
/-- **`BandTwo` through a zero-offset ordinary factor.** -/
theorem bandTwo_compose {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    (hz : ZeroOffsetOrd ω) {A : Diagram} {D₁ v₁ : ℕ} (hA : HasPHeights A D₁ v₁)
    (hB : BandTwo A D₁ v₁) :
    BandTwo (ω.compose A) (ω.period.toNat * D₁) (ω.period.toNat * v₁ + ω.width) := by
  have hAc := hA.1
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hdpos : 0 < ω.period.toNat := by omega
  have hP := hasP_propagation hω hf hz hA
  have hSc := hP.1
  have hspan : span (ω.compose A) = ω.period.toNat * span A + ω.width := by
    have := span_compose hAc hω
    have : ((span (ω.compose A) : ℕ) : ℤ) = ((ω.period.toNat * span A + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hd, this]; ring
    exact_mod_cast this
  have hwq := hω.2.2.1.2
  have hwq' : ω.width < ω.period.toNat := by
    have : (ω.width : ℤ) < ω.period.toNat := by rw [hd]; exact hwq
    exact_mod_cast this
  obtain ⟨-, hvD, hN, -, -⟩ := hA
  have hD₁ : 0 < D₁ := by omega
  set d := ω.period.toNat with hddef
  set L := span A / D₁ with hL
  have hdD : 0 < d * D₁ := Nat.mul_pos hdpos hD₁
  have hlt : d * v₁ + ω.width < d * D₁ := by nlinarith
  have hdiv : span (ω.compose A) / (d * D₁) = L := by
    have e : span (ω.compose A) = L * (d * D₁) + (d * v₁ + ω.width) := by
      rw [hspan]; nlinarith [hN]
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hdD, Nat.div_eq_of_lt hlt, zero_add]
  intro i a' hi1 hiL ha'
  rw [hdiv] at hiL
  have hda : 0 < d := hdpos
  set a₀ := a' / d with ha₀
  set r := a' % d with hr
  have hrd : r < d := Nat.mod_lt _ hda
  have hdecomp : a' = d * a₀ + r := (Nat.div_add_mod a' d).symm
  have ha₀v : a₀ ≤ v₁ := by
    by_contra hc
    have : d * (v₁ + 1) ≤ d * a₀ := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hcase : a₀ < v₁ ∨ (a₀ = v₁ ∧ r < ω.width) := by
    rcases Nat.lt_or_ge a₀ v₁ with h | h
    · exact Or.inl h
    · have : a₀ = v₁ := le_antisymm ha₀v h
      refine Or.inr ⟨this, ?_⟩
      rw [this] at hdecomp; omega
  obtain ⟨j, hj⟩ : ∃ j, j = i * D₁ + a₀ := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by
    have : 1 ≤ i * D₁ := Nat.mul_pos hi1 hD₁
    rw [hj]; exact le_trans this (Nat.le_add_right _ _)
  have hjA : j < span A := by
    have : i * D₁ + D₁ ≤ L * D₁ := by nlinarith
    omega
  have hpos : i * (d * D₁) + a' = d * j + r := by rw [hj, hdecomp]; ring
  rw [hpos]
  have hcast : (((d * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r := by
    push_cast; rw [hddef, hd]; ring
  have hHj : 1 ≤ SkewGluing.height A (minContent A + (j : ℤ)) := one_le_height_at hAc hjA
  have hHj2 : a₀ < v₁ → 2 ≤ SkewGluing.height A (minContent A + (j : ℤ)) :=
    fun h => by rw [hj]; exact hB i a₀ hi1 hiL h
  have hHj1 : 1 ≤ SkewGluing.height A (minContent A + ((j - 1 : ℕ) : ℤ)) :=
    one_le_height_at hAc (by omega)
  have hrp : (r : ℤ) < ω.period := by rw [← hd]; exact_mod_cast hrd
  by_cases hW : ω.W = ∅
  · have he : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hwz : ω.width = 0 := by simp [width, span, contents, hW]
    have h0 : a₀ < v₁ := by
      rcases hcase with h | ⟨-, h⟩
      · exact h
      · omega
    rw [hcast, height_compose_empty he hAc (by omega) hrp
      (by omega) (by exact_mod_cast hjA)]
    have := he.lo_le_hi (a := r) (by omega) (by omega)
    have := hHj2 h0
    omega
  · have hl : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨hmix, s, hph⟩ := hz.resolve_left hW
    have hwz : ω.widthZ = (ω.width : ℤ) := rfl
    rw [hcast, height_compose_coin hl hmix hph hAc (by omega) hrp (by omega)
      (by exact_mod_cast hjA) (fun _ => by exact_mod_cast hj1)]
    have hlh := hl.lo_le_hi (a := r) (by omega) (by have := hl.width_pos; omega)
    have e1 : minContent A + (j : ℤ) - 1 = minContent A + ((j - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hj1]; ring
    rw [e1]
    split_ifs with hc
    · omega
    · rcases hcase with h | ⟨-, h⟩
      · have := hHj2 h
        omega
      · have hs : s ≤ (r : ℤ) := by
          by_contra hc2; exact hc ⟨by rw [hwz]; exact_mod_cast h, by omega⟩
        have := hi_sub_lo_marked hl hph hs (by omega)
        omega

end SkewRibbonPeriod
