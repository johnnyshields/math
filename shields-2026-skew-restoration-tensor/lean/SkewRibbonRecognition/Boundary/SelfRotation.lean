-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/SelfRotation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/SelfRotation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/SelfRotation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.PrimitiveCycleChart
import SkewRibbonRecognition.BoundaryApp.EndpointSplice
import SkewRibbonRecognition.Boundary.LiteralMixed
import SkewGluing.Aligned

/-!
# Reflected native words make the full marked inner self-rotational

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" and "The primitive ordinary cycle" (`sec:boundary`, `ge:ordinary-reflection`, second
paragraph; `ge:primitive-cycle`, the chart conclusion).

On a positive ordinary(a) inner `E` of period `r`, width `v` and contacts `s`, `t`, suppose the
completed native words are reflections, `natB z = natC w` whenever `z + w ≡ s + t (mod r)`, and
`s + t = v`.  Then the two boundary words of `E` are reverses of one another,
`A_E(k) = B_E(r + v - k)` (`wordA_reflect`), so `E` is a translate of its rotation, and the full
marked inner is a translate of its rotation (`rotate_equivTranslate_of_reflection`).
`primitive_cycle_rotation` closes `ge:primitive-cycle` with this conclusion.  Type (b) follows by
actual antitransposition (`rotate_equivTranslate_of_anti`).

**Differs from the paper's route.**  The paper matches the two deletions of the marks cell by
cell under `z ↦ a - 1 - z`.  Here the reflection is read on the boundary words of `E`, which
determine `E` up to translation; the fixed-width atlas of an ordinary inner then carries the full
mark (`rotate_equivTranslate_of_diagram`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

variable {ω : MarkedInner}

/-- **Reflected boundary words.**  Native reflection with `s + t = v` makes the column word of `E`
the reverse of its row word: `A_E(k) = B_E(r + v - k)` for `1 ≤ k < r + v`. -/
theorem wordA_reflect (hl : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t)
    (hR : ∀ z w, z < ω.period.toNat → w < ω.period.toNat →
      (z + w) % ω.period.toNat = (s.toNat + t.toNat) % ω.period.toNat →
      natB (fun k : ℕ => wordB ω.E k) s.toNat z = natC (fun k : ℕ => wordA ω.E k) w)
    (hc : s.toNat + t.toNat = ω.width) :
    ∀ k : ℕ, 1 ≤ k → k < ω.period.toNat + ω.width →
      wordA ω.E (k : ℤ) = wordB ω.E ((ω.period.toNat + ω.width - k : ℕ) : ℤ) := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  set r := ω.period.toNat with hr
  set v := ω.width with hv
  set A : ℕ → ℤ := fun k : ℕ => wordA ω.E k with hA
  set B : ℕ → ℤ := fun k : ℕ => wordB ω.E k with hB
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
  have hv1 := hw.v_pos
  have hRv : ∀ z w, z < r → w < r → z + w = v → natB B s.toNat z = natC A w := by
    intro z w hz hw' hzw
    exact hR z w hz hw' (by rw [hzw, hc])
  have hRrv : ∀ z w, z < r → w < r → z + w = r + v → natB B s.toNat z = natC A w := by
    intro z w hz hw' hzw
    refine hR z w hz hw' ?_
    rw [hzw, hc, Nat.add_mod_left]
  intro k hk1 hk2
  change A k = B (r + v - k)
  rcases lt_trichotomy k v with hkv | hkv | hkv
  · -- `1 ≤ k < v`: the second copy of the row word
    set b := v - k with hb
    have e := hw.copyB b (by omega) (by omega)
    have e2 := hRv b k (by omega) (by omega) (by omega)
    rw [show r + v - k = r + b by omega, e]
    unfold natB natC at e2
    simp only [show b ≠ 0 by omega, show k ≠ 0 by omega, ↓reduceIte] at e2
    by_cases hbs : b = s.toNat
    · rw [ite_eq_left hbs] at e2
      rw [ite_eq_left hbs, hbs, hw.capB]; simp only [zero_add]; exact e2.symm
    · rw [ite_eq_right hbs] at e2
      rw [ite_eq_right hbs, add_zero]; exact e2.symm
  · -- `k = v`: both bits vanish
    rw [show r + v - k = r by omega, hw.B_r, hkv]; exact hw.A_v
  · rcases lt_or_ge k r with hkr | hkr
    · -- `v < k < r`: the first period
      have e2 := hRrv (r + v - k) k (by omega) hkr (by omega)
      unfold natB natC at e2
      simp only [show r + v - k ≠ 0 by omega, show r + v - k ≠ s.toNat by omega,
        show k ≠ 0 by omega, ↓reduceIte] at e2
      exact e2.symm
    · rcases Nat.eq_or_lt_of_le hkr with hkr' | hkr'
      · -- `k = r`: the two cap bits
        rw [show r + v - k = v by omega, ← hkr', hw.A_r, hw.B_v]
        by_cases h : 1 ≤ t.toNat
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · -- `r < k < r + v`: the second copy of the column word
        set b := k - r with hb
        have e := hw.copyA b (by omega) (by omega)
        have e2 := hRv (v - b) b (by omega) (by omega) (by omega)
        rw [show k = r + b by omega, e, show r + v - (r + b) = v - b by omega]
        unfold natB natC at e2
        simp only [show v - b ≠ 0 by omega, show b ≠ 0 by omega, ↓reduceIte] at e2
        by_cases hbt : b = t.toNat
        · rw [ite_eq_left (show v - b = s.toNat by omega)] at e2
          rw [ite_eq_left hbt, show v - b = s.toNat by omega, hw.capB]
          linarith
        · rw [ite_eq_right (show v - b ≠ s.toNat by omega)] at e2
          rw [ite_eq_right hbt, sub_zero]; exact e2.symm

/-- **`ge:ordinary-reflection`, the full mark.**  Native reflection with `s + t = v` on a positive
ordinary(a) inner makes the full marked inner a translate of its rotation. -/
theorem rotate_equivTranslate_of_reflection (hl : ω.IsLegalNonempty) (hca : ω.case = .a)
    {s t : ℤ} (hph : ω.IsPhases s t)
    (hR : ∀ z w, z < ω.period.toNat → w < ω.period.toNat →
      (z + w) % ω.period.toNat = (s.toNat + t.toNat) % ω.period.toNat →
      natB (fun k : ℕ => wordB ω.E k) s.toNat z = natC (fun k : ℕ => wordA ω.E k) w)
    (hc : s.toNat + t.toNat = ω.width) : ω.rotate.EquivTranslate ω := by
  have hJ : IsConnectedSkew ω.E := hl.1.1.1
  have hN : span ω.E = ω.period.toNat + ω.width := span_E_nat hl
  have key := wordA_reflect hl hca hph hR hc
  have hcast : ∀ k : ℕ, k ≤ ω.period.toNat + ω.width →
      ((ω.period.toNat + ω.width - k : ℕ) : ℤ) = ((ω.period.toNat + ω.width : ℕ) : ℤ) - k := by
    intro k hk; push_cast [hk]; ring
  have hrc := isConnectedSkew_rotate hJ
  obtain ⟨t', ht'⟩ := eq_translate_of_bits hJ hrc span_rotate.symm
    (fun k hk1 hk => by
      change wordA ω.E k = wordA (SkewGluing.rotate ω.E) k
      rw [wordA_rotate hJ, key k hk1 (by omega), hN, hcast k (by omega)])
    (fun k hk1 hk => by
      change wordB ω.E k = wordB (SkewGluing.rotate ω.E) k
      rw [wordB_rotate hJ, hN]
      have := key (ω.period.toNat + ω.width - k) (by omega) (by omega)
      rw [show ω.period.toNat + ω.width - (ω.period.toNat + ω.width - k) = k by omega] at this
      rw [← hcast k (by omega), this])
  exact rotate_equivTranslate_of_diagram hl.1 (Or.inl hca) ht'

/-- **`ge:primitive-cycle`**, with its chart conclusion.  Under the no-eligible implications along
a step `δ` prime to `r`, the contacts satisfy `s + t = v` and the full marked inner is a translate
of its rotation. -/
theorem primitive_cycle_rotation (hl : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {δ : ℕ} (hδ : Nat.Coprime δ ω.period.toNat)
    (hB : ∀ b ∈ toZMod ω.period.toNat (nativeRowSet ω.E ω.period.toNat s.toNat),
      b ≠ (s.toNat : ZMod ω.period.toNat) →
        b + δ ∈ toZMod ω.period.toNat (nativeRowSet ω.E ω.period.toNat s.toNat))
    (hC : ∀ c ∈ toZMod ω.period.toNat (nativeColSet ω.E ω.period.toNat),
      c ≠ (t.toNat : ZMod ω.period.toNat) →
        c - δ ∈ toZMod ω.period.toNat (nativeColSet ω.E ω.period.toNat)) :
    s.toNat + t.toNat = ω.width ∧ ω.rotate.EquivTranslate ω := by
  set r := ω.period.toNat with hr
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hvr := hw.v_lt
  have hr0 : 0 < r := by omega
  obtain ⟨hrefl, hc⟩ := primitive_cycle hl hca hph hδ hB hC
  have hBs := nativeRowSet_sub hl hca hph
  have hCs := nativeColSet_sub hl hca hph
  have hR : ∀ z w, z < r → w < r → (z + w) % r = (s.toNat + t.toNat) % r →
      natB (fun k : ℕ => wordB ω.E k) s.toNat z = natC (fun k : ℕ => wordA ω.E k) w := by
    intro z w hz hw' hzw
    rw [hw.natB_eq_mem hz, hw.natC_eq_mem hw']
    have hcong : (z : ZMod r) = s.toNat + t.toNat - w := by
      have := (ZMod.natCast_eq_natCast_iff' (z + w) (s.toNat + t.toNat) r).2 hzw
      push_cast at this
      linear_combination this
    have key : w ∈ nativeColSet ω.E r ↔ z ∈ nativeRowSet ω.E r s.toNat := by
      rw [← mem_toZMod hCs hw', ← mem_toZMod hBs hz, hrefl, mem_image]
      constructor
      · rintro ⟨b, hb, hbw⟩
        have : b = (z : ZMod r) := by rw [hcong, ← hbw]; ring
        rwa [← this]
      · intro hz'
        exact ⟨z, hz', by rw [hcong]; ring⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (key.2 h1) h2
    · exact absurd (key.1 h2) h1
    · rfl
  exact ⟨hc, rotate_equivTranslate_of_reflection hl hca hph hR hc⟩

/-- Rotation commutes with antitransposition. -/
theorem rotate_antitranspose (C : Diagram) :
    SkewGluing.rotate (antitranspose C) = antitranspose (SkewGluing.rotate C) := by
  ext y
  simp only [mem_rotate, mem_antitranspose]
  simp

/-- **`ge:ordinary-reflection`, type (b).**  If the antitransposed full marked inner is
self-rotational, so is the original ordinary one. -/
theorem rotate_equivTranslate_of_anti (hl : ω.IsLegalNonempty) (hord : ¬ ω.case.IsMixed)
    (h : ω.anti.rotate.EquivTranslate ω.anti) : ω.rotate.EquivTranslate ω := by
  obtain ⟨u, hu⟩ := h
  have hE : ω.anti.E = SkewGluing.translate u (SkewGluing.rotate ω.anti.E) := by
    have := congrArg MarkedInner.E hu
    rw [← MarkedInner.translate_eq_translateBy] at this
    simpa using this
  have hrot : SkewGluing.rotate ω.E = SkewGluing.translate (-(atVec u)) ω.E := by
    have h1 := congrArg antitranspose hE
    rw [MarkedInner.anti_E, antitranspose_translate, ← rotate_antitranspose,
      antitranspose_antitranspose] at h1
    conv_rhs => rw [h1]
    rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  have hcase : ω.case = .a ∨ ω.case = .b := by
    rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hord ⊢
  exact rotate_equivTranslate_of_diagram hl.1 hcase hrot

end SkewRibbonRecognition
