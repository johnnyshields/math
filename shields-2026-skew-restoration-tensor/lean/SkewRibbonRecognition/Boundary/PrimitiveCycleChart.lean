-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/PrimitiveCycleChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/PrimitiveCycleChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/PrimitiveCycleChart.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.Ordinary
import SkewRibbonRecognition.Boundary.PrimitiveCycle
import SkewRibbonRecognition.Boundary.OrdinaryReflection

/-!
# The primitive ordinary cycle on an actual inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The primitive ordinary cycle"
(`sec:boundary`, `ge:primitive-cycle`), the chart half.

For a positive ordinary(a) inner `J = ω.E` of period `r`, width `v < r` and contacts `s`, `t`, the
completed native sets `B = nativeRowSet J r s` and `C = nativeColSet J r` of the ordinary residue
fold, read in `ZMod r`, satisfy `s ∈ B`, `t ∈ C`, `0 ∉ B`, `v ∉ C` and `|B| = |C|`
(`native_sets_facts`).  Under the no-eligible implications along a unit step `δ`, they are
reflections, `C = (s + t) - B`, and the cap-corrected height argument gives `s + t = v`
(`primitive_cycle`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

variable {ω : MarkedInner}

/-- The image of a set of residues `< r` in `ZMod r`. -/
def toZMod (r : ℕ) (S : Finset ℕ) : Finset (ZMod r) := S.image (fun k : ℕ => (k : ZMod r))

theorem natCast_injOn_range (r : ℕ) : Set.InjOn (fun k : ℕ => (k : ZMod r)) (range r : Set ℕ) := by
  intro x hx y hy hxy
  simp only [coe_range, Set.mem_Iio] at hx hy
  have := (ZMod.natCast_eq_natCast_iff' x y r).1 hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem mem_toZMod {r : ℕ} {S : Finset ℕ} (hS : S ⊆ range r) {k : ℕ} (hk : k < r) :
    (k : ZMod r) ∈ toZMod r S ↔ k ∈ S := by
  unfold toZMod
  constructor
  · intro h
    obtain ⟨j, hj, hjk⟩ := mem_image.1 h
    have := natCast_injOn_range r (hS hj) (mem_range.2 hk) hjk
    rwa [← this]
  · intro h; exact mem_image_of_mem _ h

theorem card_toZMod {r : ℕ} {S : Finset ℕ} (hS : S ⊆ range r) : (toZMod r S).card = S.card :=
  card_image_of_injOn ((natCast_injOn_range r).mono (by exact_mod_cast hS))

theorem sum_indicator_range {r : ℕ} {S : Finset ℕ} (hS : S ⊆ range r) :
    ∑ k ∈ range r, (if k ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hS]

section Native

variable (hl : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t)
include hl hca hph

theorem nativeRowSet_sub :
    nativeRowSet ω.E ω.period.toNat s.toNat ⊆ range ω.period.toNat := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have := hw.s_le; have := hw.v_lt
  intro k hk
  unfold nativeRowSet at hk
  rcases mem_insert.1 hk with rfl | hk
  · exact mem_range.2 (by omega)
  · exact (mem_filter.1 hk).1

theorem nativeColSet_sub : nativeColSet ω.E ω.period.toNat ⊆ range ω.period.toNat := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have := hw.v_lt
  intro k hk
  unfold nativeColSet at hk
  rcases mem_insert.1 hk with rfl | hk
  · exact mem_range.2 (by omega)
  · exact (mem_filter.1 hk).1

/-- The completed native sets of an ordinary(a) inner: `s ∈ B`, `t ∈ C`, `0 ∉ B`, `v ∉ C`, and
equal ranks. -/
theorem native_sets_facts :
    s.toNat ∈ nativeRowSet ω.E ω.period.toNat s.toNat ∧
    t.toNat ∈ nativeColSet ω.E ω.period.toNat ∧
    0 ∉ nativeRowSet ω.E ω.period.toNat s.toNat ∧
    ω.width ∉ nativeColSet ω.E ω.period.toNat ∧
    (nativeRowSet ω.E ω.period.toNat s.toNat).card = (nativeColSet ω.E ω.period.toNat).card := by
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hv := hw.v_lt
  have hv1 := hw.v_pos
  refine ⟨mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · unfold nativeColSet
    rcases Nat.eq_zero_or_pos t.toNat with h0 | hpos
    · rw [h0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), hpos, hw.capA hpos⟩)
  · unfold nativeRowSet
    simp only [mem_insert, mem_filter]
    omega
  · unfold nativeColSet
    simp only [mem_insert, mem_filter, not_or]
    refine ⟨by omega, fun ⟨_, _, h⟩ => ?_⟩
    have := hw.A_v
    rw [this] at h
    exact absurd h (by norm_num)
  · have hPhi := hw.phi_constraints.2.2.2.2.1
    have hB := nativeRowSet_sub hl hca hph
    have hC := nativeColSet_sub hl hca hph
    unfold Phi fN at hPhi
    rw [show ω.period.toNat - 1 + 1 = ω.period.toNat by omega, sum_sub_distrib] at hPhi
    rw [sum_congr rfl (fun k hk => hw.natC_eq_mem (mem_range.1 hk)),
      sum_congr rfl (fun k hk => hw.natB_eq_mem (mem_range.1 hk)),
      sum_indicator_range hC, sum_indicator_range hB] at hPhi
    omega

end Native

/-- **`ge:primitive-cycle`.**  On a positive ordinary(a) inner of period `r` and width `v`, if the
completed native sets `B`, `C` satisfy the no-eligible implications along a step `δ` prime to `r`,
then `C = (s + t) - B` in `ZMod r`, and the contacts satisfy `s + t = v`. -/
theorem primitive_cycle (hl : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {δ : ℕ} (hδ : Nat.Coprime δ ω.period.toNat)
    (hB : ∀ b ∈ toZMod ω.period.toNat (nativeRowSet ω.E ω.period.toNat s.toNat),
      b ≠ (s.toNat : ZMod ω.period.toNat) →
        b + δ ∈ toZMod ω.period.toNat (nativeRowSet ω.E ω.period.toNat s.toNat))
    (hC : ∀ c ∈ toZMod ω.period.toNat (nativeColSet ω.E ω.period.toNat),
      c ≠ (t.toNat : ZMod ω.period.toNat) →
        c - δ ∈ toZMod ω.period.toNat (nativeColSet ω.E ω.period.toNat)) :
    toZMod ω.period.toNat (nativeColSet ω.E ω.period.toNat) =
      (toZMod ω.period.toNat (nativeRowSet ω.E ω.period.toNat s.toNat)).image
        (fun b => (s.toNat : ZMod ω.period.toNat) + t.toNat - b) ∧
    s.toNat + t.toNat = ω.width := by
  set r := ω.period.toNat with hr
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hv := hw.v_lt
  have hv1 := hw.v_pos
  have hr0 : 0 < r := by omega
  have : NeZero r := ⟨by omega⟩
  obtain ⟨fs, ft, f0, fv, fcard⟩ := native_sets_facts hl hca hph
  have hBs := nativeRowSet_sub hl hca hph
  have hCs := nativeColSet_sub hl hca hph
  set B := nativeRowSet ω.E r s.toNat
  set C := nativeColSet ω.E r
  have hunit : IsUnit (δ : ZMod r) := (ZMod.unitOfCoprime δ hδ).isUnit
  have hrefl := reflection_of_cycles hunit
    ((mem_toZMod hBs (by omega)).2 fs) ((mem_toZMod hCs (by omega)).2 ft)
    ⟨0, by exact_mod_cast (fun h => f0 ((mem_toZMod hBs hr0).1 (by exact_mod_cast h)))⟩
    ⟨(ω.width : ZMod r), fun h => fv ((mem_toZMod hCs hv).1 h)⟩ hB hC
    (by rw [card_toZMod hBs, card_toZMod hCs, fcard])
  refine ⟨hrefl, ?_⟩
  -- the word reflection on `[0, r)`
  have hR : ∀ z w, z < r → w < r → (z + w) % r = (s.toNat + t.toNat) % r →
      natB (fun k : ℕ => wordB ω.E k) s.toNat z = natC (fun k : ℕ => wordA ω.E k) w := by
    intro z w hz hw' hzw
    rw [hw.natB_eq_mem hz, hw.natC_eq_mem hw']
    have hcong : (z : ZMod r) = s.toNat + t.toNat - w := by
      have := (ZMod.natCast_eq_natCast_iff' (z + w) (s.toNat + t.toNat) r).2 hzw
      push_cast at this
      linear_combination this
    have key : w ∈ C ↔ z ∈ B := by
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
  have hpsum : ∀ z, partialSum (fun i => natC (fun k : ℕ => wordA ω.E k) i -
      natB (fun k : ℕ => wordB ω.E k) s.toNat i) z =
      Phi (fun k : ℕ => wordA ω.E k) (fun k : ℕ => wordB ω.E k) s.toNat z := fun _ => rfl
  refine ordinary_reflection _ _ hr0 hv hs2 ht.le hR (fun z hz => ?_) (fun z hz => ?_) ?_
  · rw [hpsum, ← hw.height_native hz]
    exact hw.words.pos z (by omega)
  · have := hw.words.pos (r + z) (by omega)
    rw [hw.height_second hz] at this
    rw [hpsum]
    exact this
  · rw [hpsum]; exact hw.phi_constraints.2.2.1

end SkewRibbonRecognition
