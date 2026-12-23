-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/SquareCapNestedChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/SquareCapNestedChain.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/SquareCapNestedChain.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SquareCapRoot
import SkewCornerDescent.EmptyClosureComplement

/-!
# The literal nested chain for the square-cap root

A single linear index orders the copies of the normalized candidate. Within a
ribbon block the content increment is its span. Between blocks the increment
loses just the source mark width.
-/

namespace SkewPeriodComparison.SquareCapNestedChain

open Finset CornerGluing CornerGluing.MarkedInner
open SkewPeriodComparison.SquareCapRoot (source_nested_row_cells literal_empty_copy_subband
  literal_subchain_band frames_from_literal_chain)
open SkewPeriodComparison.SquareCapRoot (EdgeKind)

/-- The cell met at the indicated content offset in the actual outer ribbon. -/
noncomputable def outerCell (V : Diagram) (i : ℕ) : ℤ × ℤ :=
  let c := minContent V + (i : ℤ)
  (diagLo V c, diagLo V c + c)

@[simp] theorem content_outerCell (V : Diagram) (i : ℕ) :
    content (outerCell V i) = minContent V + (i : ℤ) := by
  unfold outerCell
  exact content_mk_add _ _

theorem outerCell_mem {V : Diagram} (hV : IsConnectedSkew V) {i : ℕ} (hi : i < span V) :
    outerCell V i ∈ V := by
  apply diagLo_mem
  have hs := span_eq_of_isConnectedSkew hV
  have hic : (i : ℤ) < (span V : ℤ) := by exact_mod_cast hi
  apply (isConnectedSkew_iff_diagonal.mp hV).mem_contents_iff.mpr
  constructor <;> omega

private theorem outer_content_inj {V : Diagram} (hcard : V.card = span V) :
    (V : Set (ℤ × ℤ)).InjOn content := by
  apply Finset.card_image_iff.mp
  exact hcard.symm

theorem exists_outerCell {V : Diagram} (hV : IsConnectedSkew V) (hcard : V.card = span V)
    {x : ℤ × ℤ} (hx : x ∈ V) : ∃ i < span V, outerCell V i = x := by
  have hlo := minContent_le (content_mem_contents hx)
  have hhi := le_maxContent (content_mem_contents hx)
  have hs := span_eq_of_isConnectedSkew hV
  let i := (content x - minContent V).toNat
  have he : (i : ℤ) = content x - minContent V := Int.toNat_of_nonneg (by omega)
  have hi : i < span V := by omega
  refine ⟨i, hi, outer_content_inj hcard (outerCell_mem hV hi) hx ?_⟩
  rw [content_outerCell, he]
  omega

/-- Origins in the source row, ordered first by source copy and then by the
content of the cells of its landed ribbon outer. -/
noncomputable def nestedOrigin {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (t : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  ((i / span V : ℕ) : ℤ) • ω.v + t + (emptyMarkH U.cells).origin V (outerCell V (i % span V))

private theorem empty_period_profile {n : ℕ} (U : Profile n) :
    (emptyMarkH U.cells).period = U.xi 0 := by
  have hη : (emptyMarkH U.cells).IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  have he := hη.span_eq
  change (span U.cells : ℤ) = (emptyMarkH U.cells).period at he
  rwa [U.span_cells_eq_topVar, U.topVar_coe, eq_comm] at he

private theorem divmod_block (m j d : ℕ) (hm : 0 < m) (hd : d < m) :
    (d + m * j) / m = j ∧ (d + m * j) % m = d := by
  constructor
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hd, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem block_bound {m r j d : ℕ} (hj : j < r) (hd : d < m) :
    d + m * j < r * m := by
  calc
    d + m * j < m + m * j := Nat.add_lt_add_right hd _
    _ = (j + 1) * m := by ring
    _ ≤ r * m := Nat.mul_le_mul_right _ hj

private theorem quotient_succ (i m : ℕ) (hm : 0 < m) :
    if i % m + 1 = m then (i + 1) / m = i / m + 1 ∧ (i + 1) % m = 0
    else (i + 1) / m = i / m ∧ (i + 1) % m = i % m + 1 := by
  have hmod := Nat.mod_lt i hm
  have he := Nat.mod_add_div i m
  split_ifs with h
  · have hh : i + 1 = 0 + m * (i / m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hh]
    exact divmod_block m (i / m + 1) 0 hm hm
  · have hh : i + 1 = (i % m + 1) + m * (i / m) := by omega
    rw [hh]
    exact divmod_block m (i / m) (i % m + 1) hm (by omega)

/-- The finite original row of translated source inners is this literal array.
No choice of a geometric adjacency, overlap, or span-word period is assumed. -/
theorem nested_row_cells {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hV : IsConnectedSkew V) (hcard : V.card = span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    {r : ℕ} (hr : 1 ≤ r) :
    ω.compose (horizontalRow r) = (range (r * span V)).biUnion fun i =>
      translate (nestedOrigin U V ω t i) U.cells := by
  classical
  have hm : 0 < span V := by
    have hh := content_mem_contents (sw_mem hV.2.1)
    exact card_pos.mpr ⟨_, hh⟩
  rw [source_nested_row_cells U hV.2.1 t hE hr]
  ext x
  simp only [mem_biUnion, mem_range]
  constructor
  · rintro ⟨j, hj, d, hd, hx⟩
    obtain ⟨k, hk, hkd⟩ := exists_outerCell hV hcard hd
    obtain ⟨hdv, hmd⟩ := divmod_block (span V) j k hm hk
    refine ⟨k + span V * j, block_bound hj hk, ?_⟩
    simpa only [nestedOrigin, hdv, hmd, hkd] using hx
  · rintro ⟨i, hi, hx⟩
    refine ⟨i / span V, (Nat.div_lt_iff_lt_mul hm).mpr hi, outerCell V (i % span V),
      outerCell_mem hV (Nat.mod_lt _ hm), hx⟩

/-- Start contents of the original nested array, in the normalized coordinates
of the candidate. The term containing the quotient counts the previous overlaps. -/
theorem nested_origin_content {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (t : ℤ × ℤ) (i : ℕ) (hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width) :
    content (nestedOrigin U V ω t i) = content t + minContent V * U.xi 0 +
      (i : ℤ) * U.xi 0 - ((i / span V : ℕ) : ℤ) * ω.width := by
  rw [nestedOrigin, content_add, content_add, content_smul, ← show ω.period = content ω.v from rfl,
    MarkedInner.content_origin, content_outerCell, empty_period_profile, hp]
  have hd := congrArg (fun k : ℕ => (k : ℤ)) (Nat.mod_add_div i (span V))
  simp only [Nat.cast_add, Nat.cast_mul] at hd
  calc
    _ = content t + minContent V * U.xi 0 +
        (((i % span V : ℕ) : ℤ) + (span V : ℤ) * ((i / span V : ℕ) : ℤ)) * U.xi 0 -
          ((i / span V : ℕ) : ℤ) * ω.width := by ring
    _ = _ := by rw [hd]

/-- The within-block step is `q`; only the block boundary subtracts the
positive overlap width. -/
theorem nested_origin_step {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (t : ℤ × ℤ) (i : ℕ) (hm : 0 < span V)
    (hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width) :
    content (nestedOrigin U V ω t (i + 1)) = content (nestedOrigin U V ω t i) +
      (if i % span V + 1 = span V then U.xi 0 - ω.width else U.xi 0) := by
  rw [nested_origin_content U V ω t (i + 1) hp, nested_origin_content U V ω t i hp, Nat.cast_add, Nat.cast_one]
  have h := quotient_succ i (span V) hm
  split_ifs with he
  · simp only [ite_eq_left he] at h
    rw [h.1, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [ite_eq_right he] at h
    rw [h.1]
    ring

/-- The gap is positive, so the original copy starts are in increasing
content order. -/
theorem nested_origin_order {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (t : ℤ × ℤ) (hm : 0 < span V) (hw : (ω.width : ℤ) < U.xi 0)
    (hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width) :
    StrictMono (fun i => content (nestedOrigin U V ω t i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [nested_origin_step U V ω t i hm hp]
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  split_ifs <;> omega

/-- In a beta comparison the landed ribbon has at least two cells: no two
consecutive steps can both be a block seam. Thus nonneighboring copies are
separated in content. -/
theorem nested_origin_nonadjacent {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (t : ℤ × ℤ) (hm : 2 ≤ span V) (hw : (ω.width : ℤ) ≤ U.xi 0)
    (hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width) (i : ℕ) :
    content (nestedOrigin U V ω t i) + U.xi 0 ≤ content (nestedOrigin U V ω t (i + 2)) := by
  have hm₀ : 0 < span V := by omega
  rw [show i + 2 = (i + 1) + 1 by omega, nested_origin_step U V ω t (i + 1) hm₀ hp,
    nested_origin_step U V ω t i hm₀ hp]
  by_cases h : i % span V + 1 = span V
  · have hs := quotient_succ i (span V) hm₀
    simp only [ite_eq_left h] at hs
    have he := hs.2
    rw [ite_eq_left h, he, ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right h]
    split_ifs <;> omega

private theorem source_period_of_landing {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (t : ℤ × ℤ)
    (hE : ω.E = translate t ((emptyMarkH U.cells).compose V)) :
    ω.period = (span V : ℤ) * U.xi 0 - ω.width := by
  have hs := span_compose hV (emptyMarkH_isLegal U.isConnectedSkew_cells)
  have hz : ((emptyMarkH U.cells).width : ℤ) = 0 := by simp [emptyMarkH, width, span, contents]
  rw [empty_period_profile, hz, add_zero] at hs
  have hsrc := hω.1.span_eq
  rw [hE, span_translate, hs] at hsrc
  omega

private theorem shifted_band (D : Diagram) (v : ℤ × ℤ) (a b : ℤ) :
    (translate v D).filter (fun x => content v + a ≤ content x ∧ content x < content v + b) =
      translate v (D.filter fun x => a ≤ content x ∧ content x < b) := by
  ext x
  rw [mem_filter, mem_translate, mem_translate, mem_filter, MarkedInner.content_sub]
  exact and_congr_right (fun _ => by omega)

private theorem translated_subset_band (D : Diagram) (v : ℤ × ℤ) (q : ℤ)
    (hD : ∀ x ∈ D, 0 ≤ content x ∧ content x < q) {x : ℤ × ℤ}
    (hx : x ∈ translate v D) : content v ≤ content x ∧ content x < content v + q := by
  have h := hD _ (mem_translate.mp hx)
  rw [MarkedInner.content_sub] at h
  omega

private theorem min_landed_source {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 0 < span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0) :
    minContent ω.E = content t + minContent V * U.xi 0 := by
  let v := nestedOrigin U V ω t
  have hp := source_period_of_landing U hω hV t hE
  have hzero : content (v 0) = content t + minContent V * U.xi 0 := by
    simp only [v, nested_origin_content U V ω t 0 hp, Nat.cast_zero, Nat.zero_div, zero_mul, add_zero, sub_zero]
  have hmono := (nested_origin_order U V ω t hm hw hp).monotone
  have hunion := nested_row_cells U hV hcard t hE (by decide : 1 ≤ (1 : ℕ))
  rw [ω.compose_horizontalRow (by decide : 1 ≤ (1 : ℕ)), rowCopies_one, Nat.one_mul] at hunion
  rw [← hzero]
  apply minContent_eq_of
  · have hsw := sw_mem U.isConnectedSkew_cells.2.1
    have hmem : sw U.cells + v 0 ∈ ω.E := by
      rw [hunion]
      exact mem_biUnion.mpr ⟨0, mem_range.mpr hm, mem_translate.mpr
        (by change sw U.cells + v 0 - v 0 ∈ U.cells; simpa only [add_sub_cancel_right] using hsw)⟩
    have he := content_mem_contents hmem
    rwa [content_add, content_sw U.isConnectedSkew_cells.2.1, U.minContent_cells, zero_add] at he
  · intro i hi
    obtain ⟨a, ha⟩ := mem_contents_iff.mp hi
    rw [hunion] at ha
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
    have h := translated_subset_band U.cells (v j) (U.xi 0) (fun _ hx => U.content_bounds_cells hx) hj
    rw [content_mk_add] at h
    exact (hmono (Nat.zero_le j)).trans h.1

/-- The two complete marked source caps are the corresponding literal extremes
of the first and last candidate copies. The mark width is strictly smaller
than the candidate span, so no second copy enters either cap. -/
theorem landed_source_caps {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 0 < span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper) :
    ω.W = translate (t + (emptyMarkH U.cells).origin V (outerCell V 0))
        (U.cells.filter fun x => content x < (ω.width : ℤ)) ∧
      ω.upper = translate (t + (emptyMarkH U.cells).origin V (outerCell V (span V - 1)))
        (U.cells.filter fun x => U.xi 0 - ω.width ≤ content x) := by
  let η := emptyMarkH U.cells
  let m := span V
  let D := η.compose V
  let q := U.xi 0
  let b₀ := minContent V * q
  let b₁ := (minContent V + ((m - 1 : ℕ) : ℤ)) * q
  have hb₀ : content (outerCell V 0) * q = b₀ := by simp [b₀]
  have hb₁ : content (outerCell V (m - 1)) * q = b₁ := by simp [b₁]
  have hw0 : (0 : ℤ) ≤ ω.width := by positivity
  have hlast : m - 1 < span V := by change m - 1 < m; omega
  have hp := source_period_of_landing U hω hV t hE
  have hmin := min_landed_source U hω hV hcard hm t hE hw
  have hbot : b₀ + content t = minContent ω.E := by dsimp only [b₀, q]; omega
  have ht : b₁ + q = b₀ + (m : ℤ) * q := by
    have hm' : 1 ≤ m := by omega
    dsimp only [b₀, b₁]
    rw [Nat.cast_sub hm', Nat.cast_one]
    ring
  have htop : b₁ + q + content t = minContent ω.E + ω.period + ω.width := by
    rw [ht]
    change b₀ + (span V : ℤ) * U.xi 0 + content t = _
    rw [hp]
    linarith
  have hstart : b₁ + (q - ω.width) + content t = minContent ω.E + ω.period := by omega
  have hFirst := literal_empty_copy_subband U hV.2.1 (outer_content_inj hcard)
    (outerCell_mem hV hm) 0 (ω.width : ℤ) le_rfl hw.le
  change D.filter (fun x => content (outerCell V 0) * q + 0 ≤ content x ∧
    content x < content (outerCell V 0) * q + ω.width) = _ at hFirst
  rw [hb₀, add_zero] at hFirst
  have hLast := literal_empty_copy_subband U hV.2.1 (outer_content_inj hcard)
    (outerCell_mem hV hlast) (q - ω.width) q (sub_nonneg.mpr hw.le) le_rfl
  change D.filter (fun x => content (outerCell V (m - 1)) * q + (q - ω.width) ≤ content x ∧
    content x < content (outerCell V (m - 1)) * q + q) = _ at hLast
  rw [hb₁] at hLast
  have hLo' := shifted_band D t b₀ (b₀ + ω.width)
  have hHi' := shifted_band D t (b₁ + (q - ω.width)) (b₁ + q)
  rw [← hE, show content t + b₀ = minContent ω.E by omega,
    show content t + (b₀ + ω.width) = minContent ω.E + ω.width by omega, hLo, hFirst,
    CornerGluing.translate_translate] at hLo'
  rw [← hE, add_comm (content t) (b₁ + (q - ω.width)), hstart,
    add_comm (content t) (b₁ + q), htop, hHi, hLast, CornerGluing.translate_translate] at hHi'
  constructor
  · refine hLo'.trans (congrArg (CornerGluing.translate _) ?_)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (U.content_bounds_cells h.1).1, h.2⟩⟩
  · refine hHi'.trans (congrArg (CornerGluing.translate _) ?_)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (U.content_bounds_cells h.1).2⟩⟩

/-- Neighboring intersections in the normalized array are literal. Interior
edges have no overlap, while a block seam uses exactly the two equal source caps. -/
theorem nested_adjacent_overlap {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 0 < span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper)
    (i : ℕ) :
    (translate (nestedOrigin U V ω t i) U.cells).filter
        (fun x => content (nestedOrigin U V ω t (i + 1)) ≤ content x) =
      (translate (nestedOrigin U V ω t (i + 1)) U.cells).filter
        (fun x => content x < content (nestedOrigin U V ω t i) + U.xi 0) := by
  let v := nestedOrigin U V ω t
  let q := U.xi 0
  let m := span V
  change (translate (v i) U.cells).filter (fun x => content (v (i + 1)) ≤ content x) =
    (translate (v (i + 1)) U.cells).filter (fun x => content x < content (v i) + q)
  have hp := source_period_of_landing U hω hV t hE
  have hstep := nested_origin_step U V ω t i hm hp
  change content (v (i + 1)) = content (v i) +
    (if i % m + 1 = m then q - ω.width else q) at hstep
  by_cases h : i % m + 1 = m
  · rw [ite_eq_left h] at hstep
    have hd := quotient_succ i m hm
    simp only [ite_eq_left h] at hd
    let a := t + (emptyMarkH U.cells).origin V (outerCell V (m - 1))
    let b := t + (emptyMarkH U.cells).origin V (outerCell V 0)
    let j := ((i / m : ℕ) : ℤ) • ω.v
    have hleft : v i = j + a := by
      have hi' : i % m = m - 1 := by omega
      simp only [v, nestedOrigin, ← show m = span V from rfl, hi', a, j, add_assoc]
    have hright : v (i + 1) = j + (ω.v + b) := by
      simp only [v, nestedOrigin, ← show m = span V from rfl, hd.1, hd.2, j, b,
        Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    obtain ⟨hW, hUpper⟩ := landed_source_caps U hω hV hcard hm t hE hw hLo hHi
    have hCaps : translate a (U.cells.filter fun x => q - ω.width ≤ content x) =
        translate (ω.v + b) (U.cells.filter fun x => content x < (ω.width : ℤ)) := by
      change ω.upper = _ at hUpper
      rw [MarkedInner.upper, hW, CornerGluing.translate_translate] at hUpper
      exact hUpper.symm
    have hCaps' := congrArg (CornerGluing.translate j) hCaps
    simp only [CornerGluing.translate_translate, ← hleft, ← hright] at hCaps'
    have hL : (translate (v i) U.cells).filter (fun x => content (v (i + 1)) ≤ content x) =
        translate (v i) (U.cells.filter fun x => q - ω.width ≤ content x) := by
      ext x
      rw [mem_filter, mem_translate, mem_translate, mem_filter, MarkedInner.content_sub]
      exact and_congr_right (fun _ => by omega)
    have hR : (translate (v (i + 1)) U.cells).filter (fun x => content x < content (v i) + q) =
        translate (v (i + 1)) (U.cells.filter fun x => content x < (ω.width : ℤ)) := by
      ext x
      rw [mem_filter, mem_translate, mem_translate, mem_filter, MarkedInner.content_sub]
      exact and_congr_right (fun _ => by omega)
    exact hL.trans (hCaps'.trans hR.symm)
  · rw [ite_eq_right h] at hstep
    apply Eq.trans (b := ∅)
    · apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hm, hc⟩ := mem_filter.mp hx
      have he := translated_subset_band U.cells (v i) q (fun _ hy => U.content_bounds_cells hy) hm
      omega
    · symm
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hm, hc⟩ := mem_filter.mp hx
      have he := translated_subset_band U.cells (v (i + 1)) q (fun _ hy => U.content_bounds_cells hy) hm
      omega

private theorem singleton_from_band {n : ℕ} (U : Profile n) (G : Diagram) (a : ℤ × ℤ)
    (hBand : translate a U.cells = G.filter
      (fun x => content a ≤ content x ∧ content x < content a + U.xi 0))
    (k : ℤ) (hk : k = 0 ∨ k = U.xi 0 - 1) :
    diagLo G (content a + k) = diagHi G (content a + k) := by
  let c := content a + k
  have hshape := isConnectedSkew_iff_diagonal.mp U.isConnectedSkew_cells
  have hq : 0 < U.xi 0 := U.xi_pos 0
  have hkb : 0 ≤ k ∧ k < U.xi 0 := by rcases hk with h | h <;> omega
  have hkc : k ∈ contents U.cells := hshape.mem_contents_iff.mpr (by
    rw [U.minContent_cells, U.maxContent_cells]; omega)
  have hsingle : diagLo U.cells k = diagHi U.cells k := by
    apply hshape.2.2.2.2 _ hkc
    rcases hk with h | h
    · left
      intro h'
      have h₀ := minContent_le h'
      rw [U.minContent_cells] at h₀
      omega
    · right
      intro h'
      have h₀ := le_maxContent h'
      rw [U.maxContent_cells] at h₀
      omega
  let p : ℤ × ℤ := (diagLo U.cells k, diagLo U.cells k + k)
  have hp : p ∈ U.cells := diagLo_mem hkc
  have hpc : content p = k := content_mk_add _ _
  have hpa : p + a ∈ translate a U.cells := mem_translate.mpr (by
    simpa only [add_sub_cancel_right] using hp)
  have hG : p + a ∈ G := by rw [hBand] at hpa; exact (mem_filter.mp hpa).1
  have hGk : c ∈ contents G := by
    have hh := content_mem_contents hG
    rwa [content_add, hpc, add_comm k] at hh
  let x : ℤ × ℤ := (diagLo G c, diagLo G c + c)
  let y : ℤ × ℤ := (diagHi G c, diagHi G c + c)
  have hx : x ∈ G := diagLo_mem hGk
  have hy : y ∈ G := diagHi_mem hGk
  have hc (z : ℤ × ℤ) (hz : z ∈ G) (hc' : content z = c) : z - a ∈ U.cells := by
    apply (mem_translate (D := U.cells) (v := a) (y := z)).mp
    rw [hBand]
    exact mem_filter.mpr ⟨hz, by dsimp only [c] at hc'; omega⟩
  have hxc : content x = c := content_mk_add _ _
  have hyc : content y = c := content_mk_add _ _
  have hh := SkewCornerDescent.Matrix.private_diagonal_cells_eq hsingle
    (hc x hx hxc) (hc y hy hyc)
    (by rw [MarkedInner.content_sub, hxc]; dsimp only [c]; omega)
    (by rw [MarkedInner.content_sub, hyc]; dsimp only [c]; omega)
  have hfst := congrArg Prod.fst hh
  change diagLo G c - a.1 = diagHi G c - a.1 at hfst
  change diagLo G c = diagHi G c
  omega

/-- The source row has the complete copy bands and singleton endpoints needed
to construct the finite opposite-end frames. Singleton endpoints follow
from the complete copy slices, even at an overlap. -/
theorem nested_row_bands {n : ℕ} (U : Profile n) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 2 ≤ span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper)
    {r : ℕ} (hr : 1 ≤ r) :
    let G := ω.compose (horizontalRow r)
    let v := nestedOrigin U V ω t
    let N := r * span V - 1
    G = (Icc 0 N).biUnion (fun i => translate (v i) U.cells) ∧
      ∀ j ≤ N, diagLo G (content (v j)) = diagHi G (content (v j)) ∧
        diagLo G (content (v j) + U.xi 0 - 1) = diagHi G (content (v j) + U.xi 0 - 1) := by
  let G := ω.compose (horizontalRow r)
  let v := nestedOrigin U V ω t
  let N := r * span V - 1
  change G = (Icc 0 N).biUnion (fun i => translate (v i) U.cells) ∧ _
  have hm₀ : 0 < span V := by omega
  have hN : 0 < r * span V := Nat.mul_pos (by omega) hm₀
  have hidx : range (r * span V) = Icc 0 N := by
    ext j
    simp only [mem_range, mem_Icc, Nat.zero_le, true_and, N]
    omega
  have hG : G = (Icc 0 N).biUnion (fun i => translate (v i) U.cells) := by
    rw [← hidx]
    exact nested_row_cells U hV hcard t hE hr
  have hp := source_period_of_landing U hω hV t hE
  have hmono := (nested_origin_order U V ω t hm₀ hw hp).monotone
  have he (j : ℕ) (_ : j < N) := nested_adjacent_overlap U hω hV hcard hm₀ t hE hw hLo hHi j
  refine ⟨hG, fun j hj => ?_⟩
  have hB := literal_subchain_band U.cells v (U.xi 0) N j j le_rfl hj
    (fun _ hx => U.content_bounds_cells hx) (fun a b hab _ => hmono hab)
    (fun k _ => nested_origin_nonadjacent U V ω t hm hw.le hp k) he
  change (Icc j j).biUnion (fun i => translate (v i) U.cells) =
    ((Icc 0 N).biUnion (fun i => translate (v i) U.cells)).filter
      (fun x => content (v j) ≤ content x ∧ content x < content (v j) + U.xi 0) at hB
  rw [Icc_self, singleton_biUnion, ← hG] at hB
  constructor
  · simpa only [add_zero] using singleton_from_band U G (v j) hB 0 (Or.inl rfl)
  · simpa only [← add_sub_assoc] using
      singleton_from_band U G (v j) hB (U.xi 0 - 1) (Or.inr rfl)

open SkewCornerDescent
open SkewCornerDescent.Matrix (originalHorizontalClosure)

/-- Direction of an edge of the actual ribbon word, read in increasing content. -/
noncomputable def outerEdge (V : Diagram) (i : ℕ) : EdgeKind :=
  if (outerCell V i).1 = (outerCell V (i + 1)).1 then .horizontal else .vertical

/-- One boundary overlap is inserted after each complete block except the last. -/
noncomputable def nestedEdge (V : Diagram) (i : ℕ) : EdgeKind :=
  if i % span V + 1 = span V then .overlap else outerEdge V (i % span V)

private theorem outerEdge_not_overlap (V : Diagram) (i : ℕ) : outerEdge V i ≠ .overlap := by
  unfold outerEdge
  split_ifs <;> decide

private theorem edge_word_period (V : Diagram) (i r : ℕ) :
    nestedEdge V (i + span V * r) = nestedEdge V i := by
  simp only [nestedEdge, Nat.add_mul_mod_self_left]

private theorem range_periodic_sum (m : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i r, f (i + m * r) = f i) (r d : ℕ) :
    (∑ i ∈ range (r * m + d), f i) =
      r * (∑ i ∈ range m, f i) + ∑ i ∈ range d, f i := by
  have h (r : ℕ) : (∑ i ∈ range (r * m), f i) = r * (∑ i ∈ range m, f i) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      simpa only [Nat.mul_comm r m, Nat.add_comm (m * r)] using hf i r
  rw [Finset.sum_range_add, h]
  congr 1
  apply sum_congr rfl
  intro i _
  simpa only [Nat.mul_comm r m, Nat.add_comm (m * r)] using hf i r

private theorem edge_indicator_count (V : Diagram) (k : EdgeKind) {r : ℕ}
    (hm : 0 < span V) (hr : 1 ≤ r) :
    #{i ∈ range (r * span V - 1) | nestedEdge V i = k} =
      r * #{i ∈ range (span V - 1) | outerEdge V i = k} +
        ((r - 1) * if k = .overlap then 1 else 0) := by
  classical
  let m := span V
  let f := fun i => if nestedEdge V i = k then 1 else 0
  let f₀ := fun i => if outerEdge V i = k then 1 else 0
  have hPre : (∑ i ∈ range (m - 1), f i) = ∑ i ∈ range (m - 1), f₀ i := by
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    have him : i < m := by omega
    simp only [f, f₀, nestedEdge, ← show m = span V from rfl, Nat.mod_eq_of_lt him,
      ite_eq_right (by omega : i + 1 ≠ m)]
  have hEdge : f (m - 1) = if k = .overlap then 1 else 0 := by
    have hlt : m - 1 < m := by omega
    simp only [f, nestedEdge, ← show m = span V from rfl, Nat.mod_eq_of_lt hlt,
      Nat.sub_add_cancel (show 1 ≤ m by omega), ite_true, eq_comm (a := EdgeKind.overlap)]
  have hBlock : (∑ i ∈ range m, f i) =
      (∑ i ∈ range (m - 1), f₀ i) + (if k = .overlap then 1 else 0) := by
    have h := sum_range_succ f (m - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), hPre, hEdge] at h
    exact h
  have hLen : r * m - 1 = (r - 1) * m + (m - 1) := by
    have h : r * m = (r - 1) * m + m := by
      calc
        r * m = ((r - 1) + 1) * m := by rw [Nat.sub_add_cancel hr]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hPeriod (i j : ℕ) : f (i + m * j) = f i := by
    simp only [f, m, edge_word_period]
  rw [Finset.card_filter, Finset.card_filter]
  change (∑ i ∈ range (r * m - 1), f i) =
    r * (∑ i ∈ range (m - 1), f₀ i) + (r - 1) * (if k = .overlap then 1 else 0)
  rw [hLen, range_periodic_sum m f hPeriod, hBlock, hPre, Nat.mul_add]
  have hcoe (a : ℕ) : (r - 1) * a + a = r * a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  rw [← hcoe (∑ i ∈ range (m - 1), f₀ i)]
  ring

/-- The actual ribbon word is repeated once per source copy. The overlap count
is exactly the number of boundaries between source copies. -/
theorem nested_edge_counts (V : Diagram) {r : ℕ} (hm : 0 < span V) (hr : 1 ≤ r) :
    #{i ∈ range (r * span V - 1) | nestedEdge V i = .horizontal} =
        r * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal} ∧
      #{i ∈ range (r * span V - 1) | nestedEdge V i = .vertical} =
        r * #{i ∈ range (span V - 1) | outerEdge V i = .vertical} ∧
      #{i ∈ range (r * span V - 1) | nestedEdge V i = .overlap} = r - 1 := by
  have hz : #{i ∈ range (span V - 1) | outerEdge V i = .overlap} = 0 :=
    card_filter_eq_zero_iff.mpr (fun i _ => outerEdge_not_overlap V i)
  refine ⟨?_, ?_, ?_⟩
  · simpa using edge_indicator_count V .horizontal hm hr
  · simpa using edge_indicator_count V .vertical hm hr
  · simpa only [hz, ite_true, Nat.mul_zero, Nat.mul_one, zero_add] using
      edge_indicator_count V .overlap hm hr

private theorem outer_row_step {V : Diagram} (hV : IsConnectedSkew V) {i : ℕ}
    (hi : i + 1 < span V) :
    (outerCell V i).1 - (outerCell V (i + 1)).1 = 0 ∨
      (outerCell V i).1 - (outerCell V (i + 1)).1 = 1 := by
  have h₁ := content_mem_contents (outerCell_mem hV hi)
  have h₀ := content_mem_contents (outerCell_mem hV (show i < span V by omega))
  rw [content_outerCell] at h₁ h₀
  let k := minContent V + ((i + 1 : ℕ) : ℤ)
  have hk : k - 1 = minContent V + (i : ℤ) := by dsimp [k]; omega
  have h := ((isConnectedSkew_iff_diagonal.mp hV).2.2.2.1 k h₁ (hk.symm ▸ h₀)).1
  simp only [bitA, mem_insert, mem_singleton, hk] at h
  exact h

private theorem outer_displacement {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) {i : ℕ} (hi : i + 1 < span V) :
    (emptyMarkH U.cells).origin V (outerCell V (i + 1)) -
        (emptyMarkH U.cells).origin V (outerCell V i) =
      if outerEdge V i = .horizontal then vH U.cells else vH U.cells - eCell := by
  have hr := outer_row_step hV hi
  have hform (k : ℕ) : (emptyMarkH U.cells).origin V (outerCell V k) =
      (minContent V + (k : ℤ)) • vH U.cells + (outerCell V k).1 • eCell := by
    simp only [MarkedInner.origin, emptyMarkH, content_outerCell]
  rw [hform, hform, Nat.cast_add, Nat.cast_one]
  unfold outerEdge
  by_cases h : (outerCell V i).1 = (outerCell V (i + 1)).1
  · simp only [← h, ite_true, add_smul, one_smul]
    abel
  · have he : (outerCell V i).1 = (outerCell V (i + 1)).1 + 1 := by omega
    rw [ite_eq_right h]
    simp only [reduceCtorEq, ite_false, he, add_smul, one_smul]
    abel

/-- The displacement in candidate coordinates at the unique boundary
between two consecutive source copies. -/
noncomputable def overlapStep {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner) :
    ℤ × ℤ :=
  ω.v + (emptyMarkH U.cells).origin V (outerCell V 0) -
    (emptyMarkH U.cells).origin V (outerCell V (span V - 1))

theorem content_overlapStep {n : ℕ} (U : Profile n) (V : Diagram) (ω : MarkedInner)
    (hm : 0 < span V) (hp : ω.period = (span V : ℤ) * U.xi 0 - ω.width) :
    content (overlapStep U V ω) = U.xi 0 - ω.width := by
  unfold overlapStep
  rw [MarkedInner.content_sub, content_add, MarkedInner.content_origin, MarkedInner.content_origin,
    empty_period_profile, content_outerCell, content_outerCell,
    ← show ω.period = content ω.v from rfl, hp,
    Nat.cast_sub (show 1 ≤ span V by omega), Nat.cast_one, Nat.cast_zero]
  ring

/-- The two-copy displacement is the actual horizontal join, the actual
vertical join, or the actual overlap step, before any Schur substitution. -/
theorem nested_adjacent_displacement {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hm : 0 < span V) (ω : MarkedInner) (t : ℤ × ℤ) (i : ℕ) :
    nestedOrigin U V ω t (i + 1) - nestedOrigin U V ω t i =
      match nestedEdge V i with
      | .horizontal => vH U.cells
      | .vertical => vH U.cells - eCell
      | .overlap => overlapStep U V ω := by
  have hs := quotient_succ i (span V) hm
  by_cases h : i % span V + 1 = span V
  · simp only [ite_eq_left h] at hs
    have hmod : i % span V = span V - 1 := by omega
    have hed : nestedEdge V i = .overlap := ite_eq_left h
    rw [hed]
    simp only [nestedOrigin, hs.1, hs.2, hmod, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul, overlapStep]
    abel
  · simp only [ite_eq_right h] at hs
    have hmod : i % span V + 1 < span V := by have := Nat.mod_lt i hm; omega
    have hed : nestedEdge V i = outerEdge V (i % span V) := ite_eq_right h
    rw [hed]
    simp only [nestedOrigin, hs.1, hs.2]
    let m := span V
    have he := outer_displacement U hV hmod
    have hcancel : ((i / m : ℕ) : ℤ) • ω.v + t +
          (emptyMarkH U.cells).origin V (outerCell V (i % m + 1)) -
        (((i / m : ℕ) : ℤ) • ω.v + t +
          (emptyMarkH U.cells).origin V (outerCell V (i % m))) =
        (emptyMarkH U.cells).origin V (outerCell V (i % m + 1)) -
          (emptyMarkH U.cells).origin V (outerCell V (i % m)) := by abel
    dsimp only [m] at hcancel
    rw [hcancel, he]
    cases he' : outerEdge V (i % span V) with
    | horizontal => simp
    | vertical => simp
    | overlap => exact False.elim (outerEdge_not_overlap V _ he')

private theorem horizontal_closure_union {n : ℕ} (U : Profile n) :
    originalHorizontalClosure U = U.cells ∪ translate (vH U.cells) U.cells := by
  let η := emptyMarkH U.cells
  change η.compose (horizontalRow 2) = _
  rw [η.compose_horizontalRow (by decide : 1 ≤ (2 : ℕ))]
  simp only [rowCopies, show (2 : ℕ) = (0 + 1) + 1 from rfl, range_add_one, range_zero,
    biUnion_insert, biUnion_empty, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul,
    CornerGluing.translate_zero, empty_union, η, emptyMarkH, union_comm]

private theorem translates_union (D : Diagram) (a b : ℤ × ℤ) :
    translate a D ∪ translate b D =
      translate a (D ∪ translate (b - a) D) := by
  ext x
  simp only [mem_union, mem_translate]
  have he : x - a - (b - a) = x - b := by abel
  rw [he]

/-- Each adjacent pair in the actual array is a translate of the appropriate
literal two-copy closure. Its label is not inferred from a determinant. -/
theorem nested_edge_cells {n : ℕ} (U : Profile n) {V : Diagram}
    (hV : IsConnectedSkew V) (hm : 0 < span V) (ω : MarkedInner) (t : ℤ × ℤ) (i : ℕ) :
    let a := nestedOrigin U V ω t i
    let b := nestedOrigin U V ω t (i + 1)
    translate a U.cells ∪ translate b U.cells = translate a
      (match nestedEdge V i with
        | .horizontal => originalHorizontalClosure U
        | .vertical => originalVerticalClosure U
        | .overlap => U.cells ∪ translate (overlapStep U V ω) U.cells) := by
  dsimp only []
  rw [translates_union, nested_adjacent_displacement U hV hm]
  cases nestedEdge V i <;>
    simp only [horizontal_closure_union, originalVerticalClosure_union]

/-- Every edge of one actual ribbon is horizontal or vertical. -/
theorem outer_edge_counts_add (V : Diagram) :
    #{i ∈ range (span V - 1) | outerEdge V i = .horizontal} +
      #{i ∈ range (span V - 1) | outerEdge V i = .vertical} = span V - 1 := by
  let S := range (span V - 1)
  have he : S.filter (fun i => outerEdge V i = .vertical) =
      S.filter (fun i => ¬ outerEdge V i = .horizontal) := by
    ext i
    simp only [mem_filter]
    rcases h : outerEdge V i with _ | _ | _
    · simp
    · simp
    · exact (outerEdge_not_overlap V i h).elim
  rw [he, card_filter_add_card_filter_not, card_range]

private theorem two_index_band (j : ℕ) : Icc j (j + 1) = {j, j + 1} := by
  ext i
  simp only [mem_Icc, mem_insert, mem_singleton]
  omega

open SkewPeriodComparison.SquareCapRoot (OppositeFrame) in
set_option maxHeartbeats 2000000 in
/-- The actual landed source supplies the normalized prefix and edge profiles,
each opposite-end frame, and all three exact edge multiplicities for its row
probe. Complete source end bands are hypotheses; no candidate overlap,
singleton, frame, or literal repetition is a hypothesis. -/
theorem nested_source_frames {n : ℕ} (U : Profile (n + 1)) {V : Diagram} {ω : MarkedInner}
    (hω : ω.IsLegal) (hV : IsConnectedSkew V) (hcard : V.card = span V) (hm : 2 ≤ span V)
    (t : ℤ × ℤ) (hE : ω.E = translate t ((emptyMarkH U.cells).compose V))
    (hw : (ω.width : ℤ) < U.xi 0)
    (hLo : ω.E.filter (fun x => minContent ω.E ≤ content x ∧
      content x < minContent ω.E + ω.width) = ω.W)
    (hHi : ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x ∧
      content x < minContent ω.E + ω.period + ω.width) = ω.upper)
    (b : ℕ) :
    let r := b + 1
    let h := r * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
    let z := r * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
    let N := h + z + b
    content (overlapStep U V ω) = U.xi 0 - ω.width ∧
    (U.cells.filter (fun x => U.xi 0 - ω.width ≤ content x ∧ content x < U.xi 0) =
      translate (overlapStep U V ω) (U.cells.filter (fun x => 0 ≤ content x ∧ content x < ω.width))) ∧
    ∃ P E : ℕ → Σ k : ℕ, Profile k,
      (P 0).2.schur = U.schur ∧
      (∃ a, ω.compose (horizontalRow r) = translate a (P N).2.cells) ∧
      (∀ j < N, OppositeFrame U (E j).2 (P j).2 (P (j + 1)).2) ∧
      (∀ j < N, ∃ a : ℤ × ℤ,
        (match nestedEdge V j with
          | .horizontal => originalHorizontalClosure U
          | .vertical => originalVerticalClosure U
          | .overlap => U.cells ∪ translate (overlapStep U V ω) U.cells) =
          translate a (E j).2.cells) ∧
      #{j ∈ range N | nestedEdge V j = .horizontal} = h ∧
      #{j ∈ range N | nestedEdge V j = .vertical} = z ∧
      #{j ∈ range N | nestedEdge V j = .overlap} = b := by
  let r := b + 1
  let h := r * #{i ∈ range (span V - 1) | outerEdge V i = .horizontal}
  let z := r * #{i ∈ range (span V - 1) | outerEdge V i = .vertical}
  let N := h + z + b
  let G := ω.compose (horizontalRow r)
  let v := nestedOrigin U V ω t
  change content (overlapStep U V ω) = U.xi 0 - ω.width ∧ _ ∧ ∃ P E : ℕ → Σ k : ℕ, Profile k, _
  have hm₀ : 0 < span V := by omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hp := source_period_of_landing U hω hV t hE
  have hCount := outer_edge_counts_add V
  have hN : N = r * span V - 1 := by
    dsimp only [N, h, z]
    rw [← Nat.mul_add, hCount, Nat.mul_sub, Nat.mul_one]
    have he : r ≤ r * span V := Nat.le_mul_of_pos_right _ hm₀
    dsimp only [r] at he ⊢
    omega
  have hOverlap := content_overlapStep U V ω hm₀ hp
  refine ⟨hOverlap, ?_, ?_⟩
  · let a := t + (emptyMarkH U.cells).origin V (outerCell V (span V - 1))
    let c := t + (emptyMarkH U.cells).origin V (outerCell V 0)
    let L := U.cells.filter fun x => content x < (ω.width : ℤ)
    let R := U.cells.filter fun x => U.xi 0 - ω.width ≤ content x
    obtain ⟨hW, hUpper⟩ := landed_source_caps U hω hV hcard hm₀ t hE hw hLo hHi
    change ω.W = translate c L at hW
    change ω.upper = translate a R at hUpper
    rw [MarkedInner.upper, hW, CornerGluing.translate_translate] at hUpper
    have hStep : -a + (ω.v + c) = overlapStep U V ω := by
      dsimp only [a, c, overlapStep]
      abel
    have he := congrArg (CornerGluing.translate (-a)) hUpper.symm
    rw [CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero,
      CornerGluing.translate_translate, hStep] at he
    have hR : U.cells.filter (fun x => U.xi 0 - ω.width ≤ content x ∧ content x < U.xi 0) = R := by
      ext x
      simp only [R, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (U.content_bounds_cells h.1).2⟩⟩
    have hL : U.cells.filter (fun x => 0 ≤ content x ∧ content x < ω.width) = L := by
      ext x
      simp only [L, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (U.content_bounds_cells h.1).1, h.2⟩⟩
    rwa [hR, hL]
  · obtain ⟨hG, hSingle⟩ := nested_row_bands U hω hV hcard hm t hE hw hLo hHi hr
    change G = (Icc 0 (r * span V - 1)).biUnion (fun i => translate (v i) U.cells) at hG
    rw [← hN] at hG hSingle
    have hParent := hω.isConnectedSkew_compose_horizontalRow_all hr
    change IsConnectedSkew G at hParent
    rw [hG] at hParent
    have hlo (i : ℕ) (hi : i ≤ N) :
        diagLo ((Icc 0 N).biUnion (fun j => translate (v j) U.cells)) (content (v i)) =
          diagHi ((Icc 0 N).biUnion (fun j => translate (v j) U.cells)) (content (v i)) := by
      rw [← hG]
      exact (hSingle i hi).1
    have hhi (i : ℕ) (hi : i ≤ N) :
        diagLo ((Icc 0 N).biUnion (fun j => translate (v j) U.cells)) (content (v i) + U.xi 0 - 1) =
          diagHi ((Icc 0 N).biUnion (fun j => translate (v j) U.cells)) (content (v i) + U.xi 0 - 1) := by
      rw [← hG]
      exact (hSingle i hi).2
    have hm' := (nested_origin_order U V ω t hm₀ hw hp).monotone
    obtain ⟨P, E, hP, hEP, hStart, hFrames⟩ :=
      frames_from_literal_chain U v N hParent (fun a c hac _ => hm' hac)
        (fun i _ => nested_origin_nonadjacent U V ω t hm hw.le hp i)
        (fun i _ => nested_adjacent_overlap U hω hV hcard hm₀ t hE hw hLo hHi i) hlo hhi
    have hTerminal := hP N le_rfl
    have hCounts := nested_edge_counts V hm₀ hr
    rw [← hN] at hCounts
    refine ⟨P, E, hStart, ?_, hFrames, ?_, hCounts.1, hCounts.2.1, ?_⟩
    · change ∃ x, (Icc 0 N).biUnion (fun i => translate (v i) U.cells) =
        translate x (P N).2.cells at hTerminal
      rw [← hG] at hTerminal
      exact hTerminal
    · intro i hi
      obtain ⟨x, hx⟩ := hEP i hi
      change (Icc i (i + 1)).biUnion (fun j => translate (v j) U.cells) =
        translate x (E i).2.cells at hx
      rw [two_index_band, biUnion_insert, singleton_biUnion,
        nested_edge_cells U hV hm₀ ω t i] at hx
      refine ⟨x - v i, ?_⟩
      have he := congrArg (CornerGluing.translate (-(v i))) hx
      change CornerGluing.translate (-(v i)) (CornerGluing.translate (v i) _) =
        CornerGluing.translate (-(v i)) (CornerGluing.translate x _) at he
      simpa only [CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero,
        sub_eq_add_neg, add_comm (-(v i)) x] using he
    · simpa only [r, Nat.add_sub_cancel] using hCounts.2.2

end SkewPeriodComparison.SquareCapNestedChain
