/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Profile
import SkewGluing.CellProfile
import SkewGluing.Composition
import SkewGluing.Local.Final
import SkewGluing.OlsonHarris

/-!
# Horizontal end marks on thickened ribbons

The end strips and ordinary composition in `lem:end-marks` and `eq:lift`.
-/

namespace SkewRibbonThickening

open SkewGluing

private theorem mem_thickening {n : ℕ} (P : Profile n) (w : ℕ) (x : ℤ × ℤ) :
    x ∈ (thickening w P).cells ↔
      ∃ i : Fin (n + 1), (i : ℤ) = x.1 ∧ P.zeta i ≤ content x ∧ content x < P.xi i + w := by
  obtain ⟨a,b⟩ := x
  rw [Profile.mem_cells, (thickening_beta w P).1, (thickening_beta w P).2]
  simp only [content]
  exact exists_congr (fun i => and_congr_right (fun h => by omega))

/-- Extend every cell by the horizontal offsets from zero to the width, inclusive. -/
def horizontalExtension (w : ℕ) (D : Diagram) : Diagram :=
  (Finset.Icc (0 : ℤ) w).biUnion (fun k => translate (0, k) D)

private theorem mem_horizontalExtension {w : ℕ} {D : Diagram} {x : ℤ × ℤ} :
    x ∈ horizontalExtension w D ↔ ∃ k : ℤ, 0 ≤ k ∧ k ≤ w ∧ x - (0, k) ∈ D := by
  simp only [horizontalExtension, Finset.mem_biUnion, Finset.mem_Icc, mem_translate, and_assoc]

/-- Thickening a connected row profile is horizontal extension of its cell set. -/
theorem horizontalExtension_cells {n : ℕ} (P : Profile n) (w : ℕ) :
    horizontalExtension w P.cells = (thickening w P).cells := by
  ext x
  obtain ⟨a,b⟩ := x
  rw [mem_horizontalExtension, mem_thickening]
  simp only [show ∀ k : ℤ, (a,b) - (0,k) = (a,b-k) by intro k; exact Prod.ext (sub_zero _) rfl,
    Profile.mem_cells, content]
  constructor
  · rintro ⟨k, hk, hkw, i, hi, hlo, hhi⟩
    exact ⟨i, hi, by omega, by omega⟩
  · rintro ⟨i, hi, hlo, hhi⟩
    have hlen := P.xi_sub_zeta i
    have hpos := P.r_pos i
    refine ⟨max 0 (b - (P.xi i + i - 1)), ?_, ?_, i, hi, ?_, ?_⟩ <;> omega

/-- The horizontal strip on row `a` in the half-open column interval starting at `b`. -/
def endStrip (a b : ℤ) (w : ℕ) : Diagram :=
  (Finset.Ico b (b + w)).image (fun j => (a, j))

private theorem mem_endStrip {a b : ℤ} {w : ℕ} {x : ℤ × ℤ} :
    x ∈ endStrip a b w ↔ x.1 = a ∧ b ≤ x.2 ∧ x.2 < b + w := by
  obtain ⟨i,j⟩ := x
  simp only [endStrip, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨rfl, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨j, hk, h.symm, rfl⟩

/-- The HH end mark in the canonical profile coordinates. The inner ribbon is `P`. -/
def endMark {n : ℕ} (P : Profile n) (w : ℕ) : MarkedInner where
  E := (thickening w P).cells
  W := endStrip n n w
  v := (- (n : ℤ), P.xi 0 - n)
  case := .a

private theorem endMark_lower {n : ℕ} (P : Profile (n + 1)) (w : ℕ) :
    (endMark P w).W = endStrip ((n : ℤ) + 1) ((n : ℤ) + 1) w := by
  change endStrip ((n + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) w = _
  rw [Nat.cast_add, Nat.cast_one]

private theorem endMark_body {n : ℕ} (P : Profile n) (w : ℕ) :
    (endMark P w).E = (thickening w P).cells := rfl

@[simp] theorem endMark_period {n : ℕ} (P : Profile n) (w : ℕ) :
    (endMark P w).period = P.xi 0 := by
  change P.xi 0 - (n : ℤ) - (-(n : ℤ)) = P.xi 0
  omega

/-- The upper copy is the rightmost strip, on the top row. -/
theorem endMark_upper {n : ℕ} (P : Profile n) (w : ℕ) :
    (endMark P w).upper = endStrip 0 (P.xi 0) w := by
  ext x
  change x ∈ translate (-(n : ℤ), P.xi 0 - n) (endStrip n n w) ↔ _
  rw [mem_translate, mem_endStrip, mem_endStrip]
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

private theorem strip_contents (a b : ℤ) (w : ℕ) :
    contents (endStrip a b w) = Finset.Ico (b - a) (b - a + w) := by
  ext k
  rw [mem_contents_iff, Finset.mem_Ico]
  simp only [mem_endStrip]
  constructor
  · rintro ⟨i, rfl, hi⟩
    omega
  · intro h
    exact ⟨a, rfl, by omega, by omega⟩

@[simp] theorem endMark_width {n : ℕ} (P : Profile n) (w : ℕ) :
    (endMark P w).width = w := by
  change (contents (endStrip n n w)).card = w
  rw [strip_contents, Int.card_Ico]
  omega

private theorem endMark_content_bounds {n : ℕ} {P : Profile n} {w : ℕ} {x : ℤ × ℤ}
    (hx : x ∈ (endMark P w).E) : 0 ≤ content x ∧ content x < P.xi 0 + w := by
  obtain ⟨i, _, hlo, hhi⟩ := (mem_thickening P w x).mp hx
  have h₁ := P.zeta_nonneg i
  have h₂ := P.xi_strictAnti.antitone (Fin.zero_le i)
  omega

private theorem endMark_bottom_iff {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hb : w < P.r (Fin.last (n + 1))) (hg : ∀ j, P.g j = 0) (x : ℤ × ℤ) :
    x ∈ (endMark P w).W ↔ x ∈ (endMark P w).E ∧ content x < w := by
  let j : Fin (n + 1) := Fin.last n
  have hj : j.succ = Fin.last (n + 1) := by apply Fin.ext; rfl
  have hz : P.zeta j.castSucc = (P.r (Fin.last (n + 1)) : ℤ) := by
    have h := P.zeta_castSucc j
    rw [hj, P.zeta_last, hg j] at h
    simpa using h
  rw [endMark_lower, endMark_body, mem_endStrip, mem_thickening]
  constructor
  · rintro ⟨hx, hlo, hhi⟩
    have hr : ((Fin.last (n + 1) : Fin (n + 2)) : ℤ) = x.1 := by simpa using hx.symm
    have hxi := P.xi_sub_zeta (Fin.last (n + 1))
    rw [P.zeta_last] at hxi
    unfold content
    exact ⟨⟨Fin.last _, hr, by rw [P.zeta_last]; omega, by omega⟩, by omega⟩
  · rintro ⟨⟨i, hi, hlo, _⟩, hhi⟩
    have hilast : i = Fin.last (n + 1) := by
      by_contra hne
      have hle : i ≤ j.castSucc := by
        have hi' := i.isLt
        have hv : i.val ≠ n + 1 := fun e => hne (Fin.ext e)
        change i.val ≤ n
        omega
      have := P.zeta_strictAnti.antitone hle
      omega
    subst i
    rw [P.zeta_last] at hlo
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at hi ⊢
    unfold content at hlo hhi
    omega

private theorem endMark_top_iff {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (ht : w < P.r 0) (hg : ∀ j, P.g j = 0) (x : ℤ × ℤ) :
    x ∈ (endMark P w).upper ↔ x ∈ (endMark P w).E ∧ P.xi 0 ≤ content x := by
  let j : Fin (n + 1) := 0
  have hzero : j.castSucc = 0 := by apply Fin.ext; rfl
  have hxj : P.xi j.succ = P.zeta 0 := by
    have h := P.xi_succ_sub_zeta_castSucc j
    rw [hzero, hg j] at h
    omega
  have hlen := P.xi_sub_zeta 0
  rw [endMark_upper]
  change x ∈ endStrip 0 (P.xi 0) w ↔ x ∈ (thickening w P).cells ∧ P.xi 0 ≤ content x
  rw [mem_endStrip, mem_thickening]
  constructor
  · rintro ⟨hr, hlo, hhi⟩
    refine ⟨⟨0, by simpa using hr.symm, ?_, ?_⟩, ?_⟩ <;> unfold content <;> omega
  · rintro ⟨⟨i, hi, _, hhi⟩, hlo⟩
    have hizero : i = 0 := by
      by_contra hne
      have hle : j.succ ≤ i := by
        have hv : i.val ≠ 0 := fun e => hne (Fin.ext e)
        change 1 ≤ i.val
        omega
      have := P.xi_strictAnti.antitone hle
      omega
    subst i
    simp only [Fin.val_zero, Nat.cast_zero] at hi
    unfold content at hlo hhi
    omega

/-- Lower and upper marks are exactly the first and last content strips. -/
theorem endMark_end_strips {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0) (hg : ∀ j, P.g j = 0) :
    (∀ x, x ∈ (endMark P w).W ↔ x ∈ (endMark P w).E ∧ content x < w) ∧
    (∀ x, x ∈ (endMark P w).upper ↔ x ∈ (endMark P w).E ∧ P.xi 0 ≤ content x) :=
  ⟨endMark_bottom_iff P w hb hg, endMark_top_iff P w ht hg⟩

private theorem endMark_sw_ne {n : ℕ} (P : Profile n) (w : ℕ) :
    sw (endMark P w).E = ((n : ℤ), (n : ℤ)) ∧
    ne (endMark P w).E = (0, P.xi 0 + w - 1) := by
  let E := (endMark P w).E
  have hE : IsConnectedSkew E := (thickening w P).isConnectedSkew_cells
  have hs : ((n : ℤ), (n : ℤ)) ∈ E := (thickening w P).mem_cells_diag
  have hn : ((0 : ℤ), P.xi 0 + w - 1) ∈ E := by
    apply (mem_thickening P w _).mpr
    have h := P.xi_sub_zeta 0
    have hp := P.r_pos 0
    refine ⟨0, by simp, ?_, ?_⟩ <;> simp only [content, sub_zero] <;> omega
  have hmin : minContent E = 0 := by
    apply le_antisymm
    · simpa [content] using minContent_le (content_mem_contents hs)
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hE.2.1)
      rw [← he]
      exact (endMark_content_bounds hx).1
  have hmax : maxContent E = P.xi 0 + w - 1 := by
    apply le_antisymm
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (maxContent_mem hE.2.1)
      have := (endMark_content_bounds (P := P) (w := w) hx).2
      omega
    · simpa [content] using le_maxContent (content_mem_contents hn)
  exact ⟨(MarkedInner.eq_sw_of_content hE hs (by simp [hmin, content])).symm,
    (MarkedInner.eq_ne_of_content hE hn (by simp [hmax, content])).symm⟩

private theorem endMark_initial_row {n : ℕ} (P : Profile n) (w : ℕ) :
    IsConnectedSkew (endMark P w).W ↔ 0 < w := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.2.1
    have := (mem_endStrip (a := n) (b := n) (w := w)).mp hx
    omega
  · intro hw
    let U : Profile 0 := ribbonProfile (fun _ => w) (fun _ => hw)
    have hz : U.zeta 0 = 0 := U.zeta_last
    have hx : U.xi 0 = (w : ℤ) := by rw [Profile.xi, hz, zero_add]; rfl
    have hs : (endMark P w).W = translate (n, n) U.cells := by
      ext ⟨a,b⟩
      change (a,b) ∈ endStrip n n w ↔ _
      rw [mem_endStrip, mem_translate,
        show (a,b) - ((n : ℤ), (n : ℤ)) = (a - n, b - n) by rfl, Profile.mem_cells]
      constructor
      · rintro ⟨ha, hl, hh⟩
        refine ⟨0, ?_, ?_, ?_⟩
        · simp
          omega
        · simp [hz]; omega
        · simp [hx]; omega
      · rintro ⟨i, hi, hl, hh⟩
        have hi0 : i = 0 := by apply Fin.ext; have := i.isLt; simp
        subst i
        simp only [Fin.val_zero, Nat.cast_zero, hz, hx, add_zero] at hi hl hh
        omega
    rw [hs]
    exact isConnectedSkew_translate _ U.isConnectedSkew_cells

private theorem endMark_narrow {n : ℕ} (P : Profile n) (w : ℕ)
    (ht : w < P.r 0) : (endMark P w).IsNarrow := by
  have h := P.xi_sub_zeta 0
  have hz := P.zeta_nonneg 0
  unfold MarkedInner.IsNarrow
  rw [endMark_width, endMark_period]
  omega

private theorem endMark_attachments {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hg : ∀ j, P.g j = 0) : (endMark P w).AttachmentMatches := by
  let ω := endMark P w
  have hq : (w : ℤ) < P.xi 0 := by
    have h := P.xi_sub_zeta 0
    have hz := P.zeta_nonneg 0
    omega
  have hm (x : ℤ × ℤ) : x ∈ ω.middle ↔ x ∈ ω.E ∧ (w : ℤ) ≤ content x ∧ content x < P.xi 0 := by
    simp only [MarkedInner.middle, Finset.mem_sdiff, Finset.mem_union, not_or,
      endMark_bottom_iff P w hb hg, endMark_top_iff P w ht hg, ω]
    constructor
    · rintro ⟨hE, h₁, h₂⟩
      exact ⟨hE, le_of_not_gt (fun h => h₁ ⟨hE, h⟩), lt_of_not_ge (fun h => h₂ ⟨hE, h⟩)⟩
    · rintro ⟨hE, h₁, h₂⟩
      exact ⟨hE, fun h => (not_lt_of_ge h₁) h.2, fun h => (not_le_of_gt h₂) h.2⟩
  have hbottom : ((n + 1 : ℤ), (n : ℤ) + 1 + w) ∈ ω.middle := by
    rw [hm]
    have hx := P.xi_sub_zeta (Fin.last (n + 1))
    rw [P.zeta_last] at hx
    refine ⟨(mem_thickening P w _).mpr ⟨Fin.last _, by simp, ?_, ?_⟩, ?_, ?_⟩
    · simp [P.zeta_last, content]
    all_goals simp only [content] <;> omega
  have htop : ((0 : ℤ), P.xi 0 - 1) ∈ ω.middle := by
    rw [hm]
    have hx := P.xi_sub_zeta 0
    have hp := P.r_pos 0
    refine ⟨(mem_thickening P w _).mpr ⟨0, by simp, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [content, sub_zero] <;> omega
  have hmin : minContent ω.middle = w := by
    apply le_antisymm
    · have h := minContent_le (content_mem_contents hbottom)
      simp only [content] at h
      omega
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem ⟨_, hbottom⟩)
      rw [← he]
      exact ((hm x).mp hx).2.1
  have hmax : maxContent ω.middle = P.xi 0 - 1 := by
    apply le_antisymm
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (maxContent_mem ⟨_, htop⟩)
      have := ((hm x).mp hx).2.2
      omega
    · simpa [content] using le_maxContent (content_mem_contents htop)
  change ω.AttachmentMatches
  refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨_, hbottom, ?_, ?_⟩
    · rw [hmin]
      simp only [content]
      omega
    · exact (mem_endStrip (a := (n : ℤ) + 1) (b := (n : ℤ) + 1) (w := w)
        (x := ((n : ℤ) + 1, (n : ℤ) + 1 + w - 1))).mpr ⟨rfl, by omega, by omega⟩
  · refine ⟨_, htop, by simp [content, hmax], ?_⟩
    change _ ∈ (endMark P w).upper
    rw [endMark_upper, mem_endStrip]
    omega
  all_goals simp [ω, endMark]

private theorem endMark_wellFormed {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hg : ∀ j, P.g j = 0) : (endMark P w).IsWellFormed := by
  let ω := endMark P w
  have hW := (endMark_initial_row P w).mpr hw
  refine ⟨(thickening w P).isConnectedSkew_cells, Or.inr
    ⟨hW.2.1, hW, fun x hx => ((endMark_bottom_iff P w hb hg x).mp hx).1,
      fun x hx => ((endMark_top_iff P w ht hg x).mp hx).1, ?_, ?_,
      endMark_attachments P w hw hb ht hg⟩⟩
  · rw [(endMark_sw_ne P w).1, endMark_lower, Nat.cast_add, Nat.cast_one]
    exact (mem_endStrip (a := (n : ℤ) + 1) (b := (n : ℤ) + 1) (w := w)
      (x := ((n : ℤ) + 1, (n : ℤ) + 1))).mpr ⟨rfl, le_rfl, by omega⟩
  · rw [(endMark_sw_ne P w).2, endMark_upper, mem_endStrip]
    exact ⟨rfl, by omega, by omega⟩

private theorem endMark_maximal {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hb : w < P.r (Fin.last (n + 1))) (hg : ∀ j, P.g j = 0) : (endMark P w).IsMaximal := by
  intro U hUE hWU _ hcu
  exfalso
  refine (Finset.ssubset_iff_subset_ne.mp hWU).2 (Finset.Subset.antisymm hWU.subset ?_)
  intro x hx
  have hc := content_mem_contents hx
  rw [hcu] at hc
  rw [endMark_lower, strip_contents, Finset.mem_Ico] at hc
  exact (endMark_bottom_iff P w hb hg x).mpr
    ⟨Finset.mem_powerset.mp hUE hx, by omega⟩

private theorem endMark_periodic_row {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0) (hg : ∀ j, P.g j = 0)
    {x : ℤ × ℤ} (hx : x ∈ (endMark P w).periodicUnion)
    (h₀ : 0 ≤ content x) (hw : content x < w) : x.1 = (n : ℤ) + 1 := by
  let ω := endMark P w
  obtain ⟨k, hk⟩ := hx
  have hq : (w : ℤ) < P.xi 0 := by
    have h := P.xi_sub_zeta 0
    have hz := P.zeta_nonneg 0
    omega
  have hc : content (x - k • ω.v) = content x - k * P.xi 0 := by
    rw [MarkedInner.content_sub, MarkedInner.content_smul]
    exact congrArg (fun q : ℤ => content x - k * q) (endMark_period P w)
  have hbounds := endMark_content_bounds hk
  change 0 ≤ content (x - k • ω.v) ∧ content (x - k • ω.v) < P.xi 0 + w at hbounds
  rw [hc] at hbounds
  have hidx := MarkedInner.periodic_index (c0 := 0) (q := P.xi 0) (w := w)
    (yc := content x) (j := k) (by omega) hq h₀ (by omega) (by omega) (by omega)
  rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
  · have hu := (endMark_top_iff P w ht hg _).mpr ⟨hk, by rw [hc]; simp <;> omega⟩
    rw [endMark_upper, mem_endStrip] at hu
    have hu₁ := hu.1
    change (x - (-1 : ℤ) • ω.v).1 = 0 at hu₁
    simp [ω, endMark] at hu₁
    omega
  · simp only [zero_smul, sub_zero] at hk
    have hl := (endMark_bottom_iff P w hb hg x).mpr ⟨hk, hw⟩
    rw [endMark_lower, mem_endStrip] at hl
    exact hl.1

private theorem periodicUnion_sub_smul (ω : MarkedInner) (k : ℤ) {x : ℤ × ℤ}
    (hx : x ∈ ω.periodicUnion) : x - k • ω.v ∈ ω.periodicUnion := by
  obtain ⟨j, hj⟩ := hx
  refine ⟨j - k, ?_⟩
  rwa [sub_smul, show x - k • ω.v - (j • ω.v - k • ω.v) = x - j • ω.v by abel]

/-- Every hatted copy of the horizontal end mark is empty. -/
theorem endMark_hat_empty {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0) (hg : ∀ j, P.g j = 0)
    (m : ℤ) : (endMark P w).hatMark (translate (m • (endMark P w).v) (endMark P w).W) = ∅ := by
  let ω := endMark P w
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change (x ∈ ω.periodicUnion ∧ x + eCell ∈ translate (m • ω.v) ω.W) ∨
    (x ∈ translate (m • ω.v) ω.W ∧ x + eCell ∈ ω.periodicUnion) at hx
  have hstrip (z : ℤ × ℤ) (hz : z ∈ ω.W) :
      z.1 = (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ z.2 ∧ z.2 < (n : ℤ) + 1 + w :=
    (mem_endStrip (a := (n : ℤ) + 1) (b := (n : ℤ) + 1) (w := w)).mp hz
  have hcontent (z : ℤ × ℤ) (hz : z ∈ ω.W) : 0 ≤ content z ∧ content z < w := by
    obtain ⟨hr, hl, hh⟩ := hstrip z hz
    unfold content
    omega
  have hrow (z : ℤ × ℤ) (hz : z ∈ ω.W) : z.1 = (n : ℤ) + 1 := (hstrip z hz).1
  let y := x - m • ω.v
  have hy : x + eCell - m • ω.v = y + eCell := by dsimp [y]; abel
  rcases hx with ⟨hper, hmark⟩ | ⟨hmark, hper⟩
  · rw [mem_translate, hy] at hmark
    have hc := hcontent _ hmark
    rw [MarkedInner.content_eCell_add] at hc
    have h₁ := endMark_periodic_row P w hb ht hg (periodicUnion_sub_smul ω m hper) hc.1 hc.2
    have h₂ := hrow _ hmark
    change y.1 = _ at h₁
    simp only [Prod.fst_add, eCell] at h₂
    omega
  · rw [mem_translate] at hmark
    have hper' := periodicUnion_sub_smul ω m hper
    rw [hy] at hper'
    have hc := hcontent _ hmark
    have h₁ := endMark_periodic_row P w hb ht hg hper'
      (by rw [MarkedInner.content_eCell_add]; exact hc.1)
      (by rw [MarkedInner.content_eCell_add]; exact hc.2)
    have h₂ := hrow _ hmark
    change y.1 = _ at h₂
    simp only [Prod.fst_add, eCell] at h₁
    omega

private theorem endMark_cropped_connected {n : ℕ} (P : Profile (n + 1))
    (w b t : ℕ) (hb : b ≤ w) (ht : t ≤ w) (hbP : w < P.r (Fin.last (n + 1)))
    (htP : w < P.r 0) (hg : ∀ j, P.g j = 0) :
    IsConnectedSkew ((endMark P w).E \
      (endStrip (n + 1) (n + 1) b ∪ endStrip 0 (P.xi 0 + w - t) t)) := by
  let L (i : Fin (n + 2)) : ℕ := if i = Fin.last (n + 1) then b else 0
  let U (i : Fin (n + 2)) : ℕ := if i = 0 then t else 0
  have hL (i : Fin (n + 2)) : L i + U i ≤ w := by
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    by_cases hl : i = Fin.last (n + 1)
    · subst i
      simpa [L, U, Ne.symm hne] using hb
    · by_cases hu : i = 0
      · simpa [L, U, hl, hu] using ht
      · simp [L, U, hl, hu]
  have hLt (i : Fin (n + 2)) : L i + U i < P.r i := by
    rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hl
    · exact (hL _).trans_lt hbP
    rcases eq_or_ne i 0 with rfl | hu
    · exact (hL _).trans_lt htP
    · simpa [L, U, hl, hu] using P.r_pos i
  let Q : Profile (n + 1) :=
    { r := fun i => P.r i + w - (L i + U i)
      g := fun j => P.g j + w
      r_pos := fun i => by have := P.r_pos i; have := hL i; omega
      g_lt_castSucc := fun j => by have := hLt j.castSucc; rw [hg j]; omega
      g_lt_succ := fun j => by have := hLt j.succ; rw [hg j]; omega }
  let z (i : Fin (n + 2)) : ℤ := P.zeta i + L i - b
  let a (i : Fin (n + 2)) : ℤ := P.xi i + w - U i - b
  have hβ : a = Q.xi ∧ z = Q.zeta := by
    apply Q.eq_beta_of_equations
    · simp [z, L, P.zeta_last]
    · intro i
      have h₁ := P.xi_sub_zeta i
      have h₂ := hL i
      change a i - z i = ((P.r i + w - (L i + U i) : ℕ) : ℤ)
      dsimp [a, z]
      omega
    · intro j
      have he := P.xi_succ_sub_zeta_castSucc j
      have h₁ : j.succ ≠ (0 : Fin (n + 2)) := by intro h; simpa using congrArg Fin.val h
      have h₂ : j.castSucc ≠ Fin.last (n + 1) := by
        intro h
        have hj := j.isLt
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      change a j.succ - z j.castSucc = ((P.g j + w : ℕ) : ℤ)
      simp only [a, z, L, U, h₁, h₂, ite_false, Nat.cast_zero]
      omega
  have heq : (endMark P w).E \
      (endStrip (n + 1) (n + 1) b ∪ endStrip 0 (P.xi 0 + w - t) t) =
        translate (0, (b : ℤ)) Q.cells := by
    ext x
    obtain ⟨u,v⟩ := x
    change (u,v) ∈ (thickening w P).cells \ _ ↔ _
    rw [Finset.mem_sdiff, Finset.mem_union, mem_endStrip, mem_endStrip, mem_thickening,
      mem_translate, show (u,v) - (0,(b : ℤ)) = (u,v-b) by exact Prod.ext (sub_zero _) rfl,
      Profile.mem_cells, ← hβ.1, ← hβ.2]
    simp only [content]
    have eb (i : Fin (n + 2)) (hi : (i : ℤ) = u) :
        i = Fin.last (n + 1) ↔ u = (n : ℤ) + 1 := by
      constructor
      · rintro rfl
        simpa using hi.symm
      · intro h
        apply Fin.ext
        simp only [Fin.val_last]
        omega
    have et (i : Fin (n + 2)) (hi : (i : ℤ) = u) : i = 0 ↔ u = 0 := by
      constructor
      · rintro rfl
        simpa using hi.symm
      · intro h
        apply Fin.ext
        simp only [Fin.val_zero]
        omega
    constructor
    · rintro ⟨⟨i, hi, hl, hh⟩, hcut⟩
      refine ⟨i, hi, ?_, ?_⟩
      · by_cases hb' : i = Fin.last (n + 1)
        · have hu := (eb i hi).mp hb'
          rw [hb', P.zeta_last] at hl
          simp only [z, L, hb', ite_true, P.zeta_last] at *
          omega
        · simp only [z, L, hb', ite_false, Nat.cast_zero]
          omega
      · by_cases ht' : i = 0
        · have hu := (et i hi).mp ht'
          rw [ht'] at hh
          simp only [a, U, ht', ite_true] at *
          omega
        · simp only [a, U, ht', ite_false, Nat.cast_zero]
          omega
    · rintro ⟨i, hi, hl, hh⟩
      have h₁ : (0 : ℤ) ≤ L i := by positivity
      have h₂ : (0 : ℤ) ≤ U i := by positivity
      refine ⟨⟨i, hi, ?_, ?_⟩, ?_⟩
      · dsimp [z] at hl
        omega
      · dsimp [a] at hh
        omega
      · rintro (⟨hu, _, huv⟩ | ⟨hu, hlu, _⟩)
        · have hb' := (eb i hi).mpr (by simpa using hu)
          simp only [z, L, hb', ite_true, P.zeta_last] at *
          omega
        · have ht' := (et i hi).mpr hu
          simp only [a, U, ht', ite_true] at *
          omega
  rw [heq]
  exact isConnectedSkew_translate _ Q.isConnectedSkew_cells

/-- The bottom prefix and top suffix of a thickened ribbon form a legal HH mark. -/
theorem end_mark_legal {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hg : ∀ j, P.g j = 0) : (endMark P w).IsLegal := by
  refine ⟨endMark_wellFormed P w hw hb ht hg, endMark_maximal P w hb hg, endMark_narrow P w ht,
    ⟨?_, ?_⟩, ?_⟩
  · simpa [endMark, endStrip] using
      endMark_cropped_connected P w w 0 le_rfl (Nat.zero_le w) hb ht hg
  · rw [endMark_upper]
    simpa [endStrip] using
      endMark_cropped_connected P w 0 w (Nat.zero_le w) le_rfl hb ht hg
  · intro k m x hx y hy
    rw [endMark_hat_empty P w hb ht hg m] at hy
    exact hy.elim

private theorem endMark_zero_cells {n : ℕ} (P : Profile n) : (endMark P 0).E = P.cells :=
  rfl

/-- At width zero the construction is the ordinary empty HH mark. -/
theorem endMark_zero_empty {n : ℕ} (P : Profile n) : (endMark P 0).IsEmptyMark := by
  refine ⟨?_, ?_, rfl⟩
  · simp [endMark, endStrip]
  · rw [vH, (endMark_sw_ne P 0).1, (endMark_sw_ne P 0).2]
    apply Prod.ext <;> simp [endMark] <;> omega

/-- Cellwise form of `eq:lift`: ordinary composition commutes with horizontal extension
of the inner ribbon, without a normalization translation. -/
theorem end_mark_lift {n : ℕ} (P : Profile n) (w : ℕ) {D : Diagram} (hD : D.Nonempty) :
    (endMark P w).compose D = horizontalExtension w ((endMark P 0).compose D) := by
  have ho (b : ℕ) : ¬ (endMark P b).case.IsMixed := by simp [endMark, AttachCase.IsMixed]
  have hs (d : ℤ × ℤ) : (endMark P w).origin D d = (endMark P 0).origin D d := rfl
  ext x
  rw [MarkedInner.compose_of_ordinary hD (ho w), mem_horizontalExtension]
  constructor
  · rintro ⟨d, hd, hx⟩
    rw [mem_translate] at hx
    change _ ∈ (thickening w P).cells at hx
    rw [← horizontalExtension_cells, mem_horizontalExtension] at hx
    obtain ⟨k, hk, hkw, h⟩ := hx
    refine ⟨k, hk, hkw, ?_⟩
    rw [MarkedInner.compose_of_ordinary hD (ho 0)]
    refine ⟨d, hd, ?_⟩
    rw [mem_translate, endMark_zero_cells, ← hs,
      show x - (0,k) - (endMark P w).origin D d =
        x - (endMark P w).origin D d - (0,k) by abel]
    exact h
  · rintro ⟨k, hk, hkw, hx⟩
    rw [MarkedInner.compose_of_ordinary hD (ho 0)] at hx
    obtain ⟨d, hd, h⟩ := hx
    refine ⟨d, hd, ?_⟩
    rw [mem_translate, endMark_zero_cells, ← hs,
      show x - (0,k) - (endMark P w).origin D d =
        x - (endMark P w).origin D d - (0,k) by abel] at h
    rw [mem_translate]
    change _ ∈ (thickening w P).cells
    rw [← horizontalExtension_cells, mem_horizontalExtension]
    exact ⟨k, hk, hkw, h⟩

/-- The profile form of the lift, for a ribbon composition given in translated normal form. -/
theorem end_mark_lift_translate {n m : ℕ} (P : Profile n) (w : ℕ) {D : Diagram}
    (hD : D.Nonempty) (Q : Profile m) (u : ℤ × ℤ)
    (h : (endMark P 0).compose D = translate u Q.cells) :
    (endMark P w).compose D = translate u (thickening w Q).cells := by
  rw [end_mark_lift P w hD, h, ← horizontalExtension_cells]
  ext x
  simp only [mem_translate, mem_horizontalExtension]
  exact exists_congr (fun k => and_congr_right (fun _ => and_congr_right (fun _ => by
    rw [show x - (0, k) - u = x - u - (0, k) by abel])))

/-- Marked Schur invariance for the two orientations of a thickened ribbon inner. -/
theorem end_mark_schur_eq {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hg : ∀ j, P.g j = 0) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (heq : cellSchur D = cellSchur D') :
    cellSchur ((endMark P w).compose D) = cellSchur ((endMark P w).compose D') ∧
    cellSchur ((endMark P w).compose D) = cellSchur ((endMark P w).rotate.compose D') :=
  ⟨cellSchur_compose_eq (end_mark_legal P w hw hb ht hg) hD hD' heq,
    cellSchur_compose_eq_rotate_compose (end_mark_legal P w hw hb ht hg) hD hD' heq⟩

/-- Turning the diagram interchanges the two end strips, and the canonical representative
of the turned mark differs only by the profile's normalization translation. -/
theorem end_mark_rotate {n : ℕ} (P : Profile n) (w : ℕ) :
    endMark P.rotate w =
      (endMark P w).rotate.translate (n, P.xi 0 + w + n - 1) := by
  let u : ℤ × ℤ := (n, P.xi 0 + w + n - 1)
  have hx : P.rotate.xi 0 = P.xi 0 := by
    rw [P.xi_rotate]
    simp [P.zeta_last]
  have hE : (thickening w P.rotate).cells =
      translate u (SkewGluing.rotate (thickening w P).cells) := by
    simpa [u, (thickening_beta w P).1] using (thickening w P).cells_rotate
  have hW : endStrip n n w = translate u (SkewGluing.rotate (endMark P w).upper) := by
    rw [endMark_upper]
    ext x
    rw [mem_translate, mem_rotate, mem_endStrip, mem_endStrip]
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, u]
    omega
  change MarkedInner.mk (thickening w P.rotate).cells (endStrip n n w)
      (-(n : ℤ), P.rotate.xi 0 - n) .a =
    MarkedInner.mk (translate u (SkewGluing.rotate (thickening w P).cells))
      (translate u (SkewGluing.rotate (endMark P w).upper)) (-(n : ℤ), P.xi 0 - n) .a
  rw [hE, hW, hx]

/-- The same Schur equality, with the reversed inner word in canonical coordinates. -/
theorem end_mark_schur_eq_reversed {n : ℕ} (P : Profile (n + 1)) (w : ℕ)
    (hw : 0 < w) (hb : w < P.r (Fin.last (n + 1))) (ht : w < P.r 0)
    (hg : ∀ j, P.g j = 0) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (heq : cellSchur D = cellSchur D') :
    cellSchur ((endMark P w).compose D) = cellSchur ((endMark P.rotate w).compose D') := by
  rw [end_mark_rotate, MarkedInner.compose_translate, cellSchur_translate]
  exact (end_mark_schur_eq P w hw hb ht hg hD hD' heq).2

open scoped BigOperators in
/-- Area is the sum of the lengths of the occupied rows. -/
theorem profile_cells_card {n : ℕ} (P : Profile n) : P.cells.card = ∑ i, P.r i := by
  unfold Profile.cells
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab), Int.card_Ico]
    have := P.xi_sub_zeta i
    omega
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have he : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) :=
      (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
    exact hne (Fin.ext (by exact_mod_cast he))

/-- Thickening adds `w` cells in each row. -/
theorem thickening_cells_card {n : ℕ} (P : Profile n) (w : ℕ) :
    (thickening w P).cells.card = P.cells.card + (n + 1) * w := by
  rw [profile_cells_card, profile_cells_card]
  simp [Finset.sum_add_distrib, Nat.mul_comm]

private theorem translate_cells_card (u : ℤ × ℤ) (D : Diagram) :
    (translate u D).card = D.card := by
  exact Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem ribbon_content_inj {n : ℕ} {P : Profile n} (hg : ∀ j, P.g j = 0)
    {x y : ℤ × ℤ} (hx : x ∈ P.cells) (hy : y ∈ P.cells) (he : content x = content y) :
    x = y := by
  obtain ⟨i, hi, hxi₁, hxi₂⟩ := (mem_thickening P 0 x).mp hx
  obtain ⟨j, hj, hyj₁, hyj₂⟩ := (mem_thickening P 0 y).mp hy
  have horder (a b : Fin (n + 1)) (hab : a < b) : P.xi b ≤ P.zeta a := by
    have ha : a.val < n := by have := b.isLt; exact Nat.lt_of_lt_of_le hab (by omega)
    let k : Fin n := ⟨a.val, ha⟩
    have hk : k.castSucc = a := Fin.ext rfl
    have hkb : k.succ ≤ b := hab
    have h := P.xi_succ_sub_zeta_castSucc k
    rw [hk, hg k] at h
    have := P.xi_strictAnti.antitone hkb
    omega
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := horder i j h
      omega
    · exact h
    · have := horder j i h
      omega
  subst j
  apply Prod.ext
  · omega
  · unfold content at he
    omega

/-- Empty-mark composition of ribbons has one entire copy per outer cell. -/
theorem end_mark_zero_compose_card {n k : ℕ} (P : Profile n) (A : Profile k)
    (ha : ∀ j, A.g j = 0) :
    ((endMark P 0).compose A.cells).card = A.cells.card * P.cells.card := by
  let ω := endMark P 0
  have ho : ¬ ω.case.IsMixed := by simp [ω, endMark, AttachCase.IsMixed]
  have hEq : ω.compose A.cells =
      A.cells.biUnion (fun d => translate (ω.origin A.cells d) P.cells) := by
    ext x
    simp only [MarkedInner.compose_of_ordinary A.cells_nonempty ho, Finset.mem_biUnion,
      ω, endMark_zero_cells]
  rw [hEq, Finset.card_biUnion]
  · simp [translate_cells_card, Nat.mul_comm]
  · intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rw [mem_translate] at hz hz'
    have bounds (a : ℤ × ℤ) (h : z - ω.origin A.cells a ∈ P.cells) :
        0 ≤ content z - content a * P.xi 0 ∧ content z - content a * P.xi 0 < P.xi 0 := by
      have hb := endMark_content_bounds (w := 0) (P := P) (by exact h)
      rw [MarkedInner.content_sub, MarkedInner.content_origin] at hb
      have hp : ω.period = P.xi 0 := endMark_period P 0
      change 0 ≤ content z - content a * ω.period ∧
        content z - content a * ω.period < P.xi 0 + (0 : ℕ) at hb
      simpa only [hp, Nat.cast_zero, add_zero] using hb
    have hb₁ := bounds x hz
    have hb₂ := bounds y hz'
    have hp := P.xi_pos 0
    apply hne (ribbon_content_inj ha hx hy ?_)
    rcases lt_trichotomy (content x) (content y) with h | h | h
    · have hm := mul_le_mul_of_nonneg_right (show content x + 1 ≤ content y by omega) hp.le
      rw [add_mul, one_mul] at hm
      omega
    · exact h
    · have hm := mul_le_mul_of_nonneg_right (show content y + 1 ≤ content x by omega) hp.le
      rw [add_mul, one_mul] at hm
      omega

/-- The east and north steps of a ribbon outer move an ordinary HH copy by `v` and `v-e`. -/
theorem end_mark_origin_steps {n : ℕ} (P : Profile n) (w : ℕ) (D : Diagram)
    (a b : ℤ) :
    (endMark P w).origin D (a, b + 1) =
      (endMark P w).origin D (a, b) + (endMark P w).v ∧
    (endMark P w).origin D (a - 1, b) =
      (endMark P w).origin D (a, b) + ((endMark P w).v - eCell) := by
  have h₁ : b + 1 - a = b - a + 1 := by omega
  have h₂ : b - (a - 1) = b - a + 1 := by omega
  constructor
  · simp only [MarkedInner.origin, endMark, content, h₁, add_smul, one_smul]
    abel
  · simp only [MarkedInner.origin, endMark, content, h₂, add_smul, sub_smul,
      one_smul]
    abel

/-- Area of a lift, read from the unthickened composite's occupied rows. -/
theorem end_mark_lift_card {n m : ℕ} (P : Profile n) (w : ℕ) {D : Diagram}
    (hD : D.Nonempty) (Q : Profile m) (u : ℤ × ℤ)
    (h : (endMark P 0).compose D = translate u Q.cells) :
    ((endMark P w).compose D).card = ((endMark P 0).compose D).card + (m + 1) * w := by
  rw [end_mark_lift_translate P w hD Q u h, h, translate_cells_card,
    translate_cells_card, thickening_cells_card]

/-- The area formulas give strict decrease for both factors, including at width zero. -/
theorem marked_fiber_strict_area {m d r l w : ℕ} (hm : 1 < m) (hd : 1 < d) (hl : 0 < l) :
    m < m * d + (m * r + l) * w ∧
    d + (r + 1) * w < m * d + (m * r + l) * w := by
  have hmd₁ : m < m * d := by
    simpa using Nat.mul_lt_mul_of_pos_left hd (by omega : 0 < m)
  have hmd₂ : d < m * d := by
    simpa using Nat.mul_lt_mul_of_pos_right hm (by omega : 0 < d)
  have hr : r + 1 ≤ m * r + l := by
    have hrm := Nat.mul_le_mul_right r (show 1 ≤ m by omega)
    omega
  have hrw := Nat.mul_le_mul_right w hr
  omega

/-- The zero-width ribbon model has period equal to its number of cells. -/
theorem end_mark_period_eq_ribbon_card {n : ℕ} (P : Profile n)
    (hg : ∀ j, P.g j = 0) (w : ℕ) :
    (endMark P w).period = (P.cells.card : ℤ) := by
  rw [endMark_period, profile_cells_card, Nat.cast_sum, Fin.sum_univ_succ]
  have hz : P.zeta 0 = ∑ j : Fin n, (P.r j.succ : ℤ) := by
    unfold Profile.zeta
    apply Finset.sum_congr rfl
    intro j _
    simp [hg]
  simp only [Profile.xi, hz]
  ring

/-- The outer's first and last cell copies give the bottom and top rows of the unthickened
composition. Thus its row count is `|A| * n + (k + 1)`. -/
theorem end_mark_zero_compose_rows {n k q : ℕ} (P : Profile n) (A : Profile k) (Q : Profile q)
    (ha : ∀ j, A.g j = 0) (u : ℤ × ℤ)
    (h : (endMark P 0).compose A.cells = translate u Q.cells) :
    q + 1 = A.cells.card * n + (k + 1) := by
  let ω := endMark P 0
  let m : ℤ := A.xi 0
  have hm : m = (A.cells.card : ℤ) :=
    (endMark_period A 0).symm.trans (end_mark_period_eq_ribbon_card A ha 0)
  have ho : ¬ ω.case.IsMixed := by simp [ω, endMark, AttachCase.IsMixed]
  have horigin (d : ℤ × ℤ) : (ω.origin A.cells d).1 = d.1 - content d * n := by
    change content d * (-(n : ℤ)) + d.1 * 1 = d.1 - content d * n
    ring
  have hbounds {y : ℤ × ℤ} (hy : y ∈ ω.compose A.cells) :
      -(m - 1) * n ≤ y.1 ∧ y.1 ≤ (k : ℤ) + n := by
    obtain ⟨d, hd, hz⟩ := (MarkedInner.compose_of_ordinary A.cells_nonempty ho).mp hy
    have hArow := A.row_of_mem_cells hd
    have hAcontent := endMark_content_bounds (P := A) (w := 0) (by exact hd)
    rw [mem_translate, endMark_zero_cells] at hz
    have hProw := P.row_of_mem_cells hz
    simp only [Prod.fst_sub, horigin] at hProw
    have hn : (0 : ℤ) ≤ n := by positivity
    have h₁ := mul_nonneg hAcontent.1 hn
    have h₂ := mul_le_mul_of_nonneg_right (show content d ≤ m - 1 by
      dsimp [m]; omega) hn
    constructor <;> nlinarith only [hArow.1, hArow.2, hProw.1, hProw.2, h₁, h₂]
  have hc (d : ℤ × ℤ) (hd : d ∈ A.cells) (z : ℤ × ℤ) (hz : z ∈ P.cells) :
      z + ω.origin A.cells d ∈ ω.compose A.cells := by
    apply (MarkedInner.compose_of_ordinary A.cells_nonempty ho).mpr
    refine ⟨d, hd, ?_⟩
    rw [mem_translate, add_sub_cancel_right, endMark_zero_cells]
    exact hz
  have hAbot : ((k : ℤ), (k : ℤ)) ∈ A.cells := A.mem_cells_diag
  have hAtop : ((0 : ℤ), m - 1) ∈ A.cells := by
    have hx := ne_mem ((thickening 0 A).cells_nonempty)
    change ne (endMark A 0).E ∈ (endMark A 0).E at hx
    rw [(endMark_sw_ne A 0).2, endMark_zero_cells] at hx
    simpa [m] using hx
  have hbot := hc _ hAbot _ P.mem_cells_diag
  have htop := hc _ hAtop _ P.mem_cells_top
  change ω.compose A.cells = _ at h
  rw [h, mem_translate] at hbot htop
  have hqbottom := Q.row_of_mem_cells hbot
  have hqtop := Q.row_of_mem_cells htop
  simp only [Prod.fst_sub, Prod.fst_add, horigin, content, sub_self, sub_zero,
    zero_mul, zero_sub] at hqbottom hqtop
  have htᵤ : ((0 : ℤ), Q.zeta 0) + u ∈ ω.compose A.cells := by
    rw [h, mem_translate, add_sub_cancel_right]
    exact Q.mem_cells_top
  have hbᵤ : ((q : ℤ), (q : ℤ)) + u ∈ ω.compose A.cells := by
    rw [h, mem_translate, add_sub_cancel_right]
    exact Q.mem_cells_diag
  have htopbound := (hbounds htᵤ).1
  have hbotbound := (hbounds hbᵤ).2
  simp only [Prod.fst_add, zero_add] at htopbound hbotbound
  have hrowInt : (q : ℤ) = (A.cells.card : ℤ) * n + k := by
    rw [← hm]
    have ht : u.1 = -(m - 1) * n := by nlinarith only [hqtop.1, htopbound]
    nlinarith only [hqbottom.2, hbotbound, ht]
  exact_mod_cast (show (q : ℤ) + 1 = (A.cells.card : ℤ) * n + ((k : ℤ) + 1) by omega)

/-- Positive widths do not enter legality for the unthickened continuation of a ribbon. -/
theorem endMark_zero_legal {n : ℕ} (P : Profile n) : (endMark P 0).IsLegal := by
  let ω := endMark P 0
  have hemp := endMark_zero_empty P
  have hE : IsConnectedSkew ω.E := P.isConnectedSkew_cells
  refine ⟨⟨hE, Or.inl hemp⟩, MarkedInner.isMaximal_of_empty hemp.1, ?_,
    ⟨?_, ?_⟩, MarkedInner.noHatAdjacency_of_empty hemp.1⟩
  · exact endMark_narrow P 0 (P.r_pos _)
  · simpa [hemp.1] using hE
  · have hU : (endMark P 0).upper = ∅ := by
      simp [MarkedInner.upper, hemp.1, SkewGluing.translate]
    simpa [hU] using hE

/-- The exact area of the marked composite of a ribbon outer and a profile inner. -/
theorem end_mark_compose_area {n k : ℕ} (P : Profile n) (A : Profile k) (w : ℕ)
    (ha : ∀ j, A.g j = 0) :
    ((endMark P w).compose A.cells).card =
      A.cells.card * P.cells.card + (A.cells.card * n + (k + 1)) * w := by
  have hconn := (endMark_zero_legal P).isConnectedSkew_compose A.isConnectedSkew_cells
  obtain ⟨u, hu⟩ := hconn.exists_translate_cells
  rw [end_mark_lift_card P w A.cells_nonempty _ u hu, end_mark_zero_compose_card P A ha,
    end_mark_zero_compose_rows P A _ ha u hu]

/-- Each proper factor has strictly smaller area than the composite. -/
theorem end_mark_factors_smaller {n k : ℕ} (P : Profile n) (A : Profile k)
    (w : ℕ) (ha : ∀ j, A.g j = 0) (hm : 1 < A.cells.card) (hd : 1 < P.cells.card) :
    A.cells.card < ((endMark P w).compose A.cells).card ∧
    (endMark P w).E.card < ((endMark P w).compose A.cells).card := by
  have hp : (endMark P w).E.card = P.cells.card + (n + 1) * w :=
    thickening_cells_card P w
  rw [hp, end_mark_compose_area P A w ha]
  exact marked_fiber_strict_area hm hd (Nat.succ_pos k)

end SkewRibbonThickening
