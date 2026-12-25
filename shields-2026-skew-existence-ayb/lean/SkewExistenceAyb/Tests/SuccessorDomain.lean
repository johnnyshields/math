/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.DomainLaw
import SkewExistenceAyb.Prefix.Growth
import SkewExistenceAyb.EquationsLate.ProperBlock
import SkewExistenceAyb.Slab.Window.Successor

/-!
# The physical end strips of a wide domain

On `prop:upper-chain`, proper raw rows of the intrinsic comparison agree with the ambient
rows at the same relative indices. Reading them back in the common low units gives the actual
value on the omitted grade at the terminal contact. This comparison uses no period at the
omitted class. The calibrated wide items also agree with the ambient kernel near each end at
reaches above `c`: an uncalibrated far shift there would require a wider item too close to an end.
-/

namespace SkewExistenceAyb.Tests

open Finset SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewExistenceAyb.EquationsLate SkewExistenceAyb.CutDomains
  SkewExistenceAyb.Boxes SkewExistenceAyb.FullDiagonal
open PowerSeries (coeff)

variable {F G D D' : Diagram} {N l a b c d o : ℕ} {h : Coequal F G N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' l} {Φ : ℕ → ZMod b → HField} {B : ZMod d → HField}

include hr in
/-- A proper individual contrast of grade below `b` is the ambient contrast at the **same**
relative positions, not only at its positions shifted by the item's opening. The triangular
recovery from the raw rows uses only common low weights. No measured-list omission is filled. -/
theorem item_relative_contrast (M : Matched (D := D) (D' := D') h a l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    {i j : ℕ} (il : i < l) (j0 : 0 < j) (ji : j ≤ i) (grade : i - j < b) :
    brX M.coequal i j = brX h i j := by
  have lt := M.lt_top
  have hlow := lower_of_reach hr
  have dl := M.lower_intrinsic hlow
  have U := Offsets.commonUnits_item (g := b) (n := b) M.left h.left ν μ le_rfl
  have weights : ∀ n < b, coeff n (SkewExistenceAyb.wS M.coequal.left) =
      coeff n (SkewExistenceAyb.wS h.left) := by
    intro n nb
    rw [coeff_wS, coeff_wS, pairedW, pairedW]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [← U.left s (by omega), ← U.right (n - s) (by omega)]
  have c0 : coeff 0 (SkewExistenceAyb.wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  obtain ⟨m, hm⟩ : ∃ m, i - j = m := ⟨i - j, rfl⟩
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    have eq : ∑ s ∈ Icc j i, brX M.coequal i s * coeff (s - j) (SkewExistenceAyb.wS M.coequal.left)
        = ∑ s ∈ Icc j i, brX h i s * coeff (s - j) (SkewExistenceAyb.wS h.left) := by
      rw [← raw_row M.coequal dl il.le (by omega), ← raw_row h hlow (by omega) (by omega)]
      exact M.raw_agree hlow (by omega) il j0 (by omega)
    rw [← insert_Icc_add_one_left_eq_Icc ji, sum_insert (by simp), sum_insert (by simp),
      Nat.sub_self, weights 0 (by omega), c0, mul_one, mul_one] at eq
    have rest : ∑ s ∈ Icc (j + 1) i,
          brX M.coequal i s * coeff (s - j) (SkewExistenceAyb.wS M.coequal.left) =
        ∑ s ∈ Icc (j + 1) i, brX h i s * coeff (s - j) (SkewExistenceAyb.wS h.left) := by
      refine sum_congr rfl fun s hs => ?_
      have ⟨lo, hi⟩ := mem_Icc.1 hs
      rw [ih (i - s) (by omega) (by omega) hi (by omega) rfl, weights _ (by omega)]
    rw [rest] at eq
    exact add_right_cancel eq

/-- The actual arm at the omitted output `b` is common to the two readings; actual skewness
sets the intrinsic terminal mate to its negative. This is the fixed contact of
`eq:nested-upper-law`, not a period on the omitted class. -/
theorem item_actual_terminal_arm (M : Matched (D := D) (D' := D') h a l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (c0 : 0 < c) (cb : c < b) (bl : b < l) :
    let K := M.coequal.board 0 (item_reach hr M)
    let Y := h.board 0 hr
    K.arm (b - c) b = Y.arm (b - c) b ∧
      K.arm (b - c) (l - c) = -Y.arm (b - c) b := by
  have lt := M.lt_top
  dsimp only
  have same : (M.coequal.board 0 (item_reach hr M)).arm (b - c) b =
      (h.board 0 hr).arm (b - c) b := by
    rw [arm_eq_ent (by omega) (by omega), arm_eq_ent (by omega) (by omega),
      show b - (b - c) = c by omega]
    exact item_relative_contrast (hr := hr) M ν μ bl c0 cb.le (by omega)
  refine ⟨same, ?_⟩
  rw [(M.coequal.board 0 (item_reach hr M)).arm_skew (j := b) (by
    change l - c + b + 0 = l + (b - c)
    omega), same]

/-- At the true terminal closing the two singular multipliers cancel. The remaining coefficient
is the actual common first value, without assigning the other omissions any values. -/
theorem item_terminal_contact (M : Matched (D := D) (D' := D') h a l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (c0 : 0 < c) (cb : c < b) (bl : b < l) (A E : HField) :
    let K := M.coequal.board 0 (item_reach hr M)
    (-(K.arm (b - c) b + K.arm (b - c) (l - c)) * A + K.arm (b - c) b * E =
      (h.board 0 hr).arm (b - c) b * E) := by
  dsimp only
  obtain ⟨one, other⟩ := item_actual_terminal_arm (hr := hr) M ν μ c0 cb bl
  rw [one, other, add_neg_cancel, neg_zero, zero_mul, zero_add]

/-- The measured proper lists of a domain from `ListsAt`. No value is assigned to a free class. -/
theorem full_lists_of_domain (S : AlignedSub h b c Φ k o) (cb : c < b) :
    FullLists k 0 b c Φ := by
  intro u ub i i1 ui il iL omitClass
  unfold Coequal.rx
  rw [Nat.add_zero, show l - (i - u) = l + u - i by omega]
  refine S.lists u ub i (by omega) iL ?_
  rintro (⟨u0, iz | iz | ⟨cz, d⟩⟩ | ⟨c0, rfl, di⟩)
  · omega
  · omega
  · apply omitClass
    exact ⟨by simp [u0, cz], (ZMod.natCast_eq_zero_iff _ _).2 d⟩
  · apply omitClass
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_add, show c + (b - c) = b by omega,
      ZMod.natCast_self]
    exact ⟨rfl, (ZMod.natCast_eq_zero_iff _ _).2 di⟩

/-- `lem:proper-alignment` applies recursively to the measured child domain: its leading profile,
span and measured lists are inherited, so every wider child is calibrated too. -/
theorem alignedWide_of_domain (S : AlignedSub h b c Φ k o) (H : LeadingCycle h 0 b c d B)
    (cb : c < b) (lead : ∀ z, Φ 0 z = B (ZMod.castHom H.step_dvd (ZMod d) z))
    {n : ℕ} {δ : ℕ → ℕ} (growth : Growth Φ 0 c d n δ) : AlignedWide k b c := by
  have values := full_lists_of_domain S cb
  have D : LeadingCycle k 0 b c d B := by
    refine ⟨(fun i j _ _ ij => S.reach i j (by omega)), H.lt_step, H.step_dvd, H.pos, ?_,
      ?_, H.blank, H.odd, H.least⟩
    · have e := congrArg (ZMod.castHom H.step_dvd (ZMod d)) S.span
      rwa [map_natCast, map_natCast] at e
    · intro i i1 il om
      have eq := values 0 H.pos i i1 (by omega) (by omega) (by omega) fun ex => ?_
      · rw [lead, map_natCast] at eq
        simpa only [Nat.add_zero, Nat.sub_zero] using eq
      · refine om ⟨?_, (ZMod.natCast_eq_zero_iff _ _).1 ex.2⟩
        have cz : (c : ZMod b) = 0 := by simpa using ex.1
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 cz) cb
  intro r w E item pos large
  exact D.proper_alignment_growth values growth S.span item pos large

/-- A proper item touching the first `b` positions has width at most `b+c`. Wide items start at
positive multiples of `b`; no conclusion about the width of a leaf is needed here. -/
theorem item_width_near_opening (aW : AlignedWide k b c)
    {s w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) s (s + w))
    (endFit : s + w < l) (sb : s < b) : w ≤ b + c := by
  by_contra n
  obtain ⟨E, it⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact endFit)
  have da := (aW _ _ _ it pos (by omega)).1
  have := Nat.le_of_dvd (by have := pos.one_le; omega) da
  omega

/-- An item touching the last `b` positions has width at most `b+c`. In a domain of span
`c` modulo `b`, a wider item ends at a positive multiple of `b` from the closing cap. -/
theorem item_width_near_closing (aW : AlignedWide k b c) (lc : (l : ZMod b) = c)
    {s w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) s (s + w))
    (endFit : s + w < l) (near : l < s + w + b) : w ≤ b + c := by
  by_contra n
  obtain ⟨E, it⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact endFit)
  obtain ⟨da, wc, -⟩ := aW _ _ _ it pos (by omega)
  have d : b ∣ l - (s + w) := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub endFit.le, Nat.cast_add, lc, (ZMod.natCast_eq_zero_iff _ _).2 da, zero_add,
      wc, sub_self]
  have := Nat.le_of_dvd (by omega : 0 < l - (s + w)) d
  omega

/-- The first-strip copy at reaches above `c` in a genuinely wider child: the same strict
entry is read in the child, in the parent at the opening of the child, and at the parent's
reference strip. No vanishing or transfer hypothesis is needed. -/
theorem child_high_opening (M : Matched (D := D) (D' := D') h a l)
    (aW : AlignedWide M.coequal b c) (bl : b ≤ l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    {x j : ℕ} (x0 : 0 < x) (xb : x < b) (hi : x + c < j) (jl : j < l) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
        SkewExistenceAyb.ent (cM M.coequal.left M.coequal.span_left) x (l - j) ∧
      SkewExistenceAyb.ent (cM M.coequal.left M.coequal.span_left) x (l - j) =
        SkewExistenceAyb.ent (cM h.left h.span_left) x (N - j) := by
  have width (s e : ℕ) (pos : IsPositiveItem (wordX D) (wordY D) s e)
      (sb : s < b) (el : e < l) : e - s ≤ b + c := by
    have se := Nat.add_sub_of_le pos.lt.le
    have p : IsPositiveItem (wordX D) (wordY D) s (s + (e - s)) := by rwa [se]
    exact item_width_near_opening aW p (by rwa [se]) sb
  have near := item_near_opening M ν μ x0 xb (by omega) jl.le fun e eb el => ?_
  swap
  · by_cases eq : e = l
    · rw [eq, Nat.sub_self]
      exact ent_cM_col_zero _ _ _
    by_contra nz
    obtain ⟨s, t, sx, et, pos, tl⟩ := exists_item_of_cM_ne_zero M.coequal.left
      M.coequal.span_left x0 (by omega) (by omega) nz
    have := width s t pos (by omega) (M.coequal.span_left ▸ tl)
    omega
  have copy := first_strip_copy h.left h.span_left M.left bl (uA_eq_of_nu M ν)
    (uA_rotate_eq_of_mu M μ) width x0 xb (show 0 < j - x by omega)
    (show b + c < b + (j - x) by omega) (show x + (j - x) < l by omega)
  rw [show x + (j - x) = j by omega, show a + x + (j - x) = a + j by omega] at copy
  exact ⟨near, near.symm.trans copy.symm⟩

/-- At reaches above `c`, the retained closing strip of a wider child is read intrinsically.
Any discarded far shift has reach above `b+c`, with a column strictly within the last `b` seats;
its covering item would contradict the calibrated alignment. -/
theorem child_high_closing (M : Matched (D := D) (D' := D') h a l)
    (aW : AlignedWide M.coequal b c) (lc : (l : ZMod b) = c)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    {x j : ℕ} (x0 : 0 < x) (hi : x + c < j) (jl : j < l) (near : l - j < b) :
    SkewExistenceAyb.ent (cM h.left h.span_left) (a + x) (N - (a + j)) =
      SkewExistenceAyb.ent (cM M.coequal.left M.coequal.span_left) x (l - j) := by
  refine item_near_closing M ν μ x0 (by omega) jl near fun p px => ?_
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · exact ent_cM_row_zero _ _ _
  by_contra nz
  obtain ⟨s, t, sp, jt, pos, tl⟩ := exists_item_of_cM_ne_zero M.coequal.left
    M.coequal.span_left p0 (by omega) jl nz
  have sl := pos.lt
  have eq : s + (t - s) = t := Nat.add_sub_of_le sl.le
  have I : IsPositiveItem (wordX D) (wordY D) s (s + (t - s)) := by rwa [eq]
  have := item_width_near_closing aW lc I (by rw [eq]; exact M.coequal.span_left ▸ tl)
    (by rw [eq]; omega)
  omega

/-- The high closing-strip copy, into the physical final strip of the parent in closing-relative
coordinates. No entry of the full ambient terminal column is identified. -/
theorem child_high_closing_reference (M : Matched (D := D) (D' := D') h a l)
    (aW : AlignedWide M.coequal b c) (lc : (l : ZMod b) = c) (bl : b ≤ l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    {x j : ℕ} (x0 : 0 < x) (hi : x + c < j) (jl : j < l) (near : l - j < b) :
    SkewExistenceAyb.ent (cM M.coequal.left M.coequal.span_left) x (l - j) =
      SkewExistenceAyb.ent (cM h.left h.span_left) (N - (l - x)) (l - j) := by
  have lt := M.lt_top
  have nT : ∀ s, 0 < s → s < b → coeff s (M.turn.left.nu h.rot.left) = 0 := μ
  have eq : M.turn.left.mu h.rot.left = M.left.nu h.left := by
    change uS (isConnectedSkew_rotate (isConnectedSkew_rotate M.left.connected)) *
        (uS (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)))⁻¹ =
      uS M.left.connected * (uS h.left)⁻¹
    rw [rotate_rotate_uS, rotate_rotate_uS]
  have mT : ∀ s, 0 < s → s < b → coeff s (M.turn.left.mu h.rot.left) = 0 := by
    rw [eq]
    exact ν
  have width (s e : ℕ) (pos : IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) s e)
      (sb : s < b) (el : e < l) : e - s ≤ b + c := by
    by_contra n
    have we : s + (e - s) = e := Nat.add_sub_of_le pos.lt.le
    have sl : span (rotate D) = l := span_rotate.trans M.coequal.span_left
    have W : Wide (rotate D) (b + c) s e s (e - s) :=
      ⟨by rwa [we], by rwa [we, sl], by omega, le_rfl, by omega⟩
    have W' := W.turn (isConnectedSkew_rotate M.coequal.left) sl
    have pos' := W'.1
    have endFit := W'.2.1
    rw [rotate_rotate, we] at pos' endFit
    rw [M.coequal.span_left] at endFit
    exact n (item_width_near_closing aW lc pos' endFit (by omega))
  have p := first_strip_copy h.rot.left h.rot.span_left M.turn.left bl
    (uA_eq_of_nu M.turn nT) (uA_rotate_eq_of_mu M.turn mT) width
    (show 0 < l - j by omega) near (show 0 < j - x by omega)
    (show b + c < b + (j - x) by omega) (show l - j + (j - x) < l by omega)
  rw [show l - j + (j - x) = l - x by omega,
    show N - (a + l) + (l - j) = N - (a + j) by omega,
    show N - (a + j) + (j - x) = N - (a + x) by omega,
    cM_rotate_ent h.left h.span_left, cM_rotate_ent h.left h.span_left,
    show N - (N - (a + x)) = a + x by omega] at p
  exact (child_high_closing M aW lc ν μ x0 hi jl near).symm.trans p.symm

private theorem opening_slab_of_units (cb : c < b) (bl : b ≤ l) (lN : l ≤ N)
    (U : CommonUnits h.left k.left b)
    (cut₁ : IsCut F c) (cut₂ : IsCut F (b - 1)) :
    ∃ (root : Window h.left h.span_left c (b - c - 1))
      (child : Window k.left k.span_left c (b - c - 1)), wK child = wK root := by
  obtain ⟨r, br, _, _, same⟩ := exists_common_prefix h.left k.left h.span_left k.span_left
    lN bl (fun v vb => (U.left v vb).symm)
  have pass (e : ℕ) (eb : e < b) (cut : IsCut F e) : IsCut D e := by
    refine ⟨by rw [k.span_left]; omega, ?_⟩
    rw [Cut.heightB_words (n := e) (fun i hi => same i (by omega)) e le_rfl]
    exact cut.2
  have endEq : c + (b - c - 1) = b - 1 := by omega
  have root : Window h.left h.span_left c (b - c - 1) :=
    ⟨by omega, sep_of_isCut _ _ cut₁, endEq.symm ▸ sep_of_isCut _ _ cut₂⟩
  have child : Window k.left k.span_left c (b - c - 1) :=
    ⟨by omega, sep_of_isCut _ _ (pass c cb cut₁),
      endEq.symm ▸ sep_of_isCut _ _ (pass _ (by omega) cut₂)⟩
  refine ⟨root, child, Window.square_eq_of_letters child root (by omega) (by omega) ?_ ?_⟩
  · exact ⟨fun m mh => (U.left m (by omega)).symm, fun m mh => (U.right m (by omega)).symm⟩
  · intro m _ mh
    exact same (c + m) (by omega)

/-- Once the two actual cuts of the first slab are known, a wider domain supplies that square
when its first slab is reached as a successor. -/
theorem opening_slab_of_domain (S : AlignedSub h b c Φ k o) (cb : c < b)
    (cut₁ : IsCut F c) (cut₂ : IsCut F (b - 1)) :
    ∃ (root : Window h.left h.span_left c (b - c - 1))
      (child : Window k.left k.span_left c (b - c - 1)), wK child = wK root := by
  have two := S.two
  have fit := S.fit
  exact opening_slab_of_units (h := h) (k := k) cb (by omega) (by omega) S.units cut₁ cut₂

/-- A child reached at the other end supplies the first square of its true turn, in the common
turned units. This identifies the reflected last slab rather than copying a full terminal column. -/
theorem turned_opening_slab_of_domain (S : AlignedSub h b c Φ k o) (cb : c < b)
    (cut₁ : IsCut (rotate F) c) (cut₂ : IsCut (rotate F) (b - 1)) :
    ∃ (root : Window h.rot.left h.rot.span_left c (b - c - 1))
      (child : Window k.rot.left k.rot.span_left c (b - c - 1)), wK child = wK root := by
  have two := S.two
  have fit := S.fit
  exact opening_slab_of_units (h := h.rot) (k := k.rot) cb (by omega) (by omega)
    (CommonUnits.rotate S.units) cut₁ cut₂

/-- At an encounter with a wider child, its first square on each true heading is represented
by the parent reference. This supplies the successor existential in `short_slab_of_windows`
when the corresponding initial squares of the parent are already represented. -/
theorem child_successor_squares {τ : Type*} (S : AlignedSub h b c Φ k o) (cb : c < b)
    (cut₁ : IsCut F c) (cut₂ : IsCut F (b - 1))
    (rcut₁ : IsCut (rotate F) c) (rcut₂ : IsCut (rotate F) (b - 1))
    (ref : τ → Matrix (Fin (b - c - 1)) (Fin (b - c - 1)) HField)
    (base : ∃ p, ∀ w : Window h.left h.span_left c (b - c - 1), wK w = ref p)
    (base' : ∃ p, ∀ w : Window h.rot.left h.rot.span_left c (b - c - 1),
      wK w = Window.anti (ref p)) :
    (∃ p, ∀ w : Window k.left k.span_left c (b - c - 1), wK w = ref p) ∧
      ∃ p, ∀ w : Window k.rot.left k.rot.span_left c (b - c - 1), wK w = Window.anti (ref p) := by
  obtain ⟨v, u, eq⟩ := opening_slab_of_domain S cb cut₁ cut₂
  obtain ⟨v', u', eq'⟩ := turned_opening_slab_of_domain S cb rcut₁ rcut₂
  obtain ⟨p, hp⟩ := base
  obtain ⟨q, hq⟩ := base'
  exact ⟨⟨p, fun w => (show wK w = wK u from rfl).trans (eq.trans (hp v))⟩,
    ⟨q, fun w => (show wK w = wK u' from rfl).trans (eq'.trans (hq v'))⟩⟩

/-- The retained high moving entry of a wider child is already the smallest-domain entry of
its parent. This discharges the near-end transfer at reaches above `c` from the measured domain
and the old growth chain. -/
theorem high_end_transfer_of_domain (S : AlignedSub h b c Φ k o) (H : LeadingCycle h 0 b c d B)
    (cb : c < b) (lead : ∀ z, Φ 0 z = B (ZMod.castHom H.step_dvd (ZMod d) z))
    {n : ℕ} {δ : ℕ → ℕ} (growth : Growth Φ 0 c d n δ)
    {s w x j : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) s (s + w))
    (sl : s + w < l) (wide : b + c < w) (x0 : 0 < x) (hi : x + c < j)
    (jw : j < w) (near : x < b ∨ w - j < b) :
    SkewExistenceAyb.ent (cM k.left k.span_left) (s + x) (l - (s + j)) =
      domEntry (b + c) D k.left (s + x) (s + j) := by
  have aW := alignedWide_of_domain S H cb lead growth
  obtain ⟨sl', E', M, _, child⟩ := S.child cb aW pos sl wide
  have E := itemWord_spec k.left pos sl'
  obtain ⟨_, wc, w2, ν, μ⟩ := aW s w _ E pos wide
  have aC := alignedWide_of_domain child H cb lead growth
  have wideAt : Wide D (b + c) (s + x) (s + j) s w := ⟨pos, sl', wide, by omega, by omega⟩
  have next := domEntry_item k.left (by omega : s + x < s + j) wideAt
  rw [show s + x - s = x by omega, show s + j - s = j by omega] at next
  rw [next, domEntry_root M.coequal.left M.coequal.span_left]
  · rcases near with xo | jc
    · exact (child_high_opening M aC (by omega) ν μ x0 xo hi jw).1
    · exact child_high_closing M aC wc ν μ x0 hi jw jc
  · intro p v W
    have ⟨pFit, width, px, jv⟩ := W.2
    have vfit : p + v < w := M.coequal.span_left ▸ pFit
    rcases near with xo | jc
    · exact (not_le_of_gt width) (item_width_near_opening aC W.1 vfit (by omega))
    · exact (not_le_of_gt width) (item_width_near_closing aC wc W.1 vfit (by omega))

/-- The translated joint-grade test reads only measured outputs. If the row `I` is private
at a step dividing `b` and `J` is off the closing phase, then the raw phase of `I` is
not omitted and the other (reflected) multiplier is read at `J + (b-c)`, also not omitted.
At a true closing one uses `item_terminal_contact` instead. -/
theorem domain_private_joint_arms (S : AlignedSub h b c Φ k o) (c0 : 0 < c) (cb : c < b)
    {E I J : ℕ} (Eb : E ∣ b) (priv : (I : ZMod E) ≠ 0) (off : (J : ZMod b) ≠ c)
    (ui : b - c ≤ I) (il : I ≤ l) (jl : J + (b - c) ≤ l) :
    let Bd := k.board 0 S.reach
    (Bd.arm (b - c) I = Φ (b - c) I) ∧
      Bd.arm (b - c) (l - J) = -Φ (b - c) (J + (b - c) : ℕ) := by
  dsimp only
  have u0 : 0 < b - c := by omega
  have measured (i : ℕ) (lo : b - c ≤ i) (hi : i ≤ l) (notGrid : ¬ b ∣ i) :
      (k.board 0 S.reach).arm (b - c) i = Φ (b - c) i := by
    rw [arm_eq_ent lo hi, show l - (i - (b - c)) = l + (b - c) - i by omega]
    apply S.lists _ (by omega) i lo hi
    rintro (⟨z, _⟩ | ⟨_, _, di⟩)
    · omega
    · exact notGrid di
  have nI : ¬ b ∣ I := fun dI => priv ((ZMod.natCast_eq_zero_iff _ _).2 (Eb.trans dI))
  have nJ : ¬ b ∣ J + (b - c) := by
    intro dJ
    have z := (ZMod.natCast_eq_zero_iff _ _).2 dJ
    rw [Nat.cast_add, Nat.cast_sub cb.le, ZMod.natCast_self, zero_sub, add_neg_eq_zero] at z
    exact off z
  refine ⟨measured I ui il nI, ?_⟩
  rw [(k.board 0 S.reach).arm_skew (j := J + (b - c)) (by
    change l - J + (J + (b - c)) + 0 = l + (b - c)
    omega), measured _ (by omega) jl nJ]

/-- Periodicity at the omitted output cannot be used to prove the terminal sign: combined with
the actual skew pair it would already force this coefficient to vanish. -/
theorem omitted_period_forces_zero (cb : c < b)
    (same : (h.board 0 hr).arm (b - c) (N - c) = (h.board 0 hr).arm (b - c) b)
    (cN : c ≤ N) :
    (h.board 0 hr).arm (b - c) b = 0 := by
  have e := (h.board 0 hr).arm_skew (u := b - c) (i := N - c) (j := b) (by
    change N - c + b + 0 = N + (b - c)
    omega)
  rw [same] at e
  exact (mul_eq_zero.mp (show (2 : HField) * (h.board 0 hr).arm (b - c) b = 0 by
    linear_combination e)).resolve_left two_ne_zero

private theorem domain_arm_measured (S : AlignedSub h b c Φ k o) {u i : ℕ}
    (ub : u < b) (ui : u ≤ i) (il : i ≤ l) (hx : ¬ Excluded l b c u i) :
    (k.board 0 S.reach).arm u i = Φ u i := by
  rw [arm_eq_ent ui il, show l - (i - u) = l + u - i by omega]
  exact S.lists u ub i ui il hx

/-- On high closing tests the derivatives at the two fitted positions agree without reading the
omitted grade. A negative differentiated grade uses the actual reach zero instead. -/
theorem high_closing_deriv_eq (S : AlignedSub h b c Φ k o) (c0 : 0 < c) (cb : c < b)
    {J T t : ℕ} (hi : c < T) (tb : t ≤ b) (cj : c ≤ J) (jl : J ≤ l)
    (fit : T ≤ c + t) (past : J + t - T < l) (phase : (J : ZMod b) = c) :
    (k.board 0 S.reach).deriv (J + t - T) (l - J) (l - t) =
      (k.board 0 S.reach).deriv (c + t - T) (l - c) (l - t) := by
  by_cases ht : t < T
  · rw [k.board_deriv_zero S.reach (S.reach _ _ (by omega)),
      k.board_deriv_zero S.reach (S.reach _ _ (by omega))]
  have gu : t - T < b - c := by omega
  have val (q : ℕ) (hq : c ≤ q) (ql : q + t - T < l) :
      (k.board 0 S.reach).arm (t - T) (q + t - T) =
        Φ (t - T) (q + t - T : ℕ) := by
    refine domain_arm_measured S (by omega) (by omega) ql.le ?_
    rintro (⟨z, iz | iz | ⟨cz, _⟩⟩ | ⟨_, z, _⟩)
    · omega
    · omega
    · omega
    · omega
  have e : ((J + t - T : ℕ) : ZMod b) = (c + t - T : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, phase]
  apply k.board_deriv_congr S.reach
  simpa only [arm_eq_ent (show t - T ≤ J + t - T by omega) past.le,
    arm_eq_ent (show t - T ≤ c + t - T by omega) (show c + t - T ≤ l by omega),
    show J + t - T - (t - T) = J by omega, show c + t - T - (t - T) = c by omega] using
    (val J cj past).trans ((congrArg (Φ (t - T)) e).trans (val c le_rfl (by omega)).symm)

/-- The untruncated `eq:padded-arms` row at the last interior closing of the child, in the
direction `c` at reach `T>c`. Both fixed terms and the differentiated and quadratic values
vanish at the actual positions. -/
theorem terminal_high_ordered (k : Coequal D D' l)
    (reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0)
    (c0 : 0 < c) (cb : c < b) (len : 2 * b ≤ l) {T : ℕ} (hi : c < T) (Tb : T < b) :
    let Bd := k.board 0 reach
    let J := l - b
    let I := J + c - T
    ∑ u ∈ range (l + 1),
      ((Bd.arm u I + Bd.arm u (l - c)) * Bd.ent ((J : ℤ) - T - u) J
        - (Bd.arm u b + Bd.arm u (l - c)) * Bd.ent I ((J : ℤ) + c + u)) = 0 := by
  dsimp only
  let Bd := k.board 0 reach
  let J := l - b
  let I := J + c - T
  have hI : I = ((J : ℤ) - T) + c - (0 : ℕ) := by dsimp [I, J]; omega
  have der : Bd.deriv I (l - J) (l - c) = 0 :=
    k.board_deriv_zero reach (reach _ _ (by dsimp [I, J]; omega))
  have quad : quadPart Bd.X I (l - J) (l - c) = 0 :=
    Bd.quadPart_eq_zero (by change I + (l - J) + (l - c) + 2 * 0 < 2*l; dsimp [I, J]; omega)
  have eq := Bd.ordered_arms (x := (J : ℤ) - T) (T := T) (t := c) (I := I) (J := J)
    (U := l+1) hI (by omega) (by change I ≤ l; dsimp [I, J]; omega)
    (by change J ≤ l; dsimp [J]; omega) c0 (by change c ≤ l; omega) (by change 0 + l < l+1; omega)
  change Bd.deriv I (l - J) (l - c) =
    (∑ u ∈ range (l+1), Bd.arms ((J : ℤ) - T) T c I J u) +
      quadPart Bd.X I (l - J) (l - c) at eq
  rw [der, quad, add_zero] at eq
  refine (sum_congr rfl fun u _ => ?_).trans eq.symm
  have fst : Bd.ent ((c : ℤ) - T - u) c = 0 :=
    board_ent_outside (Or.inl (by omega))
  have snd : Bd.ent ((l : ℤ) - c) ((l : ℤ) - c + T + u) = 0 :=
    board_ent_outside (Or.inr (by omega))
  change (Bd.arm u I + Bd.arm u (l - c)) * Bd.ent ((J : ℤ) - T - u) J -
    (Bd.arm u b + Bd.arm u (l - c)) * Bd.ent I ((J : ℤ) + c + u) =
      Bd.arms ((J : ℤ) - T) T c I J u
  simp only [Board.arms, show Bd.l = l from rfl, show Bd.e = 0 from rfl, Nat.cast_zero, sub_zero,
    fst, snd, mul_zero, add_zero, show l - J = b by dsimp [J]; omega]

/-- A long closing-row entry with no wide covering item is zero in the physical kernel,
including an entry clipped at an actual end. -/
private theorem no_long_closing_entry (k : Coequal D D' l)
    (reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0)
    {s t : ℤ} (long : (b + c : ℕ) < t - s)
    (outside : ∀ a w, IsPositiveItem (wordX D) (wordY D) a (a + w) →
      a + w < l → b + c < w → (a : ℤ) ≤ s → t ≤ (a + w : ℕ) → False) :
    (k.board 0 reach).ent s t = 0 := by
  rcases lt_trichotomy s 0 with neg | zero | pos
  · exact board_ent_outside (Or.inl neg)
  · subst s
    change cint (SkewExistenceAyb.ent (cM k.left k.span_left)) 0 ((l : ℤ) - t) = 0
    unfold cint
    split_ifs
    · exact ent_cM_row_zero _ _ _
    · rfl
  rcases lt_trichotomy t (l : ℤ) with fit | eq | late
  · obtain ⟨x, hx⟩ : ∃ x : ℕ, s = x := ⟨s.toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, t = y := ⟨t.toNat, by omega⟩
    rw [board_ent_eq k reach hx hy (by omega)]
    by_contra nz
    obtain ⟨a, z, ax, yz, item, zl⟩ :=
      exists_item_of_cM_ne_zero k.left k.span_left (u := x) (v := y) (by omega) (by omega)
        (by omega) nz
    have we : a + (z - a) = z := by have := item.lt; omega
    exact outside a (z-a) (by rwa [we]) (by rw [we]; exact k.span_left ▸ zl)
      (by omega) (by omega) (by rw [we]; omega)
  · rw [eq, board_ent_eq k reach (y := s.toNat) (z := l) (by omega) rfl le_rfl, cI, Nat.sub_self]
    exact ent_cM_col_zero _ _ _
  · exact board_ent_outside (Or.inr late)

/-- The closing identities use entries of the smallest domain, not a copy of an entire terminal
column. At a free last interior column `l-b`, all strict terms ending there, passing it, or
starting below `b` already have their smallest-domain value. These three regions contain the
four families of both high closing tests. -/
theorem terminal_free_board_eq_cv (k : Coequal D D' l)
    (reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0)
    (aW : AlignedWide k b c) (lc : (l : ZMod b) = c)
    (free : Free D l b c (l - b)) {x y : ℤ} (xy : x < y)
    (region : x < b ∨ (l - b : ℕ) ≤ y) :
    (k.board 0 reach).ent x y = cv k b c x y := by
  by_cases neg : x < 0
  · rw [board_ent_outside (Or.inl neg), cv_neg neg]
  by_cases past : (l : ℤ) < y
  · rw [board_ent_outside (Or.inr past), cv_past past]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, x = p := ⟨x.toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, y = q := ⟨y.toNat, by omega⟩
  rw [board_ent_eq k reach rfl rfl (by omega), cv_nat (by omega) (by omega)]
  refine (domEntry_root k.left k.span_left fun a w W => ?_).symm
  obtain ⟨fit, width, ap, qa⟩ := W.2
  have fl : a + w < l := k.span_left ▸ fit
  refine (not_le_of_gt width) ?_
  rcases region with openBand | closeBand
  · exact item_width_near_opening aW W.1 fl (by omega)
  by_cases atEnd : q = l - b
  · exact False.elim (free a w W.1 fl width.le ⟨by omega, by omega⟩)
  exact item_width_near_closing aW lc W.1 fl (by omega)

/-- The untruncated physical subtraction at a fitted closing and the first closing of one
child domain. Only the derivative and quadratic parts are canceled here; all four families
still carry their actual, possibly unmeasured, arm values. -/
theorem high_closing_difference (S : AlignedSub h b c Φ k o)
    (c0 : 0 < c) (cb : c < b) {J T t : ℕ} (hi : c < T)
    (t0 : 0 < t) (tb : t ≤ b) (fit : T ≤ c + t)
    (cj : c ≤ J) (margin : J + b ≤ l) (phase : (J : ZMod b) = c) :
    let Bd := k.board 0 S.reach
    ∑ u ∈ range (l + 1), (Bd.arms ((J : ℤ) - T) T t (J + t - T) J u -
      Bd.arms ((c : ℤ) - T) T t (c + t - T) c u) = 0 := by
  let Bd := k.board 0 S.reach
  have der := high_closing_deriv_eq S c0 cb hi tb cj (by omega) fit (by omega) phase
  have row (C : ℕ) (cC : c ≤ C) (Cl : C + t - T ≤ l) (Cbound : C ≤ l) :
      Bd.deriv (C + t - T) (l - C) (l - t) =
        ∑ u ∈ range (l + 1), Bd.arms ((C : ℤ) - T) T t (C + t - T) C u := by
    have eq := Bd.ordered_arms (x := (C : ℤ) - T) (U := l+1)
      (I := C+t-T) (J := C) (t := t) (T := T) (by change _ = _ - 0; omega)
      (by omega) Cl Cbound t0 (by omega : t ≤ l) (by change 0+l < l+1; omega)
    have z := Bd.quadPart_eq_zero (a := C+t-T) (b := l-C) (k := l-t)
      (by change C+t-T+(l-C)+(l-t)+2*0 < 2*l; omega)
    simpa only [show Bd.l = l from rfl, z, add_zero] using eq
  rw [row J cj (by omega) (by omega), row c le_rfl (by omega) (by omega)] at der
  exact (sum_sub_distrib _ _).trans (sub_eq_zero.mpr der)

/-- The same physical subtraction when the tested column is the last interior closing. -/
theorem terminal_high_closing_difference (S : AlignedSub h b c Φ k o)
    (c0 : 0 < c) (cb : c < b) {T t : ℕ} (hi : c < T)
    (t0 : 0 < t) (tb : t ≤ b) (fit : T ≤ c + t) :
    let Bd := k.board 0 S.reach
    let J := l - b
    ∑ u ∈ range (l + 1), (Bd.arms ((J : ℤ) - T) T t (J + t - T) J u -
      Bd.arms ((c : ℤ) - T) T t (c + t - T) c u) = 0 := by
  have len := S.two
  have phase : ((l - b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_sub (by omega), S.span, ZMod.natCast_self, sub_zero]
  exact high_closing_difference S c0 cb hi t0 tb fit (by omega) (by omega) phase

/-- The same subtraction truncated at reach `b+c`. Actual geometry, not a truncation of
the board or a period on the omitted class, makes each longer term vanish. -/
theorem terminal_high_closing_truncated (S : AlignedSub h b c Φ k o)
    (aW : AlignedWide k b c) (c0 : 0 < c) (cb : c < b)
    (free : Free D l b c (l - b)) {T t : ℕ} (hi : c < T)
    (t0 : 0 < t) (tb : t ≤ b) (fit : T ≤ c + t) :
    let Bd := k.board 0 S.reach
    let J := l - b
    ∑ u ∈ range (b + c - T + 1), (Bd.arms ((J : ℤ) - T) T t (J + t - T) J u -
      Bd.arms ((c : ℤ) - T) T t (c + t - T) c u) = 0 := by
  have len := S.two
  let J := l - b
  let Bd := k.board 0 S.reach
  let P (u : ℕ) := Bd.arms ((J : ℤ) - T) T t (J + t - T) J u -
    Bd.arms ((c : ℤ) - T) T t (c + t - T) c u
  have eq : ∑ u ∈ range (l + 1), P u = 0 := terminal_high_closing_difference S c0 cb hi t0 tb fit
  change ∑ u ∈ range (b+c-T+1), P u = 0
  rw [← eq]
  refine sum_subset (range_mono (by omega)) fun u _ big => ?_
  rw [mem_range, not_lt] at big
  have first : Bd.ent ((J : ℤ) - T - u) J = 0 := by
    refine no_long_closing_entry (b := b) (c := c) k S.reach (by omega) ?_
    intro a w pos aw wb left right
    exact free a w pos aw wb.le ⟨by omega, by omega⟩
  have second : Bd.ent (J+t-T : ℕ) ((J : ℤ)+t+u) = 0 := by
    refine no_long_closing_entry (b := b) (c := c) k S.reach
      (by dsimp [J]; omega) ?_
    intro a w pos aw wb _ right
    exact (not_le_of_gt wb) (item_width_near_closing aW S.span pos aw (by
      change (J : ℤ) + t + u ≤ (a+w : ℕ) at right
      dsimp [J] at right
      omega))
  have first' : Bd.ent ((c : ℤ) - T - u) c = 0 := board_ent_outside (Or.inl (by omega))
  have second' : Bd.ent (c+t-T : ℕ) ((c : ℤ)+t+u) = 0 := by
    refine no_long_closing_entry (b := b) (c := c) k S.reach (by omega) ?_
    intro a w pos aw wb left _
    exact (not_le_of_gt wb) (item_width_near_opening aW pos aw (by omega))
  have near : Bd.ent ((t : ℤ)-T-u) t = 0 := board_ent_outside (Or.inl (by omega))
  have far : Bd.ent ((l : ℤ)-t) ((l : ℤ)-t+T+u) = 0 := board_ent_outside (Or.inr (by omega))
  simp only [P, Board.arms, show Bd.e = 0 from rfl, show Bd.l = l from rfl, Nat.cast_zero,
    sub_zero, first, second, first', second', near, far, mul_zero, add_zero]

/-- The high two-closing law in the smallest-domain entries. Conversion to `closeTermE`
uses the physical placement of each interval; it does not identify a terminal column
with an interior one. -/
theorem terminal_high_cv_truncated (S : AlignedSub h b c Φ k o)
    (aW : AlignedWide k b c) (c0 : 0 < c) (cb : c < b)
    (free : Free D l b c (l - b)) {T t : ℕ} (hi : c < T)
    (t0 : 0 < t) (tb : t ≤ b) (fit : T ≤ c + t) :
    let Bd := k.board 0 S.reach
    ∑ u ∈ range (b + c - T + 1),
      (closeTermE k b c Bd T t (l - b) u - closeTermE k b c Bd T t c u) = 0 := by
  have len := S.two
  let Bd := k.board 0 S.reach
  let J := l - b
  have term (C u : ℕ) (atC : C = J ∨ C = c) :
      closeTermE k b c Bd T t C u =
        Bd.arms ((C : ℤ) - T) T t (C + t - T) C u := by
    have cC : c ≤ C := by
      rcases atC with rfl | rfl
      · dsimp [J]
        omega
      · exact le_rfl
    have ri : ((C + t - T : ℕ) : ℤ) = (C : ℤ) - T + t := by omega
    have qi : ((C : ℤ) - T + t).toNat = C + t - T := by omega
    have noWide (x y : ℤ) (xy : x < y) (reg : x < b ∨ (J : ℤ) ≤ y) :
        Bd.ent x y = cv k b c x y :=
      terminal_free_board_eq_cv k S.reach aW S.span free xy reg
    have first := noWide ((C : ℤ) - T - u) C (by omega) (by
      rcases atC with rfl | rfl
      · exact Or.inr le_rfl
      · exact Or.inl (by omega))
    have second := noWide ((C : ℤ) - T + t) ((C : ℤ) + t + u) (by omega) (by
      rcases atC with rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
    have fixed₁ := noWide ((t : ℤ) - T - u) t (by omega) (Or.inl (by omega))
    have fixed₂ := noWide ((l : ℤ) - t) ((l : ℤ) - t + T + u) (by omega)
      (Or.inr (by dsimp [J]; omega))
    simp only [closeTermE, Board.arms, show Bd.e = 0 from rfl, show Bd.l = l from rfl,
      Nat.cast_zero, sub_zero, qi, ri, first, second, fixed₁, fixed₂]
  exact (sum_congr rfl fun u _ => congrArg₂ Sub.sub
    (term J u (Or.inl rfl)) (term c u (Or.inr rfl))).trans
    (terminal_high_closing_truncated S aW c0 cb free hi t0 tb fit)

/-- Feed the parent's actual joint arm into the truncated two-closing law of the matched child.
The true last closing reads `z`, the first closing reads `-z`, and no periodic equality between
those two readings is used. The other grades are left in their physical board form. -/
theorem terminal_high_closing_actual (M : Matched (D := D) (D' := D') h a l)
    (S : AlignedSub h b c Φ M.coequal a) (H : LeadingCycle h 0 b c d B)
    (c0 : 0 < c) (cb : c < b) (lead : ∀ z, Φ 0 z = B (ZMod.castHom H.step_dvd (ZMod d) z))
    {n : ℕ} {δ : ℕ → ℕ} (growth : Growth Φ 0 c d n δ)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (free : Free D l b c (l - b)) {T t : ℕ} (hi : c < T)
    (t0 : 0 < t) (tb : t ≤ b) (fit : T ≤ c + t) :
    let Bd := M.coequal.board 0 S.reach
    let J := l - b
    let I := J + t - T
    let u₀ := b - c
    let z := (h.board 0 hr).arm u₀ b
    let K := Bd.arm u₀ (l - t)
    ∑ u ∈ range (b + c - T + 1),
      (if u = u₀ then
        (Bd.arm u₀ I + K) * Bd.ent ((J : ℤ) - T - u₀) J -
          (z + K) * Bd.ent I ((J : ℤ) + t + u₀) +
          (K - z) * Bd.ent (c + t - T : ℕ) ((c : ℤ) + t + u₀)
      else Bd.arms ((J : ℤ) - T) T t I J u -
        Bd.arms ((c : ℤ) - T) T t (c + t - T) c u) = 0 := by
  have len := S.two
  let Bd := M.coequal.board 0 S.reach
  let J := l - b
  let I := J + t - T
  let v := b - c
  let z := (h.board 0 hr).arm v b
  let K := Bd.arm v (l - t)
  have pair : Bd.arm v b = z ∧ Bd.arm v (l - c) = -z :=
    item_actual_terminal_arm (hr := hr) M ν μ c0 cb (by omega)
  have read := terminal_high_closing_truncated S (alignedWide_of_domain S H cb lead growth)
    c0 cb free hi t0 tb fit
  refine (sum_congr rfl fun u _ => ?_).trans read
  by_cases sing : u = v
  · subst u
    rw [ite_eq_left rfl]
    change (Bd.arm v I + K) * Bd.ent ((J : ℤ) - T - v) J -
        (z + K) * Bd.ent I ((J : ℤ) + t + v) +
        (K - z) * Bd.ent (c + t - T : ℕ) ((c : ℤ) + t + v) =
      Bd.arms ((J : ℤ) - T) T t I J v - Bd.arms ((c : ℤ) - T) T t (c + t - T) c v
    have first : Bd.ent ((c : ℤ) - T - v) c = 0 := board_ent_outside (Or.inl (by omega))
    have near : Bd.ent ((t : ℤ) - T - v) t = 0 :=
      board_ent_outside (Or.inl (by dsimp [v]; omega))
    have far : Bd.ent ((l : ℤ) - t) ((l : ℤ) - t + T + v) = 0 :=
      board_ent_outside (Or.inr (by dsimp [v]; omega))
    simp only [Board.arms, show Bd.e = 0 from rfl, show Bd.l = l from rfl, Nat.cast_zero,
      sub_zero, show l - J = b by dsimp [J]; omega, pair.1, pair.2, first, near, far,
      mul_zero, add_zero, K]
    ring
  · rw [ite_eq_right sing]

/-- The high absolute upper law in the selected matched child at its last interior closing
`J=l-b` and at the direction `c`. At the joint grade the sole surviving coefficient uses
the parent's actual arm at `b`; the second multiplier is zero. Long terms are absent by
the free-column condition and the alignment of wider children, not by truncating the board. -/
theorem terminal_high_upper_law (M : Matched (D := D) (D' := D') h a l)
    (S : AlignedSub h b c Φ M.coequal a) (H : LeadingCycle h 0 b c d B)
    (c0 : 0 < c) (cb : c < b) (lead : ∀ z, Φ 0 z = B (ZMod.castHom H.step_dvd (ZMod d) z))
    {n : ℕ} {δ : ℕ → ℕ} (growth : Growth Φ 0 c d n δ)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (free : Free D l b c (l - b)) {T : ℕ} (hi : c < T) (Tb : T < b)
    (priv : ((l - b + c - T : ℕ) : ZMod b) ≠ 0) :
    let Bd := M.coequal.board 0 S.reach
    let J := l - b
    let I := J + c - T
    let z := (h.board 0 hr).arm (b - c) b
    ∑ u ∈ range (b + c - T + 1),
      ((Φ u I + (if u = b - c then -z else Φ u 0)) * Bd.ent ((J : ℤ) - T - u) J
        - (if u = b - c then 0 else 2 * Φ u 0) * Bd.ent I ((J : ℤ) + c + u)) = 0 := by
  have len := S.two
  let Bd := M.coequal.board 0 S.reach
  let J := l - b
  let I := J + c - T
  let z := (h.board 0 hr).arm (b - c) b
  let P (u : ℕ) := (Bd.arm u I + Bd.arm u (l - c)) * Bd.ent ((J : ℤ) - T - u) J -
      (Bd.arm u b + Bd.arm u (l - c)) * Bd.ent I ((J : ℤ) + c + u)
  have eq : ∑ u ∈ range (l + 1), P u = 0 := terminal_high_ordered M.coequal S.reach c0 cb len hi Tb
  have aW := alignedWide_of_domain S H cb lead growth
  have truncated : ∑ u ∈ range (b + c - T + 1), P u = 0 := by
    rw [← eq]
    refine sum_subset (range_mono (by omega)) fun u ul big => ?_
    rw [mem_range, not_lt] at big
    have first : Bd.ent ((J : ℤ) - T - u) J = 0 := by
      refine no_long_closing_entry (b := b) (c := c) M.coequal S.reach (by omega) ?_
      intro a w pos fit width left right
      exact free a w pos fit width.le ⟨by omega, by omega⟩
    have second : Bd.ent I ((J : ℤ) + c + u) = 0 := by
      refine no_long_closing_entry (b := b) (c := c) M.coequal S.reach
        (by dsimp [I, J]; omega) ?_
      intro a w pos fit width _ right
      exact (not_le_of_gt width) (item_width_near_closing aW S.span pos fit (by
        change (J : ℤ) + c + u ≤ (a + w : ℕ) at right
        dsimp [J] at right
        omega))
    simp only [P, first, second, mul_zero, sub_zero]
  have B0 : Bd.arm (b - c) b = z ∧ Bd.arm (b - c) (l - c) = -z :=
    item_actual_terminal_arm (hr := hr) M ν μ c0 cb (by omega)
  have lc : ((l - c : ℕ) : ZMod b) = 0 := by
    rw [Nat.cast_sub (by omega), S.span, sub_self]
  change ∑ u ∈ range (b + c - T + 1),
    ((Φ u I + (if u = b - c then -z else Φ u 0)) * Bd.ent ((J : ℤ) - T - u) J -
        (if u = b - c then 0 else 2 * Φ u 0) * Bd.ent I ((J : ℤ) + c + u)) = 0
  refine (sum_congr rfl fun u hu => ?_).trans truncated
  rw [mem_range] at hu
  have armI : Bd.arm u I = Φ u I := by
    refine domain_arm_measured S (by omega) (by dsimp [I, J]; omega)
      (by dsimp [I, J]; omega) ?_
    rintro (⟨_, iz | iz | ⟨cz, _⟩⟩ | ⟨_, _, di⟩)
    · dsimp [I,J] at iz
      omega
    · dsimp [I,J] at iz
      omega
    · omega
    · exact priv ((ZMod.natCast_eq_zero_iff _ _).2 di)
  by_cases sing : u = b - c
  · subst u
    dsimp only [P]
    rw [armI, B0.1, B0.2, ite_eq_left rfl, ite_eq_left rfl, add_neg_cancel]
  · have measured (i : ℕ) (lo : u ≤ i) (up : i < l) (i0 : 0 < i) :
        Bd.arm u i = Φ u i := by
      refine domain_arm_measured S (by omega) lo up.le ?_
      rintro (⟨_, iz | iz | ⟨cz, _⟩⟩ | ⟨_, uz, _⟩)
      · omega
      · omega
      · omega
      · exact sing uz
    dsimp only [P]
    rw [armI, measured b (by omega) (by omega) (by omega),
      measured (l - c) (by omega) (by omega) (by omega), ZMod.natCast_self, lc,
      ite_eq_right sing, ite_eq_right sing, two_mul]

/-- A strict interval passing through a free closing column is read in its selected domain:
no wider child can contain it. This applies also when one of its coordinates clips. -/
theorem board_eq_cv_at_free (k : Coequal D D' l)
    (reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0)
    {J : ℕ} (free : Free D l b c J) {x y : ℤ} (left : x < J) (right : (J : ℤ) ≤ y) :
    (k.board 0 reach).ent x y = cv k b c x y := by
  by_cases neg : x < 0
  · rw [board_ent_outside (Or.inl neg), cv_neg neg]
  by_cases past : (l : ℤ) < y
  · rw [board_ent_outside (Or.inr past), cv_past past]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, x = p := ⟨x.toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, y = q := ⟨y.toNat, by omega⟩
  rw [board_ent_eq k reach rfl rfl (by omega), cv_nat (by omega) (by omega)]
  refine (domEntry_root k.left k.span_left fun a w W => ?_).symm
  exact free a w W.1 (k.span_left ▸ W.2.1) W.2.2.1.le ⟨by have := W.2.2.2.1; omega,
    by have := W.2.2.2.2; omega⟩

/-- At any free column, the high absolute row in direction `c` truncates in the smallest-domain
entries. The derivative is an actual negative-grade zero, not a value read from a list.
Both moving intervals pass through `J`; the two fixed intervals clip. -/
theorem free_high_absolute_sum (k : Coequal D D' l)
    (reach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0)
    (c0 : 0 < c) (cb : c < b) (len : 2 * b ≤ l) {J T : ℕ}
    (jl : J ≤ l) (free : Free D l b c J) (fit : T ≤ J + c) (hi : c < T) :
    let Bd := k.board 0 reach
    let I := J + c - T
    ∑ u ∈ range (b + c - T + 1),
      ((Bd.arm u I + Bd.arm u (l - c)) * cv k b c ((J : ℤ) - T - u) J
        - (Bd.arm u (l - J) + Bd.arm u (l - c)) * cv k b c I ((J : ℤ) + c + u)) = 0 := by
  let Bd := k.board 0 reach
  let I := J + c - T
  have hI : (I : ℤ) = (J : ℤ) - T + c - (0 : ℕ) := by dsimp [I]; omega
  have der : Bd.deriv I (l - J) (l - c) = 0 :=
    k.board_deriv_zero reach (reach _ _ (by dsimp [I]; omega))
  have quad : quadPart Bd.X I (l - J) (l - c) = 0 :=
    Bd.quadPart_eq_zero (by change I + (l - J) + (l - c) + 2 * 0 < 2 * l; dsimp [I]; omega)
  have eq := Bd.ordered_arms (x := (J : ℤ) - T) (T := T) (t := c) (I := I) (J := J)
    (U := l + 1) hI (by omega) (by change I ≤ l; dsimp [I]; omega) jl
    c0 (by change c ≤ l; omega) (by change 0 + l < l + 1; omega)
  change Bd.deriv I (l - J) (l - c) = _ + quadPart Bd.X I (l - J) (l - c) at eq
  rw [der, quad, add_zero] at eq
  let P := fun u : ℕ => (Bd.arm u I + Bd.arm u (l - c)) * cv k b c ((J : ℤ) - T - u) J -
    (Bd.arm u (l - J) + Bd.arm u (l - c)) * cv k b c I ((J : ℤ) + c + u)
  have untruncated : ∑ u ∈ range (l + 1), P u = 0 := by
    refine (sum_congr rfl fun u _ => ?_).trans eq.symm
    have fst : Bd.ent ((c : ℤ) - T - u) c = 0 := board_ent_outside (Or.inl (by omega))
    have snd : Bd.ent ((l : ℤ) - c) ((l : ℤ) - c + T + u) = 0 :=
      board_ent_outside (Or.inr (by omega))
    have f₁ : Bd.ent ((J : ℤ) - T - u) J = cv k b c ((J : ℤ) - T - u) J :=
      board_eq_cv_at_free k reach free (by omega) le_rfl
    have f₂ : Bd.ent I ((J : ℤ) + c + u) = cv k b c I ((J : ℤ) + c + u) :=
      board_eq_cv_at_free k reach free (by dsimp [I]; omega) (by omega)
    simp only [P, Board.arms, show Bd.l = l from rfl, show Bd.e = 0 from rfl, Nat.cast_zero,
      sub_zero, fst, snd, mul_zero, add_zero, f₁, f₂]
  change ∑ u ∈ range (b + c - T + 1), P u = 0
  rw [← untruncated]
  refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
  rw [mem_range, not_lt] at hu
  have long_zero {x y : ℤ} (long : (b + c : ℕ) < y - x) : cv k b c x y = 0 := by
    unfold cv
    split_ifs with q
    · exact domEntry_large k.left (by rw [k.span_left]; omega) (by omega)
    · rfl
  simp only [P, long_zero (x := (J : ℤ) - T - u) (y := J) (by omega),
    long_zero (x := (I : ℤ)) (y := (J : ℤ) + c + u) (by dsimp [I]; omega),
    mul_zero, sub_zero]

/-- Equality of the canonical entries at two proper representatives follows from vanishing
of the intervening `b`-differences on that class. -/
theorem child_translate_of_higher (k : Coequal D D' l) {R x y : ℕ}
    (eq : (x : ZMod b) = y) (x0 : 0 < x) (y0 : 0 < y) (xl : x + R < l) (yl : y + R < l)
    (higher : ∀ q, 0 < q → q + b + R < l → (q : ZMod b) = x →
      domDiff k.left l b c R q = 0) :
    domEntry (b + c) D k.left x (x + R) = domEntry (b + c) D k.left y (y + R) := by
  wlog le : x ≤ y generalizing x y
  · exact (this eq.symm y0 x0 yl xl
      (fun q q0 ql qe => higher q q0 ql (qe.trans eq.symm)) (by omega)).symm
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 eq)
  have ey : y = x + n * b := by rw [Nat.mul_comm]; omega
  have go : ∀ m ≤ n, domEntry (b + c) D k.left x (x + R) =
      domEntry (b + c) D k.left (x + m * b) (x + m * b + R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro mn
      have edge := Nat.mul_le_mul_right b mn
      rw [Nat.succ_mul] at edge
      rw [ih (by omega), Nat.succ_mul, ← Nat.add_assoc]
      have cast : ((x + m * b : ℕ) : ZMod b) = x := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have z := higher (x + m * b) (by omega) (by omega) cast
      have fits : 0 < x + m * b ∧ x + m * b + b + R < l := by omega
      simpa only [domDiff, ite_eq_left fits, sub_eq_zero] using z
  rw [ey]
  exact go n le_rfl

/-- A private interval of reach at least `b` vanishes once its differences at this reach are
confined to the grid. Place the same residue across the genuine before-cut of the selected
domain. Only this higher reach is needed, so the argument can be used in descent. -/
theorem high_private_zero_of_child_cut [NeZero b] (k : Coequal D D' l)
    {A R x E : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (bR : b ≤ R) (capR : R ≤ b + c)
    (x0 : 0 < x) (xl : x + R < l) (priv : ¬ E ∣ x)
    (higher : ∀ y, 0 < y → y + b + R < l → ¬ E ∣ y → domDiff k.left l b c R y = 0) :
    domEntry (b + c) D k.left x (x + R) = 0 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  let s := A - b + x % b
  have rem0 : 0 < x % b := Nat.pos_of_ne_zero (fun q => priv (Eb.trans (Nat.dvd_of_mod_eq_zero q)))
  have rb := Nat.mod_lt x b0
  have cast : (s : ZMod b) = x := by
    rw [show s = A - b + x % b by rfl, Nat.cast_add, Nat.cast_sub bA,
      (ZMod.natCast_eq_zero_iff _ _).2 Ab, ZMod.natCast_self, sub_zero, zero_add,
      ZMod.natCast_mod]
  have eq := child_translate_of_higher (c := c) k cast.symm x0 (by dsimp [s]; omega)
    xl (by dsimp [s]; omega) fun p p0 pl pc => higher p p0 pl fun dp => by
      have pE := congrArg (ZMod.castHom Eb (ZMod E)) pc
      rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 dp] at pE
      exact priv ((ZMod.natCast_eq_zero_iff _ _).1 pE.symm)
  have zero := cv_cut (h := k) (b := b) (c := c) cut.2
    (show s ≤ A - 1 by dsimp [s]; omega)
    (show A - 1 < s + R by dsimp [s]; omega)
    (show s + R ≤ l by dsimp [s]; omega)
  rw [cv_nat (by omega : s < s + R) (by dsimp [s]; omega)] at zero
  exact eq.trans zero

/-- At the direction `c`, the actual joint pair at a nonterminal free closing uses `J+b`
as its second column. At that strictly greater reach its two moving entries are zero by
the preceding confinement, not because the skipped multiplier is assigned a periodic value. -/
theorem nonterminal_joint_entries_zero [NeZero b] (k : Coequal D D' l)
    {A J T E : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (cb : c < b) (hi : c < T) (Tb : T < b)
    (bJ : b + c ≤ J) (next : J + b < l) (capR : T + (b - c) ≤ b + c)
    (priv : ¬ E ∣ J + c - T)
    (higher : ∀ y, 0 < y → y + b + (T + (b - c)) < l → ¬ E ∣ y →
      domDiff k.left l b c (T + (b - c)) y = 0) :
    cv k b c ((J : ℤ) - T - (b - c : ℕ)) J = 0 ∧
      cv k b c (J + c - T : ℕ) (J + b : ℕ) = 0 := by
  let I := J + c - T
  let R := T + (b - c)
  have er : I + R = J + b := by dsimp [I, R]; omega
  have ir : I < I + R := by dsimp [R]; omega
  have zero : domEntry (b + c) D k.left I (I + R) = 0 :=
    high_private_zero_of_child_cut k Eb cut Ab bA margin (R := R) (by dsimp [R]; omega)
      capR (by dsimp [I]; omega) (by rwa [er]) priv higher
  have two : cv k b c I (J + b : ℕ) = 0 := by
    rw [← er, cv_nat ir (by rw [er]; omega)]
    exact zero
  refine ⟨?_, two⟩
  have e : (J : ℤ) - T - (b - c : ℕ) = ((J - R : ℕ) : ℤ) := by dsimp [R]; omega
  rw [e, cv_nat (by dsimp [R]; omega : J - R < J) (by omega)]
  let s := J - R
  have sr : s + R = J := by dsimp [s,R]; omega
  have si : s + b = I := by dsimp [s,R,I]; omega
  have pr : ¬ E ∣ s := fun d' => priv (show E ∣ I from si ▸ Nat.dvd_add d' Eb)
  have s0 : 0 < s := Nat.pos_of_ne_zero fun e => pr (e ▸ dvd_zero E)
  have snext : s + b + R < l := by rw [si, er]; exact next
  rw [← sr, Nat.add_sub_cancel]
  have trans := higher s s0 snext pr
  rw [domDiff, ite_eq_left ⟨s0, snext⟩, si, sub_eq_zero] at trans
  exact trans.trans zero

/-- The actual singular coefficient at a free closing in direction `c`. The second column
is `J+b`, not the first closing `c` or the physical terminal. The skipped coefficient
at `l-J` is retained here; it is the higher-reach entry, not this coefficient, that
vanishes in `nonterminal_joint_entries_zero`. -/
theorem joint_closing_term_at_neighbor (M : Matched (D := D) (D' := D') h a l)
    (ν : ∀ s, 0 < s → s < b → coeff s (M.left.nu h.left) = 0)
    (μ : ∀ s, 0 < s → s < b → coeff s (M.left.mu h.left) = 0)
    (c0 : 0 < c) (cb : c < b) (bl : b < l)
    {J T : ℕ} (hi : c < T) (fit : T ≤ J + c) :
    let Bd := M.coequal.board 0 (item_reach hr M)
    let u := b - c
    let z := (h.board 0 hr).arm u b
    closeTermE M.coequal b c Bd T c J u =
      (Bd.arm u (J + c - T) - z) * cv M.coequal b c ((J : ℤ) - T - u) J -
      (Bd.arm u (l - J) - z) * cv M.coequal b c (J + c - T : ℕ) (J + b : ℕ) := by
  dsimp only
  let Bd := M.coequal.board 0 (item_reach hr M)
  have one := (item_actual_terminal_arm (hr := hr) M ν μ c0 cb bl).2
  have j : ((J : ℤ) - T + c) = ((J + c - T : ℕ) : ℤ) := by omega
  have col : (J : ℤ) + c + (b - c : ℕ) = (J + b : ℕ) := by push_cast; omega
  have f₁ : cv M.coequal b c ((c : ℤ) - T - (b - c : ℕ)) c = 0 := cv_neg (by omega)
  have f₂ : cv M.coequal b c ((l : ℤ) - c) ((l : ℤ) - c + T + (b - c : ℕ)) = 0 :=
    cv_past (by omega)
  change closeTermE M.coequal b c Bd T c J (b - c) = _
  change Bd.arm (b - c) (l - c) = _ at one
  simp only [closeTermE, show Bd.l = l from rfl, j, col, one, f₁, f₂,
    Int.toNat_natCast, mul_zero, add_zero, sub_zero]
  ring

/-- At `h=c` the nonterminal high closing law has no contribution from the omitted grade.
All other coefficients read the measured lists. The omission is paid at the genuine neighboring
column `J+b`, using only confinement at the higher reach `T+(b-c)`. -/
theorem nonterminal_high_closing_law [NeZero b] (S : AlignedSub h b c Φ k o)
    {A J T E : ℕ} (Eb : E ∣ b) (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l) (c0 : 0 < c) (cb : c < b) (hi : c < T) (Tb : T < b)
    (bJ : b + c ≤ J) (next : J + b < l) (phase : (J : ZMod b) = c)
    (free : Free D l b c J) (priv : ¬ E ∣ J + c - T)
    (higher : ∀ y, 0 < y → y + b + (T + (b - c)) < l → ¬ E ∣ y →
      domDiff k.left l b c (T + (b - c)) y = 0) :
    let I := J + c - T
    ∑ u ∈ (range (b + c - T + 1)).erase (b - c),
      ((Φ u I + Φ u 0) * cv k b c ((J : ℤ) - T - u) J -
        (2 * Φ u 0) * cv k b c I ((J : ℤ) + c + u)) = 0 := by
  let I := J+c-T
  let Bd := k.board 0 S.reach
  let P (u : ℕ) := (Bd.arm u I + Bd.arm u (l-c)) * cv k b c ((J : ℤ)-T-u) J -
    (Bd.arm u (l-J) + Bd.arm u (l-c)) * cv k b c I ((J : ℤ)+c+u)
  have tall : 2 * b ≤ l := S.two
  have eq : ∑ u ∈ range (b+c-T+1), P u = 0 :=
    free_high_absolute_sum k S.reach c0 cb tall (by omega) free (by omega) hi
  have er : ∑ u ∈ (range (b+c-T+1)).erase (b-c), P u = 0 := by
    rw [← eq]
    refine sum_subset (erase_subset _ _) fun u hu hnot => ?_
    by_cases sing : u = b-c
    swap
    · exact False.elim (hnot (mem_erase.2 ⟨sing, hu⟩))
    subst u
    rw [mem_range] at hu
    obtain ⟨first, second⟩ := nonterminal_joint_entries_zero k Eb cut Ab bA margin cb hi Tb bJ next
      (by omega) priv higher
    have nextCol : (J : ℤ) + c + (b - c : ℕ) = (J + b : ℕ) := by push_cast; omega
    change cv k b c I (J + b : ℕ) = 0 at second
    simp only [P, nextCol, first, second, mul_zero, sub_zero]
  refine (sum_congr rfl fun u hu => ?_).trans er
  obtain ⟨sing, small⟩ := mem_erase.1 hu
  rw [mem_range] at small
  have ub : u < b := by omega
  have arm (s : ℕ) (s0 : 0 < s) (us : u ≤ s) (sl : s < l) : Bd.arm u s = Φ u s := by
    refine domain_arm_measured S ub us sl.le ?_
    rintro (⟨_, z | z | ⟨z, _⟩⟩ | ⟨_, uz, _⟩)
    · omega
    · omega
    · omega
    · exact sing uz
  have jz : ((l - J : ℕ) : ZMod b) = 0 := by
    rw [Nat.cast_sub (by omega), S.span, phase, sub_self]
  have cz : ((l - c : ℕ) : ZMod b) = 0 := by
    rw [Nat.cast_sub (by omega), S.span, sub_self]
  dsimp only [P]
  rw [arm I (by dsimp [I]; omega) (by dsimp [I]; omega) (by dsimp [I]; omega),
    arm (l - J) (by omega) (by omega) (by omega), arm (l - c) (by omega) (by omega) (by omega),
    jz, cz, two_mul]

/-- The completed high confinement gives the short first strip required by the lower pass.
Any proper item opening below `b` with width at least `b` has a private extreme; its
translate to the genuine before-cut is zero, contradicting the actual extreme. -/
theorem initial_items_below_of_high [NeZero b] (k : Coequal D D' l) (aW : AlignedWide k b c)
    {A : ℕ} (cut : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A)
    (margin : A + b + c ≤ l)
    (higher : ∀ R y, b ≤ R → R ≤ b + c → 0 < y → y + b + R < l → ¬ b ∣ y →
      domDiff k.left l b c R y = 0)
    {s w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) s (s + w))
    (sw : s + w < l) (sb : s < b) : w < b := by
  by_contra n
  have bw : b ≤ w := Nat.le_of_not_gt n
  have wb := item_width_near_opening aW pos sw sb
  have s0 := pos.one_le
  have priv : ¬ b ∣ s := fun h => by have := Nat.le_of_dvd s0 h; omega
  have zero := high_private_zero_of_child_cut k dvd_rfl cut Ab bA margin bw wb s0 sw priv
    (fun y => higher w y bw wb)
  obtain ⟨E, it⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact sw)
  have actual : domEntry (b + c) D k.left s (s+w) =
      SkewExistenceAyb.ent (cM k.left k.span_left) s (l - (s+w)) := by
    refine domEntry_root k.left k.span_left fun a v W => ?_
    exact (not_le_of_gt W.2.2.1) (item_width_near_opening aW W.1 (k.span_left ▸ W.2.1)
      (by have := W.2.2.2.1; omega))
  exact it.extreme_ne_zero k.left k.span_left (actual.symm.trans zero)

/-- The part of the confinement conclusion needed at one reach to turn actual differences
in the selected domain into cuts. A nonzero difference is on the final grid or nested in
an interval of length `c % E` opening on a step dividing `b`. -/
def DomConfinedAt (k : Coequal D D' l) (b c R : ℕ) : Prop :=
  ∀ y, 0 < y → y + b + R < l → domDiff k.left l b c R y ≠ 0 →
    (∃ E, E ∣ b ∧ E ∣ y ∧ R = c % E) ∨ b ∣ y

/-- The first slab has both actual cuts after the positive-reach confinement. The high
part first makes every item opening below `b` short. A shorter item crossing a separator
cannot be on one of the nested intervals and its extreme moves across a genuine cut.
This uses only canonical confinement, including when the domain contains wider items. -/
theorem first_slab_cuts_of_dom_confinement [NeZero b] (k : Coequal D D' l)
    (aW : AlignedWide k b c) (cb : c < b) {A C : ℕ}
    (cutA : IsCut D (A - 1)) (Ab : b ∣ A) (bA : b ≤ A) (margin : A + b + c ≤ l)
    (cutC : IsCut D C) (Cc : (C : ZMod b) = c) (cC : c ≤ C) (room : C + b ≤ l)
    (conf : ∀ R, 0 < R → DomConfinedAt k b c R) :
    IsCut D c ∧ IsCut D (b - 1) := by
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have high (R y : ℕ) (r : b ≤ R) (_ : R ≤ b + c)
      (y0 : 0 < y) (yl : y + b + R < l) (priv : ¬ b ∣ y) :
      domDiff k.left l b c R y = 0 := by
    by_contra ne
    rcases conf R (by omega) y y0 yl ne with ⟨E, _, _, ee⟩ | dy
    · have := Nat.mod_le c E
      omega
    · exact priv dy
  have kill {s w x e : ℕ}
      (pos : IsPositiveItem (wordX D) (wordY D) s (s + w)) (sw : s + w < l)
      (sb : s < b) (xx : 0 < x) (xf : x + w < l) (cls : (s : ZMod b) = x)
      (cut : IsCut D e) (xe : x ≤ e) (ex : e < x + w)
      (noNested : ∀ E, E ∣ b → E ∣ s → w ≠ c % E) : False := by
    have s0 := pos.one_le
    have w0 : 0 < w := by have := pos.lt; omega
    have ds : ¬ b ∣ s := fun z => by have := Nat.le_of_dvd s0 z; omega
    have copy := child_translate_of_higher (c := c) k cls s0 xx sw xf fun y y0 yl yc => by
      by_contra nz
      have divs (E : ℕ) (Eb : E ∣ b) (Ey : E ∣ y) : E ∣ s := by
        have eq := congrArg (ZMod.castHom Eb (ZMod E)) yc
        rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 Ey] at eq
        exact (ZMod.natCast_eq_zero_iff _ _).1 eq.symm
      rcases conf w w0 y y0 yl nz with ⟨E, Eb, Ey, ep⟩ | by'
      · exact noNested E Eb (divs E Eb Ey) ep
      · exact ds (divs b dvd_rfl by')
    have zero := cv_cut (h := k) (b := b) (c := c) cut.2 xe ex xf.le
    rw [cv_nat (by omega : x < x + w) xf.le] at zero
    obtain ⟨F', it⟩ := exists_itemWord k.left pos (by rw [k.span_left]; exact sw)
    have ent := domEntry_root (g := b + c) (x := s) (j := s + w) k.left k.span_left
      fun a v W => (not_le_of_gt W.2.2.1) (item_width_near_opening aW W.1 (k.span_left ▸ W.2.1)
        (by have := W.2.2.2.1; omega))
    exact it.extreme_ne_zero k.left k.span_left (ent.symm.trans (copy.trans zero))
  have beforeB : IsCut D (b - 1) := by
    refine ⟨by rw [k.span_left]; omega, ?_⟩
    by_contra no
    obtain ⟨s, w, E, it, pos, sb, bs⟩ := exists_item_cover k.left
      (m := b - 1) (by rw [k.span_left]; omega) no
    have sw : s + w < l := k.span_left ▸ it.lt_span
    have wb := initial_items_below_of_high k aW cutA Ab bA margin high pos sw (by omega)
    have s0 := pos.one_le
    let x := A - b + s
    have cls : (s : ZMod b) = x := by
      rw [show x = A - b + s by rfl, Nat.cast_add, Nat.cast_sub bA,
        (ZMod.natCast_eq_zero_iff _ _).2 Ab, ZMod.natCast_self, sub_self, zero_add]
    refine kill pos sw (by omega) (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
      cls cutA (by dsimp [x]; omega) (by dsimp [x]; omega) fun E Eb Es ep => ?_
    have eb : E ∣ b - s := Nat.dvd_sub Eb Es
    have := Nat.le_of_dvd (show 0 < b - s by omega) eb
    have := Nat.mod_lt c (Nat.pos_of_dvd_of_pos Eb b0)
    omega
  refine ⟨⟨by rw [k.span_left]; omega, ?_⟩, beforeB⟩
  by_contra no
  obtain ⟨s, w, E, it, pos, sc, cs⟩ := exists_item_cover k.left
    (m := c) (by rw [k.span_left]; omega) no
  have sw : s + w < l := k.span_left ▸ it.lt_span
  have wb := initial_items_below_of_high k aW cutA Ab bA margin high pos sw (by omega)
  have s0 := pos.one_le
  let x := C - c + s
  have cls : (s : ZMod b) = x := by
    rw [show x = C - c + s by rfl, Nat.cast_add, Nat.cast_sub cC, Cc, sub_self, zero_add]
  refine kill pos sw (by omega) (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
    cls cutC (by dsimp [x]; omega) (by dsimp [x]; omega) fun E _ Es ep => ?_
  have mod_eq : c % E = (c - s) % E := by
    conv_lhs => rw [show c = (c - s) + s by omega]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd Es, add_zero, Nat.mod_mod]
  have := Nat.mod_le (c - s) E
  omega

end SkewExistenceAyb.Tests
