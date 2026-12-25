/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.ShortWindowClosed
import SkewExistenceAyb.Forces.WholeForceColumns
import SkewExistenceAyb.Forces.Interior
import SkewExistenceAyb.Slab.Align

/-!
# Physical inputs of `lem:short-window-row`

Later openings are short on the actual leading profile, including excursions of the proper
interior. Column quotients are read on the actual weak windows on each heading. The same physical
translation reads the two kernel entries, including the earlier input column.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.History SkewExistenceAyb.DescLoad
open PowerSeries (coeff)

variable {A A' : Diagram} {N d : ℕ}

/-- A long intrinsic item of a reach-zero comparison opens on the least leading period.
`eq:negative-conjugation` is used on the full nesting, not on an unplaced intrinsic list. -/
theorem leading_period_dvd_of_nest [NeZero d] {h : Coequal A A' N} {a l : ℕ}
    {g : PowerSeries HField} (item : Nest h a l g) (reach : h.ReachLE 0)
    (B : ZMod d → HField) (diag : ∀ j, 0 < j → j < N → h.rx j j = B j)
    (least : ∀ p, (∀ j, B (p + j) = B j) → p = 0) (long : d ≤ l) : d ∣ a := by
  obtain ⟨head, fit⟩ := nest_facts item
  have period : ∀ j, 0 < j → j < l → B (0 + (j : ZMod d) + a) = B (0 + j) := by
    intro j j0 jl
    have e := item.conj reach j j (by omega) j0
    rw [sum_eq_single 0, sum_eq_single j] at e
    · rw [Nat.add_zero, Nat.sub_self, head, one_mul, one_mul, diag (a + j) (by omega)
        (by omega), diag j j0 (by omega), Nat.cast_add, add_comm (a : ZMod d) (j : ZMod d)] at e
      simpa only [zero_add] using e
    · intro p hp ne
      have := mem_range.1 hp
      rw [Coequal.rx_of_reach reach (by omega), mul_zero]
    · simp
    · intro u _ ne
      have := Nat.pos_of_ne_zero ne
      rw [Coequal.rx_of_reach reach (by omega), mul_zero]
    · simp
  exact (ZMod.natCast_eq_zero_iff _ _).1 (least _ (Slab.period_of_run B (a : ZMod d) 0 long period))

/-- The height of an intrinsic word is the height of its placement minus the height before
its opening. -/
private theorem height_of_intrinsic {D : Diagram} {a l : ℕ} (item : ItemOf A a l D)
    {k : ℕ} (hk : k ≤ l) : heightB A (a + k) = 1 + heightB D k := by
  have a0 := item.one_le
  have base := item.cut_left.2
  unfold heightB wordHeight at base ⊢
  rw [show a - 1 + 1 = a by omega] at base
  rw [show a + k + 1 = a + (k + 1) by omega, sum_range_add, base]
  refine congrArg (1 + ·) (sum_congr rfl fun x hx => ?_)
  have := mem_range.1 hx
  rw [item.wordX_eq _ (by omega), item.wordY_eq _ (by omega)]

/-- **`ShortOpenings` from the measured leading period.** After a start on `d`, the positive
later offsets below `d` cannot start a long item. For an excursion of height two we first cut
out its actual containing item and use its intrinsic height, then apply the nested conjugation
on the original heading. -/
theorem shortOpenings_of_leading [NeZero d] (h : Coequal A A' N) (reach : h.ReachLE 0)
    (B : ZMod d → HField) (diag : ∀ j, 0 < j → j < N → h.rx j j = B j)
    (least : ∀ p, (∀ j, B (p + j) = B j) → p = 0) {s τ w : ℕ}
    (s0 : 0 < s) (start : d ∣ s) (wd : w < d) (dτ : d ≤ τ) (fit : s + w < N) :
    ShortOpenings A s τ w := by
  intro a c l sa aw level before above ret
  by_contra tooLong
  have a0 : 0 < a := by omega
  have ac : a < c := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
  have cN : c < span A := by
    have zero : heightB A (span A) = 0 := (closedWord_wordX_wordY h.left).height_span
    by_contra le
    rcases eq_or_lt_of_le (not_lt.1 le) with eq | lt
    · rw [← eq, zero] at ret
      omega
    · have up := above (span A) (by rw [h.span_left]; omega) lt
      omega
  have off : ¬d ∣ a := by
    intro on
    have sub : d ∣ a - s := Nat.dvd_sub on start
    have := Nat.le_of_dvd (by omega : 0 < a - s) sub
    omega
  have len : d ≤ c - a := by omega
  rcases level with rfl | rfl
  · have positive : IsPositiveItem (wordX A) (wordY A) a c :=
      ⟨a0, ac, before, ret, above⟩
    obtain ⟨D, Dword⟩ := exists_itemOf h.left positive cN
    have eq : a + (c - a) = c := by omega
    obtain ⟨D', matchD, -⟩ := h.reach_match_item reach Dword (by rwa [eq]) (by omega)
    exact off (leading_period_dvd_of_nest (Nest.item matchD) reach B diag least len)
  · obtain ⟨o, p, oa, cp, outer, pN⟩ := exists_covering_item h.left (u := a - 1) (v := c)
      (by omega) (by omega) cN (fun k ka kc cut => by
        have ht := cut.2
        rcases eq_or_lt_of_le ka with eq | lt
        · rw [← eq, before] at ht
          omega
        · have := above k (by omega) kc
          omega)
    have strict : c < p := by
      rcases eq_or_lt_of_le cp with rfl | lt
      · have := outer.ret
        change heightB A c = 1 at this
        omega
      · exact lt
    obtain ⟨D, Dword⟩ := exists_itemOf h.left outer pN
    have op : o + (p - o) = p := by have := outer.lt; omega
    obtain ⟨D', matchD, -⟩ := h.reach_match_item reach Dword (by rwa [op])
      (by have := outer.lt; omega)
    have height (k : ℕ) (ok : o ≤ k) (kp : k ≤ p) : heightB A k = 1 + heightB D (k - o) := by
      have e := height_of_intrinsic Dword (k := k - o) (by omega)
      rwa [Nat.add_sub_of_le ok] at e
    have inner : IsPositiveItem (wordX D) (wordY D) (a - o) (c - o) := by
      refine ⟨by omega, by omega, ?_, ?_, fun k ka kc => ?_⟩
      · have e := height (a - 1) oa (by omega)
        rw [before, show a - 1 - o = a - o - 1 by omega] at e
        change heightB D (a - o - 1) = 1
        omega
      · have e := height c (by omega) cp
        rw [ret] at e
        change heightB D (c - o) = 1
        omega
      · have e := height (o + k) (by omega) (by omega)
        have u := above (o + k) (by omega) (by omega)
        rw [e, Nat.add_sub_cancel_left] at u
        change 1 < heightB D k
        omega
    have lc : c - o < span D := by rw [Dword.span_eq]; omega
    obtain ⟨E, Eword⟩ := exists_itemOf Dword.connected inner lc
    have eq : c - o - (a - o) = c - a := by omega
    rw [eq] at Eword
    obtain ⟨E', matchE, -⟩ := matchD.coequal.reach_match_item (matchD.reach_interior reach)
      Eword (by rwa [show a - o + (c - a) = c - o by omega]) (by omega)
    have nest := Nest.step matchD (Nest.item matchE) (by omega : a - o + (c - a) ≤ p - o)
    have on := leading_period_dvd_of_nest nest reach B diag least len
    rw [Nat.add_sub_of_le (by omega : o ≤ a)] at on
    exact off on

/-- The root's actual kernel read from a translated integer address. Addresses outside the
domain are blank, not clamped to the opening or to the terminal column. -/
noncomputable def placedKernel (hA : IsConnectedSkew A) (hN : span A = N) (shift x y : ℤ) : HField :=
  if 0 ≤ shift + x ∧ shift + x ≤ N ∧ 0 ≤ shift + y ∧ shift + y ≤ N
    then kernelEntry hA hN (shift + x).toNat (shift + y).toNat else 0

/-- Read a signed physical address by its actual two coordinates. -/
theorem placedKernel_read (hA : IsConnectedSkew A) (hN : span A = N) {shift x y : ℤ} {r s : ℕ}
    (hr : shift + x = r) (hs : shift + y = s) (rN : r ≤ N) (sN : s ≤ N) :
    placedKernel hA hN shift x y = kernelEntry hA hN r s := by
  rw [placedKernel, hr, hs, ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]

/-- The two positive placement reads in `lem:short-window-row`. The output date is `m+1=t`,
and the earlier input `y` on each board is solved for in the original exponent coordinates. -/
theorem forward_placement_reads (hA : IsConnectedSkew A) (hN : span A = N)
    {shift a b t p : ℤ} {o₁ o₂ m w : ℕ}
    (o₁eq : (o₁ : ℤ) = shift + a) (o₂eq : (o₂ : ℤ) = shift + b)
    (date : (m : ℤ) + 1 = t) (o₁N : o₁ + (m + 1) + w ≤ N) (o₂N : o₂ + (m + 1) + w ≤ N)
    (p0 : 0 ≤ p) (p₁ : p ≤ o₁) (p₂ : p ≤ o₂) :
    ∃ y₁ y₂ : Fin (N + 1), (y₁.val : ℤ) + p = o₁ ∧ (y₂.val : ℤ) + p = o₂ ∧
      placedKernel hA hN shift (a + (t + w)) (a - p) =
        kernelEntry hA hN (o₁ + (m + 1) + w) y₁.val ∧
      placedKernel hA hN shift (b + (t + w)) (b - p) =
        kernelEntry hA hN (o₂ + (m + 1) + w) y₂.val := by
  let y₁ : Fin (N + 1) := ⟨((o₁ : ℤ) - p).toNat, by omega⟩
  let y₂ : Fin (N + 1) := ⟨((o₂ : ℤ) - p).toNat, by omega⟩
  have y₁v : (y₁.val : ℤ) + p = o₁ := by dsimp [y₁]; omega
  have y₂v : (y₂.val : ℤ) + p = o₂ := by dsimp [y₂]; omega
  refine ⟨y₁, y₂, y₁v, y₂v, ?_, ?_⟩
  · exact placedKernel_read hA hN (by omega) (by omega) o₁N (by omega)
  · exact placedKernel_read hA hN (by omega) (by omega) o₂N (by omega)

/-- The measured one-row ending is independent of whether the column is read just to the cap
or on the larger genuine continuation. The off-column comparisons give the gain bound. -/
theorem short_ending_of_column (hA : IsConnectedSkew A) (hN : span A = N) {G n R : ℕ}
    (col : Fin (n + 1)) (head : CutGap A G col.val) (initial : IsCut A col.val)
    (room : R < col.val - R)
    (visible : ∀ i j : Fin (col.val + 1), i ≤ j → i ≠ 0 → j ≠ Fin.last col.val →
      kernelEntry hA hN (G + i.val) (G + j.val) = kernelEntry hA hN i.val j.val)
    (active : columnDifference hA hN G n col (col.val - R) ≠ 0)
    (least : ∀ y < col.val - R, columnDifference hA hN G n col y = 0)
    (chain : ∀ y, col.val - R < y → y ≤ col.val → columnDifference hA hN G n col y = 0) :
    Nonempty (Ending (uS hA) (fun _ => columnDifference hA hN G n col (col.val - R))
      (fun _ => R) 0 0) := by
  have read (y : ℕ) (hy : y ≤ col.val) :
      columnDifference hA hN G col.val (Fin.last col.val) y = columnDifference hA hN G n col y := by
    rw [columnDifference, columnDifference, ite_eq_left hy,
      ite_eq_left (hy.trans (Nat.lt_succ_iff.1 col.isLt)), Fin.val_last]
  have first : columnDifference hA hN G col.val (Fin.last col.val) (col.val - R) ≠ 0 := by
    rwa [read _ (Nat.sub_le _ _)]
  obtain ⟨E, -, -⟩ := ending_of_placed_column hA hN head initial (j := 0) (k := 0) (fun _ => R)
    (fun _ _ _ => le_rfl) (fun i j _ hi _ hj _ => by omega) room visible first
    (fun y hy => (read y (by omega)).trans (least y hy))
    (fun y ay yc no => (read y yc).trans
      (chain y (lt_of_le_of_ne ay (no 0 le_rfl le_rfl)) yc))
  have eq : (fun _ : ℕ => columnDifference hA hN G col.val (Fin.last col.val) (col.val - R)) =
      (fun _ : ℕ => columnDifference hA hN G n col (col.val - R)) :=
    funext fun _ => read _ (Nat.sub_le _ _)
  exact ⟨eq ▸ E⟩

/-- One physical reading of `eq:four-inputs`. The columns are measured on the free head and the
initial reference; the two continuations have honest cuts and the comparison is only on the
common slab where the measured labels agree. -/
structure ShortRatioPlacement (A : Diagram) (hA : IsConnectedSkew A) {N : ℕ}
    (hN : span A = N) (G n R dist M : ℕ) (col : Fin (n + 1)) : Prop where
  head : CutGap A G n
  initial : IsCut A n
  bottom : CutGap A (R + dist) M
  slab : CutGap A (G + (col.val + dist)) M
  remainders : R ≤ col.val
  fit : col.val + dist + M ≤ n
  ending : Nonempty (Ending (uS hA)
    (fun _ => columnDifference hA hN G n col (col.val - R)) (fun _ => R) 0 0)
  capPiece : dist = 1 ∨ CommonEndingPiece A G col.val (fun _ => R) 0 0 dist
  lead : columnDifference hA hN G n col (col.val - R) ≠ 0
  least : ∀ y < col.val - R, columnDifference hA hN G n col y = 0
  capped : ∀ y, col.val - R < y → y ≤ col.val → columnDifference hA hN G n col y = 0
  sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY A ↔ col.val + dist + x ∈ boundaryY A)
  sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX A ↔ col.val + dist + x ∈ boundaryX A)

private theorem continued_unit_solves {Q : Diagram} (hQ : IsConnectedSkew Q) {τ M s L : ℕ}
    (hL : span Q = L) (hA : IsConnectedSkew A) (q : Continues hA hQ s τ M L)
    (W : CutGap A s M) :
    (∀ x : Fin (M + 1), x ∉ (W.mask hA).S → coeff (τ + x.val) (uS hQ) = 0) ∧
      (∀ p ∈ (W.mask hA).P, coeff (τ + p.val) (hS * uS hQ) = 0) := by
  constructor
  · intro x hx
    rw [uS, PowerSeries.coeff_mk]
    refine (isInput_uA hQ).support _ fun h => hx ?_
    change x ∈ gapS A s M
    rw [← q.inputs]
    exact mem_filter.2 ⟨mem_univ _, h⟩
  · intro p hp
    rw [coeff_hS_mul_uS]
    have h : p ∈ gapP Q τ M := q.tests.symm ▸ hp
    exact vA_test hQ (mem_filter.1 h).2 (by
      have := p.isLt
      have := q.room
      omega)

private theorem low_continuation {Q : Diagram} (hQ : IsConnectedSkew Q)
    {τ M s L : ℕ} (hA : IsConnectedSkew A) (q : Continues hA hQ s τ M L) :
    PowerSeries.X ^ τ ∣ uS hQ - uS hA := by
  refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
  rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, q.low k hk, sub_self]

/-- **Read `eq:four-inputs` from a measured column.** On the tested window the quotient of the
difference of the two actual continuing inputs is the measured column ratio. Its common prefix is
supplied by the capped ending, not by a hypothesis on the coefficient at the first post. -/
theorem ShortRatioPlacement.read_ratio (hA : IsConnectedSkew A) (hN : span A = N)
    {G n R dist M : ℕ} {col : Fin (n + 1)} (p : ShortRatioPlacement A hA hN G n R dist M col)
    {Q₁ Q₂ : Diagram} (h₁ : IsConnectedSkew Q₁) (h₂ : IsConnectedSkew Q₂) {L₁ L₂ : ℕ}
    (span₁ : span Q₁ = L₁) (span₂ : span Q₂ = L₂)
    (q₁ : Continues hA h₁ (R + dist) (R + dist) M L₁)
    (q₂ : Continues hA h₂ (G + (col.val + dist)) (R + dist) M L₂)
    (τ0 : 0 < R + dist) (w : ℕ) (hw : w ≤ M) :
    coeff (R + dist + w) ((uS h₂ - uS h₁) * (uS hA)⁻¹) =
      columnRatio (columnDifference hA hN G n col) (col.val - R) (R + dist + w) := by
  let τ := R + dist
  let a := col.val - R
  let T := col.val + dist
  let C := columnDifference hA hN G n col
  let Θ : PowerSeries HField := PowerSeries.mk fun x => columnRatio C a x
  let v := uS hA * Θ
  let B : PowerSeries HField := PowerSeries.mk C
  obtain ⟨E⟩ := p.ending
  have cap := ending_line_to_fresh hA hN p.head p.initial col (fun _ => R) E p.remainders
    (fun _ _ => le_rfl) (fun i hi j hj _ => (Nat.eq_zero_of_le_zero (mem_Icc.1 (mem_coe.1 hi)).2).trans
      (Nat.eq_zero_of_le_zero (mem_Icc.1 (mem_coe.1 hj)).2).symm)
    (show col.val + dist ≤ n by have := p.fit; omega) p.lead p.least
    (fun y ay yc no => p.capped y (lt_of_le_of_ne ay (no 0 (mem_Icc.2 ⟨le_rfl, le_rfl⟩))) yc) p.capPiece
  have lead : C a ≠ 0 := p.lead
  have pre : PowerSeries.X ^ τ ∣ v - uS hA := by
    simpa only [τ, v, Θ, C, a, columnRatio, Icc_self, sum_singleton, div_self lead, map_one,
      Nat.sub_self, pow_zero, mul_one] using cap
  have split : B = PowerSeries.C (C a) * PowerSeries.X ^ a * Θ := by
    ext x
    change coeff x (PowerSeries.mk C) = _
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hx
    · change C x = C a * coeff (x - a) (PowerSeries.mk (fun k => columnRatio C a k))
      rw [PowerSeries.coeff_mk, columnRatio, Nat.add_sub_cancel' hx, mul_div_cancel₀ _ lead]
    · have zero : C x = 0 := p.least x (by change x < a; omega)
      rw [zero, mul_zero]
  obtain ⟨f, hf, uC⟩ := column_differences hA hN p.head.pos p.head.before p.head.after
    (hN ▸ p.head.after.1) p.initial col B (fun x => by
      change coeff x.val (PowerSeries.mk C) = _
      rw [PowerSeries.coeff_mk]
      exact ite_eq_left (Nat.lt_succ_iff.1 x.isLt))
  obtain ⟨inputs, tests⟩ := slab_containments (G := G) p.fit p.sameY p.sameX
  have aT : a ≤ T := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have ⟨supp, test⟩ := slab_of_window hf (uS hA) Θ B (C a) lead split uC aT p.fit
    (p.slab.mask hA) inputs tests
  have date : T - a = τ := by
    dsimp [T, a, τ]
    have := p.remainders
    omega
  have post₂ : PowerSeries.X ^ (τ + (M + 1)) ∣ v - uS h₂ := by
    have pre₂ : PowerSeries.X ^ τ ∣ v - uS h₂ := by
      rw [show v - uS h₂ = (v - uS hA) - (uS h₂ - uS hA) by ring]
      exact dvd_sub pre (low_continuation h₂ hA q₂)
    obtain ⟨supp₂, test₂⟩ := continued_unit_solves h₂ span₂ hA q₂ p.slab
    rw [date] at supp test
    exact extend_on_weak_piece (p.slab.mask hA) pre₂
      (fun x hx => ⟨supp x hx, supp₂ x hx⟩) (fun x hx => ⟨test x hx, test₂ x hx⟩)
  have post₁ : PowerSeries.X ^ (τ + (M + 1)) ∣ uS h₁ - uS hA := by
    obtain ⟨supp₁, test₁⟩ := continued_unit_solves h₁ span₁ hA q₁ p.bottom
    obtain ⟨input, test⟩ := p.bottom.unit_continues hA
    exact extend_on_weak_piece (p.bottom.mask hA) (low_continuation h₁ hA q₁)
      (fun x hx => ⟨supp₁ x hx, input x hx⟩) (fun x hx => ⟨test₁ x hx, test x hx⟩)
  have uc : PowerSeries.constantCoeff (uS hA) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
    exact one_ne_zero
  have e : ((v - uS h₂) + (uS h₁ - uS hA)) * (uS hA)⁻¹ =
      Θ - 1 - (uS h₂ - uS h₁) * (uS hA)⁻¹ := by
    have dv : v * (uS hA)⁻¹ = Θ := by
      dsimp only [v]
      rw [mul_right_comm, PowerSeries.mul_inv_cancel _ uc, one_mul]
    rw [add_mul, sub_mul, sub_mul, dv, PowerSeries.mul_inv_cancel _ uc]
    ring
  have zero := PowerSeries.X_pow_dvd_iff.1
    ((dvd_add post₂ post₁).mul_right (uS hA)⁻¹) (τ + w) (by omega)
  rw [e, map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero, sub_eq_zero] at zero
  simpa only [Θ, PowerSeries.coeff_mk] using zero.symm

/-- Below the fresh date the two prefix inputs coincide, so the coefficient of their quotient
difference uses precisely the finite convolution of post coefficients. -/
theorem continued_ratio_coefficient (hA : IsConnectedSkew A) {Q₁ Q₂ : Diagram}
    (h₁ : IsConnectedSkew Q₁) (h₂ : IsConnectedSkew Q₂) {s₁ s₂ τ m L₁ L₂ : ℕ}
    (q₁ : Continues hA h₁ s₁ τ m L₁) (q₂ : Continues hA h₂ s₂ τ m L₂) (w : ℕ) :
    coeff (τ + w) ((uS h₂ - uS h₁) * (uS hA)⁻¹) =
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ *
        (uA h₂ (τ + j) - uA h₁ (τ + j)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (τ + w).succ = τ + (w + 1) by omega, sum_range_add,
    sum_eq_zero (fun j hj => ?_), zero_add]
  · refine sum_congr rfl fun j hj => ?_
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      show τ + w - (τ + j) = w - j by omega, mul_comm]
  · have hj' := mem_range.1 hj
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, q₁.low j hj',
      q₂.low j hj', sub_self, zero_mul]

/-- The first post is nonzero and the requested later posts vanish for the two actual
continuations. This is the `lead`/`vanish` input to the independent forward and turned solves. -/
theorem ShortRatioPlacement.first_post (hA : IsConnectedSkew A) (hN : span A = N)
    {G n R dist M ι : ℕ} {col : Fin (n + 1)} (p : ShortRatioPlacement A hA hN G n R dist M col)
    {Q₁ Q₂ : Diagram} (h₁ : IsConnectedSkew Q₁) (h₂ : IsConnectedSkew Q₂) {L₁ L₂ : ℕ}
    (span₁ : span Q₁ = L₁) (span₂ : span Q₂ = L₂)
    (q₁ : Continues hA h₁ (R + dist) (R + dist) M L₁)
    (q₂ : Continues hA h₂ (G + (col.val + dist)) (R + dist) M L₂)
    (τ0 : 0 < R + dist) (fits : ι ≤ M + 1)
    (lead : columnDifference hA hN G n col (col.val + dist) ≠ 0)
    (quiet : ∀ w < ι, 0 < w → columnDifference hA hN G n col (col.val + dist + w) = 0) :
    uA h₂ (R + dist) ≠ uA h₁ (R + dist) ∧
      ∀ w < ι, 0 < w →
        ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ *
          (uA h₂ (R + dist + j) - uA h₁ (R + dist + j)) = 0 := by
  let a := col.val - R
  have date : a + (R + dist) = col.val + dist := by have := p.remainders; dsimp [a]; omega
  have read (w : ℕ) (hw : w ≤ M) :
      ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ *
        (uA h₂ (R + dist + j) - uA h₁ (R + dist + j)) =
          columnDifference hA hN G n col (col.val + dist + w) /
            columnDifference hA hN G n col a := by
    rw [← continued_ratio_coefficient hA h₁ h₂ q₁ q₂,
      p.read_ratio hA hN h₁ h₂ span₁ span₂ q₁ q₂ τ0 w hw, columnRatio, ← Nat.add_assoc, date]
  refine ⟨?_, fun w hw w0 => by rw [read w (by omega), quiet w hw w0, zero_div]⟩
  intro eq
  have test := read 0 (Nat.zero_le _)
  rw [sum_range_one, Nat.add_zero, eq, sub_self, mul_zero, Nat.add_zero] at test
  exact (div_ne_zero lead p.lead) test.symm

/-- The two measured ratios agree when their numerator and denominator are read at the same
retained kernel entries, on the respective actual headings. This uses only two column rows,
not a global extension of either table. -/
theorem columnRatios_eq_of_reads (hA : IsConnectedSkew A) (hN : span A = N)
    (hA' : IsConnectedSkew A') (hN' : span A' = N)
    {G G' n n' : ℕ} (col : Fin (n + 1)) (col' : Fin (n' + 1))
    {a a' w : ℕ} (fit : a + w ≤ n) (fit' : a' + w ≤ n')
    (active : columnDifference hA hN G n col a ≠ 0)
    (head : ∀ j ∈ ({0, w} : Finset ℕ),
      kernelEntry hA hN (G + (a + j)) (G + col.val) =
        kernelEntry hA' hN' (G' + (a' + j)) (G' + col'.val))
    (initial : ∀ j ∈ ({0, w} : Finset ℕ),
      kernelEntry hA hN (a + j) col.val = kernelEntry hA' hN' (a' + j) col'.val) :
    columnDifference hA' hN' G' n' col' a' ≠ 0 ∧
      columnRatio (columnDifference hA hN G n col) a w =
        columnRatio (columnDifference hA' hN' G' n' col') a' w := by
  have read (j : ℕ) (hj : j ∈ ({0, w} : Finset ℕ)) :
      columnDifference hA hN G n col (a + j) = columnDifference hA' hN' G' n' col' (a' + j) := by
    have le : j ≤ w := by
      rcases mem_insert.1 hj with rfl | e
      · exact Nat.zero_le _
      · rw [mem_singleton.1 e]
    rw [columnDifference, columnDifference, ite_eq_left (by omega), ite_eq_left (by omega),
      head j hj, initial j hj]
  have base := read 0 (by simp)
  rw [Nat.add_zero, Nat.add_zero] at base
  refine ⟨base ▸ active, ?_⟩
  rw [columnRatio, columnRatio, read w (by simp), base]

/-- The two labels of a placed continuation; these are compared before any solve. -/
def SameGapLabels (A : Diagram) (m s t : ℕ) : Prop :=
  gapS A s m = gapS A t m ∧ gapP A s m = gapP A t m

private theorem Continues.relabel {Q : Diagram} (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q)
    {s t τ m L : ℕ} (q : Continues hA hQ s τ m L) (e : SameGapLabels A m s t) :
    Continues hA hQ t τ m L :=
  ⟨q.low, q.cut_before, q.cut_after, q.room, q.inputs.trans e.1, q.tests.trans e.2⟩

/-- The two words of one reading of `eq:four-inputs` at the solve's actual starts.
On turning the two starts may exchange their roles; the sign of the ratio changes, not its
nonvanishing and vanishing tests. -/
theorem ShortRatioPlacement.exists_actual_words (hA : IsConnectedSkew A) (hN : span A = N)
    {G n R dist M ι s₁ s₂ : ℕ} {col : Fin (n + 1)}
    (p : ShortRatioPlacement A hA hN G n R dist M col)
    (reads : (SameGapLabels A M (R + dist) s₁ ∧
      SameGapLabels A M (G + (col.val + dist)) s₂) ∨
      (SameGapLabels A M (G + (col.val + dist)) s₁ ∧ SameGapLabels A M (R + dist) s₂))
    (fits : ι ≤ M + 1)
    (lead : columnDifference hA hN G n col (col.val + dist) ≠ 0)
    (quiet : ∀ w < ι, 0 < w → columnDifference hA hN G n col (col.val + dist + w) = 0) :
    ∃ (Q₁ Q₂ : Diagram) (h₁ : IsConnectedSkew Q₁) (h₂ : IsConnectedSkew Q₂),
      span Q₁ = R + dist + M + 1 ∧ span Q₂ = R + dist + M + 1 ∧
      Continues hA h₁ s₁ (R + dist) M (R + dist + M + 1) ∧
      Continues hA h₂ s₂ (R + dist) M (R + dist + M + 1) ∧
      uA h₂ (R + dist) ≠ uA h₁ (R + dist) ∧
        ∀ w < ι, 0 < w →
          ∑ j ∈ range (w + 1), coeff (w - j) (uS hA)⁻¹ *
            (uA h₂ (R + dist + j) - uA h₁ (R + dist + j)) = 0 := by
  obtain ⟨U, hU, sU, qU⟩ := exists_continues hA hN p.bottom.pos p.bottom.before p.bottom.after
    (hN ▸ p.bottom.after.1) p.bottom.pos p.bottom.before
  obtain ⟨V, hV, sV, qV⟩ := exists_continues hA hN p.slab.pos p.slab.before p.slab.after
    (hN ▸ p.slab.after.1) p.bottom.pos p.bottom.before
  obtain ⟨nz, van⟩ := p.first_post hA hN hU hV sU sV qU qV p.bottom.pos fits lead quiet
  rcases reads with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩
  · exact ⟨U, V, hU, hV, sU, sV, qU.relabel hA hU r₁, qV.relabel hA hV r₂, nz, van⟩
  · refine ⟨V, U, hV, hU, sV, sU, qV.relabel hA hV r₁, qU.relabel hA hU r₂,
      nz.symm, fun w hw w0 => ?_⟩
    have neg := congrArg Neg.neg (van w hw w0)
    rw [neg_zero, ← sum_neg_distrib] at neg
    exact (sum_congr rfl fun j _ => by ring).trans neg

/-- The turned fresh start is on `d` when the original base and date are on `d` and the
true span has residue `R` modulo `d`. The unit offset in the turned start cancels with
the one omitted position in the common weak beginning. -/
theorem turned_fresh_on_period {o g κ dist R τ : ℕ} (base : g + o = N + 1)
    (width : κ + 1 = dist) (date : τ = R + dist)
    (residue : N ≡ R [MOD d]) (origin : d ∣ o) (fresh : d ∣ τ) : d ∣ g + κ := by
  have move : g + κ + o + R ≡ 0 + R [MOD d] := by
    calc
      g + κ + o + R = N + τ := by omega
      _ ≡ R + 0 [MOD d] := residue.add fresh.modEq_zero_nat
      _ = 0 + R := by rw [add_zero, zero_add]
  have first := Nat.ModEq.add_right_cancel' R move
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel origin.modEq_zero_nat
    (show g + κ + o ≡ 0 + 0 [MOD d] from first))

/-- **The positive placement comparison of `lem:short-window-row`.** Both ratios are measured,
the shorter later openings follow from the leading profile on each heading, and the table reads
are the true signed addresses in the one domain. No reflection law is needed for an individual
table; it is used on the contrast after taking the two forward comparisons. -/
theorem short_window_forward_from_columns [NeZero d] {B B' : Diagram}
    (h : Coequal A B N) (ht : Coequal (rotate A) B' N) (reach : h.ReachLE 0) (reach' : ht.ReachLE 0)
    (P P' : ZMod d → HField)
    (diag : ∀ j, 0 < j → j < N → h.rx j j = P j)
    (diag' : ∀ j, 0 < j → j < N → ht.rx j j = P' j)
    (least : ∀ z, (∀ j, P (z + j) = P j) → z = 0)
    (least' : ∀ z, (∀ j, P' (z + j) = P' j) → z = 0)
    {o₁ o₂ g₁ g₂ m n n' κ R dist ι G nC G' nC' : ℕ}
    {col : Fin (nC + 1)} {col' : Fin (nC' + 1)} (shift b c e : ℤ)
    (address₁ : (o₁ : ℤ) = shift + (c - R)) (address₂ : (o₂ : ℤ) = shift + b)
    (base₁ : g₁ + o₁ = N + 1) (base₂ : g₂ + o₂ = N + 1)
    (date : m + 1 = R + dist) (width : κ + 1 = dist)
    (id : ι ≤ d) (in₁ : ι ≤ n + 1) (in₂ : ι ≤ n' + 1)
    (inputRoom₁ : ι ≤ o₁) (inputRoom₂ : ι ≤ o₂)
    (origin₁ : d ∣ o₁) (origin₂ : d ∣ o₂) (fresh : d ∣ m + 1) (residue : N ≡ R [MOD d])
    (reading : ShortRatioPlacement A h.left h.span_left G nC R dist n col)
    (reading' : ShortRatioPlacement (rotate A) (isConnectedSkew_rotate h.left)
      (span_rotate.trans h.span_left) G' nC' R dist n' col')
    (reads : (SameGapLabels A n (R + dist) (o₁ + (m + 1)) ∧
      SameGapLabels A n (G + (col.val + dist)) (o₂ + (m + 1))) ∨
      (SameGapLabels A n (G + (col.val + dist)) (o₁ + (m + 1)) ∧
        SameGapLabels A n (R + dist) (o₂ + (m + 1))))
    (reads' : (SameGapLabels (rotate A) n' (R + dist) (g₁ + κ) ∧
      SameGapLabels (rotate A) n' (G' + (col'.val + dist)) (g₂ + κ)) ∨
      (SameGapLabels (rotate A) n' (G' + (col'.val + dist)) (g₁ + κ) ∧
        SameGapLabels (rotate A) n' (R + dist) (g₂ + κ)))
    (lead : columnDifference h.left h.span_left G nC col (col.val + dist) ≠ 0)
    (lead' : columnDifference (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
      G' nC' col' (col'.val + dist) ≠ 0)
    (quiet : ∀ w < ι, 0 < w →
      columnDifference h.left h.span_left G nC col (col.val + dist + w) = 0)
    (quiet' : ∀ w < ι, 0 < w →
      columnDifference (isConnectedSkew_rotate h.left) (span_rotate.trans h.span_left)
        G' nC' col' (col'.val + dist + w) = 0)
    (fragment : IsCut A m)
    (inputs₁ : gapS A o₁ m ⊆ gapS A 0 m) (inputs₂ : gapS A o₂ m ⊆ gapS A 0 m)
    (tests₁ : gapP A 0 m ⊆ gapP A o₁ m) (tests₂ : gapP A 0 m ⊆ gapP A o₂ m)
    (gap₁ : CutGap A (o₁ + (m + 1)) n) (gap₂ : CutGap A (o₂ + (m + 1)) n)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A →
      o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A →
      m + 1 + k.val ∈ boundaryX A)
    (g₁gap : CutGap (rotate A) g₁ (κ + n')) (g₂gap : CutGap (rotate A) g₂ (κ + n'))
    (stop₁ : IsCut (rotate A) (g₁ + κ - 1)) (stop₂ : IsCut (rotate A) (g₂ + κ - 1))
    (common : 0 < κ → SameGapLabels (rotate A) (κ - 1) g₁ g₂)
    (he : 0 ≤ e) :
    ∀ w : ℤ, 0 < w → w < ι → e < ι - w → ι - w ≠ (m + 1 : ℕ) - (R : ℤ) + e →
      placementDiff (placedKernel h.left h.span_left shift) (c - R) b
        ((m + 1 : ℕ) + w) (ι - w - e) = 0 := by
  have τ0 : 0 < R + dist := by omega
  have dt := Nat.le_of_dvd (Nat.succ_pos m) fresh
  have phase₁ := Nat.dvd_add origin₁ fresh
  have phase₂ := Nat.dvd_add origin₂ fresh
  have phase₁' := turned_fresh_on_period base₁ width date residue origin₁ fresh
  have phase₂' := turned_fresh_on_period base₂ width date residue origin₂ fresh
  obtain ⟨Q₁, Q₂, u₁, u₂, sp₁, sp₂, q₁, q₂, lead₁, van₁⟩ :=
    reading.exists_actual_words h.left h.span_left reads in₁ lead quiet
  have rN : span (rotate A) = N := span_rotate.trans h.span_left
  obtain ⟨Q₁', Q₂', u₁', u₂', sp₁', sp₂', q₁', q₂', lead₂, van₂⟩ :=
    reading'.exists_actual_words (isConnectedSkew_rotate h.left) rN reads' in₂ lead' quiet'
  rw [← date] at sp₁ sp₂ q₁ q₂ lead₁ van₁ sp₁' sp₂' q₁' q₂' lead₂ van₂
  have w₁ : o₁ + (m + 1) + n < N := h.span_left ▸ gap₁.after.1
  have w₂ : o₂ + (m + 1) + n < N := h.span_left ▸ gap₂.after.1
  have t₁ : g₁ + (κ + n') < N := rN ▸ g₁gap.after.1
  have t₂ : g₂ + (κ + n') < N := rN ▸ g₂gap.after.1
  have initialRange : m + 1 + n < N := by
    have := h.span_left ▸ reading.bottom.after.1
    omega
  have before' : IsCut (rotate A) (m + 1 - 1) := by
    rw [date]
    exact reading'.bottom.before
  have align (w : Fin (n + 1)) (wi : w.val < ι) (w0 : 0 < w.val) :
      Aligned A (o₁ + (m + 1)) n (m + 1) w.val ∧ Aligned A (o₂ + (m + 1)) n (m + 1) w.val := by
    have wn := w.isLt
    exact ⟨aligned_of_short h.left h.span_left gap₁.pos gap₁.before gap₁.after w₁ w0
      (by omega) (by omega) (shortOpenings_of_leading h reach P diag least gap₁.pos phase₁
        (by omega) dt (by omega)),
      aligned_of_short h.left h.span_left gap₂.pos gap₂.before gap₂.after w₂ w0
        (by omega) (by omega) (shortOpenings_of_leading h reach P diag least gap₂.pos phase₂
          (by omega) dt (by omega))⟩
  have align' (w : Fin (n' + 1)) (w0 : 0 < w.val) (wi : w.val < ι) :
      Aligned (rotate A) (g₁ + κ) n' (m + 1) w.val ∧
        Aligned (rotate A) (g₂ + κ) n' (m + 1) w.val := by
    have wn := w.isLt
    have pos₁ : 0 < g₁ + κ := by have := g₁gap.pos; omega
    have pos₂ : 0 < g₂ + κ := by have := g₂gap.pos; omega
    have end₁ : IsCut (rotate A) (g₁ + κ + n') := by
      simpa only [Nat.add_assoc] using g₁gap.after
    have end₂ : IsCut (rotate A) (g₂ + κ + n') := by
      simpa only [Nat.add_assoc] using g₂gap.after
    exact ⟨aligned_of_short (isConnectedSkew_rotate h.left) rN pos₁ stop₁ end₁ (by omega)
      w0 (by omega) (by omega) (shortOpenings_of_leading ht reach' P' diag' least' pos₁
        phase₁' (by omega) dt (by omega)),
      aligned_of_short (isConnectedSkew_rotate h.left) rN pos₂ stop₂ end₂ (by omega)
        w0 (by omega) (by omega) (shortOpenings_of_leading ht reach' P' diag' least' pos₂
          phase₂' (by omega) dt (by omega))⟩
  obtain ⟨total, weak, unit⟩ := initial_fragment h.left h.span_left fragment (by omega)
  let L₁ := gap₁.mask h.left
  let L₂ := gap₂.mask h.left
  let u := uS h.left
  let f : Fin (n + 1) → HField := fun l => postForce u (m + 1) l.val
  have sol₁ := continuation_of_word h.left u₁ sp₁ gap₁.pos gap₁.before gap₁.after (by omega) q₁
  have sol₂ := continuation_of_word h.left u₂ sp₂ gap₂.pos gap₂.before gap₂.after (by omega) q₂
  have live : (L₂.inverse *ᵥ f) 0 ≠ (L₁.inverse *ᵥ f) 0 := by
    intro same
    have a := sol₁ 0
    have b := sol₂ 0
    simp only [Fin.val_zero, Nat.add_zero] at a b
    exact lead₁ (neg_injective (b.symm.trans (same.trans a)))
  have values : L₂.inverse *ᵥ f - L₁.inverse *ᵥ f =
      -(fun l : Fin (n + 1) => uA u₂ (m + 1 + l.val) - uA u₁ (m + 1 + l.val)) := by
    funext l
    rw [Pi.sub_apply, Pi.neg_apply, show (L₁.inverse *ᵥ f) l = _ from sol₁ l,
      show (L₂.inverse *ᵥ f) l = _ from sol₂ l]
    ring
  have scalar (w : Fin (n + 1)) (w0 : 0 < w.val) (wi : w.val < ι) :
      (toep n u⁻¹ *ᵥ (L₂.inverse *ᵥ f)) w = (toep n u⁻¹ *ᵥ (L₁.inverse *ᵥ f)) w := by
    apply sub_eq_zero.1
    rw [← Pi.sub_apply, ← mulVec_sub, values, mulVec_neg, Pi.neg_apply,
      toep_mulVec_range u⁻¹ (fun j : ℕ => uA u₂ (m + 1 + j) - uA u₁ (m + 1 + j)) w,
      van₁ _ wi w0, neg_zero]
  have Hu : ∀ k < m + 1, coeff k u ∈ lettersBefore (m + 1) :=
    unit_low_before h.left (Nat.succ_pos m) (by simpa using fragment)
  intro w w0 wi ew center
  let z : Fin (n + 1) := ⟨w.toNat, by omega⟩
  have zv : (z.val : ℤ) = w := by dsimp [z]; omega
  have z0 : 0 < z.val := by omega
  have zi : z.val < ι := by omega
  let p : ℕ := ((ι : ℤ) - w - e).toNat
  have pv : (p : ℤ) = (ι : ℤ) - w - e := by dsimp [p]; omega
  have pi : p < ι := by omega
  have px₁ : p ≤ o₁ := pi.le.trans inputRoom₁
  have px₂ : p ≤ o₂ := pi.le.trans inputRoom₂
  obtain ⟨y₁, y₂, y₁e, y₂e, at₁, at₂⟩ := forward_placement_reads h.left h.span_left
    address₁ address₂ (m := m) (w := z.val) (t := m + 1) (p := p) (by omega)
    (by have := z.isLt; omega) (by have := z.isLt; omega)
    (by omega) (Int.ofNat_le.2 px₁) (Int.ofNat_le.2 px₂)
  have match₁ : y₁.val + p = o₁ := by omega
  have match₂ : y₂.val + p = o₂ := by omega
  have back := backInput_common h.left h.span_left base₁ base₂ g₁gap.pos g₂gap.pos g₁gap.before
    g₁gap.after g₂gap.before g₂gap.after t₁ t₂ stop₁ stop₂ common (Nat.succ_pos m) before'
    (id.trans dt) in₂ u₁' u₂' sp₁' sp₂' q₁' q₂' lead₂ van₂ align' (p := p) (by omega)
    pi (by omega) y₁ y₂ match₁ match₂
  have eq := short_window_forward h.left h.span_left (by omega) (by omega) total weak unit
    inputs₁ inputs₂ tests₁ tests₂ gap₁.before gap₁.after gap₂.before gap₂.after w₁ w₂ initialRange
    inputs tests (Nat.succ_pos m) Hu (id.trans dt) live scalar
    (fun w w0 wi l hl => gap_rows_end h.left h.span_left gap₁.pos gap₂.pos gap₁.before gap₁.after
      gap₂.before gap₂.after w₁ w₂ (Nat.succ_pos m) (by simpa using fragment) w (by omega)
      live (scalar w w0 wi) (align w wi w0).1 (align w wi w0).2 l hl)
    z z0 zi p y₁ y₂ match₁ match₂ back
  unfold placementDiff
  rw [← pv, ← zv, Nat.cast_add, Nat.cast_one, at₁, at₂, eq, sub_self]

/-- **`lem:short-window-row` on the contrast.** Use the actual measured forward comparison
on each facing word. The reflection belongs to their difference, not to either individual table.
The pre-fresh incoming comparison is the independent negative-placement comparison. -/
theorem short_window_row_from_columns (C C' : ℤ → ℤ → HField) (a b d e t R i : ℤ)
    (forward : ∀ w, 0 < w → w < i → e < i - w → i - w ≠ t - R + e →
      placementDiff C a b (t + w) (i - w - e) = 0)
    (forward' : ∀ w, 0 < w → w < i → e < i - w → i - w ≠ t - R + e →
      placementDiff C' a b (t + w) (i - w - e) = 0)
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R →
      placementDiff (C - C') a b x p = 0)
    (reflected : ∀ j, e < j → j < t - R + i →
      let Δ := fun k => (C - C') (a - k + (t + i)) (a - k + e) -
        (C - C') (b - k + (t + i)) (b - k + e)
      Δ (t - R + i + e - j) = Δ j)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    (C - C') (a - j + (t + i)) (a - j + e) = (C - C') (b - j + (t + i)) (b - j + e) := by
  refine sub_eq_zero.1 (short_window_row_of_forward (C - C') a b d e t R i _
    (fun _ => rfl) reflected incoming (fun w w0 wi ew center => ?_) he lower upper off center)
  have diff (x p : ℤ) : placementDiff (C - C') a b x p =
      placementDiff C a b x p - placementDiff C' a b x p := by
    unfold placementDiff
    simp only [Pi.sub_apply]
    ring
  rw [diff, forward w w0 wi ew center, forward' w w0 wi ew center, sub_self]

end SkewExistenceAyb.LagMarker
