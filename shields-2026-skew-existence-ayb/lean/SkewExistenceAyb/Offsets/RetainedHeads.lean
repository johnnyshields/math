/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.RetainedDiagonal
import SkewExistenceAyb.Offsets.Strips
import SkewExistenceAyb.Slab.Passage
import SkewExistenceAyb.Slab.Three.Chart

/-!
# Ordered bounds for the separated heads

The free comparisons of `lem:two-offsets` supply the retained rectangle of `lem:head-rank`
on one physical word. The terminal bound is the initial bound on the turned word.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb.Columns SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Induction
  SkewExistenceAyb.LeafArms SkewExistenceAyb.Placements SkewExistenceAyb.Slab
  SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {A : Diagram} {N b c H Q d : ℕ}

private theorem initial_kernel (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut A c) (fit : c < N) (i j : Fin (c + 1)) :
    let U := UpperMask.initial hA hN (n := c + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using sep_of_isCut hA hN cut)
    ent (cM hA hN) i.val (N - j.val) =
      -(lower (c + 1) (uS hA)⁻¹ * U.L * lower (c + 1) (uS (isConnectedSkew_rotate hA))⁻¹)
        i j := by
  dsimp only
  let ι : Fin (c + 1) → Fin (N + 1) := Fin.castLE (by omega)
  let α := (uS hA)⁻¹
  let β := (uS (isConnectedSkew_rotate hA))⁻¹
  have restr : ∀ f : Fin (N + 1) → HField, (∀ k, c < k.val → f k = 0) →
      ∑ k, f k = ∑ k, f (ι k) := by
    intro f zero
    symm
    refine Fintype.sum_of_injective ι (Fin.castLE_injective _) _ f (fun k hk => ?_) fun _ => rfl
    apply zero
    by_contra! small
    exact hk ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩
  have a : ∀ f : PowerSeries HField, ∀ p q : Fin (c + 1),
      toep N f (ι p) (ι q) = lower (c + 1) f p q := by
    intro f p q
    simp only [toep, lower, of_apply, Fin.le_def]
    rfl
  have βcut : ∀ k : Fin (N + 1), c < k.val →
      (toep N α * lM hA hN) (ι i) k = 0 := by
    intro k hk
    rw [mul_apply]
    refine sum_eq_zero fun p _ => ?_
    by_cases pc : p.val ≤ c
    · rw [sep_of_isCut hA hN cut p k pc hk, mul_zero]
    · have ii := i.isLt
      rw [toep, of_apply, ite_eq_right (show ¬ p ≤ ι i by change ¬p.val ≤ i.val; omega), zero_mul]
  rw [ent_of_lt _ (by have := i.isLt; omega) (by omega), cM_eq, Matrix.neg_apply,
    submatrix_apply, id_eq]
  congr 1
  have jlt := j.isLt
  have rev : (⟨N - j.val, by omega⟩ : Fin (N + 1)).rev = ι j :=
    Fin.ext (by rw [Fin.val_rev]; change N + 1 - (N - j.val + 1) = j.val; omega)
  rw [rev]
  change (toep N α * lM hA hN * toep N β) (ι i) (ι j) =
    (lower (c + 1) α * (lM hA hN).submatrix ι ι * lower (c + 1) β) i j
  rw [mul_apply, restr _ (fun q hq => by rw [βcut q hq, zero_mul]), mul_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [a, mul_apply, restr _ (fun p hp => ?_), mul_apply]
  · rfl
  · have ii := i.isLt
    rw [toep, of_apply, ite_eq_right (show ¬ p ≤ ι i by change ¬p.val ≤ i.val; omega), zero_mul]

private theorem upper_rank_data (hA : IsConnectedSkew A) (hN : span A = N)
    (U : UpperMask hA (c + 1)) {s : ℕ} (w : Window hA hN s (c + 1)) :
    HeadRankData (lower (c + 1) hS) (lower (c + 1) (uS hA)⁻¹)
      (lower (c + 1) (uS (isConnectedSkew_rotate hA))⁻¹) U.L (wL w) U.S U.P (Slab.wS w) (wP w)
      {U.zero} ∅ U.zero := by
  have tri : ∀ f : PowerSeries HField, ∀ i j : Fin (c + 1), i < j → lower (c + 1) f i j = 0 := by
    intro f i j hij
    exact ite_eq_right (not_le.mpr hij)
  have diag : ∀ {E : Diagram} (hE : IsConnectedSkew E) (i : Fin (c + 1)),
      lower (c + 1) (uS hE)⁻¹ i i ≠ 0 := by
    intro E hE i
    simp only [lower, of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (constantCoeff_uS hE)
  have line : (lower (c + 1) (uS hA)⁻¹ *ᵥ fun x : Fin (c + 1) => coeff x.val (uS hA))
      = fun x : Fin (c + 1) => coeff x.val (1 : PowerSeries HField) := by
    funext i
    rw [lower_mulVec_coeff, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA)]
  refine {
    hT := tri _
    hD := tri _
    hD' := diag hA
    hE := tri _
    hE' := diag (isConnectedSkew_rotate hA)
    squareA := by rw [sdiff_singleton_eq_erase]; exact U.square
    squareB := by rw [sdiff_empty]; exact isPaddedInverse_window w
    head := fun z hz => (mem_singleton.mp hz).symm ▸ ⟨U.zero_val, U.zero_mem⟩
    balA := by rw [card_singleton]; exact U.card_eq
    term := fun z hz => (notMem_empty z hz).elim
    balB := fun h => (singleton_ne_empty _ h.symm).elim
    input := fun _ => ⟨fun x => coeff x.val (uS hA), U.line_support, ?_, ?_, ?_⟩
    unit := fun h => (singleton_ne_empty _ h.symm).elim }
  · intro p hp
    rw [lower_mulVec_coeff]
    exact U.line_test p hp
  · intro z hz
    rw [mem_singleton.mp hz]
    change coeff U.zero.val (uS hA) ≠ 0
    rw [U.zero_val, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_uS hA
  · intro x hx
    rw [line]
    change coeff x.val (1 : PowerSeries HField) = 0
    rw [PowerSeries.coeff_one, ite_eq_right]
    intro z
    exact hx (mem_singleton.mpr (Fin.ext (z.trans U.zero_val.symm)))

variable [NeZero b] [NeZero d] {F G : Diagram}

private theorem free_head_column (h : Coequal F G N) {S₀ T y : ℕ} (phase : (S₀ : ZMod b) = 0)
    (cb : c < b) (be : b ≤ S₀) (fit : S₀ + c ≤ N) (cut : IsCut F (S₀ - 1))
    (left : S₀ ≤ y) (right : y + T ≤ S₀ + c) :
    ClosesNoLeaf b c (entryAt h.left h.span_left) T y := by
  intro e
  have off : y + T = S₀ + c := by
    have q : ((y + T - S₀ : ℕ) : ZMod b) = c := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, e, phase, sub_zero]
    have v := congrArg ZMod.val q
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt cb] at v
    omega
  rw [show y - (b + c - T) = S₀ - b by omega, entryAt_eq h.left h.span_left (by omega)]
  exact cM_eq_zero_of_cut h.left h.span_left cut (by have := NeZero.ne b; omega)
    (by omega) (by omega)

/-- In a genuinely separated weak head, the retained rectangle relative to the initial head
agrees on every visible entry. The closing diagonal is included. -/
theorem natural_head_visible (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {p : ℕ} (bp : b ≤ p) (pd : b ∣ p) (fit : p + c + b ≤ N) (cut : IsCut F (p - 1))
    {i j : ℕ} (i0 : 0 < i) (ij : i ≤ j) (jc : j ≤ c) :
    ent (cM h.left h.span_left) i (N - j) = ent (cM h.left h.span_left) (p + i) (N - (p + j)) := by
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have cb : c < b := by omega
  have cd : c < d := by omega
  have qc : (Q : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have pc : (p : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 pd
  have qs : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans dvd)
  have ps : (p : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (S.dvd.trans pd)
  have nonzero : (i : ZMod d) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd i0 ((ZMod.natCast_eq_zero_iff _ _).1 e)
    omega
  have same : ((Q + i : ℕ) : ZMod b) = (p + i : ℕ) := by
    rw [Nat.cast_add, Nat.cast_add, qc, pc]
  have private_ : ((Q + i : ℕ) : ZMod b) ≠ 0 := by
    intro e
    have q := congrArg (ZMod.castHom S.dvd (ZMod d)) e
    rw [Nat.cast_add, map_add, map_natCast, map_natCast, map_zero, qs, zero_add] at q
    exact nonzero q
  let T := j - i
  have comp : entryAt h.left h.span_left T (Q + i) = entryAt h.left h.span_left T (p + i) := by
    by_cases T0 : T = 0
    · have cuse : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 (Q + i) :=
        free_head_column h qc cb bQ (by omega) ⟨by rw [h.span_left]; omega, head.cut_before⟩
          (by omega) (by omega)
      have pfree : ClosesNoLeaf b c (entryAt h.left h.span_left) 0 (p + i) :=
        free_head_column h pc cb bp (by omega) cut (by omega) (by omega)
      by_cases ic : i = c
      · exact T0 ▸ natural_diagonal_free_mixed h S head head' bQ dvd room short growth
          (by omega) (by omega) same (by rw [Nat.cast_add, qs, zero_add, ic]) cuse pfree
      · exact T0 ▸ natural_diagonal_two_private h S head head' bQ dvd room short growth
          (by omega) (by omega) same (by rwa [Nat.cast_add, qs, zero_add]) (by
            rw [Nat.cast_add, qs, zero_add, Ne, ZMod.natCast_eq_natCast_iff',
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt cd]
            exact ic)
    · exact natural_retained_private_any h S head head' bQ dvd room short growth (by omega)
        (by omega) (by omega) same private_ fun _ =>
        ⟨Or.inl (by rwa [Nat.cast_add, qs, zero_add]),
          free_head_column h qc cb bQ (by omega) ⟨by rw [h.span_left]; omega, head.cut_before⟩
            (by omega)
            (by dsimp [T]; omega),
          free_head_column h pc cb bp (by omega) cut (by omega) (by dsimp [T]; omega)⟩
  rw [entryAt_eq h.left h.span_left (by dsimp [T]; omega),
    entryAt_eq h.left h.span_left (by dsimp [T]; omega),
    show Q + i + T = Q + j by dsimp [T]; omega, show p + i + T = p + j by dsimp [T]; omega] at comp
  exact (head_entry h.left h.span_left head bQ cb (by omega) i0 (by omega) jc).trans comp

/-- A free separated head is bounded above by the initial head in the ordered mask. -/
theorem natural_head_upper_bound (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {p : ℕ} (bp : b ≤ p) (pd : b ∣ p) (fit : p + c + b ≤ N)
    (before : IsCut F (p - 1)) (after : IsCut F (p + c)) :
    Caps.labels F p c ⊆ Caps.labels F 0 c := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have cut : IsCut F c := ⟨by rw [h.span_left]; omega, head.initial_cut⟩
  let U := UpperMask.initial h.left h.span_left (n := c + 1) (by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel] using sep_of_isCut h.left h.span_left cut)
  let w : Window h.left h.span_left (p - 1) (c + 1) :=
    ⟨by omega, sep_of_isCut h.left h.span_left before, by
      rw [show p - 1 + (c + 1) = p + c by omega]
      exact sep_of_isCut h.left h.span_left after⟩
  have incl := head_inclusions (upper_rank_data h.left h.span_left U w) (fun i j ij zi _ => by
    have i0 : 0 < i.val := Nat.pos_of_ne_zero fun e => zi (mem_singleton.2 (Fin.ext e))
    have cij := natural_head_visible h S head head' bQ dvd room short growth bp pd fit before
      i0 ij (by have := j.isLt; omega)
    have a := initial_kernel h.left h.span_left cut (by omega) i j
    change _ = -(lower (c + 1) (uS h.left)⁻¹ * U.L *
      lower (c + 1) (uS (isConnectedSkew_rotate h.left))⁻¹) i j at a
    rw [← neg_inj, ← a, ← Matrix.neg_apply, ← wK_eq w, wK, of_apply]
    have e : p - 1 + 1 = p := by omega
    rw [e]
    exact cij.symm)
  rintro ⟨i, x⟩ hx
  have ic := Caps.le_of_mem_labels hx
  let k : Fin (c + 1) := ⟨i, by omega⟩
  have yS : k ∈ Slab.wS w ↔ p + i ∈ boundaryY F := by
    unfold Slab.wS
    rw [mem_filter]
    simp only [mem_univ, true_and, pos_val, show p - 1 + 1 = p by omega]
    rfl
  have xP : k ∈ wP w ↔ p + i ∈ boundaryX F := by
    simp only [wP, mem_filter, mem_univ, true_and, pos_val, show p - 1 + 1 = p by omega]
    exact and_iff_left (by change p + i ≠ N; omega)
  have ys : k ∈ U.S ↔ i ∈ boundaryY F := by simp [U, UpperMask.initial, k]
  have xp : k ∈ U.P ↔ i ∈ boundaryX F := by
    have old := UpperMask.mem_initial_P h.left h.span_left (n := c + 1) (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using sep_of_isCut h.left h.span_left cut) k
    have ne : i ≠ N := by omega
    change k ∈ U.P ↔ i ∈ boundaryX F ∧ i ≠ N at old
    rwa [and_iff_left ne] at old
  cases x
  · have hnx := (Caps.mem_labels_false.mp hx).2
    exact Caps.mem_labels_false.mpr ⟨ic, fun t => hnx (xP.mp
      (incl.2 (xp.mpr (by simpa only [Nat.zero_add] using t))))⟩
  · have hy := (Caps.mem_labels_true.mp hx).2
    exact Caps.mem_labels_true.mpr ⟨ic, by
      simpa only [Nat.zero_add] using ys.mp (incl.1 (yS.mpr hy))⟩

/-- The terminal head bounds every separated interior head from below, by turning the
actual upper-bound comparison. -/
theorem natural_head_lower_bound (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {p : ℕ} (bp : b ≤ p) (pd : b ∣ p) (fit : p + c + b ≤ N)
    (before : IsCut F (p - 1)) (after : IsCut F (p + c)) :
    Caps.labels F (N - c) c ⊆ Caps.labels F p c := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  let R := N - (p + c)
  have Rphase : b ∣ R := by
    rw [show R = N - c - p by dsimp [R]; omega]
    exact Nat.dvd_sub S.span.2 pd
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have sp := h.span_left
  have sp' := h.span_leftT
  have beforeR : IsCut (rotate F) (R - 1) := by
    refine ⟨by rw [sp']; dsimp [R]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [sp]; dsimp [R]; omega), sp,
      show N - 1 - (R - 1) = p + c by dsimp [R]; omega]
    exact after.2
  have afterR : IsCut (rotate F) (R + c) := by
    refine ⟨by rw [sp']; dsimp [R]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [sp]; dsimp [R]; omega), sp,
      show N - 1 - (R + c) = p - 1 by dsimp [R]; omega]
    exact before.2
  have upper := natural_head_upper_bound h.rot (shorter_lists_rot h S) head' head'' bQ dvd room
    (shortItems_turn h short) (offsetGrowth_neg growth)
    (by dsimp [R]; omega) Rphase (by dsimp [R]; omega) beforeR afterR
  rintro ⟨i, x⟩ hx
  have ic := Caps.le_of_mem_labels hx
  by_contra no
  have a := Caps.mem_labels_rotate h.left (p := R) (c := c) (i := c - i)
    (by rw [sp]; dsimp [R]; omega) (by omega) (!x)
  rw [sp, show N - (R + c) = p by dsimp [R]; omega,
    show c - (c - i) = i by omega, Bool.not_not] at a
  have u := upper (a.mpr no)
  have b := Caps.mem_labels_rotate h.left (p := 0) (c := c) (i := c - i)
    (by rw [sp]; omega) (by omega) (!x)
  rw [sp, zero_add, show c - (c - i) = i by omega, Bool.not_not] at b
  exact b.mp u hx

private theorem head_bounds_from_cuts (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {m : ℕ} (form : N = m * b + c) (m2 : 2 ≤ m) (cuts : HeadCuts F N b c) :
    Slab.HeadBounds F F N b c := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have upper : ∀ i, 0 < i → i < m → Caps.labels F (i * b) c ⊆ Caps.labels F 0 c := by
    intro i i0 im
    have le := Nat.mul_le_mul_right b (show i + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at le
    exact natural_head_upper_bound h S head head' bQ dvd room short growth
      (Nat.le_mul_of_pos_left b i0) (dvd_mul_left b i) (by omega)
      (cuts.before i i0 (by omega)) (cuts.after i (by omega))
  have terminal : Caps.labels F (m * b) c ⊆ Caps.labels F 0 c := by
    have le := Nat.mul_le_mul_right b m2
    have bef := cuts.before 1 le_rfl (by omega : 1 * b + c ≤ N)
    have aft := cuts.after 1 (by omega : 1 * b + c < N)
    have lo := natural_head_lower_bound h S head head' bQ dvd room short growth
      (p := b) le_rfl dvd_rfl (by omega) (by simpa only [one_mul] using bef)
      (by simpa only [one_mul] using aft)
    rw [show N - c = m * b by omega] at lo
    exact lo.trans (by simpa only [one_mul] using upper 1 Nat.one_pos (by omega))
  intro i i0 fit v vc
  have iM : i ≤ m := by
    by_contra! iM
    have := Nat.mul_le_mul_right b (show m + 1 ≤ i by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have inc := (iM.eq_or_lt.elim (fun e => e.symm ▸ terminal) (upper i i0))
  constructor
  · intro z
    have q := (Caps.mem_labels_true.mp (inc (Caps.mem_labels_true.mpr ⟨vc, z⟩))).2
    rwa [Nat.zero_add] at q
  · intro t _
    by_contra nχ
    have z := (Caps.mem_labels_false.mp (inc (Caps.mem_labels_false.mpr ⟨vc, nχ⟩))).2
    rw [Nat.zero_add] at z
    exact z t

omit [NeZero b] in
private theorem chart_width_of_span {F : Diagram} {χ : Chart} {m : ℕ}
    (proper : χ.IsProperLegal) (chart : χ.IsChartOf F) (per : χ.period = b)
    (spanF : span F = m * b + c) (cb : c < b) : χ.ω.width = c := by
  obtain ⟨v, hv⟩ := chart
  have pn : χ.ω.period = (b : ℤ) := per
  have eq := MarkedInner.span_compose proper.1 proper.2.2.2
  have hp : span χ.parent = m * b + c := by rw [hv, span_translate] at spanF; exact spanF
  change ((span χ.parent : ℕ) : ℤ) = _ at eq
  rw [hp, pn] at eq
  have natEq : m * b + c = span χ.D * b + χ.ω.width := by exact_mod_cast eq
  have narrow := proper.2.2.2.2.2.1.2
  rw [pn] at narrow
  have wb : χ.ω.width < b := by exact_mod_cast narrow
  have phase := congrArg (fun x : ℕ => x % b) natEq
  rw [Nat.mul_comm m b, Nat.mul_comm (span χ.D) b, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt cb, Nat.mod_eq_of_lt wb] at phase
  exact phase.symm

/-- In the least-step case, if no width-`(b+c)` leaf is present, the retained head bounds and
whole weak slabs assemble the period-`b`, width-`c` chart. All cuts are produced from the word. -/
theorem natural_chart_least_step_no_leaf (h : Coequal F G N)
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (no_leaf : ShortItems F (b + c - 1)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have cp := S.width
  have step := S.step
  have cb : c < b := by omega
  have hb : 2 ≤ b := by omega
  have short : ShortItems F (b + c) := fun a j p hn => le_trans (no_leaf a j p hn) (by omega)
  have growth : OffsetGrowth Fu H b b := .base
  obtain ⟨m, hm⟩ := S.span.2
  have eN : N = m * b + c := by rw [Nat.mul_comm]; omega
  have m2 : 2 ≤ m := by
    by_contra! e
    have := Nat.mul_le_mul_right b (show m ≤ 1 by omega)
    simp only [one_mul] at this
    omega
  have free : ∀ k a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) := by
    intro k a inside _ _ pos
    have := no_leaf _ _ pos (by rw [h.span_left]; exact inside)
    omega
  have beforeAfter : ∀ i < m, IsCut F (i * b + c) ∧ IsCut F (i * b + b - 1) := by
    intro i iM
    have ib := Nat.mul_le_mul_right b (show i + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at ib
    have pfit : i * b + c + (b - c - 1) + c < N := by omega
    obtain ⟨a, z⟩ := natural_free_slab_cuts h S head head' bQ dvd room short growth
      (s := i * b + c) (by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add])
      pfit (fun k _ => free k)
    exact ⟨a, by rwa [show i * b + b - 1 = i * b + c + (b - c - 1) by omega]⟩
  have cuts : HeadCuts F N b c := by
    refine ⟨⟨m, eN⟩, ?_, ?_⟩
    · intro i i0 fit
      have im : i ≤ m := by
        by_contra! im
        have := Nat.mul_le_mul_right b (show m + 1 ≤ i by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      have e := (beforeAfter (i - 1) (by omega)).2
      have ib := Nat.le_mul_of_pos_left b i0
      rwa [show (i - 1) * b + b - 1 = i * b - 1 by rw [Nat.sub_mul, one_mul]; omega] at e
    · intro i fit
      have im : i < m := by
        by_contra! im
        have := Nat.mul_le_mul_right b im
        omega
      exact (beforeAfter i im).1
  have bounds := head_bounds_from_cuts h S head head' bQ dvd room short growth eN m2 cuts
  have head'' : NaturalHead (rotate (rotate F)) N Q c b := by rwa [rotate_rotate]
  have bounds' := head_bounds_from_cuts h.rot (shorter_lists_rot h S) head' head'' bQ dvd room
    (shortItems_turn h short) (offsetGrowth_neg growth) eN m2 (cuts.rotate h.left h.span_left cb)
  have slab : ∀ i v, i < m → c < v → v < b →
      wordY F (i * b + v) = wordY F v ∧ wordX F (i * b + v) = wordX F v := by
    intro i v im cv vb
    have bN := Nat.le_mul_of_pos_left b (show 0 < m by omega)
    have ib := Nat.mul_le_mul_right b (show i + 1 ≤ m by omega)
    rw [Nat.add_mul, one_mul] at ib
    obtain ⟨w, w', a, z⟩ := least_step_free_slab_masks h S head head' bQ dvd room short growth
      (s := i * b + c) (s' := 0 * b + c)
      (by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add])
      (by simp) (by omega) (by omega) (fun k _ => free k)
    have letters := Slab.Three.letters_of_masks cb w w' a z (by omega) (by omega) v cv vb
    simpa only [Slab.Three.Letters, zero_mul, zero_add, and_comm] using letters
  have each : ∀ i j v, i < m → j < m → c < v → v < b →
      Slab.Three.Letters F (i * b + v) F (j * b + v) := by
    intro i j v im jm cv vb
    obtain ⟨ay, ax⟩ := slab i v im cv vb
    obtain ⟨by', bx⟩ := slab j v jm cv vb
    exact ⟨ax.trans bx.symm, ay.trans by'.symm⟩
  obtain ⟨χ, pχ, wχ, bχ⟩ := Slab.Three.chart_of_slabs h.left h.left
    (h.span_left.trans eN) h.span_left cb hb m2 (by omega) (eN ▸ cuts)
    (eN ▸ bounds) (eN ▸ bounds') (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) each
  exact ⟨χ, pχ, wχ, bχ, chart_width_of_span pχ wχ bχ (h.span_left.trans eN) cb⟩

end SkewExistenceAyb.Offsets
