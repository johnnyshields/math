/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderPaper
import SkewExistenceAyb.Coefficient.Opening

/-!
# An instance of the hypotheses of item 3 of `lem:holder-price`

The two-row word of span 12 with inputs at `0, 4` and outputs at `6, 12`, against its half-turn,
satisfies `Side` on both readings: `b = H = 2`, lag `4`, the owner at `a = 4` and, on the turn,
at `z₀ = 6`, with trivial change `T = 1`.  So the hypotheses of `eq:owner-square` are not
contradictory.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

private def xw (q k : ℕ) : ℤ := if k = q ∨ k = 12 then 1 else 0

private def yw (p k : ℕ) : ℤ := if k = 0 ∨ k = p then 1 else 0

/-- `A` is the two-row word of span 12 with inputs at `0, p` and outputs at `q, 12`. -/
private structure Two (p q : ℕ) (A : Diagram) : Prop where
  connected : IsConnectedSkew A
  span_eq : span A = 12
  words : ∀ k ≤ 12, wordX A k = xw q k ∧ wordY A k = yw p k

private theorem closed46 : ClosedWord 12 (xw 6) (yw 4) := by
  refine ⟨by norm_num, by decide, by decide, fun k h1 h2 => ?_, fun k hk => ?_, by decide⟩
  · interval_cases k <;> decide
  · interval_cases k <;> decide

private theorem turn46 {A : Diagram} (T : Two 4 6 A) : Two 6 8 (rotate A) := by
  refine ⟨isConnectedSkew_rotate T.connected, span_rotate.trans T.span_eq, fun k hk => ?_⟩
  have e1 := (T.words (12 - k) (by omega)).2
  have e2 := (T.words (12 - k) (by omega)).1
  rw [wordX_rotate T.connected (by rw [T.span_eq]; exact hk),
    wordY_rotate T.connected (by rw [T.span_eq]; exact hk), T.span_eq, e1, e2]
  interval_cases k <;> decide

private theorem turn68 {A : Diagram} (T : Two 6 8 A) : Two 4 6 (rotate A) := by
  refine ⟨isConnectedSkew_rotate T.connected, span_rotate.trans T.span_eq, fun k hk => ?_⟩
  have e1 := (T.words (12 - k) (by omega)).2
  have e2 := (T.words (12 - k) (by omega)).1
  rw [wordX_rotate T.connected (by rw [T.span_eq]; exact hk),
    wordY_rotate T.connected (by rw [T.span_eq]; exact hk), T.span_eq, e1, e2]
  interval_cases k <;> decide

private theorem hK_ne (n : ℕ+) : (hK (n : ℕ) : HField) ≠ 0 := by
  intro c
  have := SkewExistenceAyb.Coefficient.dh_hK_self n
  rw [c, dh_zero] at this
  exact zero_ne_one this

section Word

variable {p q : ℕ} {A : Diagram}

private theorem memX (T : Two p q A) {k : ℕ} : k ∈ boundaryX A ↔ k = q ∧ q ≤ 12 ∨ k = 12 := by
  unfold boundaryX
  rw [mem_filter, mem_range, T.span_eq]
  constructor
  · rintro ⟨hk, e⟩
    rw [(T.words k (by omega)).1] at e
    unfold xw at e
    split_ifs at e with c
    · omega
    · exact absurd e (by norm_num)
  · intro c
    have hk : k ≤ 12 := by omega
    refine ⟨by omega, ?_⟩
    rw [(T.words k hk).1]
    unfold xw
    rw [if_pos (by omega)]

private theorem memY (T : Two p q A) (p12 : p ≤ 12) {k : ℕ} :
    k ∈ boundaryY A ↔ k = 0 ∨ k = p := by
  unfold boundaryY
  rw [mem_filter, mem_range, T.span_eq]
  constructor
  · rintro ⟨hk, e⟩
    rw [(T.words k (by omega)).2] at e
    unfold yw at e
    split_ifs at e with c
    · exact c
    · exact absurd e (by norm_num)
  · intro c
    have hk : k ≤ 12 := by omega
    refine ⟨by omega, ?_⟩
    rw [(T.words k hk).2]
    unfold yw
    rw [if_pos c]

/-- A list with a head at `0` and one value at `p`. -/
private theorem heat_two (p0 : 0 < p) (a c : HField) (k : ℕ) :
    heat (fun j => if j = 0 then a else if j = p then c else 0) k
      = hK k * a + if p ≤ k then hK (k - p) * c else 0 := by
  unfold heat
  have e : ∀ j, hK (k - j) * (if j = 0 then a else if j = p then c else (0 : HField))
      = (if j = 0 then hK k * a else 0) + (if j = p then hK (k - p) * c else 0) := by
    intro j
    by_cases j0 : j = 0
    · rw [if_pos j0, if_pos j0, if_neg (by omega), add_zero, j0, Nat.sub_zero]
    by_cases jp : j = p
    · rw [if_neg j0, if_pos jp, if_neg j0, if_pos jp, zero_add, jp]
    · rw [if_neg j0, if_neg jp, if_neg j0, if_neg jp, mul_zero, add_zero]
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega))]
  by_cases c' : p ≤ k
  · rw [if_pos (mem_range.2 (by omega)), if_pos c']
  · rw [if_neg (by rw [mem_range]; omega), if_neg c']

variable (T : Two p q A) (p0 : 0 < p) (pq : p < q) (q12 : q < 12)

include p0 pq q12 in
private theorem input : uA T.connected
    = fun j => if j = 0 then 1 else if j = p then -(hK q / hK (q - p)) else 0 := by
  symm
  refine eq_uA T.connected ⟨fun k hk => ?_, if_pos rfl, fun k hk hkN => ?_⟩
  · rw [memY T (by omega), not_or] at hk
    simp only [if_neg hk.1, if_neg hk.2]
  · rw [memX T, T.span_eq] at *
    have kq : k = q := by omega
    have ne : (hK (q - p) : HField) ≠ 0 := by
      have := hK_ne ⟨q - p, by omega⟩
      simpa using this
    rw [kq, heat_two p0, if_pos (by omega), mul_one, mul_neg, mul_div_cancel₀ _ ne,
      add_neg_cancel]

include p0 pq q12 in
/-- The inverse of the unit lives on the multiples of `p`. -/
private theorem inverse_grid (m : ℕ) (hm : ¬p ∣ m) : coeff m (uS T.connected)⁻¹ = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have m0 : m ≠ 0 := fun c => hm (c ▸ dvd_zero p)
    have U : uS T.connected
        = 1 + PowerSeries.C (-(hK q / hK (q - p))) * PowerSeries.X ^ p := by
      ext k
      rw [uS, PowerSeries.coeff_mk, input T p0 pq q12, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul_X_pow]
      by_cases k0 : k = 0
      · rw [k0]
        simp only [if_true, if_neg (show (0 : ℕ) ≠ p by omega), add_zero]
      · simp only [if_neg k0, zero_add]
    have one : uS T.connected * (uS T.connected)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [uS_coeff_zero]; exact one_ne_zero)
    have c := congrArg (coeff m) one
    nth_rewrite 1 [U] at c
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, if_neg m0] at c
    split_ifs at c with pm
    · rw [ih (m - p) (by omega) fun d => hm (by
        have := dvd_add d (dvd_refl p)
        rwa [Nat.sub_add_cancel pm] at this)] at c
      simpa using c
    · simpa using c

end Word

/-- **The support of `[C_A]`** for a two-row word against its turn: a nonzero entry has row
`r = p` modulo `p`, and column `k ≤ q` with `q - k` a multiple of the other step. -/
private theorem entry {p q p' q' : ℕ} {A : Diagram} (T : Two p q A)
    (R : Two p' q' (rotate A)) (p0 : 0 < p) (pq : p < q) (q12 : q < 12) (p0' : 0 < p')
    (pq' : p' < q') (q12' : q' < 12) (hN : span A = 12) {r k : ℕ} (hr : r ≤ 12) (hk : k ≤ 12)
    (ne : ent (cM T.connected hN) r (12 - k) ≠ 0) :
    p ≤ r ∧ p ∣ (r - p) ∧ k ≤ q ∧ p' ∣ (q - k) := by
  set UR := (uS (isConnectedSkew_rotate T.connected))⁻¹ with hUR
  set g : PowerSeries HField := UR * PowerSeries.X ^ k with hg
  set d : HField := coeff q g / hK (q - p) with hd
  set v : ℕ → HField := fun j => if j = 0 then 0 else if j = p then d else 0 with hv
  have hne : (hK (q - p) : HField) ≠ 0 := by
    have := hK_ne ⟨q - p, by omega⟩
    simpa using this
  have Sv : Solves A 12 (fun m => coeff m g) v := by
    refine ⟨fun j hj => ?_, if_pos rfl, fun j hj hjN => ?_⟩
    · rw [memY T (by omega), not_or] at hj
      simp only [hv, if_neg hj.1, if_neg hj.2]
    · rw [memX T] at hj
      have jq : j = q := by omega
      rw [jq, hv, heat_two p0, mul_zero, zero_add, if_pos (by omega), hd,
        mul_div_cancel₀ _ hne]
  set f : ℕ → HField := fun m => if m = k then 1 else 0 with hf
  have mkf : PowerSeries.mk f = PowerSeries.X ^ k := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  have Res := cM_response T.connected hN f (v := v) (by rw [mkf]; exact Sv) hr
  rw [sum_eq_single k (fun m _ ne => by simp only [hf, if_neg ne, mul_zero])
    (fun c => absurd (mem_range.2 (by omega)) c)] at Res
  simp only [hf, if_true, mul_one] at Res
  rw [Res, neg_ne_zero] at ne
  have mkv : PowerSeries.mk v = PowerSeries.C d * PowerSeries.X ^ p := by
    ext j
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul_X_pow]
    simp only [hv]
    by_cases j0 : j = 0
    · rw [if_pos j0, if_neg (by omega)]
    · rw [if_neg j0]
  rw [mkv, ← mul_assoc, PowerSeries.coeff_mul_X_pow'] at ne
  split_ifs at ne with pr
  swap
  · exact absurd rfl ne
  rw [mul_comm, PowerSeries.coeff_C_mul] at ne
  obtain ⟨d0, inv0⟩ := mul_ne_zero_iff.1 ne
  have grid : p ∣ (r - p) := by
    by_contra c
    exact inv0 (inverse_grid T p0 pq q12 _ c)
  have gq : coeff q g ≠ 0 := fun c => d0 (by rw [hd, c, zero_div])
  rw [hg, PowerSeries.coeff_mul_X_pow'] at gq
  split_ifs at gq with kq
  swap
  · exact absurd rfl gq
  refine ⟨pr, grid, kq, ?_⟩
  by_contra c
  exact gq (inverse_grid R p0' pq' q12' _ c)

private theorem height_two {p q : ℕ} {A : Diagram} (T : Two p q A) (k : ℕ) (hk : k ≤ 12) :
    heightB A k = ∑ j ∈ range (k + 1), (yw p j - xw q j) := by
  unfold heightB wordHeight
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [(T.words j (by omega)).1, (T.words j (by omega)).2]

private theorem heights46 {A : Diagram} (T : Two 4 6 A) (k : ℕ) (hk : k < 12) :
    heightB A k = if k = 4 ∨ k = 5 then 2 else 1 := by
  rw [height_two T k hk.le]
  interval_cases k <;> decide

private theorem heights68 {A : Diagram} (T : Two 6 8 A) (k : ℕ) (hk : k < 12) :
    heightB A k = if k = 6 ∨ k = 7 then 2 else 1 := by
  rw [height_two T k hk.le]
  interval_cases k <;> decide

/-- Both two-row words have trivial input through `z^3`. -/
private theorem low {p q : ℕ} {A : Diagram} (T : Two p q A) (p4 : 4 ≤ p) (pq : p < q)
    (q12 : q < 12) {k : ℕ} (hk : k < 4) (hA : IsConnectedSkew A) :
    uA hA k = if k = 0 then 1 else 0 := by
  rw [show uA hA = uA T.connected from rfl, input T (by omega) pq q12]
  simp only [if_neg (show k ≠ p by omega)]

private theorem exists_owner {p q x : ℕ} {A : Diagram} (T : Two p q A) (x1 : 1 ≤ x)
    (x10 : x + 2 < 12) (cut : heightB A (x - 1) = 1) (ret : heightB A (x + 2) = 1)
    (up : heightB A x = 2) (up' : heightB A (x + 1) = 2) : ∃ D, ItemOf A x 2 D := by
  have item : IsPositiveItem (wordX A) (wordY A) x (x + 2) := by
    refine ⟨x1, by omega, cut, ret, fun k k1 k2 => ?_⟩
    change 1 < heightB A k
    rcases (show k = x ∨ k = x + 1 by omega) with rfl | rfl
    · omega
    · omega
  obtain ⟨D, hD⟩ := exists_itemOf T.connected item (by rw [T.span_eq]; omega)
  exact ⟨D, by rwa [show x + 2 - x = 2 by omega] at hD⟩

private theorem subst_one (Y : ℕ → ℕ → HField) (a b : ℕ) :
    SkewExistenceAyb.Slab.subst 1 Y a b = Y a b := by
  unfold SkewExistenceAyb.Slab.subst
  simp only [mul_one, ← pow_mul, one_mul, PowerSeries.coeff_X_pow]
  rw [sum_eq_single a, sum_eq_single b]
  · simp
  · intro j _ ne
    rw [if_neg (Ne.symm ne), mul_zero]
  · intro c
    exact absurd (mem_range.2 (by omega)) c
  · intro i _ ne
    exact sum_eq_zero fun j _ => by rw [if_neg (Ne.symm ne), mul_zero, zero_mul]
  · intro c
    exact absurd (mem_range.2 (by omega)) c

/-- The normal form of the difference with `T = 1`, from the support of the two entries. -/
private theorem side_of {x : ℕ} {F G D : Diagram} (h : Coequal F G 12) (I : ItemOf F x 2 D)
    (room : x + 2 < 12) (even : 2 ∣ x)
    (agree : ∀ k < 4, uA h.right k = uA h.left k)
    (turned : ∀ k < 4, uA (isConnectedSkew_rotate h.right) k
      = uA (isConnectedSkew_rotate h.left) k)
    (visible : ∀ r ≤ x + 1, ∀ k ≤ 12, r ≤ k → ent h.xM r (12 - k) ≠ 0 → 2 ∣ r ∧ 2 ∣ k)
    (suffix : ∀ i < 2, ∀ k ≤ 12, x + 2 < k → ent h.xM (x + i) (12 - k) = 0)
    (exact_width : ∀ a e, h.Covers x 2 a e → a = x ∧ e = x + 2)
    (none : ∀ E, ¬ItemOf G x 2 E)
    (below : ∀ r ≤ x + 1, ∀ k ≤ 12, ent h.xM r (12 - k) ≠ 0 → 10 ≤ r + (12 - k)) :
    Side 12 x 2 2 4 1 h D ∧ Grid x 2 2 1 h := by
  have grid : Grid x 2 2 1 h := by
    refine ⟨even, fun r c => if r ≤ x + 1 then ent h.xM r c else 0, fun p q pq => ?_,
      fun r hr c _ => ?_, fun r c rc ne => ?_⟩
    · dsimp only
      split_ifs with hp
      swap
      · rfl
      by_contra ne
      by_cases q12 : q ≤ 12
      swap
      · exact ne (by
          unfold ent
          rw [dif_neg (by omega)])
      have := below p hp (12 - q) (by omega) (by rwa [show 12 - (12 - q) = q by omega])
      omega
    · rw [subst_one, if_pos (by omega)]
    · dsimp only at ne
      split_ifs at ne with hr
      swap
      · exact absurd rfl ne
      have := visible r hr (12 - c) (by omega) (by omega)
        (by rwa [show 12 - (12 - c) = c by omega])
      exact ⟨this.1, by omega⟩
  refine ⟨?_, grid⟩
  obtain ⟨-, X', -, subs, vis⟩ := grid
  refine ⟨I, room, agree, turned, ⟨X', subs, vis⟩, even, exact_width, fun i hi q hq => ?_,
    fun E J => absurd J (none E)⟩
  have := suffix i hi (12 - q) (by omega) (by omega)
  rwa [show 12 - (12 - q) = q by omega] at this

private theorem nonzero_xM {F G : Diagram} (h : Coequal F G 12) {r c : ℕ}
    (ne : ent h.xM r c ≠ 0) :
    ent (cM h.right h.span_right) r c ≠ 0 ∨ ent (cM h.left h.span_left) r c ≠ 0 := by
  by_contra d
  rw [not_or, not_not, not_not] at d
  apply ne
  rw [h.ent_xM, d.1, d.2, sub_zero]

/-- **The hypotheses of `eq:owner-square` are satisfiable**: a two-row word of span 12 against
its half-turn, with `b = H = 2`, lag `4`, owners at `a = 4` and `z₀ = 6`, and `T = 1`.  The
hypotheses of `holder_price_grid` hold for it too. -/
theorem side_instance :
    ∃ (F D D' : Diagram) (h₁ : Coequal F (rotate F) 12)
      (h₂ : Coequal (rotate F) (rotate (rotate F)) 12),
      Side 12 4 2 2 4 1 h₁ D ∧ Side 12 6 2 2 4 1 h₂ D' ∧ Grid 4 2 2 1 h₁ ∧
        Grid 6 2 2 1 h₂ ∧ ent h₁.xM 4 (12 - (4 + 2)) ≠ 0 := by
  obtain ⟨F, hF, sF, words, -⟩ := exists_connectedSkew_of_closedWord closed46
  have TF : Two 4 6 F := ⟨hF, sF, words⟩
  have TG := turn46 TF
  have TF' := turn68 TG
  have h₁ : Coequal F (rotate F) 12 :=
    ⟨hF, TG.connected, (cellSchur_rotate F).symm, sF⟩
  have h₂ : Coequal (rotate F) (rotate (rotate F)) 12 :=
    ⟨TG.connected, TF'.connected, (cellSchur_rotate (rotate F)).symm, TG.span_eq⟩
  obtain ⟨D, I⟩ := exists_owner (x := 4) TF (by omega) (by omega)
    (by rw [heights46 TF _ (by omega)]; decide) (by rw [heights46 TF _ (by omega)]; decide)
    (by rw [heights46 TF _ (by omega)]; decide) (by rw [heights46 TF _ (by omega)]; decide)
  obtain ⟨D', I'⟩ := exists_owner (x := 6) TG (by omega) (by omega)
    (by rw [heights68 TG _ (by omega)]; decide) (by rw [heights68 TG _ (by omega)]; decide)
    (by rw [heights68 TG _ (by omega)]; decide) (by rw [heights68 TG _ (by omega)]; decide)
  -- the supports of the two individual matrices
  have eF : ∀ (A : Diagram) (T : Two 4 6 A) (hA : IsConnectedSkew A) (hN : span A = 12)
      (r k : ℕ), r ≤ 12 → k ≤ 12 → ent (cM hA hN) r (12 - k) ≠ 0 →
      4 ≤ r ∧ 4 ∣ (r - 4) ∧ k ≤ 6 ∧ 6 ∣ (6 - k) := fun A T hA hN r k hr hk ne =>
    entry T (turn46 T) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hN
      hr hk ne
  have eG : ∀ (A : Diagram) (T : Two 6 8 A) (hA : IsConnectedSkew A) (hN : span A = 12)
      (r k : ℕ), r ≤ 12 → k ≤ 12 → ent (cM hA hN) r (12 - k) ≠ 0 →
      6 ≤ r ∧ 6 ∣ (r - 6) ∧ k ≤ 8 ∧ 4 ∣ (8 - k) := fun A T hA hN r k hr hk ne =>
    entry T (turn68 T) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hN
      hr hk ne
  have lowF : ∀ (A : Diagram) (_ : Two 4 6 A) (hA : IsConnectedSkew A) (k : ℕ), k < 4 →
      uA hA k = if k = 0 then 1 else 0 := fun A T hA k hk =>
    low T (by omega) (by omega) (by omega) hk hA
  have lowG : ∀ (A : Diagram) (_ : Two 6 8 A) (hA : IsConnectedSkew A) (k : ℕ), k < 4 →
      uA hA k = if k = 0 then 1 else 0 := fun A T hA k hk =>
    low T (by omega) (by omega) (by omega) hk hA
  have active : ent h₁.xM 4 (12 - (4 + 2)) ≠ 0 := by
    have gz : ent (cM h₁.right h₁.span_right) 4 (12 - (4 + 2)) = 0 := by
      by_contra ne
      have := eG _ TG _ _ 4 6 (by omega) (by omega) ne
      omega
    rw [h₁.ent_xM, gz, zero_sub, neg_ne_zero]
    exact I.extreme_ne_zero h₁.left h₁.span_left
  have one : Side 12 4 2 2 4 1 h₁ D ∧ Grid 4 2 2 1 h₁ := by
    refine side_of h₁ I (by omega) (by omega)
      (fun k hk => (lowG _ TG _ k hk).trans (lowF _ TF _ k hk).symm)
      (fun k hk => (lowF _ TF' _ k hk).trans (lowG _ TG _ k hk).symm)
      (fun r hr k hk rk ne => ?_) (fun i hi k hk far => ?_) (fun a e cov => ?_)
      (fun E J => ?_) (fun r hr k hk ne => ?_)
    · rcases nonzero_xM h₁ ne with c | c
      · have := eG _ TG _ _ r k (by omega) hk c
        omega
      · have := eF _ TF _ _ r k (by omega) hk c
        omega
    · by_contra ne
      rcases nonzero_xM h₁ ne with c | c
      · have := eG _ TG _ _ (4 + i) k (by omega) hk c
        omega
      · have := eF _ TF _ _ (4 + i) k (by omega) hk c
        omega
    · obtain ⟨item | item, eN, ax, ee⟩ := cov
      · have a1 := item.one_le
        have up : ∀ j, a ≤ j → j < e → 1 < heightB F j := item.above
        have h1 := up a le_rfl (by omega)
        rw [heights46 TF _ (by omega)] at h1
        split_ifs at h1 with c
        swap
        · omega
        refine ⟨by omega, ?_⟩
        by_contra ne
        have h2 := up 6 (by omega) (by omega)
        rw [heights46 TF _ (by omega)] at h2
        exact absurd h2 (by decide)
      · have h1 : 1 < heightB (rotate F) a := item.above a le_rfl (by omega)
        rw [heights68 TG _ (by omega), if_neg (by omega)] at h1
        omega
    · have c := J.cut_right.2
      rw [heights68 TG _ (by omega)] at c
      exact absurd c (by decide)
    · rcases nonzero_xM h₁ ne with c | c
      · have := eG _ TG _ _ r k (by omega) hk c
        omega
      · have := eF _ TF _ _ r k (by omega) hk c
        omega
  have two : Side 12 6 2 2 4 1 h₂ D' ∧ Grid 6 2 2 1 h₂ := by
    refine side_of h₂ I' (by omega) (by omega)
      (fun k hk => (lowF _ TF' _ k hk).trans (lowG _ TG _ k hk).symm)
      (fun k hk => (lowG _ (turn46 TF') _ k hk).trans (lowF _ (turn68 TG) _ k hk).symm)
      (fun r hr k hk rk ne => ?_) (fun i hi k hk far => ?_) (fun a e cov => ?_)
      (fun E J => ?_) (fun r hr k hk ne => ?_)
    · rcases nonzero_xM h₂ ne with c | c
      · have := eF _ TF' _ _ r k (by omega) hk c
        omega
      · have := eG _ TG _ _ r k (by omega) hk c
        omega
    · by_contra ne
      rcases nonzero_xM h₂ ne with c | c
      · have := eF _ TF' _ _ (6 + i) k (by omega) hk c
        omega
      · have := eG _ TG _ _ (6 + i) k (by omega) hk c
        omega
    · obtain ⟨item | item, eN, ax, ee⟩ := cov
      · have a1 := item.one_le
        have up : ∀ j, a ≤ j → j < e → 1 < heightB (rotate F) j := item.above
        have h1 := up a le_rfl (by omega)
        rw [heights68 TG _ (by omega)] at h1
        split_ifs at h1 with c
        swap
        · omega
        refine ⟨by omega, ?_⟩
        by_contra ne
        have h2 := up 8 (by omega) (by omega)
        rw [heights68 TG _ (by omega)] at h2
        exact absurd h2 (by decide)
      · have up : ∀ j, a ≤ j → j < e → 1 < heightB (rotate (rotate F)) j := item.above
        have h2 := up 6 (by omega) (by omega)
        rw [heights46 TF' _ (by omega)] at h2
        exact absurd h2 (by decide)
    · have c := J.cut_left.2
      rw [heights46 TF' _ (by omega)] at c
      exact absurd c (by decide)
    · rcases nonzero_xM h₂ ne with c | c
      · have := eF _ TF' _ _ r k (by omega) hk c
        omega
      · have := eG _ TG _ _ r k (by omega) hk c
        omega
  exact ⟨F, D, D', h₁, h₂, one.1, two.1, one.2, two.2, active⟩

/-- **The hypotheses of `holder_item3` and of `holder_item2` are satisfiable** on the same pair,
with `[X'] = [X]` and `T = 1`: the two items apply to it. -/
theorem paper_instance :
    ∃ (F D : Diagram) (h : Coequal F (rotate F) 12) (_ : ItemOf F 4 2 D),
      (∀ b' e, h.Covers 4 2 b' e → b' = 4 ∧ e = 4 + 2) ∧ ent h.xM 4 (12 - 2 - 4) ≠ 0 ∧
      (∀ i < 4, ent h.xM i (12 - 2 - i) = 0) ∧
      (∀ p q, p + q < 12 - 2 → ent h.xM p q = 0) ∧
      (∀ p q, p + q ≤ 12 → ent h.xM p q ≠ 0 → 2 ∣ p ∧ 2 ∣ q) ∧
      PriceStrip 12 2 2 4 (ent h.xM) ∧ PriceStrip 12 2 2 (12 - 4 - 2) (ent h.xM) ∧
      ∀ s < 2, dh 2 (uA h.left s) = 0 ∧ dh 2 (uA h.right s) = 0 ∧
        dh 2 (uA (halfTurn h).left s) = 0 ∧ dh 2 (uA (halfTurn h).right s) = 0 := by
  obtain ⟨F, hF, sF, words, -⟩ := exists_connectedSkew_of_closedWord closed46
  have TF : Two 4 6 F := ⟨hF, sF, words⟩
  have TG := turn46 TF
  have h : Coequal F (rotate F) 12 := ⟨hF, TG.connected, (cellSchur_rotate F).symm, sF⟩
  -- the support of `[X]`
  have supp : ∀ p q, ent h.xM p q ≠ 0 → 2 ∣ p ∧ 2 ∣ q ∧ 4 ≤ p ∧ 10 ≤ p + q := by
    intro p q ne
    have box : p < 13 ∧ q < 13 := by
      by_contra c
      apply ne
      unfold ent
      rw [dif_neg (by omega)]
    have e : q = 12 - (12 - q) := by omega
    rw [e] at ne
    rcases nonzero_xM h ne with c | c
    · have := entry TG (turn68 TG) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h.span_right (r := p) (k := 12 - q) (by omega) (by omega) c
      omega
    · have := entry TF TG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        h.span_left (r := p) (k := 12 - q) (by omega) (by omega) c
      omega
  have zero : ∀ p q, ¬(2 ∣ p ∧ 2 ∣ q ∧ 4 ≤ p ∧ 10 ≤ p + q) → ent h.xM p q = 0 := fun p q c =>
    by_contra fun ne => c (supp p q ne)
  obtain ⟨D, I⟩ := exists_owner (x := 4) TF (by omega) (by omega)
    (by rw [heights46 TF _ (by omega)]; decide) (by rw [heights46 TF _ (by omega)]; decide)
    (by rw [heights46 TF _ (by omega)]; decide) (by rw [heights46 TF _ (by omega)]; decide)
  have active : ent h.xM 4 (12 - 2 - 4) ≠ 0 := by
    have gz : ent (cM h.right h.span_right) 4 6 = 0 := by
      by_contra ne
      have := entry TG (turn68 TG) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h.span_right (r := 4) (k := 6) (by omega) (by omega) ne
      omega
    rw [show 12 - 2 - 4 = 6 by rfl, h.ent_xM, gz, zero_sub, neg_ne_zero]
    exact I.extreme_ne_zero h.left h.span_left
  have low4 : ∀ (A : Diagram) (hA : IsConnectedSkew A),
      (∀ k < 4, uA hA k = if k = 0 then 1 else 0) → ∀ s < 2, dh 2 (uA hA s) = 0 := by
    intro A hA e s hs
    rw [e s (by omega)]
    split_ifs
    · exact dh_one 2
    · exact dh_zero 2
  have lowF : ∀ (A : Diagram) (_ : Two 4 6 A) (hA : IsConnectedSkew A), ∀ k < 4,
      uA hA k = if k = 0 then 1 else 0 := fun A T hA k hk =>
    low T (by omega) (by omega) (by omega) hk hA
  have lowG : ∀ (A : Diagram) (_ : Two 6 8 A) (hA : IsConnectedSkew A), ∀ k < 4,
      uA hA k = if k = 0 then 1 else 0 := fun A T hA k hk =>
    low T (by omega) (by omega) (by omega) hk hA
  refine ⟨F, D, h, I, fun a e cov => ?_, active, fun i hi => zero _ _ (by omega),
    fun p q pq => zero _ _ (by omega), fun p q _ ne => ⟨(supp p q ne).1, (supp p q ne).2.1⟩,
    fun i j i0 ib ji => zero _ _ (by omega), fun i j i0 ib ji => zero _ _ (by omega),
    fun s hs => ⟨low4 F _ (lowF F TF _) s hs, low4 _ _ (lowG _ TG _) s hs,
      low4 _ _ (lowG _ TG _) s hs, low4 _ _ (lowF _ (turn68 TG) _) s hs⟩⟩
  obtain ⟨item | item, eN, ax, ee⟩ := cov
  · have a1 := item.one_le
    have up : ∀ j, a ≤ j → j < e → 1 < heightB F j := item.above
    have h1 := up a le_rfl (by omega)
    rw [heights46 TF _ (by omega)] at h1
    split_ifs at h1 with c
    swap
    · omega
    refine ⟨by omega, ?_⟩
    by_contra ne
    have h2 := up 6 (by omega) (by omega)
    rw [heights46 TF _ (by omega)] at h2
    exact absurd h2 (by decide)
  · have h1 : 1 < heightB (rotate F) a := item.above a le_rfl (by omega)
    rw [heights68 TG _ (by omega), if_neg (by omega)] at h1
    omega

end SkewExistenceAyb.Layers
