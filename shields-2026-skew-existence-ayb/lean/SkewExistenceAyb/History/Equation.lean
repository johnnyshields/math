/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Prepared
import SkewExistenceAyb.History.Arrays

/-!
# `eq:cutoff-sum` from the normalized arrays

The arrays of `eq:lower-original` are skew, satisfy `eq:polarized` and keep the two lowest totals.
At a grid argument `y s` and two further exponents `β`, `γ` with `y s + β + γ = n + v + (a+w) s`,
`v < s`, the two terms of `eq:polarized` carried by `y s` are the sum `eq:cutoff-sum` when `X` lies
on `s ℤ²` through total `(a+w) s + v`; the other terms vanish when `β`, `γ` are off `s ℤ`
(regular lists), or pair with the transposed sum when one of them is on it (mixed lists).

The unit `s` of the visible support and the anchor condition `A_{a+j,a-q} = 0` are also derived.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction
open PowerSeries (coeff)

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- The facts on the normalized arrays used below. -/
structure ArrayFacts (N m n : ℕ) (X₀ X Y : ℕ → ℕ → HField) : Prop where
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_row : ∀ j, X 0 j = 0
  X_below : ∀ i j, i + j < m → X i j = 0
  Y_below : ∀ i j, i + j < n → Y i j = 0
  /-- The first diagonal of `X` is unchanged. -/
  diag : ∀ i j, i + j = m → X i j = X₀ i j
  polarized : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
    polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0

theorem arrayFacts (data : Entry h m n Q t D q₀) {Q' p' : ℕ} (pre : Prepared h m Q' p' X Y) :
    ArrayFacts N m n (ent h.xM) X Y := by
  have base : ArrayFacts N m n (ent h.xM) (ent h.xM) (ent h.turn.xM) := by
    have row : ∀ j, ent h.xM 0 j = 0 := fun j => by
      unfold ent
      split_ifs
      · exact h.xM_zero_row _
      · rfl
    refine ⟨h.ent_skew, h.turn.ent_skew, row, fun i j c => ?_, fun i j c => ?_,
      fun _ _ _ => rfl, fun a ha b hb c hc => h.polarized ha hb hc⟩
    · by_cases b : i ≤ N ∧ j ≤ N
      · exact data.vX i j b.1 b.2 c
      · exact dite_eq_right (by omega)
    · by_cases b : i ≤ N ∧ j ≤ N
      · exact data.vY i j b.1 b.2 c
      · exact dite_eq_right (by omega)
  have step : ∀ {X' Y' : ℕ → ℕ → HField}, Layers.Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ArrayFacts N m n (ent h.xM) X' Y' := by
    intro X' Y' ch
    induction ch with
    | refl => exact base
    | step θ r hr _ ih =>
      have c0 := Layers.constantCoeff_shift θ r
      have c1 := Layers.coeff_one_shift θ hr
      refine ⟨Layers.substXY_skew _ _ ih.X_skew, Layers.substXY_skew _ _ ih.Y_skew,
        Layers.substXY_row_zero _ _ ih.X_row, fun i j c => substXY_eq_zero ih.X_below c,
        fun i j c => substXY_eq_zero ih.Y_below c, fun i j c => ?_,
        fun a ha b hb c hc => polarized_subst c0 _ _ ih.polarized ha hb hc⟩
      rw [substXY_diag c0 c1 ih.X_below c, ih.diag i j c]
  exact step pre.1

/-- A table entry, zero at a negative exponent. -/
noncomputable def atZ (Y : ℕ → ℕ → HField) (x z : ℤ) : HField :=
  if 0 ≤ x ∧ 0 ≤ z then Y x.toNat z.toNat else 0

/-- The score `A_{a+j,y} = X_{y s, (a+j-y) s}` at a proper site. -/
noncomputable def score (X : ℕ → ℕ → HField) (a s j y : ℕ) : HField :=
  if y < a + j then X (y * s) ((a + j - y) * s) else 0

/-- **The two terms of `eq:polarized` carried by a grid argument.** -/
theorem pair_sum {s a w v y β γ : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y) (am : a * s = m)
    (s0 : 0 < s) (vs : v < s)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + β + γ = n + v + (a + w) * s) :
    ∑ q ∈ range (β + 1), X (y * s) q * Y (β - q) γ
        + ∑ q ∈ range (γ + 1), X q (y * s) * Y β (γ - q)
      = ∑ j ∈ range (w + 1), score X a s j y
          * (atZ Y ((β : ℤ) - ((a : ℤ) + j - y) * s) γ
            - atZ Y β ((γ : ℤ) - ((a : ℤ) + j - y) * s)) := by
  -- one convolution, read on the scores
  have conv : ∀ (L : ℕ) (g : ℕ → HField), (∀ q ≤ L, g q ≠ 0 → y * s + q ≤ (a + w) * s + v) →
      (∀ q, g q ≠ 0 → X (y * s) q ≠ 0) →
      ∑ q ∈ range (L + 1), g q = ∑ j ∈ range (w + 1),
        if y < a + j ∧ (a + j - y) * s ≤ L then g ((a + j - y) * s) else 0 := by
    intro L g bound nz
    rw [← sum_filter]
    symm
    refine sum_of_injOn (fun j => (a + j - y) * s) (fun i hi j hj e => ?_) (fun j hj => ?_)
      (fun q hq hq' => ?_) (fun j _ => rfl)
    · have ci := (mem_filter.1 hi).2.1
      have cj := (mem_filter.1 hj).2.1
      have := Nat.eq_of_mul_eq_mul_right s0 e
      omega
    · have c := (mem_filter.1 hj).2.2
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le c))
    · by_contra ne
      have qL : q ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hq)
      have le := bound q qL ne
      have Xne := nz q ne
      obtain ⟨-, d⟩ := grid _ _ le Xne
      obtain ⟨k, rfl⟩ := d
      -- the total of a nonzero entry is at least `m`
      have low : a * s ≤ y * s + s * k := by
        by_contra c
        exact Xne (H.X_below _ _ (by omega))
      have hk : a ≤ y + k := by
        refine Nat.le_of_mul_le_mul_right (c := s) ?_ s0
        rwa [add_mul, mul_comm k]
      have top : y + k < a + w + 1 := by
        refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
        calc (y + k) * s = y * s + s * k := by ring
          _ ≤ (a + w) * s + v := le
          _ < (a + w + 1) * s := by rw [add_mul (a + w), one_mul]; omega
      have k0 : 0 < k := Nat.pos_of_ne_zero fun c => by
        rw [c, mul_zero] at Xne
        exact Xne (by rw [H.X_skew, H.X_row, neg_zero])
      refine hq' ⟨y + k - a, mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), by omega, ?_⟩), ?_⟩
      · rw [show a + (y + k - a) - y = k by omega, mul_comm]
        exact qL
      · change (a + (y + k - a) - y) * s = s * k
        rw [show a + (y + k - a) - y = k by omega, mul_comm]
  have first : ∑ q ∈ range (β + 1), X (y * s) q * Y (β - q) γ = ∑ j ∈ range (w + 1),
      if y < a + j ∧ (a + j - y) * s ≤ β then
        X (y * s) ((a + j - y) * s) * Y (β - (a + j - y) * s) γ else 0 := by
    refine conv β (fun q => X (y * s) q * Y (β - q) γ) (fun q qL ne => ?_)
      (fun q ne => left_ne_zero_of_mul ne)
    by_contra c
    exact ne (by rw [H.Y_below (β - q) γ (by omega), mul_zero])
  have second : ∑ q ∈ range (γ + 1), X q (y * s) * Y β (γ - q) = ∑ j ∈ range (w + 1),
      if y < a + j ∧ (a + j - y) * s ≤ γ then
        X ((a + j - y) * s) (y * s) * Y β (γ - (a + j - y) * s) else 0 := by
    refine conv γ (fun q => X q (y * s) * Y β (γ - q)) (fun q qL ne => ?_)
      (fun q ne => ?_)
    · by_contra c
      exact ne (by rw [H.Y_below β (γ - q) (by omega), mul_zero])
    · rw [H.X_skew, neg_ne_zero]
      exact left_ne_zero_of_mul ne
  rw [first, second, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold score
  by_cases c : y < a + j
  swap
  · simp [c]
  have cast : ((a : ℤ) + j - y) * s = (((a + j - y) * s : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub c.le, Nat.cast_add]
  have at1 : ∀ x z : ℕ, ∀ k : ℕ, atZ Y ((x : ℤ) - (k : ℤ)) z
      = if k ≤ x then Y (x - k) z else 0 := by
    intro x z k
    unfold atZ
    by_cases le : k ≤ x
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left le]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right le]
  have at2 : ∀ x z : ℕ, ∀ k : ℕ, atZ Y x ((z : ℤ) - (k : ℤ))
      = if k ≤ z then Y x (z - k) else 0 := by
    intro x z k
    unfold atZ
    by_cases le : k ≤ z
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left le]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right le]
  rw [ite_eq_left c, cast, at1, at2, H.X_skew ((a + j - y) * s)]
  simp only [c, true_and]
  split_ifs <;> ring

/-- The terms of `eq:polarized` carried by an exponent `z` off `s ℤ`. -/
private theorem off_terms {s a w v z L c : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (nz : ¬s ∣ z) (total : L + c + z = n + v + (a + w) * s) :
    ∑ q ∈ range (L + 1), X q z * Y c (L - q) = 0 ∧
      ∑ q ∈ range (L + 1), X z q * Y (L - q) c = 0 := by
  constructor
  · refine sum_eq_zero fun q hq => ?_
    have qL : q ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hq)
    by_cases big : n ≤ c + (L - q)
    · have : X q z = 0 := by_contra fun ne => nz (grid q z (by omega) ne).2
      rw [this, zero_mul]
    · rw [H.Y_below _ _ (by omega), mul_zero]
  · refine sum_eq_zero fun q hq => ?_
    have qL : q ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hq)
    by_cases big : n ≤ L - q + c
    · have : X z q = 0 := by_contra fun ne => nz (grid z q (by omega) ne).1
      rw [this, zero_mul]
    · rw [H.Y_below _ _ (by omega), mul_zero]

/-- **`eq:cutoff-sum` on the regular lists**: `β` and `γ` off `s ℤ`. -/
theorem cutoff_sum_regular {s a w v y β γ : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y)
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (_ : 0 < y)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + β + γ = n + v + (a + w) * s) (nβ : ¬s ∣ β) (nγ : ¬s ∣ γ)
    (yN : y * s ≤ N) (βN : β ≤ N) (γN : γ ≤ N) :
    ∑ j ∈ range (w + 1), score X a s j y
      * (atZ Y ((β : ℤ) - ((a : ℤ) + j - y) * s) γ
        - atZ Y β ((γ : ℤ) - ((a : ℤ) + j - y) * s)) = 0 := by
  have pol := H.polarized (y * s) yN β βN γ γN
  rw [← pair_sum H am s0 vs grid total]
  have t1 := (off_terms H grid (z := β) (L := y * s) (c := γ) nβ (by omega)).1
  have t2 := (off_terms H grid (z := β) (L := γ) (c := y * s) nβ (by omega)).2
  have t3 := (off_terms H grid (z := γ) (L := β) (c := y * s) nγ (by omega)).1
  have t4 := (off_terms H grid (z := γ) (L := y * s) (c := β) nγ (by omega)).2
  unfold polTerm at pol
  linear_combination pol - t1 - t2 - t3 - t4

/-- **`eq:cutoff-sum` on the mixed lists**: the second exponent `i s` on the grid, `γ` off it.
The sum at `y` and its transpose add to zero. -/
theorem cutoff_sum_mixed {s a w v y i γ : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y)
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (_ : 0 < y) (_ : 0 < i)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + i * s + γ = n + v + (a + w) * s) (nγ : ¬s ∣ γ)
    (yN : y * s ≤ N) (iN : i * s ≤ N) (γN : γ ≤ N) :
    ∑ j ∈ range (w + 1), score X a s j y
        * (atZ Y (((i * s : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) γ
          - atZ Y ((i * s : ℕ) : ℤ) ((γ : ℤ) - ((a : ℤ) + j - y) * s))
      + ∑ j ∈ range (w + 1), score X a s j i
        * (atZ Y (((y * s : ℕ) : ℤ) - ((a : ℤ) + j - i) * s) γ
          - atZ Y ((y * s : ℕ) : ℤ) ((γ : ℤ) - ((a : ℤ) + j - i) * s)) = 0 := by
  have pol := H.polarized (y * s) yN (i * s) iN γ γN
  rw [← pair_sum H am s0 vs grid total, ← pair_sum H am s0 vs grid (by omega)]
  have t3 := (off_terms H grid (z := γ) (L := i * s) (c := y * s) nγ (by omega)).1
  have t4 := (off_terms H grid (z := γ) (L := y * s) (c := i * s) nγ (by omega)).2
  have e1 : ∑ q ∈ range (γ + 1), X (i * s) q * Y (γ - q) (y * s)
      = ∑ q ∈ range (γ + 1), X q (i * s) * Y (y * s) (γ - q) := by
    refine sum_congr rfl fun q _ => ?_
    rw [H.X_skew (i * s), H.Y_skew (γ - q)]
    ring
  -- the transposed pair
  have e3 : ∑ q ∈ range (y * s + 1), X q (i * s) * Y γ (y * s - q)
      = ∑ q ∈ range (y * s + 1), X (i * s) q * Y (y * s - q) γ := by
    refine sum_congr rfl fun q _ => ?_
    rw [H.X_skew q, H.Y_skew γ]
    ring
  unfold polTerm at pol
  linear_combination pol - t3 - t4 - e1 - e3

/-- **The unit of the visible support**: `l ∣ s ∣ p`, with `X` on `s ℤ²` through total `N`. -/
theorem exists_unit (H : ArrayFacts N m n (ent h.xM) X Y) {W : ℤ → HField}
    (LD : LeadingData h m n p l W) (grid : Grid N l (N + 1) X) (mN : m ≤ N) :
    ∃ s, 0 < s ∧ l ∣ s ∧ s ∣ p ∧ Grid N s (N + 1) X := by
  classical
  set S := (range (N + 1) ×ˢ range (N + 1)).filter
    fun c => c.1 + c.2 ≤ N ∧ X c.1 c.2 ≠ 0 with hS
  set s := S.gcd fun c => Nat.gcd c.1 c.2 with hs
  have dvd : ∀ u u', u + u' ≤ N → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' := by
    intro u u' le ne
    have mem : (u, u') ∈ S := by
      rw [hS, mem_filter, mem_product, mem_range, mem_range]
      exact ⟨⟨by omega, by omega⟩, le, ne⟩
    have d : s ∣ Nat.gcd u u' := gcd_dvd (f := fun c : ℕ × ℕ => Nat.gcd c.1 c.2) mem
    exact ⟨d.trans (Nat.gcd_dvd_left _ _), d.trans (Nat.gcd_dvd_right _ _)⟩
  have ls : l ∣ s := by
    refine dvd_gcd fun c hc => ?_
    rw [hS, mem_filter, mem_product, mem_range, mem_range] at hc
    obtain ⟨⟨h1, h2⟩, le, ne⟩ := hc
    obtain ⟨a, b⟩ := grid c.1 c.2 (by omega) (by omega) (by omega) ne
    exact Nat.dvd_gcd a b
  -- the first diagonal is supported on `s ℤ`, so `s ∣ p`
  have sp : s ∣ p := by
    have le : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m)))
        ≤ AddSubgroup.zmultiples (s : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rw [Function.mem_support, intList] at hx
      split_ifs at hx with c
      swap
      · exact absurd rfl hx
      have km : x.toNat ≤ m := by
        by_contra big
        exact hx (by rw [diagList, ite_eq_right big])
      rw [diagList, ite_eq_left km, ← H.diag _ _ (by omega)] at hx
      have d := (dvd _ _ (by omega) hx).1
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff,
        show x = (x.toNat : ℤ) from (Int.toNat_of_nonneg c).symm]
      exact Int.natCast_dvd_natCast.2 d
    have m' : (p : ℤ) ∈ AddSubgroup.zmultiples (s : ℤ) := by
      refine le ?_
      rw [LD.gen]
      exact AddSubgroup.mem_zmultiples _
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 m')
  have s0 : 0 < s := Nat.pos_of_ne_zero fun c => by
    rw [c, zero_dvd_iff] at sp
    exact absurd sp LD.p_pos.ne'
  exact ⟨s, s0, ls, sp, fun u u' _ _ lt ne => dvd u u' (by omega) ne⟩

/-- **`A_{a+j,a-q} = 0`** off `P ℤ`, from the normalization of `eq:lower-original`. -/
theorem score_anchor_eq_zero {s j : ℕ} (s0 : 0 < s)
    (sp : s ∣ p) (pm : p ∣ m) (pQ : p ∣ Q) (Qm : Q < m) (norm : Normalized N m Q p X)
    (j0 : 0 < j) (jP : ¬p / s ∣ j) (jN : m + j * s ≤ N) :
    score X (m / s) s j (m / s - Q / s) = 0 := by
  have sm : s ∣ m := sp.trans pm
  have sQ : s ∣ Q := sp.trans pQ
  have as : m / s * s = m := Nat.div_mul_cancel sm
  have qs : Q / s * s = Q := Nat.div_mul_cancel sQ
  have qa : Q / s < m / s := Nat.lt_of_mul_lt_mul_right (a := s) (by rw [as, qs]; exact Qm)
  unfold score
  split_ifs with c
  swap
  · rfl
  rw [show (m / s - Q / s) * s = m - Q by rw [Nat.sub_mul, as, qs],
    show (m / s + j - (m / s - Q / s)) * s = Q + j * s by
      rw [show m / s + j - (m / s - Q / s) = Q / s + j by omega, add_mul, qs]]
  refine norm (j * s) (Nat.mul_pos j0 s0) (fun d => jP ?_) jN
  refine Nat.dvd_of_mul_dvd_mul_right s0 ?_
  rwa [Nat.div_mul_cancel sp]

/-- **No leading site below `q`**, by the minimality of `Q`: the sites repeat vacuously. -/
theorem leadScore_eq_zero_below (data : Entry h m n Q t D q₀) {s y : ℕ} (s0 : 0 < s)
    (sQ : s ∣ Q) (yq : y < Q / s) : leadScore h m s y = 0 := by
  unfold leadScore
  split_ifs with c
  swap
  · rfl
  have lt : y * s < Q := by
    have := Nat.mul_lt_mul_of_pos_right yq s0
    rwa [Nat.div_mul_cancel sQ] at this
  unfold diagList
  split_ifs with le
  · exact data.minX _ lt
  · rfl

/-- The leading score of the data is the score `j = 0` of the arrays. -/
theorem leadScore_eq_score (H : ArrayFacts N m n (ent h.xM) X Y) {s y : ℕ} (sm : s ∣ m)
    (y0 : 0 < y) : leadScore h m s y = score X (m / s) s 0 y := by
  have as : m / s * s = m := Nat.div_mul_cancel sm
  unfold leadScore score
  rw [add_zero]
  by_cases c : y < m / s
  swap
  · rw [ite_eq_right (fun d => c d.2), ite_eq_right c]
  have le : y * s ≤ m := by
    have := Nat.mul_le_mul_right s c.le
    rwa [as] at this
  have tot : y * s + (m / s - y) * s = m := by
    rw [← add_mul, Nat.add_sub_cancel' c.le, as]
  rw [ite_eq_left ⟨y0, c⟩, ite_eq_left c, diagList, ite_eq_left le,
    show m - y * s = (m / s - y) * s by omega, H.diag _ _ tot]

/-- The scores are skew. -/
theorem score_skew (H : ArrayFacts N m n (ent h.xM) X Y) {a s j y : ℕ} (y0 : 0 < y)
    (ya : y < a + j) : score X a s j (a + j - y) = -score X a s j y := by
  unfold score
  rw [ite_eq_left (show a + j - y < a + j by omega), ite_eq_left ya,
    Nat.sub_sub_self ya.le, H.X_skew]

/-- The table `V_w` of the arrays: the entries of `Y` at total `n + v + w s` with first exponent
`i s + τ`. -/
noncomputable def table (Y : ℕ → ℕ → HField) (n v s τ w : ℕ) (i : ℤ) : HField :=
  atZ Y (i * s + τ) ((n : ℤ) + v + w * s - (i * s + τ))

/-- **`eq:cutoff-sum` in the form of the linked equations**, on the regular lists. -/
theorem table_equation_regular {s a w v y i τ γ : ℕ} (H : ArrayFacts N m n (ent h.xM) X Y)
    (am : a * s = m) (s0 : 0 < s) (vs : v < s) (y0 : 0 < y)
    (grid : ∀ u u', u + u' ≤ (a + w) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (total : y * s + (i * s + τ) + γ = n + v + (a + w) * s) (nβ : ¬s ∣ τ) (nγ : ¬s ∣ γ)
    (yN : y * s ≤ N) (βN : i * s + τ ≤ N) (γN : γ ≤ N) :
    ∑ j ∈ range (w + 1), score X a s j y
      * (table Y n v s τ (w - j) i - table Y n v s τ (w - j) ((i : ℤ) + y - a - j)) = 0 := by
  have e := cutoff_sum_regular (β := i * s + τ) H am s0 vs y0 grid total
    (fun d => nβ ((Nat.dvd_add_right (dvd_mul_left s i)).1 d)) nγ yN βN γN
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun j hj => ?_) e
  have jw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have tot : (γ : ℤ) = n + v + (a + w) * s - y * s - (i * s + τ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) total
    push_cast at this
    linear_combination this
  have c : ((w - j : ℕ) : ℤ) = w - j := Nat.cast_sub jw
  have first : table Y n v s τ (w - j) i
      = atZ Y ((i * s + τ : ℕ) : ℤ) ((γ : ℤ) - ((a : ℤ) + j - y) * s) := by
    unfold table
    rw [c, tot]
    push_cast
    congr 1
    ring
  have second : table Y n v s τ (w - j) ((i : ℤ) + y - a - j)
      = atZ Y (((i * s + τ : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) γ := by
    unfold table
    rw [c, tot]
    push_cast
    congr 1
    · ring
    · ring
  rw [first, second]
  ring

end SkewExistenceAyb.History
