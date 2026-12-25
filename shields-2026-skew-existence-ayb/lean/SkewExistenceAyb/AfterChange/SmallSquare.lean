/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.PostTerms
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The small square after the change

`subsec:after-change` of `shields-2026-skew-existence-ayb.tex`, the paragraph after
`eq:post-term`: at `0 < r < a`, `l ∤ r`, the positions `i, j = 0, l, …, P - l` have a private
third leg `k`, whose terms cancel; the sum
`∑_{0 ≤ u < r, l ∣ u} z_i^u (y_j^{r-u} - y_{j+i-δ+u}^{r-u})` is skew in `i, j`, and the argument
of `eq:separate-small` with `lem:skew-sums` kills every summand separately.
-/

namespace SkewExistenceAyb.AfterChange

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The inputs of the small square.  `W u i` is `y_i^u = Y'_{N-i,i+u}` and `Z u i` is
`z_i^u = X'_{N-i,i-δ+u}`.  `period` is the fitted `P`-step of the positive lists and `period_zero`
that of the leading list off `P` at proper positions `0 < x, y < N`, both from `subsec:pre-change`;
no value is compared with a literal axis.  `grid` says that a nonzero pair
of grade below `a` with both complementary positions unexcluded has both exponents on `l`; this is
the definition of `l`, together at grade zero with the support of the carrier on `a`.
`identity` is `eq:post-term`. -/
structure SmallSquareData (N H δ P l : ℤ) (a : ℕ) (W Z : ℕ → ℤ → K) : Prop where
  l_pos : 0 < l
  P_pos : 0 < P
  l_dvd_P : l ∣ P
  l_dvd_N : l ∣ N
  l_dvd_δ : l ∣ δ
  P_dvd : P ∣ N - H
  a_le : (a : ℤ) ≤ P
  room : 3 * P ≤ N
  δ_nonneg : 0 ≤ δ
  skewW : ∀ (s : ℕ) i, W s i + W s (N - s - i) = 0
  skewZ : ∀ (u : ℕ) i, Z u i + Z u (N + δ - u - i) = 0
  shift_pos : ∀ (u : ℕ) i, Z u i ≠ 0 → 0 < i - δ + u
  period : ∀ s : ℕ, 0 < s → s < a → ∀ x y : ℤ, 0 ≤ x → x + s ≤ N → 0 ≤ y → y + s ≤ N →
    P ∣ y - x → W s x = W s y
  period_zero : ∀ x y : ℤ, 0 < x → x < N → 0 < y → y < N → P ∣ y - x → ¬P ∣ x →
    W 0 x = W 0 y
  grid : ∀ u : ℕ, u < a → ∀ i, Z u i ≠ 0 → ¬Excluded P H i → ¬Excluded P H (N + δ - u - i) →
    l ∣ N - i ∧ l ∣ i - δ + u
  identity : ∀ r : ℕ, r < a → ∀ i j k : ℤ, i + j + k = N + δ - r →
    0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N →
    ¬Excluded P H i → ¬Excluded P H j → ¬Excluded P H k →
    ∑ u ∈ range (r + 1), (W u i * (Z (r - u) j + Z (r - u) k)
      + W u j * (Z (r - u) i + Z (r - u) k)
      + W u k * (Z (r - u) i + Z (r - u) j)) = 0

namespace SmallSquareData

variable {N H δ P l : ℤ} {a : ℕ} {W Z : ℕ → ℤ → K}

omit [CharZero K] in
/-- On a position of the small square only the grades on `l` are present; in particular there is
no current term. -/
theorem grid_leg (D : SmallSquareData N H δ P l a W Z) {u : ℕ} (hu : u < a) {i : ℤ}
    (hi : l ∣ i) (hiP : i < P) (hlu : ¬l ∣ (u : ℤ)) : Z u i = 0 := by
  by_contra ne
  apply hlu
  by_cases hm : Excluded P H (N + δ - u - i)
  · have h : P ∣ (N + δ - u - i - H) - (N - H) := dvd_sub hm.1 D.P_dvd
    have h' := (D.l_dvd_δ.sub hi).sub (D.l_dvd_P.trans h)
    rwa [show δ - i - (N + δ - u - i - H - (N - H)) = (u : ℤ) by ring] at h'
  · have h := (D.grid u hu i ne (fun e => absurd e.2 (not_le.2 hiP)) hm).2
    have h' := h.sub (hi.sub D.l_dvd_δ)
    rwa [show i - δ + (u : ℤ) - (i - δ) = u by ring] at h'

omit [CharZero K] in
/-- The terms on the private third leg cancel: an earlier excluded mate gives the fitted `P`-step,
and a current one, necessarily `i + j`, has the two opposite leading values. -/
theorem third_leg (D : SmallSquareData N H δ P l a W Z) {r u : ℕ} (hr : r < a)
    (hlr : ¬l ∣ (r : ℤ)) (ur : u ≤ r) {i j k : ℤ} (hi : l ∣ i) (hj : l ∣ j) (hi0 : 0 ≤ i)
    (hiP : i < P) (hj0 : 0 ≤ j) (hjP : j < P) (total : i + j + k = N + δ - r) :
    Z u k * (W (r - u) i + W (r - u) j) = 0 := by
  by_cases ne : Z u k = 0
  · rw [ne, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  have hra := D.a_le
  have hroom := D.room
  have hk : ¬l ∣ k := fun c => hlr (by
    have h := (((D.l_dvd_N.add D.l_dvd_δ).sub hi).sub hj).sub c
    rwa [show N + δ - i - j - k = (r : ℤ) by omega] at h)
  have hkex : ¬Excluded P H k := fun e => hk (by
    have h := (D.l_dvd_P.trans (dvd_add e.1 D.P_dvd))
    have h' := h.sub D.l_dvd_N
    have hPN : l ∣ k - H + (N - H) - N + 2 * H := by
      have hH : l ∣ H := by
        have := D.l_dvd_N.sub (D.l_dvd_P.trans D.P_dvd)
        rwa [sub_sub_cancel] at this
      exact h'.add (hH.mul_left 2)
    rwa [show k - H + (N - H) - N + 2 * H = k by ring] at hPN)
  have hm : Excluded P H (i + j + (r - u : ℕ)) := by
    by_contra hm
    have e : N + δ - u - k = i + j + (r - u : ℕ) := by omega
    have h := (D.grid u (by omega) k ne hkex (e ▸ hm)).1
    exact hk (by
      have := D.l_dvd_N.sub h
      rwa [sub_sub_cancel] at this)
  have hshift : P ∣ (N - (r - u : ℕ) - j) - i := by
    have h := D.P_dvd.sub hm.1
    rwa [show N - H - (i + j + (r - u : ℕ) - H) = N - (r - u : ℕ) - j - i by ring] at h
  have eq : W (r - u) i = W (r - u) (N - (r - u : ℕ) - j) := by
    rcases Nat.eq_zero_or_pos (r - u) with h0 | h0
    · rw [h0] at hm hshift ⊢
      have hmP := hm.2
      have hi_pos : 0 < i := by
        push_cast at hmP
        omega
      have hj_pos : 0 < j := by
        push_cast at hmP
        omega
      exact D.period_zero i _ hi_pos (by omega) (by omega) (by omega) hshift
        (fun c => by
          have := Int.le_of_dvd hi_pos c
          omega)
    · exact D.period (r - u) h0 (by omega) i _ hi0 (by omega) (by omega) (by omega) hshift
  have skew := D.skewW (r - u) j
  rw [eq]
  linear_combination skew

omit [CharZero K] in
/-- The sum on the small square is skew: this is `eq:post-term` with the third leg removed.  When
the third leg is above the box neither shift is present. -/
theorem skew (D : SmallSquareData N H δ P l a W Z) {r : ℕ} (hr : r < a) (hlr : ¬l ∣ (r : ℤ))
    {i j : ℤ} (hi : l ∣ i) (hj : l ∣ j) (hi0 : 0 ≤ i) (hiP : i < P) (hj0 : 0 ≤ j)
    (hjP : j < P) :
    ∑ u ∈ range (r + 1), (Z u i * (W (r - u) j - W (r - u) (j + (i - δ + u)))
      + Z u j * (W (r - u) i - W (r - u) (i + (j - δ + u)))) = 0 := by
  have hra := D.a_le
  have hroom := D.room
  have hδ := D.δ_nonneg
  set k := N + δ - r - i - j with hk
  by_cases hkN : k ≤ N
  swap
  · refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    have z : ∀ x, x ≤ i + j → Z u x = 0 := fun x hx => by
      by_contra ne
      have := D.shift_pos u x ne
      omega
    rw [z i (by omega), z j (by omega), zero_mul, zero_mul, add_zero]
  have unex : ∀ x, x < P → ¬Excluded P H x := fun x hx e => absurd e.2 (not_le.2 hx)
  have hkex : ¬Excluded P H k := by
    intro e
    have hH : l ∣ H := by
      have := D.l_dvd_N.sub (D.l_dvd_P.trans D.P_dvd)
      rwa [sub_sub_cancel] at this
    have hlk : l ∣ k := by
      have := (D.l_dvd_P.trans e.1).add hH
      rwa [sub_add_cancel] at this
    refine hlr ?_
    have h := (((D.l_dvd_N.add D.l_dvd_δ).sub hi).sub hj).sub hlk
    rwa [show N + δ - i - j - k = (r : ℤ) by omega] at h
  have eq := D.identity r hr i j k (by omega) hi0 (by omega) hj0 (by omega) (by omega) hkN
    (unex i hiP) (unex j hjP) hkex
  have regroup : ∑ u ∈ range (r + 1), (W u i * (Z (r - u) j + Z (r - u) k)
        + W u j * (Z (r - u) i + Z (r - u) k) + W u k * (Z (r - u) i + Z (r - u) j))
      = ∑ u ∈ range (r + 1), (Z u i * (W (r - u) j + W (r - u) k)
        + Z u j * (W (r - u) i + W (r - u) k) + Z u k * (W (r - u) i + W (r - u) j)) := by
    have reflect : ∀ x y : ℤ, ∑ u ∈ range (r + 1), W u x * Z (r - u) y
        = ∑ u ∈ range (r + 1), Z u y * W (r - u) x := fun x y => by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun u hu => ?_
      rw [mem_range] at hu
      rw [show r + 1 - 1 - u = r - u by omega, show r - (r - u) = u by omega, mul_comm]
    simp only [mul_add, sum_add_distrib, reflect]
    ring
  rw [regroup] at eq
  refine (sum_congr rfl fun u hu => ?_).trans eq
  rw [mem_range] at hu
  have land : ∀ x y : ℤ, x + y + k = N + δ - r →
      W (r - u) (y + (x - δ + u)) = -W (r - u) k := fun x y h => by
    have := D.skewW (r - u) k
    rw [show N - ((r - u : ℕ) : ℤ) - k = y + (x - δ + u) by omega] at this
    linear_combination this
  rw [D.third_leg hr hlr (by omega) hi hj hi0 hiP hj0 hjP (by omega), add_zero,
    land i j (by omega), land j i (by omega), sub_neg_eq_add, sub_neg_eq_add]

/-- **The small square separates**: at `0 < r < a`, `l ∤ r`, every summand of the skew sum
vanishes separately, including the grade zero. -/
theorem separates (D : SmallSquareData N H δ P l a W Z) {r : ℕ} (hr : r < a)
    (hlr : ¬l ∣ (r : ℤ)) {u : ℕ} (ur : u < r) (hu : l ∣ (u : ℤ)) {i j : ℤ} (hi : l ∣ i)
    (hj : l ∣ j) (hi0 : 0 ≤ i) (hiP : i < P) (hj0 : 0 ≤ j) (hjP : j < P) :
    Z u i * (W (r - u) j - W (r - u) (j + (i - δ + u))) = 0 := by
  have hl := D.l_pos
  have hP := D.P_pos
  have hra := D.a_le
  have hroom := D.room
  have hδ := D.δ_nonneg
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = l := ⟨l.toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l * (n : ℤ) = P := by
    obtain ⟨c, hc⟩ := D.l_dvd_P
    have c0 : 0 < c := pos_of_mul_pos_right (hc ▸ hP) hl.le
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg c0.le, hc]⟩
  obtain ⟨d, hd⟩ := D.l_dvd_δ
  have he0 : 0 < e := by omega
  have : NeZero n := ⟨fun c => by
    rw [c, Nat.cast_zero, mul_zero] at hn
    omega⟩
  set pos : ZMod n → ℤ := fun z => l * (z.val : ℤ) with hpos
  have pos_bounds : ∀ z, l ∣ pos z ∧ 0 ≤ pos z ∧ pos z < P := fun z =>
    ⟨dvd_mul_right _ _, mul_nonneg hl.le (Int.natCast_nonneg _),
      hn ▸ mul_lt_mul_of_pos_left (by exact_mod_cast z.val_lt) hl⟩
  have pos_cast : ∀ t : ℤ, P ∣ l * t - pos t := fun t => by
    refine ⟨t / n, ?_⟩
    simp only [hpos]
    rw [ZMod.val_intCast, ← hn, Int.emod_def]
    ring
  induction r using Nat.strong_induction_on generalizing u i j with
  | _ r ih =>
    have hr0 : 0 < r := by omega
    set m := (r - 1) / e + 1 with hm
    have hmlt : ∀ w, w < m → e * w < r := fun w hw => by
      have h1 : e * w ≤ e * ((r - 1) / e) := Nat.mul_le_mul_left _ (by omega)
      have h2 := Nat.mul_div_le (r - 1) e
      omega
    have hltm : ∀ w, e * w < r → w < m := fun w hw => by
      have : w ≤ (r - 1) / e := (Nat.le_div_iff_mul_le he0).2 (by
        rw [Nat.mul_comm]
        omega)
      omega
    have hew : ∀ w : ℕ, ((e * w : ℕ) : ℤ) = l * w := fun w => by rw [Nat.cast_mul, he]
    set A : Fin m → ZMod n → K := fun w z => Z (e * w) (pos z) with hA
    set F : Fin m → ZMod n → K := fun w z => W (r - e * w) (pos z) with hF
    set c : Fin m → ZMod n := fun w => (((w : ℕ) : ℤ) - d : ℤ) with hc
    -- the column of a present shift is the actual landing
    have land : ∀ (w v : Fin m) (x z : ZMod n), A w z ≠ 0 →
        e * w + (r - e * v) ≤ r →
        F v (x + z + c w) = W (r - e * v) (pos x + (pos z - δ + (e * w : ℕ))) := by
      intro w v x z ne hfit
      have hv := hmlt v v.2
      have hw := hmlt w w.2
      have sp := D.shift_pos _ _ ne
      have bx := pos_bounds x
      have bz := pos_bounds z
      have cast : x + z + c w = ((((x.val : ℤ) + z.val + ((w : ℕ) - d)) : ℤ) : ZMod n) := by
        simp only [hc, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      have eq : l * ((x.val : ℤ) + z.val + ((w : ℕ) - d))
          = pos x + (pos z - δ + (e * w : ℕ)) := by
        rw [hew, hd]
        simp only [hpos]
        ring
      have per := pos_cast ((x.val : ℤ) + z.val + ((w : ℕ) - d))
      rw [← cast, eq] at per
      have b' := pos_bounds (x + z + c w)
      refine D.period (r - e * v) (by omega) (by omega) _ _ b'.2.1 (by omega) (by omega)
        (by omega) per
    have D_eq : ∀ (w : Fin m) (x z : ZMod n), diffMatrix (A w) (F w) (c w) z x
        = -(Z (e * w) (pos z) * (W (r - e * w) (pos x)
          - W (r - e * w) (pos x + (pos z - δ + (e * w : ℕ))))) := by
      intro w x z
      rw [diffMatrix]
      by_cases ne : A w z = 0
      · have h0 : Z (e * w) (pos z) = 0 := ne
        rw [ne, h0, zero_mul, zero_mul, neg_zero]
      rw [land w w x z ne (by have := hmlt w w.2; omega)]
      simp only [hA, hF]
      ring
    -- only the grades on `l` below `r` are present
    have collapse : ∀ x y : ℤ, l ∣ x → x < P →
        ∑ w : Fin m, Z (e * w) x * (W (r - e * w) y - W (r - e * w) (y + (x - δ + (e * w : ℕ))))
          = ∑ u ∈ range (r + 1), Z u x * (W (r - u) y - W (r - u) (y + (x - δ + u))) := by
      intro x y hx hxP
      rw [Fin.sum_univ_eq_sum_range
        (fun w => Z (e * w) x * (W (r - e * w) y - W (r - e * w) (y + (x - δ + (e * w : ℕ)))))]
      rw [← sum_image (f := fun u => Z u x * (W (r - u) y - W (r - u) (y + (x - δ + u))))
        (g := fun w => e * w) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he0 h)]
      refine sum_subset (fun v hv => ?_) (fun v hv hn' => ?_)
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        have := hmlt w (mem_range.1 hw)
        exact mem_range.2 (by omega)
      rw [mem_range] at hv
      refine mul_eq_zero_of_left (D.grid_leg (by omega) hx hxP fun cd => ?_) _
      rw [← he, Int.natCast_dvd_natCast] at cd
      obtain ⟨w, rfl⟩ := cd
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hv) with h | h
      · exact hn' (mem_image.2 ⟨w, mem_range.2 (hltm w h), rfl⟩)
      · exact hlr (by rw [← h, hew]; exact dvd_mul_right _ _)
    have sep := skew_sum_eq_zero A F c 0 (fun x y _ => ?_) (fun w v hwv s hs x y => ?_)
    · obtain ⟨w, rfl⟩ : ∃ w : ℕ, u = e * w := by
        rw [← he, Int.natCast_dvd_natCast] at hu
        exact hu
      have hw : w < m := hltm w ur
      have rep : ∀ x : ℤ, l ∣ x → 0 ≤ x → x < P → ∃ z : ZMod n, pos z = x := by
        rintro x ⟨q, rfl⟩ x0 xP
        have q0 : 0 ≤ q := nonneg_of_mul_nonneg_right x0 hl
        have qn : q < n := lt_of_mul_lt_mul_left (hn ▸ xP) hl.le
        refine ⟨(q : ZMod n), ?_⟩
        simp only [hpos]
        rw [ZMod.val_intCast, Int.emod_eq_of_lt q0 qn]
      obtain ⟨z, hz⟩ := rep i hi hi0 hiP
      obtain ⟨x, hx⟩ := rep j hj hj0 hjP
      have := sep ⟨w, hw⟩ z x
      rw [D_eq, neg_eq_zero, hz, hx] at this
      exact this
    · simp only [D_eq, sum_add_distrib, sum_neg_distrib]
      have bx := pos_bounds x
      have by' := pos_bounds y
      rw [collapse _ _ bx.1 bx.2.2, collapse _ _ by'.1 by'.2.2, ← neg_add, ← sum_add_distrib,
        D.skew hr hlr bx.1 by'.1 bx.2.1 bx.2.2 by'.2.1 by'.2.2, neg_zero]
    · -- the shifts of an earlier cost have acted on the later lists at a smaller total
      have wv : (w : ℕ) < v := hwv
      have hv := hmlt v v.2
      have ewv : e * (w : ℕ) < e * v := Nat.mul_lt_mul_of_pos_left wv he0
      have per : ∀ s ∈ shiftGroup (A w) (c w), ∀ t, F v (t + s) = F v t := by
        intro s hs
        induction hs using AddSubgroup.closure_induction with
        | mem s hs =>
          obtain ⟨z, ne, rfl⟩ := hs
          intro t
          set r' := r - e * v + e * w with hr'
          have hlr' : ¬l ∣ (r' : ℤ) := fun cd => hlr (by
            have h := (cd.add (dvd_mul_right l (v : ℤ))).sub (dvd_mul_right l (w : ℤ))
            rwa [← hew, ← hew, show (r' : ℤ) + (e * v : ℕ) - (e * w : ℕ) = r by omega] at h)
          have bt := pos_bounds t
          have bz := pos_bounds z
          have old := ih r' (by omega) (by omega) hlr' (u := e * w) (by omega)
            (hew w ▸ dvd_mul_right _ _) bz.1 bt.1 bz.2.1 bz.2.2 bt.2.1 bt.2.2
          rw [show r' - e * w = r - e * v by omega] at old
          rw [← add_assoc, land w v t z ne (by omega)]
          exact (sub_eq_zero.1 ((mul_eq_zero.1 old).resolve_left ne)).symm
        | zero => intro t; rw [add_zero]
        | add s s' _ _ h h' => intro t; rw [← add_assoc, h', h]
        | neg s _ h => intro t; rw [← h (t + -s), neg_add_cancel_right]
      rw [diffMatrix, diffMatrix, show y + s + x + c v = y + x + c v + s by ring, per s hs,
        per s hs]

end SmallSquareData

/-- The small square on the actual boxes: `eq:post-term` supplies the equation and the skewness of
the two lists.  The remaining hypotheses are the older carrier grid, the pre-change `P`-steps and
the definition of `l`. -/
theorem small_square_of_box {X Y : ℕ → ℕ → K} {N H δ P a : ℕ} {l : ℤ}
    (l_pos : 0 < l) (P_pos : 0 < P) (l_dvd_P : l ∣ (P : ℤ)) (l_dvd_N : l ∣ (N : ℤ))
    (l_dvd_δ : l ∣ (δ : ℤ)) (Pdiff : P ∣ N - H) (HN : H ≤ N) (hδ : δ ≤ H) (a_le : a ≤ P)
    (room : 3 * P ≤ N)
    (hX : ∀ i j, X i j = -X j i) (hY : ∀ i j, Y i j = -Y j i)
    (hXlow : ∀ i j, i + j < N - H → X i j = 0) (hYlow : ∀ i j, i + j < N → Y i j = 0)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      (∑ p ∈ range (b + 1), X a p * Y (b - p) c + ∑ p ∈ range (a + 1), X p b * Y c (a - p))
        + (∑ p ∈ range (c + 1), X b p * Y (c - p) a
          + ∑ p ∈ range (b + 1), X p c * Y a (b - p))
        + (∑ p ∈ range (a + 1), X c p * Y (a - p) b
          + ∑ p ∈ range (c + 1), X p a * Y b (c - p)) = 0)
    (old : ∀ b c, b + c < N - δ → X b c ≠ 0 → P ∣ b ∧ P ∣ c) (axis : ∀ b, X b 0 = 0)
    (period : ∀ s : ℕ, 0 < s → s < a → ∀ x y : ℤ, 0 ≤ x → x + s ≤ N → 0 ≤ y → y + s ≤ N →
      (P : ℤ) ∣ y - x → tabC Y N s x = tabC Y N s y)
    (period_zero : ∀ x y : ℤ, 0 < x → x < N → 0 < y → y < N → (P : ℤ) ∣ y - x → ¬(P : ℤ) ∣ x →
      tabC Y N 0 x = tabC Y N 0 y)
    (grid : ∀ u : ℕ, u < a → ∀ i : ℤ, tabX X N δ u i ≠ 0 → ¬Excluded P H i →
      ¬Excluded P H ((N : ℤ) + δ - u - i) → l ∣ (N : ℤ) - i ∧ l ∣ i - δ + u)
    {r u : ℕ} (hr : r < a) (hlr : ¬l ∣ (r : ℤ)) (ur : u < r) (hu : l ∣ (u : ℤ)) {i j : ℤ}
    (hi : l ∣ i) (hj : l ∣ j) (hi0 : 0 ≤ i) (hiP : i < P) (hj0 : 0 ≤ j) (hjP : j < P) :
    tabX X N δ u i * (tabC Y N (r - u) j - tabC Y N (r - u) (j + (i - δ + u))) = 0 := by
  have D : SmallSquareData (N : ℤ) H δ P l a (tabC Y N) (tabX X N δ) :=
    { l_pos := l_pos
      P_pos := by exact_mod_cast P_pos
      l_dvd_P := l_dvd_P
      l_dvd_N := l_dvd_N
      l_dvd_δ := l_dvd_δ
      P_dvd := by
        rw [← Nat.cast_sub HN]
        exact Int.natCast_dvd_natCast.2 Pdiff
      a_le := by exact_mod_cast a_le
      room := by exact_mod_cast room
      δ_nonneg := Int.natCast_nonneg _
      skewW := fun s i => by
        unfold tabC
        rw [zent_skew hY ((N : ℤ) - (N - s - i))]
        rw [show (N : ℤ) - s - i + s = N - i by ring,
          show (N : ℤ) - (N - s - i) = i + s by ring, add_neg_cancel]
      skewZ := fun u i => by
        unfold tabX
        rw [zent_skew hX ((N : ℤ) - (N + δ - u - i))]
        rw [show (N : ℤ) + δ - u - i + u - δ = N - i by ring,
          show (N : ℤ) - (N + δ - u - i) = i + u - δ by ring, add_neg_cancel]
      shift_pos := fun u i ne => by
        unfold tabX zent at ne
        split_ifs at ne with fit
        · by_contra! h
          exact ne (by rw [show i + (u : ℤ) - δ = 0 by omega, Int.toNat_zero, axis])
        · exact (ne rfl).elim
      period := period
      period_zero := period_zero
      grid := grid
      identity := fun r _ i j k sum i0 iN j0 jN k0 kN hi hj hk =>
        post_term_unexcluded Pdiff HN hδ hX hY hXlow hYlow pol old axis sum i0 iN j0 jN k0 kN
          hi hj hk }
  exact D.separates hr hlr ur hu hi hj hi0 hiP hj0 hjP

end SkewExistenceAyb.AfterChange
