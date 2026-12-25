/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.WholeLayerAnchor
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The support divisors and the lag in the first carrier layer

The remaining assertions of `lem:whole-layer`: the period of the completion divides the support
gcd of the opposite list, the lag is below it at a nonzero layer, and the lag is the carrier
minimum `Q` when every layer through `c` vanishes.  The lag is read through `eq:pivot`.
-/

namespace SkewExistenceAyb.Layers

open Finset SkewGluing SkewRestorationClock.Words

variable {K : Type*} [Field K]

/-! ### Changes of variable and the rows of a matrix -/

/-- Vanishing rows stay vanishing. -/
theorem Changed.rows_zero {X Y X' Y' : ℕ → ℕ → K} (h : Changed X Y X' Y') (n N : ℕ)
    (z : ∀ i ≤ n, ∀ q ≤ N, X i q = 0) : ∀ i ≤ n, ∀ q ≤ N, X' i q = 0 := by
  induction h with
  | refl => exact z
  | step θ r _ _ ih =>
    intro i hi q hq
    unfold substXY
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    rw [mem_range] at ha hb
    rw [ih a (by omega) b (by omega), mul_zero]

/-- A nonzero entry of row at most `D` and total at most `N` survives the changes of variable:
the least one is unchanged. -/
theorem Changed.entry_ne {X Y X' Y' : ℕ → ℕ → K} (h : Changed X Y X' Y') (D N : ℕ)
    (z : ∃ i q, i ≤ D ∧ i + q ≤ N ∧ X i q ≠ 0) : ∃ i q, i ≤ D ∧ i + q ≤ N ∧ X' i q ≠ 0 := by
  classical
  induction h with
  | refl => exact z
  | @step M _ θ r hr _ ih =>
    have ex : ∃ i, ∃ q, i ≤ D ∧ i + q ≤ N ∧ M i q ≠ 0 := by
      obtain ⟨i, q, h⟩ := ih
      exact ⟨i, q, h⟩
    set i := Nat.find ex with hi
    have exq : ∃ q, i ≤ D ∧ i + q ≤ N ∧ M i q ≠ 0 := Nat.find_spec ex
    set q := Nat.find exq with hq
    obtain ⟨iD, iqN, ne⟩ := Nat.find_spec exq
    refine ⟨i, q, iD, iqN, ?_⟩
    have diag : ∀ n, powC (shift θ r : PowerSeries K) n n = 1 := fun n => by
      rw [powC_shift θ r (by omega), if_pos rfl]
    have only : substXY (shift θ r) M i q = M i q := by
      unfold substXY
      rw [sum_eq_single i, sum_eq_single q]
      · rw [diag, diag, one_mul, one_mul]
      · intro b hb hne
        rw [mem_range] at hb
        have : M i b = 0 := by
          by_contra c
          exact Nat.find_min exq (show b < q by omega) ⟨iD, by omega, c⟩
        rw [this, mul_zero]
      · intro c; exact absurd (mem_range.2 (by omega)) c
      · intro a ha hne
        rw [mem_range] at ha
        refine sum_eq_zero fun b hb => ?_
        rw [mem_range] at hb
        have : M a b = 0 := by
          by_contra c
          exact Nat.find_min ex (show a < i by omega) ⟨b, by omega, by omega, c⟩
        rw [this, mul_zero]
      · intro c; exact absurd (mem_range.2 (by omega)) c
    rw [only]
    exact ne

/-- The first diagonal of `Y` is unchanged. -/
theorem Changed.diag_Y {X Y X' Y' : ℕ → ℕ → K} (h : Changed X Y X' Y') (n : ℕ)
    (below : ∀ i j, i + j < n → Y i j = 0) :
    (∀ i j, i + j < n → Y' i j = 0) ∧ ∀ i j, i + j = n → Y' i j = Y i j := by
  induction h with
  | refl => exact ⟨below, fun _ _ _ => rfl⟩
  | step θ r hr _ ih =>
    refine ⟨fun i j h => substXY_eq_zero ih.1 h, fun i j h => ?_⟩
    rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) ih.1 h]
    exact ih.2 i j h

/-! ### The divisor of the opposite list -/

/-- The least period of the completion divides every support point of the opposite list `G` and
of its profile. -/
theorem Carrier.period_dvd_support [CharZero K] {d : ℕ} [NeZero d] (S : Carrier K d) (r : ℕ)
    (hr : 0 < r) (hrc : r ≤ S.c) (low : S.Lower r) (nz : (S.layer r hr hrc low).strip.F ≠ 0)
    (k : ℕ) (kd : k ∣ d)
    (least : ∀ t : ℕ, (∀ s, (S.layer r hr hrc low).strip.F (s + t)
      = (S.layer r hr hrc low).strip.F s) → k ∣ t)
    (per : ∀ s, (S.layer r hr hrc low).strip.F (s + k) = (S.layer r hr hrc low).strip.F s)
    (hkH : (k : ℤ) ∣ S.H) :
    (∀ i : ℤ, S.oppL i ≠ 0 → (k : ℤ) ∣ i) ∧ ∀ s : ZMod d, S.g s ≠ 0 → k ∣ s.val := by
  set L := S.layer r hr hrc low with hL
  obtain ⟨k', k1, k'd, k'dvd, hkA, per', least', kavg⟩ := L.strip.exists_period cyclicSeparation nz
  have : NeZero k' := ⟨by omega⟩
  have e : k = k' := Nat.dvd_antisymm (least k' per') (least' k per)
  have hB := L.strip.B_off_period cyclicSeparation nz k1 k'd k'dvd hkA per' least' kavg
  have supp := L.strip.C_support k'dvd hkA hB
  have G : ∀ i : ℤ, S.oppL i ≠ 0 → (k : ℤ) ∣ i := by
    intro i hi
    have h := (supp (i - S.H) (by
      change S.oppL (i - S.H + S.H) ≠ 0
      rwa [sub_add_cancel])).1
    rw [← e] at h
    have := dvd_add h hkH
    rwa [sub_add_cancel] at this
  refine ⟨G, fun s hs => ?_⟩
  have hd := S.hd
  have hm := S.hm
  have hH := S.hH
  have sb : ¬ ((s.val : ℤ) ≤ S.H + S.c) := fun h => hs (by
    have := S.g_blank s.val (by omega) h
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at this)
  have sd : s.val < d := ZMod.val_lt s
  have dm : d ≤ S.m := by
    refine Nat.le_of_dvd ?_ S.hdm
    have := S.hQm
    have := S.hQ
    omega
  have eq : S.Y (s.val - S.H) (S.m - s.val) = S.g s := by
    have h := S.G_eq s.val (by omega) (by omega) (fun ⟨_, v⟩ => by
      have h1 := Nat.dvd_sub S.hdm v
      rw [show S.m - (S.m - s.val) = s.val by omega] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega)
    rw [h]
    exact congrArg S.g (ZMod.natCast_zmod_val s)
  have : S.oppL s.val = S.g s := by
    unfold Carrier.oppL
    rw [show (s.val : ℤ) - S.H = ((s.val - S.H : ℕ) : ℤ) by omega,
      show (S.m : ℤ) - (s.val : ℤ) = ((S.m - s.val : ℕ) : ℤ) by omega,
      S.ext_nat _ _ _ (by omega) (by omega), eq]
  exact_mod_cast G s.val (this ▸ hs)

/-! ### The lag -/

/-- **`lem:whole-layer` for a coequal pair.**  `D` is the lag: the first index where the two
inputs differ.  After the changes of variable, either every carrier layer through `c` vanishes and
`D = Q`; or at the first nonzero cost the slice is the completion, whose least period `k`
divides `d`, `H` and the support of the opposite list, and `D < k`. -/
theorem whole_layer_lag {F G : Diagram} {d : ℕ} [NeZero d]
    (S : Carrier HField d) (h : Coequal F G (S.m + S.c)) (hX : S.X = ent h.xM)
    (D : ℕ) (hu : ∀ i < D, uA h.left i = uA h.right i)
    (hD : uA h.left D ≠ uA h.right D) :
    ∃ S' : Carrier HField d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      Changed S.X S.Y S'.X S'.Y ∧
      ((S'.Lower (S.c + 1) ∧ D = S.Q) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          (∀ i, -L.r < i → i < L.m → L.x i = L.strip.F ((i - L.H : ℤ) : ZMod d)) ∧
          ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ k ∣ S.H ∧
            (∀ s, L.strip.F (s + k) = L.strip.F s) ∧ S.c - r < k ∧
            (∀ i : ℤ, S.oppL i ≠ 0 → (k : ℤ) ∣ i) ∧ (∀ s : ZMod d, S.g s ≠ 0 → k ∣ s.val) ∧
            D < k) := by
  have hne : ¬ IsTranslate F G := by
    rintro ⟨v, rfl⟩
    apply hD
    have input : IsInput (translate v F) (uA h.left) := by
      have hs : span (translate v F) = span F := span_translate v
      have eX : boundaryX (translate v F) = boundaryX F := by
        unfold boundaryX
        rw [hs]
        refine filter_congr fun k hk => ?_
        rw [mem_range] at hk
        rw [wordX_translate h.left v (by omega)]
      have eY : boundaryY (translate v F) = boundaryY F := by
        unfold boundaryY
        rw [hs]
        refine filter_congr fun k hk => ?_
        rw [mem_range] at hk
        rw [wordY_translate h.left v (by omega)]
      have i := isInput_uA h.left
      exact ⟨eY ▸ i.support, i.head, eX ▸ hs ▸ i.test⟩
    exact congrFun (eq_uA h.right input) D
  -- `D` is the lag of the pivot
  obtain ⟨D', D'0, D'N, hu', hune', hrows, j, hj, hjne⟩ := h.exists_pivot_row cutWindow hne
  have DD : D = D' := by
    rcases lt_trichotomy D D' with c | c | c
    · exact absurd (hu' D c) hD
    · exact c
    · exact absurd (hu D' c) hune'
  subst DD
  rw [← hX] at hrows hjne
  obtain ⟨S', e1, e2, e3, e4, e5, ch, alt⟩ := whole_layer_carrier S
  refine ⟨S', e1, e2, e3, e4, ch, ?_⟩
  have hQm := S.hQm
  have hQ := S.hQ
  have hH := S.hH
  -- rows below `D` stay zero
  have rows : ∀ n < D, ∀ i ≤ n, ∀ q ≤ S.m + S.c, S'.X i q = 0 := fun n hn =>
    ch.rows_zero n _ fun i hi q hq => hrows i (by omega) q hq
  rcases alt with low | ⟨r, hr, hrc, low, nz, value, -, k, k1, kd, kdvd, hkH, per, least, long,
    -, -⟩
  · left
    refine ⟨low, ?_⟩
    have le : D ≤ S.Q := by
      by_contra c
      have := rows S.Q (by omega) S.Q le_rfl (S'.m - S'.Q) (by omega)
      rw [← e4] at this
      exact S'.aQ this
    have ge : S.Q ≤ D := by
      obtain ⟨i, q, iD, iq, ne⟩ := ch.entry_ne D (S.m + S.c) ⟨D, j, le_rfl, hj, hjne⟩
      have total : i + q = S.m := by
        rcases lt_trichotomy (i + q) S.m with c | c | c
        · exact absurd (S'.X_below i q (by omega)) ne
        · exact c
        · exact absurd (low i (by omega) q (by omega) (by omega) (by omega)) ne
      have := (S'.a_supp i q (by omega) ne).2.1
      omega
    omega
  · right
    refine ⟨r, hr, hrc, low, value, ?_⟩
    set L := S'.layer r hr hrc low with hL
    have nzF : L.strip.F ≠ 0 := by
      obtain ⟨i, h1, h2, h3⟩ := nz
      intro c
      exact h3 (by rw [value i h1 h2, c]; rfl)
    have hkH' : (k : ℤ) ∣ (S'.H : ℤ) := hkH
    have supp := S'.period_dvd_support r hr hrc low nzF k kdvd least per hkH'
    have dm : d ≤ S'.m := by
      refine Nat.le_of_dvd ?_ S'.hdm
      have := S'.hQm
      have := S'.hQ
      omega
    have long' : S.c - r < k := by
      change (S'.c : ℤ) - r < k at long
      omega
    have diag := (ch.diag_Y (S.m - S.H) S.Y_below).2
    have oppL : ∀ i, S'.oppL i = S.oppL i := by
      intro i
      unfold Carrier.oppL Carrier.ext
      rw [e1, e2, e3]
      split_ifs with c
      swap
      · rfl
      exact diag _ _ (by omega)
    have hg : S'.g = S.g := e5
    refine ⟨k, k1, kd, kdvd, by rw [← e2]; exact Int.natCast_dvd_natCast.1 hkH', per, long',
      fun i hi => supp.1 i (by rwa [oppL]), fun s hs => supp.2 s (by rwa [hg]), ?_⟩
    -- an active row below the period
    have : NeZero k := ⟨by omega⟩
    have Fper : ∀ z z' : ℤ, (k : ℤ) ∣ z - z' → L.strip.F z = L.strip.F z' := by
      intro z z' hz
      rw [← periodic_val_castHom kdvd L.strip.F per z,
        ← periodic_val_castHom kdvd L.strip.F per z', map_intCast, map_intCast]
      congr 3
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hz
    have hkm : (k : ℤ) ∣ (S'.m : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans kdvd S'.hdm)
    obtain ⟨j₀, j1, jk, jne⟩ : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ L.strip.F ((-(j : ℤ) : ℤ) : ZMod d) ≠ 0 := by
      by_contra c
      push Not at c
      apply nzF
      have all : ∀ z : ℤ, ¬ (k : ℤ) ∣ z → L.strip.F z = 0 := by
        intro z hz
        have h1 := Int.emod_nonneg (-z) (show (k : ℤ) ≠ 0 by omega)
        have h2 := Int.emod_lt_of_pos (-z) (show (0 : ℤ) < k by omega)
        have h3 := Int.mul_ediv_add_emod (-z) k
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (-z) % k := ⟨((-z) % (k : ℤ)).toNat, by omega⟩
        have n0 : n ≠ 0 := by
          intro e
          apply hz
          rw [← dvd_neg]
          exact Int.dvd_of_emod_eq_zero (by omega)
        have h4 := c n (by omega) (by omega)
        rw [Fper z (-(n : ℤ)) ⟨-((-z) / k), by rw [mul_neg]; omega⟩]
        exact h4
      have zero : ∀ z : ℤ, L.strip.F z = 0 := by
        intro z
        by_cases hz : (k : ℤ) ∣ z
        swap
        · exact all z hz
        -- the class zero reflects to the class `-r`
        by_cases hrk : (k : ℤ) ∣ (r : ℤ)
        · have odd := L.strip.F_odd ((0 : ℤ) : ZMod d)
          have e : (L.strip.A : ZMod d) - L.strip.σ - ((0 : ℤ) : ZMod d)
              = ((L.strip.A - L.strip.σ - 0 : ℤ) : ZMod d) := by push_cast; rfl
          rw [e, Fper (L.strip.A - L.strip.σ - 0) 0 (by
            change (k : ℤ) ∣ ((S'.m : ℤ) - S'.H) - ((S'.H : ℤ) + r) - 0 - 0
            rw [sub_zero, sub_zero]
            exact dvd_sub (dvd_sub hkm hkH') (dvd_add hkH' hrk))] at odd
          have h2 : (2 : HField) * L.strip.F ((0 : ℤ) : ZMod d) = 0 := by
            rw [two_mul]; nth_rw 2 [odd]; ring
          rw [Fper z 0 (by rwa [sub_zero])]
          exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
        · have odd := L.strip.F_odd ((z : ℤ) : ZMod d)
          have e : (L.strip.A : ZMod d) - L.strip.σ - ((z : ℤ) : ZMod d)
              = ((L.strip.A - L.strip.σ - z : ℤ) : ZMod d) := by push_cast; rfl
          rw [e, all (L.strip.A - L.strip.σ - z) (fun c' => hrk (by
            change (k : ℤ) ∣ ((S'.m : ℤ) - S'.H) - ((S'.H : ℤ) + r) - z at c'
            have := dvd_sub (dvd_sub (dvd_sub (dvd_sub hkm hkH') hkH') hz) c'
            rwa [show (S'.m : ℤ) - S'.H - S'.H - z - ((S'.m : ℤ) - S'.H - (S'.H + r) - z) = r
              by ring] at this))] at odd
          exact neg_eq_zero.1 odd.symm
      funext s
      have := zero (s.val : ℤ)
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    have entry : S'.X j₀ (S'.m + r - j₀) ≠ 0 := by
      have v := value ((S'.m : ℤ) - j₀) (by
        change -(r : ℤ) < (S'.m : ℤ) - j₀
        omega) (by
        change (S'.m : ℤ) - j₀ < (S'.m : ℤ)
        omega)
      have ex : L.x ((S'.m : ℤ) - j₀) = S'.X j₀ (S'.m + r - j₀) := by
        change S'.ext S'.X ((S'.m : ℤ) - (S'.m - j₀)) ((S'.m : ℤ) - j₀ + r) = _
        rw [sub_sub_cancel, show (S'.m : ℤ) - j₀ + r = ((S'.m + r - j₀ : ℕ) : ℤ) by omega,
          S'.ext_nat _ _ _ (by omega) (by omega)]
      rw [ex] at v
      rw [v]
      have : L.strip.F (((S'.m : ℤ) - j₀ - L.H : ℤ) : ZMod d)
          = L.strip.F ((-(j₀ : ℤ) : ℤ) : ZMod d) :=
        Fper _ _ (by
          change (k : ℤ) ∣ (S'.m : ℤ) - j₀ - S'.H - -(j₀ : ℤ)
          rw [show (S'.m : ℤ) - j₀ - S'.H - -(j₀ : ℤ) = S'.m - S'.H by ring]
          exact dvd_sub hkm hkH')
      rw [this]
      exact jne
    have : D ≤ j₀ := by
      by_contra c
      exact entry (rows j₀ (by omega) j₀ le_rfl _ (by omega))
    omega

end SkewExistenceAyb.Layers
