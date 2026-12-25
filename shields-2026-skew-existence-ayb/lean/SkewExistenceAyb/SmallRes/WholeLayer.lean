/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.WholeLayerLag
import SkewExistenceAyb.Layers.WholeLayerGrades

/-!
# `lem:whole-layer` as one statement

Every assertion of the lemma for one coequal pair and one final change of variable: the dichotomy
with the lag, and in the nonzero case the slice as a skew list, its period and blanks, and the
separate pairing of every grade up to the cost of the slice.
-/

namespace SkewExistenceAyb.SmallRes

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Layers

/-- The common change of variable which anchors the first nonzero carrier layer. -/
theorem carrier_anchored {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d] (S : Carrier K d) :
    ∃ S' : Carrier K d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          L.x L.Q = L.strip.lift (L.Q - L.H) ∧ ∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) := by
  have main : ∀ n ≤ S.c, ∃ S' : Carrier K d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      S'.g = S.g ∧ Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (n + 1) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          L.x L.Q = L.strip.lift (L.Q - L.H) ∧ ∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨S, rfl, rfl, rfl, rfl, rfl, .refl, Or.inl fun i _ j _ h1 h2 => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨S₁, e1, e2, e3, e4, e5, ch, h | h⟩ := ih (by omega)
      swap
      · exact ⟨S₁, e1, e2, e3, e4, e5, ch, Or.inr h⟩
      have hr : 0 < n + 1 := by omega
      have hrc : n + 1 ≤ S₁.c := by omega
      set θ := S₁.anchorCoeff (n + 1) with hθ
      set S₂ := S₁.change θ (n + 1) hr with hS₂
      have low : S₂.Lower (n + 1) := S₁.change_lower θ (n + 1) hr h
      have ch₂ : Changed S.X S.Y S₂.X S₂.Y := .step θ (n + 1) hr ch
      refine ⟨S₂, e1, e2, e3, e4, e5, ch₂, ?_⟩
      by_cases nz : ∃ i, -((n + 1 : ℕ) : ℤ) < i ∧ i < (S₂.m : ℤ) ∧ S₂.xL (n + 1) i ≠ 0
      · exact Or.inr ⟨n + 1, hr, hrc, low, S₁.anchored (n + 1) hr hrc h, nz⟩
      left
      intro i hi j hj h1 h2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h3 | h3
      · exact low i hi j hj h1 (by omega)
      by_cases hi0 : i = 0
      · rw [hi0, S₂.X_row]
      by_cases hj0 : j = 0
      · rw [hj0, S₂.X_skew, S₂.X_row, neg_zero]
      have z : S₂.xL (n + 1) ((S₂.m : ℤ) - i) = 0 := by
        by_contra hz
        exact nz ⟨_, by omega, by omega, hz⟩
      unfold Carrier.xL at z
      rw [show (S₂.m : ℤ) - (S₂.m - i) = (i : ℤ) by ring,
        show (S₂.m : ℤ) - i + ((n + 1 : ℕ) : ℤ) = (j : ℤ) by
          have h4 : i + j = S₂.m + (n + 1) := h3
          omega, S₂.ext_nat _ _ _ hi hj] at z
      exact z
  exact main S.c le_rfl

/-- **`lem:whole-layer`.**  For a coequal pair with lag `D`, after one common change of variable:
either every positive carrier layer through cost `c` vanishes and `D = Q`; or at the first nonzero
cost `r` the slice `x` is `F (i - H)` for a list `F` with `F (-r - i - H) = -F (i - H)`, whose
period `k` is proper, divides `d`, `H` and the support of the opposite list and of its profile,
exceeds `c - r` and `D`, with `F` blank on `[1, c - r]` and `[-c, -r - 1]`; the two axes of the
slice vanish, and every grade `0 < s ≤ r` of the opposite array pairs on its own. -/
theorem whole_layer_full {F G : Diagram} {d : ℕ} [NeZero d]
    (S : Carrier HField d) (h : Coequal F G (S.m + S.c)) (hX : S.X = ent h.xM)
    (D : ℕ) (hu : ∀ i < D, uA h.left i = uA h.right i)
    (hD : uA h.left D ≠ uA h.right D) :
    ∃ S' : Carrier HField d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      Changed S.X S.Y S'.X S'.Y ∧
      ((S'.Lower (S.c + 1) ∧ D = S.Q) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          (∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) ∧
          (∀ i, -L.r < i → i < L.m → L.x i = L.strip.F ((i - L.H : ℤ) : ZMod d)) ∧
          (∀ s, L.strip.F (-(L.r : ZMod d) - s - L.H) = -L.strip.F (s - L.H)) ∧
          (∀ j, S'.X 0 j = 0 ∧ S'.X j 0 = 0) ∧
          (∀ s, 0 < s → s ≤ r → S'.Pairs s) ∧
          ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ k ∣ S.H ∧
            (∀ s, L.strip.F (s + k) = L.strip.F s) ∧
            (∀ t : ℕ, (∀ s, L.strip.F (s + t) = L.strip.F s) → k ∣ t) ∧ S.c - r < k ∧
            (∀ i : ℤ, 1 ≤ i → i ≤ L.c - L.r → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0) ∧
            (∀ i : ℤ, -L.c ≤ i → i ≤ -L.r - 1 → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0) ∧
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
  obtain ⟨S', e1, e2, e3, e4, e5, ch, alt⟩ := carrier_anchored S
  refine ⟨S', e1, e2, e3, e4, ch, ?_⟩
  have hQm := S.hQm
  have hQ := S.hQ
  have hH := S.hH
  -- rows below `D` stay zero
  have rows : ∀ n < D, ∀ i ≤ n, ∀ q ≤ S.m + S.c, S'.X i q = 0 := fun n hn =>
    ch.rows_zero n _ fun i hi q hq => hrows i (by omega) q hq
  rcases alt with low | ⟨r, hr, hrc, low, anchor, nz⟩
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
    obtain ⟨value, skew, k, k1, kd, kdvd, hkH, per, least, long, blank1, blank2⟩ :=
      whole_layer cyclicSeparation _ anchor nz
    have axes : ∀ j, S'.X 0 j = 0 ∧ S'.X j 0 = 0 := fun j =>
      ⟨S'.X_row j, by rw [S'.X_skew, S'.X_row, neg_zero]⟩
    have pairs : ∀ s, 0 < s → s ≤ r → S'.Pairs s := fun s s0 sr => by
      rcases lt_or_eq_of_le sr with c | rfl
      · exact S'.pairs_below r low s s0 c hrc
      · exact S'.pairs_top s hr hrc low anchor
    refine ⟨r, hr, hrc, low, nz, value, skew, axes, pairs, ?_⟩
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
    refine ⟨k, k1, kd, kdvd, by rw [← e2]; exact Int.natCast_dvd_natCast.1 hkH', per, least, long',
      blank1, blank2, fun i hi => supp.1 i (by rwa [oppL]), fun s hs => supp.2 s (by rwa [hg]), ?_⟩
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
    obtain ⟨j₀, j1, jk, jne⟩ : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ L.strip.F ((-(j : ℤ) : ℤ) : ZMod d) ≠ 0
      := by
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

end SkewExistenceAyb.SmallRes
