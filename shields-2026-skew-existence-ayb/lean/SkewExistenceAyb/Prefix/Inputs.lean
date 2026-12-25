/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Post
import SkewExistenceAyb.Coefficient.Opening

/-!
# Genuine words used in the principal prefix

Constructions behind `lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex`: the input of
a word after a single differing position, the word after a switch, padding to a common span, and
the ratio test of `lem:first-coefficient`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {a n s : ℕ}

/-! ## Genuine words -/

/-- **The input after a switch.**  Let `F` and `G` have the same inputs below `a`, the same words
up to the cut `n` of `G` except possibly at `a`, and let `D` carry the letters of `F` after `a`
    through `n`.  Then
`U_G = U_F + (U_G[a] - U_F[a]) z^a U_D` through `n`. -/
theorem uA_after_switch {F G D : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hD : IsConnectedSkew D) (ha : 1 ≤ a) (han : a ≤ n) (cut : IsCut G n)
    (nF : n < span F) (hDs : n - a < span D)
    (same : ∀ k ≤ n, k ≠ a → wordX G k = wordX F k ∧ wordY G k = wordY F k)
    (post : ∀ k, 1 ≤ k → k ≤ n - a → wordX D k = wordX F (a + k) ∧ wordY D k = wordY F (a + k))
    (below : ∀ k < a, uA hG k = uA hF k) :
    ∀ k ≤ n, uA hG k = uA hF k + if a ≤ k then (uA hG a - uA hF a) * uA hD (k - a) else 0 := by
  obtain ⟨Q, hQ, hQs, hQw, hQu⟩ := exists_prefix hG cut
  have hcn := cut.1
  set κ := uA hG a - uA hF a with hκ
  set w : ℕ → HField := fun k =>
    if k ≤ n then uA hF k + (if a ≤ k then κ * uA hD (k - a) else 0) else 0 with hw
  have input : IsInput Q w := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · rw [hw]; dsimp only
      split_ifs with h1 h2
      swap
      · rcases Nat.lt_or_ge k a with q | q
        swap
        · exact absurd q h2
        rw [add_zero]
        refine (isInput_uA hF).support k fun c => hk ?_
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range] at c ⊢
        exact ⟨by omega, by rw [(hQw k h1).2, (same k h1 (by omega)).2]; exact c.2⟩
      swap
      · rfl
      have nG : k ∉ boundaryY G := fun c => hk (by
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range] at c ⊢
        exact ⟨by omega, by rw [(hQw k h1).2]; exact c.2⟩)
      have yG : wordY G k ≠ 1 := fun c => nG (by
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, c⟩)
      rcases h2.eq_or_lt with rfl | h2'
      · rw [Nat.sub_self, uA_zero, mul_one, hκ, add_sub_cancel]
        exact (isInput_uA hG).support _ nG
      have yF : wordY F k ≠ 1 := (same k h1 (by omega)).2 ▸ yG
      rw [(isInput_uA hF).support k (fun c => yF (Finset.mem_filter.mp c).2), zero_add,
        (isInput_uA hD).support (k - a) (fun c => yF ?_), mul_zero]
      have := (post (k - a) (by omega) (by omega)).2
      rw [show a + (k - a) = k by omega] at this
      rw [← this]; exact (Finset.mem_filter.mp c).2
    · rw [hw]; dsimp only
      rw [ite_eq_left (Nat.zero_le _), uA_zero, ite_eq_right (by omega), add_zero]
    · simp only [boundaryX, Finset.mem_filter, Finset.mem_range] at hk
      have kn : k ≤ n := by omega
      have xG : wordX G k = 1 := by rw [← (hQw k kn).1]; exact hk.2
      have memG : k ∈ boundaryX G := by
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, xG⟩
      have tG : heat (uA hG) k = 0 := (isInput_uA hG).test k memG (by omega)
      have split : heat w k = heat (uA hF) k + if a ≤ k then κ * heat (uA hD) (k - a) else 0 := by
        have e1 : heat w k = heat (uA hF) k
            + ∑ j ∈ Finset.range (k + 1), hK (k - j) * (if a ≤ j then κ * uA hD (j - a) else 0)
                := by
          unfold heat
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          rw [hw]; dsimp only
          rw [ite_eq_left (by omega), mul_add]
        rw [e1]
        congr 1
        split_ifs with q
        swap
        · exact Finset.sum_eq_zero fun j hj => by
            have := Finset.mem_range.mp hj
            rw [ite_eq_right (by omega), mul_zero]
        rw [show k + 1 = a + (k - a + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero,
          zero_add, heat, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,
            show k - (a + j) = k - a - j by omega]
          ring
        · intro j hj
          have := Finset.mem_range.mp hj
          rw [ite_eq_right (by omega), mul_zero]
      rw [split]
      rcases lt_trichotomy k a with q | rfl | q
      · rw [ite_eq_right (by omega), add_zero]
        refine (isInput_uA hF).test k ?_ (by omega)
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rw [← (same k kn (by omega)).1]; exact xG⟩
      · rw [ite_eq_left le_rfl, Nat.sub_self]
        have h0 : heat (uA hD) 0 = 1 := by
          rw [heat, Finset.sum_range_one, uA_zero, Nat.sub_zero,
            show hK 0 = 1 by rw [hK, hPos_zero, map_one], one_mul]
        have diff : heat (uA hG) k = heat (uA hF) k + κ := by
          unfold heat
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
            show hK 0 = 1 by rw [hK, hPos_zero, map_one], one_mul, one_mul,
            Finset.sum_congr rfl fun j hj => by rw [below j (Finset.mem_range.mp hj)], hκ]
          ring
        rw [h0, mul_one, ← diff, tG]
      · have xF : wordX F k = 1 := by rw [← (same k kn (by omega)).1]; exact xG
        rw [(isInput_uA hF).test k (by
            simp only [boundaryX, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, xF⟩)
          (by omega), ite_eq_left (by omega), zero_add]
        have mD : k - a ∈ boundaryX D := by
          simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [(post (k - a) (by omega) (by omega)).1, show a + (k - a) = k by omega]
          exact xF
        have : heat (uA hD) (k - a) = 0 := (isInput_uA hD).test _ mD (by omega)
        rw [this, mul_zero]
  intro k hk
  have := congrFun (eq_uA hQ input) k
  rw [← hQu k hk, ← this, hw]
  dsimp only
  rw [ite_eq_left hk]

/-- A word of span `m ≥ 1` with no interior letter. -/
theorem exists_flat {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Diagram, IsConnectedSkew C ∧ span C = m := by
  set X' : ℕ → ℤ := fun k => if k = m then 1 else 0 with hX
  set Y' : ℕ → ℤ := fun k => if k = 0 then 1 else 0 with hY
  have hh : ∀ k < m, wordHeight X' Y' k = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [wordHeight, Finset.sum_range_one, hX, hY]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
    | succ k ih =>
      intro hk
      rw [wordHeight_succ, ih (by omega), hX, hY]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, add_zero]
  have word : ClosedWord m X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · rw [hX, hY]; dsimp only
      exact ⟨ite_eq_left rfl, ite_eq_right (by omega)⟩
    · rw [hX, hY]; dsimp only
      exact ⟨ite_eq_right (by omega), ite_eq_left rfl⟩
    · rw [hX, hY]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    · rw [hh k hk]; exact one_pos
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [wordHeight_succ, hh j (by omega), hX, hY]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      rfl
  obtain ⟨C, hC, hs, -⟩ := exists_connectedSkew_of_closedWord word
  exact ⟨C, hC, hs⟩

/-- Padding a word to a longer span keeps the input below the old span. -/
theorem exists_pad {A : Diagram} (hA : IsConnectedSkew A) {L : ℕ} (hL : span A < L) :
    ∃ (J : Diagram) (hJ : IsConnectedSkew J), span J = L ∧ ∀ i < span A, uA hJ i = uA hA i := by
  obtain ⟨C, hC, hCs⟩ := exists_flat (m := L - span A) (by omega)
  have pos := SkewRestorationClock.Words.span_pos hA
  obtain ⟨J, hJ⟩ := exists_join hA hC (l := span A) pos rfl hCs
  exact ⟨J, hJ.connected, by rw [hJ.span_eq]; omega, fun i hi =>
    hJ.uA_low hA hC rfl hCs hi⟩

/-- **Two first differences in ratio `q` force `q = 1`** (`lem:first-coefficient`). -/
theorem coeff_of_ratio {A B A' B' : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B')
    (sA : s < span A) (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t) {x : HField}
    {q : ℕ} (hq : 2 ≤ q) (e : uA hB s - uA hA s = x) (e' : uA hB' s - uA hA' s = q * x) :
    x = 0 := by
  by_contra hx
  have first : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      s < span A → s < span B → (∀ t < s, uA hA t = uA hB t) → uA hB s - uA hA s ≠ 0 →
        Coefficient.GaussUnit (uA hB s - uA hA s) := by
    intro A B hA hB sA sB low ne
    set L := span A + span B with hL
    have pA := SkewRestorationClock.Words.span_pos hA
    have pB := SkewRestorationClock.Words.span_pos hB
    obtain ⟨J, hJ, Js, Ju⟩ := exists_pad hA (L := L) (by omega)
    obtain ⟨K, hK', Ks, Ku⟩ := exists_pad hB (L := L) (by omega)
    have ds : uA hK' s - uA hJ s = uA hB s - uA hA s := by rw [Ju s sA, Ku s sB]
    have nt : ¬ IsTranslate J K := by
      intro t
      have w : uA hJ = uA hK' := uA_congr hJ hK' (Js.trans Ks.symm) fun k hk =>
        words_of_isTranslate hJ t hk
      rw [w, sub_self] at ds
      exact ne ds.symm
    obtain ⟨l, -, -, -, -, lu, -, gu⟩ := Coefficient.first_coefficient hJ hK' Js Ks nt
    have ls : l = s := by
      rcases lt_trichotomy l s with q | q | q
      · exact absurd (by rw [Ju l (by omega), Ku l (by omega), low l q, sub_self]) gu.ne_zero
      · exact q
      · rw [lu s q, sub_self] at ds
        exact absurd ds.symm ne
    rw [ls, ds] at gu
    exact gu
  have g1 := first hA hB sA sB low (e ▸ hx)
  have g2 := first hA' hB' sA' sB' low' (e' ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hx)
  rw [e] at g1
  rw [e'] at g2
  rcases Coefficient.GaussUnit.ratio_eq_one_or g1 g2 (q : ℚ) (by rw [map_natCast]) with r | r
  · have : q = 1 := by exact_mod_cast r
    omega
  · have : (0 : ℚ) ≤ q := Nat.cast_nonneg q
    rw [r] at this
    linarith

theorem dS_inv_zero {f : PowerSeries HField} (hf : PowerSeries.constantCoeff f ≠ 0)
    (ℓ : ℕ+) (h : dS ℓ f = 0) : dS ℓ f⁻¹ = 0 := by
  have one : dS ℓ (1 : PowerSeries HField) = 0 := by
    ext n
    rw [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs
    · exact dh_one ℓ
    · exact dh_zero ℓ
  have e := congrArg (dS ℓ) (PowerSeries.mul_inv_cancel f hf)
  rw [dS_mul, h, zero_mul, zero_add, one] at e
  exact (mul_eq_zero.mp e).resolve_left fun c => hf (by rw [c, map_zero])

theorem dS_uS_zero {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) (h : span A ≤ ℓ) :
    dS ℓ (uS hA) = 0 := by
  ext n
  rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, dh_uA hA h, map_zero]

/-- The word after the position `a`, closed after the cut `a + n`. -/
theorem exists_post {F : Diagram} (hF : IsConnectedSkew F) (cut : heightB F a = 1)
    (cut' : heightB F (a + n) = 1) (lt : a + n < span F) :
    ∃ (D : Diagram) (_ : IsConnectedSkew D), span D = n + 1 ∧
      ∀ k, 1 ≤ k → k ≤ n → wordX D k = wordX F (a + k) ∧ wordY D k = wordY F (a + k) := by
  have hcw := closedWord_wordX_wordY hF
  set X' : ℕ → ℤ := fun k => if k = 0 then 0 else if k ≤ n then wordX F (a + k) else 1 with hX
  set Y' : ℕ → ℤ := fun k => if k = 0 then 1 else if k ≤ n then wordY F (a + k) else 0 with hY
  have hh : ∀ k ≤ n, wordHeight X' Y' k = wordHeight (wordX F) (wordY F) (a + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, show wordHeight (wordX F) (wordY F) a = 1 from cut, wordHeight,
        Finset.sum_range_one, hX, hY]
      rfl
    | succ k ih =>
      intro hk
      rw [show a + (k + 1) = a + k + 1 by omega, wordHeight_succ, wordHeight_succ, ih (by omega),
        hX, hY]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hk,
        ite_eq_left hk]
      rfl
  have word : ClosedWord (n + 1) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · rw [hX, hY]; exact ⟨rfl, rfl⟩
    · rw [hX, hY]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact ⟨rfl, rfl⟩
    · have hk : k ≤ n := by omega
      rw [hX, hY]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left hk, ite_eq_right (by omega), ite_eq_left hk]
      exact hcw.binary (a + k) (by omega) (by omega)
    · rw [hh k (by omega)]
      exact hcw.height_pos _ (by omega)
    · rw [wordHeight_succ, hh n le_rfl, show wordHeight (wordX F) (wordY F) (a + n) = 1 from cut',
        hX, hY]
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
  obtain ⟨D, hD, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  refine ⟨D, hD, hs, fun k h1 h2 => ?_⟩
  have := hw k (by omega)
  rw [hX, hY] at this
  dsimp only at this
  rwa [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by omega), ite_eq_left h2] at this

end SkewExistenceAyb
