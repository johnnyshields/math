/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastChart
import SkewRibbonPeriod.Aligned.Lift.Lists

/-!
# The calibrated overlap and pin words from a word package

A word package consists of two bit lists `SX`, `SY`, an extended diagram `V` whose words are those
lists with one more row `sx` and one more column `tx`, the first window of the mate carrying `SX`
and `SY` with the extra column `tx`, its last window carrying `SX` with the extra row `sx` and
`SY`, and every interior pin carrying `SX` and `SY`.  Then `V` is a calibrated overlap and every
interior pin is the word of `V` with the slot pair deleted.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The pin words of the mate against an overlap `U` and slots `x`, `y`, in the deleted form: the
word of every interior pin is the word of `U` with the slot pair deleted. -/
def PinWordsRight (H U : Diagram) (M p w : ℕ) (x y : ℤ) : Prop :=
  ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
    Xw H (j * p + c) = Xw U c - (if c = x then 1 else 0) ∧
      Yw H (j * p + c) = Yw U c - (if c = y then 1 else 0)


/-- **The calibrated overlap and the pin words of a word package.** -/
theorem chart_words_of_package_right {H V : Diagram} {M p w sx tx : ℕ} {SX SY : Finset ℤ}
    (hV : IsConnectedSkew V) (hVs : span V = w) (hsx0 : 0 < sx) (hsxw : sx ≤ w) (htxw : tx < w)
    (hsxn : (sx : ℤ) ∉ SX) (htxn : (tx : ℤ) ∉ SY)
    (hVw : ∀ k : ℕ, k ≤ w →
      Xw V (k : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw V (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH2 : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0))
    (hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) :
    (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = w ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧
      y < w ∧ OrdinaryCapCalibratedWords H U M p w x y) ∧
    (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = w →
      OrdinaryCapCalibratedWords H U M p w x y → PinWordsRight H U M p w x y) := by
  classical
  have hcal : OrdinaryCapCalibratedWords H V M p w (sx : ℤ) (tx : ℤ) := by
    constructor
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ w := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH1 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      rw [a1, b1, a2, b2]
      refine ⟨?_, rfl⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SX) k sx (fun h => by subst h; exact hsxn)
      simp only [Nat.cast_inj]
      exact this.symm
    · intro k hk0 hkw
      lift k to ℕ using hk0
      have hk : k ≤ w := by exact_mod_cast hkw
      obtain ⟨a1, a2⟩ := hH2 k hk
      obtain ⟨b1, b2⟩ := hVw k hk
      have e : (M : ℤ) * (p : ℤ) + (k : ℤ) = ((M * p + k : ℕ) : ℤ) := by push_cast; ring
      rw [e, a1, a2, b1, b2]
      refine ⟨rfl, ?_⟩
      have := ite_or_sub_single ((k : ℤ) ∈ SY) k tx (fun h => by subst h; exact htxn)
      simp only [Nat.cast_inj]
      exact this.symm
  have hrightV : ∀ j : ℤ, 0 < j → j < M → ∀ c : ℤ, 0 ≤ c → c ≤ w →
      Xw H (j * p + c) = Xw V c - (if c = (sx : ℤ) then 1 else 0) ∧
        Yw H (j * p + c) = Yw V c - (if c = (tx : ℤ) then 1 else 0) := by
    intro j hj hjM c hc0 hcw
    lift j to ℕ using hj.le
    lift c to ℕ using hc0
    have hj0 : 0 < j := by exact_mod_cast hj
    have hjM' : j < M := by exact_mod_cast hjM
    have hc' : c ≤ w := by exact_mod_cast hcw
    obtain ⟨a1, a2⟩ := hH3 j hj0 hjM' c hc'
    obtain ⟨b1, b2⟩ := hVw c hc'
    have e : (j : ℤ) * (p : ℤ) + (c : ℤ) = ((j * p + c : ℕ) : ℤ) := by push_cast; ring
    rw [e, a1, a2, b1, b2]
    refine ⟨?_, ?_⟩
    · have := ite_or_sub_single ((c : ℤ) ∈ SX) c sx (fun h => by subst h; exact hsxn)
      simp only [Nat.cast_inj]
      exact this.symm
    · have := ite_or_sub_single ((c : ℤ) ∈ SY) c tx (fun h => by subst h; exact htxn)
      simp only [Nat.cast_inj]
      exact this.symm
  refine ⟨⟨V, (sx : ℤ), (tx : ℤ), hV, hVs, by exact_mod_cast hsx0, by exact_mod_cast hsxw,
    by positivity, by exact_mod_cast htxw, hcal⟩, ?_⟩
  intro U x y hU hUs hcalU
  let a : Fin (w + 1) := ⟨sx, by omega⟩
  let b : Fin (w + 1) := ⟨w - tx, by omega⟩
  have hb : (w : ℤ) - (b.val : ℤ) = (tx : ℤ) := by
    change (w : ℤ) - ((w - tx : ℕ) : ℤ) = _
    rw [Nat.cast_sub htxw.le]; ring
  have h' : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H k = Xw V k - (if k = (a.val : ℤ) then 1 else 0) ∧ Yw H k = Yw V k :=
    fun k hk0 hkw => hcal.1 k hk0 hkw
  have h'' : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw H ((M : ℤ) * p + k) = Xw V k ∧
      Yw H ((M : ℤ) * p + k) = Yw V k - (if k = (w : ℤ) - b.val then 1 else 0) := by
    intro k hk0 hkw
    rw [hb]
    exact hcal.2 k hk0 hkw
  obtain ⟨hXY, hx, hy⟩ := calibration_unique hcalU h' h''
  rw [hb] at hy
  have hx' : x = (sx : ℤ) := hx
  intro j hj hjM c hc0 hcw
  obtain ⟨u1, u2⟩ := hXY c hc0 hcw
  obtain ⟨r1, r2⟩ := hrightV j hj hjM c hc0 hcw
  rw [hx', hy, u1, u2]
  exact ⟨r1, r2⟩

/-- **The calibrated overlap and the pin words of a word package.** -/
theorem chart_words_of_package {H V : Diagram} {M p w sx tx : ℕ} {SX SY : Finset ℤ}
    (hV : IsConnectedSkew V) (hVs : span V = w) (hsx0 : 0 < sx) (hsxw : sx ≤ w) (htxw : tx < w)
    (hsxn : (sx : ℤ) ∉ SX) (htxn : (tx : ℤ) ∉ SY)
    (hVw : ∀ k : ℕ, k ≤ w →
      Xw V (k : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw V (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH2 : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0))
    (hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) :
    (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = w ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧
      y < w ∧ OrdinaryCapCalibratedWords H U M p w x y) ∧
    (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = w →
      OrdinaryCapCalibratedWords H U M p w x y → OrdinaryPinWords H U M p w x y) := by
  obtain ⟨h1, h2⟩ := chart_words_of_package_right hV hVs hsx0 hsxw htxw hsxn htxn hVw hH1 hH2 hH3
  exact ⟨h1, fun U x y hU hUs hc j hj hjM c hc0 hcw =>
    Or.inr (h2 U x y hU hUs hc j hj hjM c hc0 hcw)⟩

/-- The height of a diagram at `-1` is zero. -/
theorem hwd_at_neg_one (D : Diagram) : hwd D (-1) = 0 := by
  unfold hwd
  simp

/-- The height recursion, started at `-1`. -/
theorem hwd_step_from_neg_one (D : Diagram) (k : ℤ) (hk : -1 ≤ k) :
    hwd D (k + 1) = hwd D k + (Yw D (k + 1) - Xw D (k + 1)) := by
  rcases hk.eq_or_lt with h | h
  · rw [← h]
    have e : (-1 : ℤ) + 1 = 0 := by norm_num
    rw [e, hwd_zero, hwd_at_neg_one, Yw_zero, Xw_zero]
    norm_num
  · exact hwd_succ D (by omega)

/-- **The height of a window is the height of its two bit lists, up to the height before it.** -/
theorem hwd_eq_height_add {D : Diagram} {q K : ℕ} {X Y : Finset ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y)
    (hXw : ∀ k : ℕ, k ≤ K → Xw D ((q + k : ℕ) : ℤ) = if (k : ℤ) ∈ X then 1 else 0)
    (hYw : ∀ k : ℕ, k ≤ K → Yw D ((q + k : ℕ) : ℤ) = if (k : ℤ) ∈ Y then 1 else 0) :
    ∀ j : ℕ, j ≤ K → hwd D ((q + j : ℕ) : ℤ) =
      SkewRibbonPeriod.height X Y (j : ℤ) + hwd D ((q : ℤ) - 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := hwd_step_from_neg_one D ((q : ℤ) - 1) (by omega)
    have h2 := SkewRibbonPeriod.height_step X Y 0
    have h3 : SkewRibbonPeriod.height X Y (-1) = 0 := by
      unfold SkewRibbonPeriod.height
      have a1 : Y.filter (· ≤ (-1 : ℤ)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx => by have := hY x hx; omega
      have a2 : X.filter (· ≤ (-1 : ℤ)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx => by have := hX x hx; omega
      rw [a1, a2]
      simp
    have e : (q : ℤ) - 1 + 1 = ((q + 0 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h1
    have hx := hXw 0 (by omega)
    have hy := hYw 0 (by omega)
    unfold SkewRibbonPeriod.indicator at h2
    rw [hx, hy] at h1
    push_cast at h1 h2 ⊢
    rw [h3] at h2
    omega
  | succ j ih =>
    intro hj
    have h1 := hwd_step_from_neg_one D (((q + j : ℕ) : ℤ)) (by omega)
    have h2 := SkewRibbonPeriod.height_step X Y ((j + 1 : ℕ) : ℤ)
    have e : ((q + j : ℕ) : ℤ) + 1 = ((q + (j + 1) : ℕ) : ℤ) := by push_cast; ring
    have e' : (((j + 1 : ℕ) : ℤ)) - 1 = (j : ℤ) := by push_cast; ring
    rw [e] at h1
    rw [e'] at h2
    have hx := hXw (j + 1) hj
    have hy := hYw (j + 1) hj
    unfold SkewRibbonPeriod.indicator at h2
    have ih' := ih (by omega)
    rw [hx, hy] at h1
    rw [h1, ih']
    push_cast at h2 ⊢
    omega

/-- Inserting a position into a bit list is the disjunction with equality to it. -/
theorem ite_insert_eq (S : Finset ℤ) (a k : ℕ) :
    (if ((k : ℤ) ∈ S ∨ k = a) then (1 : ℤ) else 0) =
      if (k : ℤ) ∈ insert (a : ℤ) S then 1 else 0 := by
  simp only [Finset.mem_insert, Nat.cast_inj, or_comm]

/-- **Two bit lists with positive height below `w` and equal sizes are the words of a connected
diagram of span `w`.** -/
theorem exists_word_diagram {X Y : Finset ℤ} {n w : ℕ} (hX : X.card = n + 1)
    (hY : Y.card = n + 1) (hY0 : 0 ∈ Y) (hYnn : ∀ y ∈ Y, 0 ≤ y) (hYlt : ∀ y ∈ Y, y < w)
    (hXpos : ∀ x ∈ X, 0 < x) (hw : (w : ℤ) ∈ X) (hXle : ∀ x ∈ X, x ≤ w)
    (hh : ∀ j : ℤ, 0 ≤ j → j < w → 0 < SkewRibbonPeriod.height X Y j) :
    ∃ V : Diagram, IsConnectedSkew V ∧ span V = w ∧ ∀ k : ℕ, k ≤ w →
      Xw V (k : ℤ) = (if (k : ℤ) ∈ X then 1 else 0) ∧
        Yw V (k : ℤ) = (if (k : ℤ) ∈ Y then 1 else 0) := by
  classical
  obtain ⟨P, hPX, hPY, hP0⟩ := SkewRibbonPeriod.exists_profile_of_height (n := n) hX hY hY0 hYnn
    hXpos (R := (w : ℤ)) hw hXle hh
  have hV : IsConnectedSkew P.cells := Profile.isConnectedSkew_cells P
  have hVs : span P.cells = w := by
    have := Profile.span_cells P
    rw [hP0] at this
    exact_mod_cast this
  have hbX : SkewRibbonPeriod.betaX P.cells = X := by
    rw [SkewRibbonPeriod.betaX_cells, hPX]
  have hbY : SkewRibbonPeriod.betaY P.cells = Y := by
    rw [SkewRibbonPeriod.betaY_cells, hPY]
  refine ⟨P.cells, hV, hVs, fun k hk => ⟨?_, ?_⟩⟩
  · refine word_ite (Xw_bit hV (by positivity) (by rw [hVs]; exact_mod_cast hk)) ?_
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.cast_zero, Xw_zero]
      constructor
      · intro h; exact absurd h (by norm_num)
      · intro h; have := hXpos _ h; simp at this
    · have hmem := SkewRibbonPeriod.mem_betaX_iff_Xw hV (k : ℤ)
      rw [hbX] at hmem
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hkw : (k : ℤ) ≤ (span P.cells : ℤ) := by rw [hVs]; exact_mod_cast hk
      exact ⟨fun h => hmem.mpr ⟨hk1, hkw, h⟩, fun h => (hmem.mp h).2.2⟩
  · refine word_ite (Yw_bit hV (by positivity) (by rw [hVs]; exact_mod_cast hk)) ?_
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.cast_zero, Yw_zero]
      exact ⟨fun _ => hY0, fun _ => rfl⟩
    · by_cases hkw : k = w
      · subst hkw
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
        have h1 : Yw P.cells (span P.cells : ℤ) = 0 :=
          Yw_span (by rw [hVs]; exact_mod_cast hk1)
        rw [hVs] at h1
        rw [h1]
        constructor
        · intro h; exact absurd h (by norm_num)
        · intro h; have := hYlt _ h; omega
      · have hmem := SkewRibbonPeriod.mem_betaY_iff_Yw hV (k : ℤ)
        rw [hbY] at hmem
        have hk1 : (0 : ℤ) ≤ k := by positivity
        have hkw' : (k : ℤ) < (span P.cells : ℤ) := by
          rw [hVs]; exact_mod_cast (by omega : k < w)
        exact ⟨fun h => hmem.mpr ⟨hk1, hkw', h⟩, fun h => (hmem.mp h).2.2⟩

/-- **The calibrated overlap and the pin words from the bit lists of the windows.**  The first
window carries `SX` and `SY` with the extra column `tx`, the last window `SX` with the extra row
`sx` and `SY`, and every interior pin `SX` and `SY`.  With `tx < sx`, the lists with both extras
have positive height below `w` and are the words of a connected diagram of span `w`. -/
theorem chart_words_of_lists_right {H : Diagram} {M p w sx tx : ℕ} {SX SY : Finset ℤ}
    (hH : IsConnectedSkew H) (hspan : span H = M * p + w) (hw0 : 0 < w)
    (hSX : ∀ x ∈ SX, 0 ≤ x ∧ x ≤ w) (hSY : ∀ y ∈ SY, 0 ≤ y ∧ y ≤ w)
    (hcard : SX.card = SY.card) (hsx0 : 0 < sx) (hsxw : sx ≤ w) (htx : tx < sx)
    (hsxn : (sx : ℤ) ∉ SX) (htxn : (tx : ℤ) ∉ SY)
    (hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH2 : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0))
    (hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) :
    (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = w ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧
      y < w ∧ OrdinaryCapCalibratedWords H U M p w x y) ∧
    (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = w →
      OrdinaryCapCalibratedWords H U M p w x y → PinWordsRight H U M p w x y) := by
  classical
  have hspZ : (span H : ℤ) = ((M * p + w : ℕ) : ℤ) := by rw [hspan]
  -- the ends of the lists
  have h0X : (0 : ℤ) ∉ SX := by
    have := (hH1 0 (by omega)).1
    rw [Nat.cast_zero, Xw_zero] at this
    by_contra h
    rw [ite_eq_left h] at this
    exact absurd this (by norm_num)
  have h0Y : (0 : ℤ) ∈ SY ∨ tx = 0 := by
    have := (hH1 0 (by omega)).2
    rw [Nat.cast_zero, Yw_zero] at this
    by_contra h
    have h' := not_or.mp h
    rw [ite_eq_right (by rintro (h1 | h2); exacts [h'.1 h1, h'.2 h2.symm])] at this
    exact absurd this (by norm_num)
  have hwY : (w : ℤ) ∉ SY := by
    have := (hH2 w le_rfl).2
    rw [← hspZ, Yw_span (by omega)] at this
    by_contra h
    rw [ite_eq_left h] at this
    exact absurd this (by norm_num)
  have hwX : (w : ℤ) ∈ SX ∨ w = sx := by
    have := (hH2 w le_rfl).1
    rw [← hspZ, Xw_span (by omega)] at this
    by_contra h
    rw [ite_eq_right h] at this
    exact absurd this (by norm_num)
  -- the two extended lists
  set XV : Finset ℤ := insert (sx : ℤ) SX with hXV
  set YV : Finset ℤ := insert (tx : ℤ) SY with hYV
  have cX : XV.card = SX.card + 1 := Finset.card_insert_of_notMem hsxn
  have cY : YV.card = SY.card + 1 := Finset.card_insert_of_notMem htxn
  -- heights of the first window
  have hfirst := hwd_eq_height_add (D := H) (q := 0) (K := w) (X := SX) (Y := YV)
    (fun x hx => (hSX x hx).1)
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; positivity
      · exact (hSY y h).1)
    (fun k hk => by simpa using (hH1 k hk).1)
    (fun k hk => by
      have e : ((0 + k : ℕ) : ℤ) = (k : ℤ) := by simp
      rw [e, (hH1 k hk).2]
      exact ite_insert_eq SY tx k)
  -- heights of the last window
  have hlast := hwd_eq_height_add (D := H) (q := M * p) (K := w) (X := XV) (Y := SY)
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; positivity
      · exact (hSX x h).1)
    (fun y hy => (hSY y hy).1)
    (fun k hk => by
      rw [(hH2 k hk).1]
      exact ite_insert_eq SX sx k)
    (fun k hk => (hH2 k hk).2)
  -- the height before the last window is one
  have hc : hwd H (((M * p : ℕ) : ℤ) - 1) = 1 := by
    have h1 := hlast w le_rfl
    rw [← hspZ, hwd_span hH] at h1
    have e1 : (YV.filter (· ≤ (w : ℤ))) = YV := Finset.filter_true_of_mem (fun y hy => by
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact_mod_cast (by omega : tx ≤ w)
      · exact (hSY y h).2)
    have e2 : (SY.filter (· ≤ (w : ℤ))) = SY := Finset.filter_true_of_mem (fun y hy =>
      (hSY y hy).2)
    have e3 : (XV.filter (· ≤ (w : ℤ))) = XV := Finset.filter_true_of_mem (fun x hx => by
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact_mod_cast hsxw
      · exact (hSX x h).2)
    unfold SkewRibbonPeriod.height at h1
    rw [e2, e3, cX] at h1
    have : (SX.card : ℤ) = SY.card := by exact_mod_cast hcard
    push_cast at h1 ⊢
    omega
  -- positive height below `w`
  have hh : ∀ j : ℤ, 0 ≤ j → j < w → 0 < SkewRibbonPeriod.height XV YV j := by
    intro j hj0 hjw
    lift j to ℕ using hj0
    have hjw' : j < w := by exact_mod_cast hjw
    by_cases hjs : j < sx
    · have e := height_row_insert SX YV hsxn (j : ℤ)
      rw [hXV, e, ite_eq_right (by exact_mod_cast (by omega : ¬ sx ≤ j))]
      have h1 := hfirst j hjw'.le
      simp only [Nat.zero_add, Nat.cast_zero, zero_sub, hwd_at_neg_one, add_zero] at h1
      have h2 := hwd_pos hH (k := (j : ℤ)) (by positivity) (by
        rw [hspZ]; exact_mod_cast (by omega : j < M * p + w))
      omega
    · have e := height_col_insert XV SY htxn (j : ℤ)
      rw [hYV, e, ite_eq_left (by exact_mod_cast (by omega : tx ≤ j))]
      have h1 := hlast j hjw'.le
      have h2 := hwd_pos hH (k := ((M * p + j : ℕ) : ℤ)) (by positivity) (by
        rw [hspZ]; exact_mod_cast (by omega : M * p + j < M * p + w))
      rw [hc] at h1
      omega
  obtain ⟨V, hV, hVs, hVw⟩ := exists_word_diagram (n := SX.card) (w := w) (X := XV) (Y := YV)
    cX (by rw [cY, hcard]) (by
      rcases h0Y with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [hYV, h]; simp)
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; positivity
      · exact (hSY y h).1)
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact_mod_cast (by omega : tx < w)
      · have := (hSY y h).2
        have hne : y ≠ w := fun e => hwY (e ▸ h)
        omega)
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact_mod_cast hsx0
      · have := (hSX x h).1
        have hne : x ≠ 0 := fun e => h0X (e ▸ h)
        omega)
    (by
      rcases hwX with h | h
      · exact Finset.mem_insert_of_mem h
      · rw [hXV, h]; simp)
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact_mod_cast hsxw
      · exact (hSX x h).2)
    hh
  refine chart_words_of_package_right (M := M) (p := p) (SX := SX) (SY := SY) (sx := sx) (tx := tx)
    hV hVs hsx0 hsxw (by omega) hsxn htxn (fun k hk => ?_) hH1 hH2 hH3
  obtain ⟨a, b⟩ := hVw k hk
  rw [a, b, ← ite_insert_eq SX sx k, ← ite_insert_eq SY tx k]
  exact ⟨rfl, rfl⟩

/-- **The calibrated overlap and the pin words from the bit lists of the windows.** -/
theorem chart_words_of_lists {H : Diagram} {M p w sx tx : ℕ} {SX SY : Finset ℤ}
    (hH : IsConnectedSkew H) (hspan : span H = M * p + w) (hw0 : 0 < w)
    (hSX : ∀ x ∈ SX, 0 ≤ x ∧ x ≤ w) (hSY : ∀ y ∈ SY, 0 ≤ y ∧ y ≤ w)
    (hcard : SX.card = SY.card) (hsx0 : 0 < sx) (hsxw : sx ≤ w) (htx : tx < sx)
    (hsxn : (sx : ℤ) ∉ SX) (htxn : (tx : ℤ) ∉ SY)
    (hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0))
    (hH2 : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0))
    (hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) :
    (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = w ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧
      y < w ∧ OrdinaryCapCalibratedWords H U M p w x y) ∧
    (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = w →
      OrdinaryCapCalibratedWords H U M p w x y → OrdinaryPinWords H U M p w x y) := by
  obtain ⟨h1, h2⟩ := chart_words_of_lists_right hH hspan hw0 hSX hSY hcard hsx0 hsxw htx hsxn htxn
    hH1 hH2 hH3
  exact ⟨h1, fun U x y hU hUs hc j hj hjM c hc0 hcw =>
    Or.inr (h2 U x y hU hUs hc j hj hjM c hc0 hcw)⟩

end SkewRestorationBash
