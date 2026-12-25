/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.EqualMonic
import SkewExistenceAyb.Forces.Facing
import SkewExistenceAyb.Forces.FirstCut
import SkewExistenceAyb.Boundary.Border
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Boundary.FirstCoefficient
import SkewExistenceAyb.Boundary.PairedInput

/-!
# The facing inputs, and the lag of two tied first wholes

For coequal words the paired input `∑ U_A[k] U_{A*}[m-k]` is common, so a direct agreement of
the inputs through a position gives the agreement of the turned inputs, and with cuts both ends
of the words agree: `Z = (P')^*`.

A first whole `[0, K]` of a mask is a word `D`, and row zero of its weak inverse is the turned
input of `D` over its monic.  So two tied wholes are coequal words, whose turned inputs first
differ below `K / 2`.  For `K ≤ 2z` this excludes the last case of `equal_monic_border`.

* `turned_inputs_of_direct`, `words_eq_of_inputs`, `facing_ends`.
* `whole_word`: the word of a first whole and row zero.
* `equal_monic_closed`: for `z ≤ K ≤ 2z` the rows agree or their entry at `K` vanishes.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {A B : Diagram}

/-! ### The facing inputs -/

/-- **The paired identity supplies the other orientation.**  Coequal words whose inputs agree
through `c` have turned inputs agreeing through `c`. -/
theorem turned_inputs_of_direct (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {c : ℕ} (hc : c ≤ span A)
    (direct : ∀ i ≤ c, uA hA i = uA hB i) :
    ∀ i ≤ c, uA (isConnectedSkew_rotate hA) i = uA (isConnectedSkew_rotate hB) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have e := paired_input hA hB h (m := i) (hi.trans hc)
    unfold pairedW at e
    rw [sum_range_succ', sum_range_succ', uA_zero, uA_zero, one_mul, one_mul,
      Nat.sub_zero] at e
    have rest : ∑ k ∈ range i, uA hA (k + 1) * uA (isConnectedSkew_rotate hA) (i - (k + 1))
        = ∑ k ∈ range i, uA hB (k + 1) * uA (isConnectedSkew_rotate hB) (i - (k + 1)) := by
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [direct (k + 1) (by omega), ih (i - (k + 1)) (by omega) (by omega)]
    rw [rest] at e
    exact add_left_cancel e

/-- **Words with a common cut and one input** agree through the cut. -/
theorem words_eq_of_inputs (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {c : ℕ}
    (cutA : IsCut A c) (cutB : IsCut B c) (inputs : ∀ i ≤ c, uA hA i = uA hB i) (k : ℕ)
    (hk : k ≤ c) : wordX B k = wordX A k ∧ wordY B k = wordY A k := by
  set S : Diagram → Finset (Fin (c + 1)) := fun D =>
    univ.filter fun x => x.val ∈ boundaryY D with hS
  set P : Diagram → Finset (Fin (c + 1)) := fun D =>
    univ.filter fun x => x.val ∈ boundaryX D with hP
  set v : Fin (c + 1) → HField := fun x => uA hA x.val with hv
  have facts : ∀ (D : Diagram) (hD : IsConnectedSkew D), IsCut D c →
      (∀ i ≤ c, uA hD i = uA hA i) →
      (S D).card = (P D).card + 1 ∧ v ∈ homog (S D) (P D) := by
    intro D hD cut same
    have cD := cut.1
    constructor
    · have e := heightB_eq_card hD cD.le
      rw [cut.2] at e
      have count : ∀ T : Finset ℕ,
          (univ.filter fun x : Fin (c + 1) => x.val ∈ T).card = (T.filter (· ≤ c)).card := by
        intro T
        refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun a _ b _ q => Fin.ext q)
          fun y hy => ?_
        · have := x.isLt
          exact mem_filter.2 ⟨(mem_filter.1 hx).2, by omega⟩
        · obtain ⟨yT, yc⟩ := mem_filter.1 hy
          exact ⟨⟨y, by omega⟩, mem_filter.2 ⟨mem_univ _, yT⟩, rfl⟩
      rw [hS, hP]
      change (univ.filter fun x : Fin (c + 1) => x.val ∈ boundaryY D).card
        = (univ.filter fun x : Fin (c + 1) => x.val ∈ boundaryX D).card + 1
      rw [count, count]
      omega
    · have vv : v = vec c (uS hD) := funext fun x => by
        rw [vec, uS, PowerSeries.coeff_mk, hv]
        exact (same x.val (Nat.lt_succ_iff.1 x.isLt)).symm
      rw [vv]
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
      · rw [uS, PowerSeries.coeff_mk]
        exact (isInput_uA hD).support _ fun c' => hx (mem_filter.2 ⟨mem_univ _, c'⟩)
      · rw [coeff_hS_mul_uS]
        refine vA_test hD (mem_filter.1 hp).2 ?_
        have := p.isLt
        omega
  obtain ⟨tA, hA'⟩ := facts A hA cutA (fun _ _ => rfl)
  obtain ⟨tB, hB'⟩ := facts B hB cutB (fun i hi => (inputs i hi).symm)
  have head : v 0 = 1 := by
    rw [hv]
    exact uA_zero hA
  obtain ⟨sS, sP⟩ := masks_eq_of_inputs tA tB hA' hB' head
  have kc : k < c + 1 := by omega
  have bit : ∀ (D : Diagram) (hD : IsConnectedSkew D), IsCut D c →
      (wordY D k = if (⟨k, kc⟩ : Fin (c + 1)) ∈ S D then 1 else 0) ∧
        (wordX D k = if (⟨k, kc⟩ : Fin (c + 1)) ∈ P D then 1 else 0) := by
    intro D hD cut
    have cD := cut.1
    have bin : (wordX D k = 0 ∨ wordX D k = 1) ∧ (wordY D k = 0 ∨ wordY D k = 1) := by
      have w := closedWord_wordX_wordY hD
      rcases Nat.eq_zero_or_pos k with z | z
      · rw [z, w.cap_zero.1, w.cap_zero.2]
        exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact w.binary k z (by omega)
    have mem : ∀ T : ℕ → ℤ, (T k = 0 ∨ T k = 1) →
        T k = if (⟨k, kc⟩ : Fin (c + 1)) ∈ univ.filter
          (fun x : Fin (c + 1) => x.val ∈ (range (span D + 1)).filter fun j => T j = 1)
        then 1 else 0 := by
      intro T b
      have iff : ((⟨k, kc⟩ : Fin (c + 1)) ∈ univ.filter
          (fun x : Fin (c + 1) => x.val ∈ (range (span D + 1)).filter fun j => T j = 1))
          ↔ T k = 1 := by
        rw [mem_filter, mem_filter, mem_range]
        exact ⟨fun q => q.2.2, fun q => ⟨mem_univ _, by change k < span D + 1; omega, q⟩⟩
      rcases b with b | b
      · rw [ite_eq_right (fun q => by rw [iff, b] at q; exact zero_ne_one q), b]
      · rw [ite_eq_left (iff.2 b), b]
    exact ⟨mem (wordY D) bin.2, mem (wordX D) bin.1⟩
  obtain ⟨yA, xA⟩ := bit A hA cutA
  obtain ⟨yB, xB⟩ := bit B hB cutB
  rw [xA, xB, yA, yB, sS, sP]
  exact ⟨rfl, rfl⟩

/-- **`Z = (P')^*` on coequal words**: a direct agreement of the inputs through `R` and cuts at
`R` of the turns give the same labels on the terminal windows. -/
theorem facing_ends (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {R : ℕ} (hR : R ≤ span A)
    (direct : ∀ i ≤ R, uA hA i = uA hB i) (cutA : IsCut (rotate A) R)
    (cutB : IsCut (rotate B) R) (k : ℕ) (hk : k ≤ R) :
    wordX B (span B - k) = wordX A (span A - k) ∧
      wordY B (span B - k) = wordY A (span A - k) := by
  have sp : span A = span B := (coequal_invariants hA hB h).1
  obtain ⟨x, y⟩ := words_eq_of_inputs (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB)
    cutA cutB (turned_inputs_of_direct hA hB h hR direct) k hk
  rw [wordX_rotate hA (by omega), wordX_rotate hB (by omega)] at x
  rw [wordY_rotate hA (by omega), wordY_rotate hB (by omega)] at y
  exact ⟨y, x⟩

/-! ### A first whole as a word -/

variable {n : ℕ}

/-- **The word of a first whole** `[0, K]` of a weak mask: a connected word of span `K` whose
monic is `1 / L_{0K}` and whose turned input gives row zero. -/
theorem whole_word (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) :
    ∃ (D : Diagram) (hD : IsConnectedSkew D), span D = K.val ∧
      W.inverse 0 K = (chi hD)⁻¹ ∧
      ∀ y ≤ K, W.inverse 0 y
        = uA (isConnectedSkew_rotate hD) (K.val - y.val) / chi hD := by
  obtain ⟨g, γ, g0, glow, _, χ0, col⟩ := first_column W h0 K first K0
  set χ := hK K.val + γ with hχ
  obtain ⟨V, j, jv, Vstop, VS, VP, KP⟩ := properMask_exists W h0 K first K0
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  set C := W.cut K stop with hC
  have hL := C.isPaddedInverse
  have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ K := fun s => mem_filter
  have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ K := fun p => mem_filter
  have eC : ∀ x z, x ≤ K → z ≤ K → C.inverse x z = W.inverse x z := fun x z hx hz =>
    W.inverse_cut K stop x z hx hz
  have KS : K ∉ W.S := by
    intro c
    have h4 : (W.S.filter (· ≤ K)).card = (W.P.filter (· ≤ K)).card := stop
    have before : (W.P.filter (· ≤ j)).card < (W.S.filter (· ≤ j)).card := by
      have jK : j < K := by
        rw [Fin.lt_def]
        omega
      refine lt_of_le_of_ne (W.weak j) fun c' => ?_
      have : W.stopFrom 0 ≤ j := min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, c'.symm⟩)
      exact not_le.2 jK (first ▸ this)
    have h2 := card_le_step W.P j K (by omega)
    have : W.S.filter (· ≤ K) = insert K (W.S.filter (· ≤ j)) := by
      ext x
      simp only [mem_filter, mem_insert, Fin.le_def, Fin.ext_iff, jv]
      constructor
      · rintro ⟨hx, le⟩
        rcases eq_or_lt_of_le le with e | e
        · exact Or.inl e
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (e | ⟨hx, le⟩)
        · have : x = K := Fin.ext e
          exact ⟨this ▸ c, e.le⟩
        · exact ⟨hx, by omega⟩
    rw [this, card_insert_of_notMem fun c' => by
      have : K.val ≤ j.val := (mem_filter.1 c').2
      omega] at h4
    omega
  have gval : ∀ x ≤ K, g x = χ * C.inverse x K := by
    intro x hx
    rw [eC x K hx le_rfl, col x hx, mul_div_cancel₀ _ χ0]
  have gS : ∀ x ≤ K, x ∉ W.S → g x = 0 := by
    intro x hx hS'
    rw [gval x hx, show C.inverse x K = 0 from by_contra fun c =>
      hS' ((CS x).1 (hL.support _ _ c).1).1, mul_zero]
  have KC : K ∈ C.P := (CP K).2 ⟨KP, le_rfl⟩
  -- the heat of `g` on the tests
  have gtest : ∀ p ∈ W.P, p ≤ K →
      ∑ s ∈ univ.filter (· ≤ K), heatSquare n p s * g s = if p = K then χ else 0 := by
    intro p pW pK
    have r := hL.right p ((CP p).2 ⟨pW, pK⟩) K KC
    rw [mul_apply] at r
    have e : ∑ s ∈ univ.filter (· ≤ K), heatSquare n p s * g s
        = χ * ∑ s, heatSquare n p s * C.inverse s K := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs with h
      · rw [gval s h]
        ring
      · rw [show C.inverse s K = 0 from by_contra fun c =>
          h ((CS s).1 (hL.support _ _ c).1).2, mul_zero, mul_zero]
    rw [e, r, mul_ite, mul_one, mul_zero]
  -- the word
  set m := K.val - 1 with hm
  have mK : m + 1 = K.val := by omega
  have Kn := K.isLt
  set SD : Finset (Fin (m + 1)) := window W.S 0 m with hSD
  set PD : Finset (Fin (m + 1)) := window W.P 0 m with hPD
  set v : Fin (m + 1) → HField := fun x => g ⟨x.val, by have := x.isLt; omega⟩ with hv
  have lift : ∀ (T : Finset (Fin (n + 1))) (x : Fin (m + 1)),
      x ∈ window T 0 m ↔ (⟨x.val, by have := x.isLt; omega⟩ : Fin (n + 1)) ∈ T := by
    intro T x
    rw [mem_window]
    refine ⟨fun ⟨y, yT, e⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
    · have : (⟨x.val, by have := x.isLt; omega⟩ : Fin (n + 1)) = y := Fin.ext (by
        change x.val = y.val
        omega)
      exact this ▸ yT
    · change x.val = 0 + x.val
      omega
  have cnt : ∀ T : Finset (Fin (n + 1)), (window T 0 m).card = (T.filter (· ≤ j)).card := by
    intro T
    refine card_bij (fun x _ => ⟨x.val, by have := x.isLt; omega⟩) (fun x hx => ?_)
      (fun a _ b _ e => Fin.ext (by simpa using congrArg Fin.val e)) fun y hy => ?_
    · have := x.isLt
      refine mem_filter.2 ⟨(lift T x).1 hx, ?_⟩
      rw [Fin.le_def]
      change x.val ≤ j.val
      omega
    · obtain ⟨yT, yj⟩ := mem_filter.1 hy
      have : y.val ≤ j.val := yj
      exact ⟨⟨y.val, by omega⟩, (lift T ⟨y.val, by omega⟩).2 yT, rfl⟩
  have total : SD.card = PD.card + 1 := by
    have h4 : (W.S.filter (· ≤ K)).card = (W.P.filter (· ≤ K)).card := stop
    have s : W.S.filter (· ≤ K) = W.S.filter (· ≤ j) := by
      refine filter_congr fun x hx => ?_
      have : x.val ≠ K.val := fun e => KS (Fin.ext e ▸ hx)
      simp only [Fin.le_def]
      omega
    have p : W.P.filter (· ≤ K) = insert K (W.P.filter (· ≤ j)) := by
      ext x
      simp only [mem_filter, mem_insert, Fin.le_def, Fin.ext_iff, jv]
      constructor
      · rintro ⟨hx, le⟩
        rcases eq_or_lt_of_le le with e | e
        · exact Or.inl e
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (e | ⟨hx, le⟩)
        · have : x = K := Fin.ext e
          exact ⟨this ▸ KP, e.le⟩
        · exact ⟨hx, by omega⟩
    rw [hSD, hPD, cnt, cnt, ← s, h4, p, card_insert_of_notMem]
    intro c'
    have : K.val ≤ j.val := (mem_filter.1 c').2
    omega
  have sumle : ∀ (f : Fin (n + 1) → HField),
      ∑ s : Fin (m + 1), f ⟨s.val, by have := s.isLt; omega⟩
        = ∑ s ∈ univ.filter (· ≤ j), f s := by
    intro f
    refine sum_bij (fun s _ => ⟨s.val, by have := s.isLt; omega⟩) (fun s _ => ?_)
      (fun a _ b _ e => Fin.ext (by simpa using congrArg Fin.val e)) (fun y hy => ?_)
      fun _ _ => rfl
    · have := s.isLt
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Fin.le_def]
      change s.val ≤ j.val
      omega
    · have : y.val ≤ j.val := (mem_filter.1 hy).2
      exact ⟨⟨y.val, by omega⟩, mem_univ _, rfl⟩
  have vmem : v ∈ homog SD PD := by
    refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => ?_⟩
    · have := x.isLt
      refine gS _ (by rw [Fin.le_def]; change x.val ≤ K.val; omega) fun c => ?_
      exact hx ((lift W.S x).2 c)
    · have pW := (lift W.P p).1 hp
      have plt := p.isLt
      set p' : Fin (n + 1) := ⟨p.val, by omega⟩ with hp'
      have pK : p' < K := by
        rw [Fin.lt_def]
        change p.val < K.val
        omega
      have t := gtest p' pW pK.le
      rw [ite_eq_right pK.ne] at t
      have drop : ∑ s ∈ univ.filter (· ≤ K), heatSquare n p' s * g s
          = ∑ s ∈ univ.filter (· ≤ j), heatSquare n p' s * g s := by
        refine (sum_subset (fun s hs => ?_) fun s hs ns => ?_).symm
        · have : s.val ≤ j.val := (mem_filter.1 hs).2
          exact mem_filter.2 ⟨mem_univ _, by rw [Fin.le_def]; omega⟩
        · have sK : s.val ≤ K.val := (mem_filter.1 hs).2
          have : ¬s.val ≤ j.val := fun c => ns (mem_filter.2 ⟨mem_univ _, c⟩)
          have e : s = K := Fin.ext (by omega)
          rw [e, gS K le_rfl KS, mul_zero]
      rw [drop, ← sumle] at t
      change ∑ s, heatSquare m p s * v s = 0
      rw [← t]
      refine sum_congr rfl fun s _ => ?_
      rw [heatSquare_apply, heatSquare_apply]
  have vhead : v 0 = 1 := by
    rw [hv]
    exact g0
  obtain ⟨D, hD, sp, lab, _⟩ := word_of_mask total vmem vhead
  have sD : span D = K.val := by omega
  -- the input of the word
  have uD : ∀ s ≤ K.val, ∀ hs : s < n + 1, uA hD s = g ⟨s, hs⟩ := by
    intro s sK hs
    rcases eq_or_lt_of_le sK with e | e
    · have z : uA hD s = 0 := by
        refine (isInput_uA hD).support _ fun c => ?_
        have q := (mem_filter.1 c).2
        rw [e, ← sD] at q
        rw [(closedWord_wordX_wordY hD).cap_span.1] at q
        exact zero_ne_one q
      have e' : (⟨s, hs⟩ : Fin (n + 1)) = K := Fin.ext e
      rw [z, e', gS K le_rfl KS]
    · have sm : s < m + 1 := by omega
      exact (lab ⟨s, sm⟩).2.2
  have χD : chi hD = χ := by
    rw [← vA_span hD, sD]
    have t := gtest K KP le_rfl
    rw [ite_eq_left rfl] at t
    rw [← t, vA, heat]
    refine sum_bij (fun s hs => (⟨s, by have := mem_range.1 hs; omega⟩ : Fin (n + 1)))
      (fun s hs => ?_) (fun a _ b _ e => by simpa using congrArg Fin.val e) (fun y hy => ?_)
      fun s hs => ?_
    · have := mem_range.1 hs
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Fin.le_def]
      change s ≤ K.val
      omega
    · have : y.val ≤ K.val := (mem_filter.1 hy).2
      exact ⟨y.val, mem_range.2 (by omega), rfl⟩
    · have sK := mem_range.1 hs
      rw [uD s (by omega) (by omega), heatSquare_eq_toep, toep, of_apply,
        ite_eq_left (by rw [Fin.le_def]; change s ≤ K.val; omega), hS, PowerSeries.coeff_mk]
  have L0K : W.inverse 0 K = (chi hD)⁻¹ := by
    rw [col 0 (Fin.zero_le _), g0, one_div, χD]
  refine ⟨D, hD, sD, L0K, ?_⟩
  -- row zero from the turned input
  set E := isConnectedSkew_rotate hD with hE
  have sE : span (rotate D) = K.val := span_rotate.trans sD
  have XE : ∀ k ≤ K.val, wordX (rotate D) k = wordY D (K.val - k) := fun k hk => by
    rw [wordX_rotate hD (by omega), sD]
  have YE : ∀ k ≤ K.val, wordY (rotate D) k = wordX D (K.val - k) := fun k hk => by
    rw [wordY_rotate hD (by omega), sD]
  set r : Fin (n + 1) → HField := fun y =>
    if y ≤ K then uA E (K.val - y.val) / χ else 0 with hr
  have rsupp : ∀ y, y ∉ C.P → r y = 0 := by
    intro y hy
    rw [hr]
    dsimp only
    split_ifs with h
    swap
    · rfl
    have yv : y.val ≤ K.val := h
    have yP : y ∉ W.P := fun c => hy ((CP y).2 ⟨c, h⟩)
    have ylt : y.val < K.val := by
      rcases eq_or_lt_of_le yv with e | e
      · exact absurd (Fin.ext e ▸ KP) yP
      · exact e
    have z : uA E (K.val - y.val) = 0 := by
      refine (isInput_uA E).support _ fun c => ?_
      have q := (mem_filter.1 c).2
      rw [YE _ (Nat.sub_le _ _), Nat.sub_sub_self yv] at q
      have ym : y.val < m + 1 := by omega
      have := (lab ⟨y.val, ym⟩).2.1
      change wordX D y.val = _ at this
      rw [this] at q
      split_ifs at q with c'
      · exact yP ((lift W.P ⟨y.val, ym⟩).1 c')
      · exact zero_ne_one q
    rw [z, zero_div]
  have rT : ∀ s ∈ C.S, (r ᵥ* heatSquare n) s = if (0 : Fin (n + 1)) = s then 1 else 0 := by
    intro s hs
    obtain ⟨sW, sK⟩ := (CS s).1 hs
    have sv : s.val ≤ K.val := sK
    have slt : s.val < K.val := by
      rcases eq_or_lt_of_le sv with e | e
      · exact absurd (Fin.ext e ▸ sW) KS
      · exact e
    have e : (r ᵥ* heatSquare n) s = vA E (K.val - s.val) / χ := by
      change ∑ p, r p * heatSquare n p s = _
      rw [vA, heat, sum_div]
      symm
      refine sum_bij_ne_zero (fun t ht _ => (⟨K.val - t, by omega⟩ : Fin (n + 1)))
        (fun _ _ _ => mem_univ _) (fun a ha _ b hb _ e => ?_) (fun p _ hp => ?_)
        fun t ht _ => ?_
      · have := mem_range.1 ha
        have := mem_range.1 hb
        have := congrArg Fin.val e
        change K.val - a = K.val - b at this
        omega
      · have pK : p ≤ K := by
          by_contra c
          apply hp
          rw [hr]
          dsimp only
          rw [ite_eq_right c, zero_mul]
        have sp' : s ≤ p := by
          by_contra c
          exact hp (by rw [heatSquare_lower p s (not_le.1 c), mul_zero])
        have pv : p.val ≤ K.val := pK
        have sv' : s.val ≤ p.val := sp'
        refine ⟨K.val - p.val, mem_range.2 (by omega), ?_,
          Fin.ext (by change K.val - (K.val - p.val) = p.val; omega)⟩
        intro c
        apply hp
        rw [hr]
        dsimp only
        rw [ite_eq_left pK, heatSquare_eq_toep, toep, of_apply, ite_eq_left sp', hS,
          PowerSeries.coeff_mk]
        have e : K.val - s.val - (K.val - p.val) = p.val - s.val := by omega
        rw [e] at c
        rw [div_mul_eq_mul_div, mul_comm (uA E _), c]
      · have tr := mem_range.1 ht
        have le : (⟨K.val - t, by omega⟩ : Fin (n + 1)) ≤ K := by
          rw [Fin.le_def]
          change K.val - t ≤ K.val
          omega
        rw [hr]
        dsimp only
        rw [ite_eq_left le, heatSquare_eq_toep, toep, of_apply, ite_eq_left (by
          rw [Fin.le_def]
          change s.val ≤ K.val - t
          omega), hS, PowerSeries.coeff_mk, div_mul_eq_mul_div, mul_comm (uA E _)]
        have e1 : K.val - (K.val - t) = t := by omega
        have e2 : K.val - t - s.val = K.val - s.val - t := by omega
        rw [e1, e2]
    rw [e]
    rcases eq_or_ne s 0 with rfl | s0
    · have z : vA E K.val = chi E := by
        have q := vA_span E
        rwa [sE] at q
      rw [ite_eq_left rfl, Fin.val_zero, Nat.sub_zero, z, show chi E = chi hD from chi_rotate hD,
        χD, div_self χ0]
    have s1 : 0 < s.val := Nat.pos_of_ne_zero fun c => s0 (Fin.ext c)
    have test : K.val - s.val ∈ boundaryX (rotate D) := by
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      rw [XE _ (Nat.sub_le _ _), Nat.sub_sub_self sv]
      have sm : s.val < m + 1 := by omega
      have := (lab ⟨s.val, sm⟩).1
      change wordY D s.val = _ at this
      rw [this, ite_eq_left]
      exact (lift W.S ⟨s.val, sm⟩).2 sW
    rw [vA_test E test (by omega), zero_div, ite_eq_right s0.symm]
  have rows : r = C.inverse 0 := by
    have h0C : (0 : Fin (n + 1)) ∈ C.S := (CS 0).2 ⟨h0, Fin.zero_le _⟩
    set d := r - C.inverse 0 with hd
    have dsupp : ∀ y, y ∉ C.P → d y = 0 := fun y hy => by
      rw [hd, Pi.sub_apply, rsupp y hy, zero_sub, neg_eq_zero]
      exact by_contra fun c => hy (hL.support _ _ c).2
    have dT : ∀ s ∈ C.S, (d ᵥ* heatSquare n) s = 0 := by
      intro s hs
      have l : (C.inverse 0 ᵥ* heatSquare n) s = if (0 : Fin (n + 1)) = s then 1 else 0 :=
        hL.left 0 h0C s hs
      rw [hd, sub_vecMul, Pi.sub_apply, rT s hs, l, sub_self]
    have e1 : (d ᵥ* heatSquare n) ᵥ* C.inverse = 0 := by
      funext y
      change ∑ s, (d ᵥ* heatSquare n) s * C.inverse s y = 0
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ C.S
      · rw [dT s hs, zero_mul]
      · rw [show C.inverse s y = 0 from by_contra fun c => hs (hL.support _ _ c).1, mul_zero]
    have d0 : d = 0 := by
      funext y
      by_cases hy : y ∈ C.P
      swap
      · exact dsupp y hy
      have e2 : (d ᵥ* (heatSquare n * C.inverse)) y = d y := by
        change ∑ p, d p * (heatSquare n * C.inverse) p y = d y
        rw [sum_eq_single y]
        · rw [hL.right y hy y hy, ite_eq_left rfl, mul_one]
        · intro p _ hp
          by_cases hpP : p ∈ C.P
          · rw [hL.right p hpP y hy, ite_eq_right hp, mul_zero]
          · rw [dsupp p hpP, zero_mul]
        · exact fun c => absurd (mem_univ _) c
      rw [Pi.zero_apply, ← e2, ← vecMul_vecMul, e1, Pi.zero_apply]
    exact sub_eq_zero.1 d0
  intro y hy
  rw [← eC 0 y (Fin.zero_le _) hy, ← rows, χD, hr]
  dsimp only
  rw [ite_eq_left hy]

/-! ### The tied wholes -/

/-- **The equal-monic border for `z ≤ K ≤ 2z`.**  The turned inputs of two coequal words first
differ below `K / 2 ≤ z` (`eq:half`), against the last case of `equal_monic_border`. -/
theorem equal_monic_closed (A' B' : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A'.S)
    (hB : (0 : Fin (n + 1)) ∈ B'.S) (K : Fin (n + 1)) (fA : A'.stopFrom 0 = K)
    (fB : B'.stopFrom 0 = K) (K0 : 0 < K.val) (w : Fin (n + 1)) (tA : A'.stopFrom w = K)
    (tB : B'.stopFrom w = K) (monic : A'.inverse 0 K = B'.inverse 0 K) {z : ℕ} (z0 : 0 < z)
    (zK : z ≤ K.val) (Kz : K.val ≤ 2 * z) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hu : ∀ t < z, coeff t u ∈ lettersBefore z)
    (hinv : ∀ t ≤ w.val, coeff t u⁻¹ ∈ lettersBefore K.val) (η : HField)
    (hη : η ∈ lettersBefore K.val)
    (scalar : ∑ l, (B'.stopPostRow u w η l - A'.stopPostRow u w η l) * postForce u z l.val = 0) :
    A'.stopPostRow u w η = B'.stopPostRow u w η ∨ A'.stopPostRow u w η K = 0 := by
  rcases equal_monic_border A' B' hA hB K fA fB K0 w tA tB monic z0 zK u u0 hu hinv η hη
    scalar with h | h | far
  · exact Or.inl h
  · exact Or.inr h
  refine Or.inl ?_
  obtain ⟨D, hD, sD, LD, rowD⟩ := whole_word A' hA K fA K0
  obtain ⟨D', hD', sD', LD', rowD'⟩ := whole_word B' hB K fB K0
  have χeq : chi hD = chi hD' := by
    rw [LD, LD', _root_.inv_inj] at monic
    exact monic
  have sch : cellSchur D = cellSchur D' :=
    cellSchur_eq_of_chi_eq hD hD' (sD.trans sD'.symm) χeq
  have χ0 : chi hD ≠ 0 := chi_ne_zero _
  have Kn := K.isLt
  -- the turned inputs agree throughout
  have all : ∀ t ≤ K.val, uA (isConnectedSkew_rotate hD) t = uA (isConnectedSkew_rotate hD') t := by
    by_contra c
    push Not at c
    classical
    have ex : ∃ t, uA (isConnectedSkew_rotate hD) t ≠ uA (isConnectedSkew_rotate hD') t :=
      let ⟨t, _, h⟩ := c
      ⟨t, h⟩
    set τ := Nat.find ex with hτ
    have τd : uA (isConnectedSkew_rotate hD) τ ≠ uA (isConnectedSkew_rotate hD') τ :=
      Nat.find_spec ex
    have τK : τ ≤ K.val :=
      let ⟨t, tK, h⟩ := c
      (Nat.find_min' ex h).trans tK
    have τ0 : 0 < τ := by
      refine Nat.pos_of_ne_zero fun h => τd ?_
      rw [h, uA_zero, uA_zero]
    have low : ∀ i < τ, uA (isConnectedSkew_rotate hD) i = uA (isConnectedSkew_rotate hD') i :=
      fun i hi => not_not.1 (Nat.find_min ex hi)
    have ne : ¬IsTranslate (rotate D) (rotate D') := by
      intro h
      have sp : span (rotate D) = span (rotate D') := by
        rw [span_rotate, span_rotate, sD, sD']
      have words : ∀ k ≤ span (rotate D), wordX (rotate D') k = wordX (rotate D) k
          ∧ wordY (rotate D') k = wordY (rotate D) k := fun k hk =>
        words_of_isTranslate (isConnectedSkew_rotate hD) h hk
      exact τd (congrFun (uA_congr (isConnectedSkew_rotate hD) (isConnectedSkew_rotate hD') sp
        words) τ)
    have half := eq_half (isConnectedSkew_rotate hD) (isConnectedSkew_rotate hD')
      (by rw [cellSchur_rotate, cellSchur_rotate, sch]) ne τ0 low τd
    rw [span_rotate, sD] at half
    -- the row entry at `K - τ` lies beyond `K - z`
    set y : Fin (n + 1) := ⟨K.val - τ, by omega⟩ with hy
    have yK : y ≤ K := by
      rw [Fin.le_def]
      exact Nat.sub_le _ _
    have e := far y (by change K.val < K.val - τ + z; omega)
    rw [rowD y yK, rowD' y yK, ← χeq, div_left_inj' χ0,
      show K.val - y.val = τ by change K.val - (K.val - τ) = τ; omega] at e
    exact τd e
  have rows : A'.inverse 0 = B'.inverse 0 := by
    funext y
    rcases le_or_gt y K with h | h
    · rw [rowD y h, rowD' y h, ← χeq, all _ (Nat.sub_le _ _)]
    · rw [inverse_eq_zero_of_stop A' K (fA ▸ (A'.stopFrom_spec 0).2) 0 y (Fin.zero_le _) h,
        inverse_eq_zero_of_stop B' K (fB ▸ (B'.stopFrom_spec 0).2) 0 y (Fin.zero_le _) h]
  obtain ⟨sS, sP⟩ := row_zero_determines A' B' hA hB K fA fB rows
  have stopA : A'.IsStop K := fA ▸ (A'.stopFrom_spec 0).2
  have stopB : B'.IsStop K := fB ▸ (B'.stopFrom_spec 0).2
  have cuts : (A'.cut K stopA).inverse = (B'.cut K stopB).inverse := by
    refine (B'.cut K stopB).eq_inverse ?_
    change IsPaddedInverse (heatSquare n) (B'.S.filter (· ≤ K)) (B'.P.filter (· ≤ K))
      (A'.cut K stopA).inverse
    rw [← sS, ← sP]
    exact (A'.cut K stopA).isPaddedInverse
  have eA : A'.stopInverse w = (A'.cut K stopA).inverse := by
    unfold stopInverse
    subst tA
    rfl
  have eB : B'.stopInverse w = (B'.cut K stopB).inverse := by
    unfold stopInverse
    subst tB
    rfl
  funext y
  unfold stopPostRow
  rw [eA, eB, cuts]

end SkewExistenceAyb.Forces
