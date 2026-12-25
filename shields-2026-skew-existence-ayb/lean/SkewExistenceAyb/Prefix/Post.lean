/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Solve
import SkewExistenceAyb.Reach.Alignment

/-!
# The two words after a switch

Tools for the post-switch words of `lem:principal-prefix` of
`shields-2026-skew-existence-ayb.tex`, under a lower triangular `[X]` with first diagonal `p`:

* the two words have the same cuts, and they agree at a position which is not reached by an item
  of width `> p` and carries no diagonal entry;
* an item of width `< p` carries no diagonal entry at a multiple of `p`;
* the corner derivative on an item (`corner`): for a list on the columns of a connected word
  whose tests have prescribed values, the derivative in a letter above the span sees only the
  last value and the head.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {N p a l s : ℕ}

/-- A proper position which is not a cut lies in a positive item. -/
theorem exists_item_cover {A : Diagram} (hA : IsConnectedSkew A) {m : ℕ} (hm : m < span A)
    (hcut : heightB A m ≠ 1) :
    ∃ s l, ∃ D, ItemOf A s l D ∧ IsPositiveItem (wordX A) (wordY A) s (s + l) ∧ s ≤ m ∧
      m < s + l := by
  classical
  have hcw := closedWord_wordX_wordY hA
  have h0 : wordHeight (wordX A) (wordY A) 0 = 1 := by
    rw [wordHeight, Finset.sum_range_one, wordY_zero, wordX_zero, sub_zero]
  set c := Nat.findGreatest (fun c => wordHeight (wordX A) (wordY A) c = 1) m with hc
  have c1 : wordHeight (wordX A) (wordY A) c = 1 :=
    Nat.findGreatest_spec (P := fun c => wordHeight (wordX A) (wordY A) c = 1) (Nat.zero_le m) h0
  have cm : c < m := lt_of_le_of_ne (Nat.findGreatest_le m) fun e => hcut (by
    change wordHeight (wordX A) (wordY A) m = 1
    rw [← e]; exact c1)
  have none : ∀ k, c < k → k ≤ m → wordHeight (wordX A) (wordY A) k ≠ 1 := fun k h1 h2 =>
    Nat.findGreatest_is_greatest (hc ▸ h1) h2
  rcases exists_item_of_cut hcw (a := c + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; exact c1) with h | ⟨b, hb, h⟩
  · exact absurd h.2.2 (none (c + 1) (by omega) (by omega))
  have mb : m < b := by
    by_contra d
    have := h.lt
    exact none b (by omega) (by omega) h.ret
  obtain ⟨D, hD⟩ := exists_itemOf hA h hb
  have e : c + 1 + (b - (c + 1)) = b := by omega
  exact ⟨c + 1, b - (c + 1), D, hD, e.symm ▸ h, by omega, by omega⟩

namespace ActiveFirst

variable {F G D D' : Diagram} {h : Coequal F G N}

private theorem cut_right (hl : h.Lower) {m : ℕ} (hm : m < N) (hG : heightB G m = 1) :
    heightB F m = 1 := by
  by_contra c
  obtain ⟨s, l, D, hD, hpos, h1, h2⟩ := exists_item_cover h.left (h.span_left.symm ▸ hm) c
  obtain ⟨D', hpos', -⟩ := h.lower_match_item hl hD hpos
  have := hpos'.above m h1 h2
  change wordHeight (wordX G) (wordY G) m = 1 at hG
  omega

/-- **The two words have the same cuts.** -/
theorem cut_iff (hl : h.Lower) {m : ℕ} (hm : m < N) : heightB F m = 1 ↔ heightB G m = 1 := by
  refine ⟨fun hF => ?_, cut_right hl hm⟩
  have sl : h.swap.Lower := fun i j hij hj => by rw [h.ent_swap, hl i j hij hj, neg_zero]
  exact cut_right sl hm hF

/-- An item of width at most `p` has the same intrinsic word on both sides. -/
theorem item_words (H : ActiveFirst h p) (M : Matched (D := D) (D' := D') h a l) (hl : l ≤ p) :
    (∀ k ≤ l, wordX D' k = wordX D k ∧ wordY D' k = wordY D k) ∧
      uS M.right.connected = uS M.left.connected ∧
      uS (isConnectedSkew_rotate M.right.connected)
        = uS (isConnectedSkew_rotate M.left.connected) := by
  obtain ⟨v, hv⟩ := H.item_literal M (M.left.span_eq ▸ SkewRestorationClock.Words.span_pos
    M.left.connected) hl
  have w : ∀ k ≤ l, wordX D' k = wordX D k ∧ wordY D' k = wordY D k := fun k hk =>
    words_of_isTranslate M.left.connected ⟨v, hv⟩ (M.left.span_eq.symm ▸ hk)
  have sp : span D' = span D := M.right.span_eq.trans M.left.span_eq.symm
  have c1 : uA M.left.connected = uA M.right.connected :=
    uA_congr M.left.connected M.right.connected sp.symm fun k hk =>
      w k (M.left.span_eq ▸ hk)
  have c2 : uA (isConnectedSkew_rotate M.left.connected)
      = uA (isConnectedSkew_rotate M.right.connected) := by
    refine uA_congr _ _ (by rw [span_rotate, span_rotate, sp]) fun k hk => ?_
    rw [span_rotate] at hk
    have hk' : k ≤ span D' := by rw [sp]; exact hk
    rw [wordX_rotate M.right.connected hk', wordX_rotate M.left.connected hk,
      wordY_rotate M.right.connected hk', wordY_rotate M.left.connected hk, sp]
    have := w (span D - k) (by rw [M.left.span_eq]; exact Nat.sub_le _ _)
    exact ⟨this.2, this.1⟩
  refine ⟨w, ?_, ?_⟩
  · rw [uS, uS, c1]
  · rw [uS, uS, c2]

/-- A singleton at which the two words differ carries a diagonal entry `±1`. -/
theorem diag_of_letters_ne (hl : h.Lower) {j : ℕ} (hj0 : 0 < j) (hjN : j < N)
    (c1 : heightB F (j - 1) = 1) (c2 : heightB F j = 1)
    (ne : ¬ (wordX G j = wordX F j ∧ wordY G j = wordY F j)) :
    h.diagK j = 1 ∨ h.diagK j = -1 := by
  have step : ∀ E : Diagram, IsConnectedSkew E → span E = N → heightB E (j - 1) = 1 →
      heightB E j = 1 → wordY E j = wordX E j ∧ (wordX E j = 0 ∨ wordX E j = 1) := by
    intro E hE hN e1 e2
    have h1 := wordHeight_succ (wordX E) (wordY E) (j - 1)
    rw [show j - 1 + 1 = j by omega] at h1
    change wordHeight (wordX E) (wordY E) (j - 1) = 1 at e1
    change wordHeight (wordX E) (wordY E) j = 1 at e2
    exact ⟨by omega, ((closedWord_wordX_wordY hE).binary j (by omega) (by omega)).1⟩
  have f := step F h.left h.span_left c1 c2
  have g := step G h.right h.span_right ((cut_iff hl (by omega)).mp c1) ((cut_iff hl hjN).mp c2)
  have memY : ∀ E : Diagram, span E = N → (j ∈ boundaryY E ↔ wordY E j = 1) := by
    intro E hE
    simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
  have memX : ∀ E : Diagram, span E = N → (j ∈ boundaryX E ↔ wordX E j = 1) := by
    intro E hE
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
  rcases f.2 with xF | xF <;> rcases g.2 with xG | xG
  · exact absurd ⟨xG.trans xF.symm, by rw [f.1, g.1, xF, xG]⟩ ne
  · refine Or.inr (h.diagK_of_loss_output hl hj0 hjN
      (fun c => zero_ne_one (xF.symm.trans ((memX F h.span_left).mp c)))
      ((memX G h.span_right).mpr xG))
  · refine Or.inl (h.diagK_of_loss_input hl hj0 hjN
      ((memY F h.span_left).mpr (f.1.trans xF))
      (fun c => zero_ne_one ((g.1.trans xG).symm.trans ((memY G h.span_right).mp c))))
  · exact absurd ⟨xG.trans xF.symm, by rw [f.1, g.1, xF, xG]⟩ ne

/-- **The two words agree** at a proper position reached only by items of width at most `p`, and
carrying no diagonal entry if it is a singleton. -/
theorem words_agree (H : ActiveFirst h p) {j : ℕ} (hj0 : 0 < j) (hjN : j < N)
    (items : ∀ s l D, ItemOf F s l D → IsPositiveItem (wordX F) (wordY F) s (s + l) → s ≤ j →
      j ≤ s + l → l ≤ p)
    (diag : heightB F (j - 1) = 1 → heightB F j = 1 → h.diagK j = 0) :
    wordX G j = wordX F j ∧ wordY G j = wordY F j := by
  by_cases c : heightB F (j - 1) = 1 ∧ heightB F j = 1
  · by_contra ne
    have d := diag c.1 c.2
    rcases diag_of_letters_ne H.lower hj0 hjN c.1 c.2 ne with e | e
    · exact one_ne_zero (e.symm.trans d)
    · exact one_ne_zero (neg_eq_zero.mp (e.symm.trans d))
  obtain ⟨m, hm, ncut⟩ : ∃ m, (m = j - 1 ∨ m = j) ∧ heightB F m ≠ 1 := by
    by_cases c1 : heightB F (j - 1) = 1
    · exact ⟨j, Or.inr rfl, fun c2 => c ⟨c1, c2⟩⟩
    · exact ⟨j - 1, Or.inl rfl, c1⟩
  obtain ⟨s, l, D, hD, hpos, h1, h2⟩ :=
    exists_item_cover h.left (m := m) (by rw [h.span_left]; omega) ncut
  have sj : s ≤ j := by omega
  have jl : j ≤ s + l := by omega
  obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
  have w := (H.item_words ⟨hD, hD', chi_eq⟩ (items s l D hD hpos sj jl)).1 (j - s) (by omega)
  have e : s + (j - s) = j := by omega
  have k : j - s ≤ l := by omega
  rw [hD'.wordX_eq _ k, hD'.wordY_eq _ k, hD.wordX_eq _ k, hD.wordY_eq _ k, e] at w
  exact w

/-- An item of width `< p` carries no diagonal entry at its opening. -/
private theorem diag_opening (H : ActiveFirst h p) (M : Matched (D := D) (D' := D') h a l)
    (hl : l < p) : h.diagK a = 0 := by
  have hN := M.lt_top
  have row := M.lower_row (le_refl l)
  rw [Nat.add_sub_cancel] at row
  have mu : coeff l (M.left.mu h.left) = coeff l (M.right.mu h.right) := by
    have e := (H.item_words M hl.le).2.2
    have ag : Agree l (uS (isConnectedSkew_rotate h.left))⁻¹
        (uS (isConnectedSkew_rotate h.right))⁻¹ := by
      have low := H.rot.lag.2.1
      have a0 : Agree l (uS (isConnectedSkew_rotate h.left))
          (uS (isConnectedSkew_rotate h.right)) := fun k hk => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact low k (by omega)
      have c : ∀ {E : Diagram} (hE : IsConnectedSkew E),
          PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
        rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
      exact a0.inv (c _) (c _)
    exact ((show Agree l (uS (isConnectedSkew_rotate M.left.connected))
      (uS (isConnectedSkew_rotate M.right.connected)) by rw [e]; exact fun _ _ => rfl).mul ag)
      l le_rfl
  rw [mu, sub_self, zero_mul] at row
  exact row

/-- **An item of width `< p` carries no diagonal entry at a multiple of `p`.** -/
theorem item_diag_zero (H : ActiveFirst h p) (hD : ItemOf F s l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) s (s + l)) (hl : l < p) {j : ℕ} (h1 : s ≤ j)
    (h2 : j ≤ s + l) : h.diagK j = 0 := by
  obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
  have M : Matched (D := D) (D' := D') h s l := ⟨hD, hD', chi_eq⟩
  have hN := M.lt_top
  rcases h1.eq_or_lt with rfl | h1
  · exact H.diag_opening M hl
  rcases h2.lt_or_eq with h2 | h2
  swap
  · -- the closing is the opening of the turned item
    have r := H.rot.diag_opening M.turn hl
    rw [← h2] at r
    unfold Coequal.diagK at r ⊢
    rw [h.ent_rot, show N - (N - j) = j by omega, neg_eq_zero, h.ent_skew, neg_eq_zero] at r
    exact r
  obtain ⟨i, rfl⟩ : ∃ i, j = s + i := ⟨j - s, by omega⟩
  have hi0 : 0 < i := by omega
  have hil : i < l := by omega
  rw [M.lower_diag H.lower hi0 hil, Coequal.diagK]
  have uu := (H.item_words M hl.le).2.1
  refine row_zero_of_logs M.coequal (p := i) (q := l - 1) hil.le (by omega) (fun t _ _ => ?_)
    (l - i) (by omega)
  rw [qS, qS, uu]

end ActiveFirst

/-! ## The corner derivative -/

private theorem dh_heat (b : ℕ+) (u : ℕ → HField) {k : ℕ} (hk : k < b) :
    dh b (heat u k) = heat (fun j => dh b (u j)) k := by
  unfold heat
  rw [dh_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dh_mul, dh_hK, ite_eq_right (by omega), zero_mul, zero_add]

/-- **The corner derivative.**  Let `x` be supported on the columns of a connected word `C` of
span `l`, with prescribed tests `G`, and let `b > l` be a letter not seen by the proper values.
Then `∂_b G(l) = χ_C ∂_b x(0)`. -/
theorem corner {C : Diagram} (hC : IsConnectedSkew C) (hl : span C = l) (b : ℕ+) (hb : l < b)
    (x G : ℕ → HField) (supp : ∀ y ≤ l, y ∉ boundaryY C → x y = 0)
    (tests : ∀ k ∈ boundaryX C, heat x k = G k)
    (indep : ∀ k ∈ boundaryX C, k ≠ l → dh b (G k) = 0) :
    dh b (G l) = chi hC * dh b (x 0) := by
  have du : ∀ j, dh b (uA hC j) = 0 := dh_uA hC (by rw [hl]; omega)
  have dchi : dh b (chi hC) = 0 := by
    rw [dh_chi hC (by rw [hl]; omega), ite_eq_right (by rw [hl]; omega)]
  set v : ℕ → HField := fun y => if y ≤ l then x y - x 0 * uA hC y else 0 with hv
  have v0 : v 0 = 0 := by
    rw [hv]; dsimp only
    rw [ite_eq_left (Nat.zero_le _), uA_zero, mul_one, sub_self]
  have vsupp : ∀ y, y ∉ boundaryY C → v y = 0 := by
    intro y hy
    rw [hv]; dsimp only
    split_ifs with h
    · rw [supp y h hy, (isInput_uA hC).support y hy, mul_zero, sub_self]
    · rfl
  have vtest : ∀ k ∈ boundaryX C, k ≤ l → heat v k = G k - x 0 * heat (uA hC) k := by
    intro k hk hkl
    rw [← tests k hk]
    unfold heat
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hv]; dsimp only
    rw [ite_eq_left (show j ≤ l by omega)]
    ring
  have bound : ∀ k ∈ boundaryX C, k ≤ l := by
    intro k hk
    have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    omega
  -- the derivative of `v` is a homogeneous input
  have input : IsInput C (fun y => uA hC y + dh b (v y)) := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · rw [(isInput_uA hC).support k hk, vsupp k hk, dh_zero, add_zero]
    · rw [uA_zero, v0, dh_zero, add_zero]
    · have hkl := bound k hk
      have split : heat (fun y => uA hC y + dh b (v y)) k
          = heat (uA hC) k + heat (fun y => dh b (v y)) k := by
        unfold heat
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have z : heat (uA hC) k = 0 := (isInput_uA hC).test k hk hkN
      rw [split, z, zero_add, ← dh_heat b v (by omega), vtest k hk hkl, z, mul_zero, sub_zero]
      exact indep k hk (hl ▸ hkN)
  have dv : ∀ y, dh b (v y) = 0 := fun y => by
    have := congrFun (eq_uA hC input) y
    exact add_eq_left.mp this
  have last : l ∈ boundaryX C := by
    rw [← hl]
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, wordX_span hC⟩
  have e := congrArg (dh b) (vtest l last le_rfl)
  have zero : heat (fun j => dh b (v j)) l = 0 :=
    Finset.sum_eq_zero fun j _ => by simp only [dv, mul_zero]
  have vc : heat (uA hC) l = chi hC := by rw [← hl]; exact vA_span hC
  rw [dh_heat b v hb, zero, vc, sub_eq_add_neg, dh_add, dh_neg, dh_mul, dchi, mul_zero,
    add_zero] at e
  linear_combination -e

end SkewExistenceAyb
