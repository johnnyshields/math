/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.SubstitutedAlignment
import SkewExistenceAyb.Layers.HolderPrice
import SkewExistenceAyb.Prefix.Inputs
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.CellsSec.Cycle
import SkewExistenceAyb.CyclicPass.SmallRegularVertical

/-!
# Proper opening at a first gauge offset

The item and both cuts are actual, and the entry tests are read in the substituted proper
rectangle.  All tested inputs are positive and fit before the actual closing.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Closeout
  SkewExistenceAyb.Shifted
open PowerSeries (coeff X)

/-- A single actual proper test kills the transformed gauge coefficient.  Both the translated
higher-grade equality and the moving leading increment are physical entries, not completions. -/
theorem small_opening_test {F G A B : Diagram} {N Q L j l : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (reach : h.ReachLE 0)
    (M : Matched (D := A) (D' := B) h Q L)
    (hj : 0 < j) (hl : 0 < l) (fit : l + j < L)
    (prior : ∀ k, 0 < k → k < j →
      coeff k (substGauge θ Q (M.left.nu h.left)) = 0)
    (transfer : substRx θ h (Q + l + j) (Q + l) = substRx θ h (l + j) l)
    (moving : substRx θ h (Q + l + j) (Q + l + j) ≠ substRx θ h l l) :
    coeff j (substGauge θ Q (M.left.nu h.left)) = 0 := by
  have item := substituted_item hθ reach M
  have eq := item.conj (j := l) (w := j) hl (by omega)
  rw [sum_range_succ, sum_eq_single 0] at eq
  rotate_left
  · intro k hk hk0
    have hk' := mem_range.mp hk
    rw [prior k (Nat.pos_of_ne_zero hk0) hk', zero_mul]
  · exact fun hbad => absurd (mem_range.mpr hj) hbad
  simp only [item.nu0, one_mul, Nat.add_zero, Nat.sub_zero] at eq
  rw [transfer, sub_self, zero_add, show l + j - j = l by omega] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr moving)

/-- A family of real private moving tests gives the complete transformed-gauge prefix.
The witnesses retain their positive input, strict item fit, and both individual physical reads. -/
theorem small_opening_prefix {F G A B : Diagram} {N Q L s d p : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (reach : h.ReachLE 0)
    (M : Matched (D := A) (D' := B) h Q L)
    (tests : ∀ j, 0 < j → j ≤ s → ∃ l, 0 < l ∧ l < d ∧
      ¬ d ∣ l + j ∧ l + j < p ∧ l + j < L ∧
      substRx θ h (Q + l + j) (Q + l) = substRx θ h (l + j) l ∧
      substRx θ h (Q + l + j) (Q + l + j) ≠ substRx θ h l l) :
    ∀ j, 0 < j → j ≤ s → coeff j (substGauge θ Q (M.left.nu h.left)) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj hs
    obtain ⟨l, hl, _, _, _, hfit, transfer, moving⟩ := tests j hj hs
    exact small_opening_test h hθ reach M hj hl hfit
      (fun k hk hkj => ih k hkj hk (by omega)) transfer moving

/-- A change that is flat below order `j` does not change the coefficients of a series
through order `j`. -/
theorem small_opening_subst_coeff {θ ν : PowerSeries HField} {j : ℕ}
    (hθ : PowerSeries.constantCoeff θ = 1) (hj : 0 < j)
    (flat : ∀ k, 0 < k → k < j → coeff k θ = 0) :
    ∀ n ≤ j, coeff n (ν.subst (X * θ)) = coeff n ν := by
  have h0 : PowerSeries.constantCoeff (X * θ) = 0 := by simp
  have h1 : coeff 1 (X * θ) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]
  have flatφ : ∀ k, 2 ≤ k → k ≤ j → coeff k (X * θ) = 0 := by
    intro k hk hkj
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul]
    exact flat m (by omega) (by omega)
  intro n hn
  rw [coeff_subst_phi, sum_eq_single n]
  · have e := powC_near h0 h1 hj flatφ n 0 (by omega)
    have e' : powC (X * θ) n n = 1 := by simpa [hj.ne', hj.ne] using e
    change coeff n ((X * θ) ^ n) = 1 at e'
    rw [e', mul_one]
  · intro m hm hmn
    have hm' := mem_range.mp hm
    have hmn' : m < n := by omega
    have e := powC_near h0 h1 hj flatφ m (n - m) (by omega)
    rw [show m + (n - m) = n by omega] at e
    have zero : coeff n ((X * θ) ^ m) = 0 := by
      change powC (X * θ) n m = 0
      rw [e]
      split_ifs with a b
      · omega
      · omega
      · have : m = 0 := by omega
        simp [this]
      · simp
    rw [zero, mul_zero]
  · exact fun hbad => absurd (mem_range.mpr (by omega)) hbad

/-- At the first angular motion, the transformed gauge coefficient differs from the genuine
proper input quotient by exactly `Q θ[j]`. -/
theorem small_opening_first_coefficient {θ ν : PowerSeries HField} {j Q : ℕ}
    (hθ : PowerSeries.constantCoeff θ = 1) (hj : 0 < j)
    (flat : ∀ k, 0 < k → k < j → coeff k θ = 0)
    (hν : PowerSeries.constantCoeff ν = 1)
    (test : coeff j (substGauge θ Q ν) = 0) :
    coeff j ν = -((Q : HField) * coeff j θ) := by
  have u0 : coeff 0 (ν.subst (X * θ)) = 1 := by
    rw [small_opening_subst_coeff hθ hj flat 0 (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hν]
  have p := coeff_pow_first (T := θ) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    hj flat (ν.subst (X * θ)) u0 Q
  rw [show θ ^ Q * ν.subst (X * θ) = substGauge θ Q ν from rfl, test,
    small_opening_subst_coeff hθ hj flat j le_rfl] at p
  exact eq_neg_of_add_eq_zero_left (by linear_combination -p.2)

/-- Under a flat angular change, the already-vanishing transformed prefix is the genuine
proper quotient prefix. -/
theorem small_opening_quotient_prefix {θ ν : PowerSeries HField} {j Q : ℕ}
    (hθ : PowerSeries.constantCoeff θ = 1) (hj : 0 < j)
    (flat : ∀ k, 0 < k → k < j → coeff k θ = 0)
    (hν : PowerSeries.constantCoeff ν = 1)
    (earlier : ∀ k, 0 < k → k < j → coeff k (substGauge θ Q ν) = 0) :
    ∀ k, 0 < k → k < j → coeff k ν = 0 := by
  have u0 : coeff 0 (ν.subst (X * θ)) = 1 := by
    rw [small_opening_subst_coeff hθ hj flat 0 (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hν]
  have p := coeff_pow_first (T := θ) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    hj flat (ν.subst (X * θ)) u0 Q
  intro k hk hkj
  have e := p.1 k hkj
  rw [show θ ^ Q * ν.subst (X * θ) = substGauge θ Q ν from rfl,
    earlier k hk hkj, small_opening_subst_coeff hθ hj flat k (by omega)] at e
  exact e.symm

/-- At a genuine matched opening, actual proper tests through `j` give the first coefficient
of the intrinsic item/parent input quotient. -/
theorem small_opening_actual_quotient {F G A B : Diagram} {N Q L j d p : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (reach : h.ReachLE 0)
    (M : Matched (D := A) (D' := B) h Q L) (hj : 0 < j)
    (flat : ∀ k, 0 < k → k < j → coeff k θ = 0)
    (tests : ∀ k, 0 < k → k ≤ j → ∃ l, 0 < l ∧ l < d ∧
      ¬ d ∣ l + k ∧ l + k < p ∧ l + k < L ∧
      substRx θ h (Q + l + k) (Q + l) = substRx θ h (l + k) l ∧
      substRx θ h (Q + l + k) (Q + l + k) ≠ substRx θ h l l) :
    (∀ k, 0 < k → k < j → coeff k (M.left.nu h.left) = 0) ∧
      coeff j (M.left.nu h.left) = -((Q : HField) * coeff j θ) := by
  have earlier := small_opening_prefix h hθ reach M tests
  have nu0 := (constantCoeff_nu M.left h.left).1
  exact ⟨small_opening_quotient_prefix hθ hj flat nu0
      (fun k hk hkj => earlier k hk (by omega)),
    small_opening_first_coefficient hθ hj flat nu0 (earlier j hj le_rfl)⟩

/-- Pad the real intrinsic item to the parent's span without changing the quotient through
the tested order.  Thus the words required by the first-coefficient consumer are actual
connected words of equal span, not an assumed quotient. -/
theorem small_opening_padded_words {F A : Diagram} {N Q L j : ℕ}
    (hF : IsConnectedSkew F) (hFN : span F = N) (I : ItemOf F Q L A) (hjL : j < L) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = span Z ∧ ∀ k ≤ j,
        coeff k (uS hZ * (uS hP)⁻¹) = coeff k (I.nu hF) := by
  have hLN : span A < N := by have := I.lt_span; rw [I.span_eq, hFN] at *; omega
  obtain ⟨Z, hZ, hZN, hZu⟩ := exists_pad I.connected hLN
  have diff : X ^ (j + 1) ∣ uS hZ - uS I.connected := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      hZu k (by rw [I.span_eq]; omega), sub_self]
  have prod : X ^ (j + 1) ∣ (uS hZ * (uS hF)⁻¹) - I.nu hF := by
    have e : (uS hZ * (uS hF)⁻¹) - I.nu hF =
        (uS hZ - uS I.connected) * (uS hF)⁻¹ := by unfold ItemOf.nu; ring
    rw [e]
    exact diff.mul_right _
  refine ⟨F, Z, hF, hZ, hFN.trans hZN.symm, fun k hk => ?_⟩
  have z := PowerSeries.X_pow_dvd_iff.mp prod k (by omega)
  rwa [map_sub, sub_eq_zero] at z

/-- A nontrivial shift of a primitive odd cycle moves two private positions.  The two omitted
increments are restored together by `step_of_centered`. -/
theorem small_opening_private_move {d j : ℕ} (hd : 0 < d) (hj : 0 < j) (hjd : j < d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0) :
    ∃ l, 0 < l ∧ l < d ∧ ¬ d ∣ l + j ∧ B (l + j) ≠ B l := by
  have : NeZero d := ⟨hd.ne'⟩
  have jnz : (j : ZMod d) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt hj hjd) ((ZMod.natCast_eq_zero_iff j d).mp hz)
  have move : ∃ x : ZMod d, x ≠ 0 ∧ x ≠ -(j : ZMod d) ∧ B (x + j) ≠ B x := by
    by_contra h
    push Not at h
    exact jnz (least _ (CellsSec.step_of_centered B odd _ h))
  obtain ⟨x, hx, hmx, hne⟩ := move
  refine ⟨x.val, ?_, ZMod.val_lt x, ?_, ?_⟩
  · have : x.val ≠ 0 := fun hz => hx (by rw [← ZMod.natCast_zmod_val x, hz, Nat.cast_zero])
    omega
  · intro h
    have e : (x : ZMod d) + j = 0 := by
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact h
    exact hmx (eq_neg_of_add_eq_zero_left e)
  · simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hne

/-- Construct all required proper tests from actual private leading reads and actual translated
higher-grade entries.  No completed joint value is read. -/
theorem small_opening_tests_from_private {F G : Diagram} {N Q L s d p : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (hd : 0 < d) (hs : s < d)
    (h2 : 2 * d ≤ p) (wide : p ≤ L) (endfit : Q + L < N) (hQ : d ∣ Q)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ v, (∀ x, B (x + v) = B x) → v = 0)
    (read : ∀ x, 0 < x → x < N → (x < L ∨ Q < x ∧ x < Q + L) → ¬ d ∣ x →
      substRx θ h x x = B x)
    (transfer : ∀ k l, 0 < k → k ≤ s → 0 < l → l < d → ¬ d ∣ l + k →
      substRx θ h (Q + l + k) (Q + l) = substRx θ h (l + k) l) :
    ∀ k, 0 < k → k ≤ s → ∃ l, 0 < l ∧ l < d ∧
      ¬ d ∣ l + k ∧ l + k < p ∧ l + k < L ∧
      substRx θ h (Q + l + k) (Q + l) = substRx θ h (l + k) l ∧
      substRx θ h (Q + l + k) (Q + l + k) ≠ substRx θ h l l := by
  intro k hk hks
  obtain ⟨l, hl, hld, hoff, hm⟩ := small_opening_private_move hd hk (by omega) B odd least
  have hlp : l + k < p := by omega
  have hlL : l + k < L := by omega
  have hoffQ : ¬ d ∣ Q + l + k := by
    intro hz
    apply hoff
    have z := Nat.dvd_sub hz hQ
    simpa [show Q + l + k - Q = l + k by omega] using z
  have hoffl : ¬ d ∣ l := Nat.not_dvd_of_pos_of_lt hl hld
  refine ⟨l, hl, hld, hoff, hlp, hlL, transfer k l hk hks hl hld hoff, ?_⟩
  have fitN : Q + l + k < N := lt_trans (by omega : Q + l + k < Q + L) endfit
  rw [read (Q + l + k) (by omega) fitN (Or.inr ⟨by omega, by omega⟩) hoffQ,
    read l hl (by omega) (Or.inl (by omega)) hoffl]
  have hQz : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr hQ
  simpa [Nat.cast_add, hQz] using hm

/-- Construct the equal-span connected words from the real positive opening and its matched
cover.  Each proper test is a positive fitted private input with an actual translated entry
equality and a nonzero physical leading increment. -/
theorem small_opening_words {F G : Diagram} {N Q L j d p : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (reach : h.ReachLE 0)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + L)) (endfit : Q + L < N)
    (hj : 0 < j) (flat : ∀ k, 0 < k → k < j → coeff k θ = 0)
    (tests : ∀ k, 0 < k → k ≤ j → ∃ l, 0 < l ∧ l < d ∧
      ¬ d ∣ l + k ∧ l + k < p ∧ l + k < L ∧
      substRx θ h (Q + l + k) (Q + l) = substRx θ h (l + k) l ∧
      substRx θ h (Q + l + k) (Q + l + k) ≠ substRx θ h l l) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = span Z ∧
      (∀ k, 0 < k → k < j → coeff k (uS hZ * (uS hP)⁻¹) = 0) ∧
      coeff j (uS hZ * (uS hP)⁻¹) = -((Q : HField) * coeff (j + 1) (X * θ)) := by
  have hl : 0 < L := by have := pos.lt; omega
  obtain ⟨A, I⟩ := exists_itemOf h.left pos (by rw [h.span_left]; exact endfit)
  have I' : ItemOf F Q L A := by simpa using I
  obtain ⟨B, M, _⟩ := h.reach_match_item reach I' pos hl
  have q := small_opening_actual_quotient h hθ reach M hj flat tests
  obtain ⟨l, _, _, _, _, hLj, _, _⟩ := tests j hj le_rfl
  obtain ⟨P, Z, hP, hZ, hspan, eq⟩ :=
    small_opening_padded_words (j := j) h.left h.span_left M.left (by omega)
  refine ⟨P, Z, hP, hZ, hspan, ?_, ?_⟩
  · intro k hk hkj
    rw [eq k (by omega)]
    exact q.1 k hk hkj
  · rw [eq j le_rfl, PowerSeries.coeff_succ_X_mul]
    exact q.2

/-- Assemble the exceptional carrier zero from the real proper opening and actual private
translated comparisons.  The opening comparison may be on a different coequal reading than
the carrier; no equality of their physical entries is inferred here. -/
theorem small_opening_exceptional_zero {F G E H : Diagram} {N p n d D i t Q L : ℕ}
    (h : Coequal F G N) (g : Coequal E H N) {θ : PowerSeries HField}
    {W : ℕ → ℕ → HField} (hθ : PowerSeries.constantCoeff θ = 1)
    (hD : 0 < D) (low : ∀ k < D, uA h.left k = uA h.right k)
    (ne : uA h.left D ≠ uA h.right D)
    (strict : ∀ a b, a + b < N → substXY (X * θ) (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY (X * θ) (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY (X * θ) (ent h.xM)) N) W n p)
    (hd : listPeriod (W 0) = d) (hdp : d ∣ p)
    (hi : i < d) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p)
    (place : i + n = D + t) (ht : 0 < t) (htn : t < n) (htd : t < d)
    (hfit : D + t ≤ N) (hDQ : D < Q)
    (reach : g.ReachLE 0) (pos : IsPositiveItem (wordX E) (wordY E) Q (Q + L))
    (wide : p ≤ L) (endfit : Q + L < N) (hQ : d ∣ Q)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ v, (∀ x, B (x + v) = B x) → v = 0)
    (read : ∀ x, 0 < x → x < N → (x < L ∨ Q < x ∧ x < Q + L) → ¬ d ∣ x →
      substRx θ g x x = B x)
    (transfer : ∀ k l, 0 < k → k ≤ t → 0 < l → l < d → ¬ d ∣ l + k →
      substRx θ g (Q + l + k) (Q + l) = substRx θ g (l + k) l) :
    carrierList (substXY (X * θ) (ent h.xM)) N n i = 0 := by
  have hd0 : 0 < d := by omega
  have tests := small_opening_tests_from_private g hd0 htd h2 wide endfit hQ B odd least
    read transfer
  have h0 : PowerSeries.constantCoeff (X * θ) = 0 := by simp
  have h1 : coeff 1 (X * θ) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]
  apply small_regular_exceptional_zero h hD low ne h0 h1 strict leading hm hd hdp hi hn h2
    place ht htn htd hfit hDQ
  intro j hj hjt flatφ
  have flatθ : ∀ k, 0 < k → k < j → coeff k θ = 0 := by
    intro k hk hkj
    have e := flatφ (k + 1) (by omega) (by omega)
    rwa [PowerSeries.coeff_succ_X_mul] at e
  exact small_opening_words g hθ reach pos endfit hj flatθ
    (fun k hk hkj => tests k hk (by omega))

end SkewExistenceAyb.CyclicPass
