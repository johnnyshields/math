/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateOwner
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.FullDiagonal.DomainEntry

/-!
# Earlier cuts on the other physical reading

Before the true direct lag, cuts of the two original words agree.  An owner on the other
opposite reading still needs a genuine earlier strict entry or another real interval producer.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Induction
  SkewExistenceAyb.Shifted
open PowerSeries (coeff)

/-- Below the true direct lag, the two original boundary words have the same height at
every actual position. -/
theorem final_early_height_agreement {F G : Diagram} {N D : ℕ}
    (h : Coequal F G N) (hDN : D < N)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) :
    ∀ k < D, heightB F k = heightB G k := by
  have lag : IsLag h.left h.right D :=
    ⟨by rw [h.span_left]; exact hDN, fun i hi => (low i hi).symm, fun e => ne e.symm⟩
  have hs : span F = span G := h.span_left.trans h.span_right.symm
  intro k hk
  unfold heightB wordHeight
  apply sum_congr rfl
  intro i hi
  have ii : i < D := by have := mem_range.mp hi; omega
  have words := word_eq_of_lt_lag h.left h.right hs lag ii
  rw [words.1, words.2]

/-- An actual earlier cut on either original word is automatically a cut on the other;
the lag cutoff is used only for the prefix on which it is valid. -/
theorem final_early_cut_iff {F G : Diagram} {N D u : ℕ}
    (h : Coequal F G N) (hDN : D < N) (u0 : 0 < u) (uD : u < D)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) :
    IsCut F (u - 1) ↔ IsCut G (u - 1) := by
  have eq := final_early_height_agreement h hDN low ne (u - 1) (by omega)
  constructor
  · intro c
    exact ⟨by rw [h.span_right]; omega, by rw [← eq]; exact c.2⟩
  · intro c
    exact ⟨by rw [h.span_left]; omega, by rw [eq]; exact c.2⟩

/-- The other opposite reading has exactly the same substituted normalized array at every
physical coordinate, not merely the same completed cycle. -/
theorem final_early_other_substRx_same {F G : Diagram} {N : ℕ}
    (h : Coequal F G N) (θ : PowerSeries HField) (i j : ℕ) :
    Closeout.substRx θ h.turn.rot.swap i j = Closeout.substRx θ h.turn i j := by
  have arrays : ent h.turn.rot.swap.xM = ent h.turn.xM := by
    funext a b
    exact final_owner_opposite_readings_same h a b
  unfold Closeout.substRx
  rw [arrays]

/-- If the other original word itself has the real near-`Q` item, the pre-lag common cut
forces its proposed cost-to-`u+p` strict entry to vanish.  The same is then true on its
actual opposite-reading partner. -/
theorem final_early_other_near_Q_crossings_zero {F G : Diagram} {N D p u Q J : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (u0 : 0 < u) (uD : u < D) (hDN : D < N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (room : u + p < N) (reach : h.turn.ReachLE 0) (cutF : IsCut F (u - 1))
    (ownerG : IsPositiveItem (wordX G) (wordY G) Q (Q + J))
    (before : u < Q) (near : Q ≤ u + p) :
    ent (cM h.right h.span_right) u (N - (u + p)) = 0 ∧
      ent (cM h.turn.rot.swap.right h.turn.rot.swap.span_right) u (N - (u + p)) = 0 := by
  have cutG := (final_early_cut_iff h hDN u0 uD low ne).mp cutF
  have zero := final_owner_cost_strict_entry_conflicts_near_Q h.swap hp u0 room cutG ownerG before near
  have reach' : h.turn.rot.swap.ReachLE 0 := by
    intro i j hi hj hij
    rw [final_owner_opposite_readings_same h i j]
    exact reach i j hi hj hij
  have z := reach'.entry (i := u) (j := u + p) (by omega) room.le
  rw [h.turn.rot.swap.ent_xM, sub_eq_zero] at z
  have cm : cM h.turn.rot.swap.left h.turn.rot.swap.span_left = cM h.right h.span_right :=
    FullDiagonal.cM_congr _ _ _ _ fun i hi => by
      simp only [rotate_rotate, and_self]
  have zero' : ent (cM h.turn.rot.swap.left h.turn.rot.swap.span_left) u (N - (u + p)) = 0 := by
    rw [cm]
    exact zero
  exact ⟨zero, z.trans zero'⟩

/-- A strict individual entry on the actual other original word, together with a genuine
cut before `u`, constructs a matched owner on that reading.  It is an explicit placement
assumption, not inferred from the minimum contrast. -/
theorem final_early_other_reading_matched {F G : Diagram} {N p u : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (reach : h.turn.ReachLE 0) (cutG : IsCut G (u - 1))
    (entryG : ent (cM h.right h.span_right) u (N - (u + p)) ≠ 0) :
    ∃ (L : ℕ) (A C : Diagram), Nonempty (Matched (D := A) (D' := C) h.turn.rot.swap u L) ∧
      p ≤ L ∧ u + L < N := by
  have gCut : IsCut (rotate (rotate G)) (u - 1) := by simpa only [rotate_rotate] using cutG
  have cm : cM h.turn.rot.swap.left h.turn.rot.swap.span_left = cM h.right h.span_right :=
    FullDiagonal.cM_congr _ _ _ _ fun i hi => by
      simp only [rotate_rotate, and_self]
  have gEntry : ent (cM h.turn.rot.swap.left h.turn.rot.swap.span_left)
      u (N - (u + p)) ≠ 0 := by rw [cm]; exact entryG
  have reach' : h.turn.rot.swap.ReachLE 0 := by
    intro i j hi hj hij
    rw [final_owner_opposite_readings_same h i j]
    exact reach i j hi hj hij
  have opened := final_owner_open_interval_of_strict_entry h.turn.rot.swap hp u0 room gCut gEntry
  have word := closedWord_wordX_wordY h.turn.rot.swap.left
  have choice := exists_item_of_cut word (a := u) u0
    (by rw [h.turn.rot.swap.span_left]; omega) gCut.2
  rcases choice with neutral | ⟨e, eN, item⟩
  · have gt := opened u le_rfl (by omega)
    change wordHeight (wordX (rotate (rotate G))) (wordY (rotate (rotate G))) u > 1 at gt
    have eq := neutral.2.2
    omega
  have eBound : u + p ≤ e := by
    by_contra no
    have gt := opened e (by have := item.lt; omega) (by omega)
    change wordHeight (wordX (rotate (rotate G))) (wordY (rotate (rotate G))) e > 1 at gt
    have eq := item.ret
    omega
  have eN' : e < N := by rwa [h.turn.rot.swap.span_left] at eN
  obtain ⟨A, I⟩ := exists_itemOf h.turn.rot.swap.left item eN
  let L := e - u
  have IU : ItemOf (rotate (rotate G)) u L A := by simpa [L] using I
  have pos : IsPositiveItem (wordX (rotate (rotate G))) (wordY (rotate (rotate G))) u (u + L) := by
    simpa [L, show u + (e - u) = e by have := item.lt; omega] using item
  obtain ⟨C, M, _⟩ := h.turn.rot.swap.reach_match_item reach' IU pos (by have := item.lt; dsimp [L]; omega)
  exact ⟨L, A, C, ⟨M⟩, by dsimp [L]; omega, by dsimp [L]; omega⟩

/-- At a genuine cost-owner on the other reading, the actual minimum and measured earlier
grades clear the transformed gauge strictly before the current grade.  The two opposite
arrays are identified entry by entry, and no current-grade period is assumed. -/
theorem final_early_other_owner_earlier_gauge {F G A C : Diagram} {N p n u r d L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (zd : n - u ≤ d)
    (fitCarrier : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 a = B a)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := C) h.turn.rot.swap u L)
    (wide : p ≤ L) :
    ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.rot.swap.left)) = 0 := by
  let W := fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
  have periodP : ∀ z a, W z (a + p) = W z a := fittedCompletion_periodic _ _ _ _
  have du := final_frequency_minimum_cost_floor
    (substXY_skew (PowerSeries.X * θ) (ent h.xM) h.ent_skew) pN periodP periodD minimum
    hu fitCarrier roff soff active
  have perD : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [W, periodD] using listPeriod_periodic (W 0) a
  have profile := final_regular_profile_of_initial hd perD B initial
  let C₀ : ZMod d → HField := fun x => -B x
  have oddC : ∀ x, C₀ (-x) = -C₀ x := by
    intro x
    simp only [C₀, odd, neg_neg]
  have leastC : ∀ s, (∀ x, C₀ (x + s) = C₀ x) → s = 0 := by
    intro s hs
    apply least s
    intro x
    exact neg_injective (hs x)
  have realProfile : ∀ b, 0 < b → b < N → (b < L ∨ u < b ∧ b < u + L) → ¬ d ∣ b →
      W 0 b = -C₀ b := by
    intro b _ _ _ boff
    simpa [C₀] using profile b boff
  have realRead := small_reads_leading_private h θ F₀ hp hdp C₀ base step realProfile
  have readOther : ∀ x, 0 < x → x < N → (x < L ∨ u < x ∧ x < u + L) → ¬ d ∣ x →
      Closeout.substRx θ h.turn.rot.swap x x = C₀ x := by
    intro x hx hN hxL hoff
    rw [final_early_other_substRx_same h θ]
    exact realRead x hx hN hxL hoff
  have reach' : h.turn.rot.swap.ReachLE 0 := by
    intro i j hi hj hij
    rw [final_owner_opposite_readings_same h i j]
    exact reach i j hi hj hij
  have ownerEnd : u + L < N := h.turn.rot.swap.span_left ▸ M.left.lt_span
  have tests := small_opening_tests_from_private h.turn.rot.swap hd (s := n - u - 1) (by omega)
    h2 wide ownerEnd du C₀ oddC leastC readOther (fun k l k0 kbound l0 ld loff => by
      rw [final_early_other_substRx_same h θ, final_early_other_substRx_same h θ]
      apply final_lagbridge_earlier_u_transfer h F₀ pN hu k0 (by omega) fitCarrier (by omega)
        roff soff active minimum fitPeriod)
  have gauge := small_opening_prefix h.turn.rot.swap hθ reach' M tests
  intro s s0 sz
  exact gauge s s0 (by omega)

/-- Proper conjugation on a real cost-owner of the **other** opposite reading gives the same
physical current-table price as the original reading.  The current owner coefficient and
both genuine leading entries are retained. -/
theorem final_early_other_owner_price {F G A C : Diagram} {N p n u v L : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (v0 : 0 < v)
    (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0)
    (M : Matched (D := A) (D' := C) h.turn.rot.swap u L)
    (gaugeEarlier : ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.rot.swap.left)) = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) -
        fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v =
      coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.rot.swap.left)) *
        (substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) -
          substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v)) := by
  have reach' : h.turn.rot.swap.ReachLE 0 := by
    intro i j hi hj hij
    rw [final_owner_opposite_readings_same h i j]
    exact reach i j hi hj hij
  have item := Closeout.substituted_item hθ reach' M
  have e := item.conj (j := v) (w := n - u) v0 (by omega)
  rw [sum_range_succ, sum_eq_single 0] at e
  rotate_left
  · intro s hs sne
    have hs' := mem_range.mp hs
    rw [gaugeEarlier s (Nat.pos_of_ne_zero sne) hs', zero_mul]
  · intro hbad
    exact (hbad (mem_range.mpr (by omega))).elim
  simp only [item.nu0, one_mul, Nat.add_zero, Nat.sub_zero] at e
  simp only [final_early_other_substRx_same h θ] at e
  unfold Closeout.substRx at e
  simp only [small_reads_subst_eq] at e
  have cur := final_lagbridge_fitted_two_entries (v := v) h (PowerSeries.X * θ) F₀ hu fit fitPeriod
  have e' : substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + u)) -
        substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + (n - u)) (N - v) +
      coeff (n - u) (Closeout.substGauge θ u (M.left.nu h.turn.rot.swap.left)) *
        (substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) -
          substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v)) = 0 := by
    simpa only [show u + v + (n - u) = v + n by omega,
      show u + v = v + u by omega, show v + u + (n - u) = v + n by omega,
      Nat.add_sub_cancel_right] using e
  linear_combination cur - e'

/-- Both opposite readings force the same private leading equality when the weight is on
`d`.  The readings are connected by their actual common physical matrix. -/
theorem final_early_other_owner_d_weight {F G A C : Diagram} {N p n u v L d : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (hθ : PowerSeries.constantCoeff θ = 1)
    (hu : u < n) (v0 : 0 < v) (fit : v + n ≤ N) (ownerFit : v + (n - u) < L)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := C) h.turn.rot.swap u L)
    (gaugeEarlier : ∀ s, 0 < s → s < n - u →
      coeff s (Closeout.substGauge θ u (M.left.nu h.turn.rot.swap.left)) = 0)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (dn : d ∣ n) (voff : ¬ p ∣ v) (vnoff : ¬ p ∣ v + n)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  let Y := substXY (PowerSeries.X * θ) (ent h.turn.xM)
  let W := fittedCompletion Y N p F₀
  have privateRead := fittedCompletion_private F₀ hp base step
  have per : ∀ a, W 0 (a + d) = W 0 a := fun a => by
    simpa [W, Y, periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) a
  have level := periodic_of_dvd per dn v
  have rawLevel : oppositeList Y N 0 (v + n) = oppositeList Y N 0 v := by
    rw [← privateRead (v + n) (by omega) vnoff, ← privateRead v (by omega) voff]
    exact level
  have skew := substXY_skew (PowerSeries.X * θ) (ent h.turn.xM) h.turn.ent_skew
  have leading : Y (v + n) (N - (v + n)) = Y v (N - v) := by
    unfold oppositeList at rawLevel
    simp only [Nat.add_zero] at rawLevel
    have s1 : Y (v + n) (N - (v + n)) = -Y (N - (v + n)) (v + n) :=
      skew (v + n) (N - (v + n))
    have s0 : Y v (N - v) = -Y (N - v) v := skew v (N - v)
    rw [s1, s0, rawLevel]
  have price := final_early_other_owner_price h F₀ hθ hu v0 fit ownerFit reach M gaugeEarlier fitPeriod
  change W (n - u) (v + u) - W (n - u) v = _ at price
  change W (n - u) (v + u) = W (n - u) v
  rw [show substXY (PowerSeries.X * θ) (ent h.turn.xM) (v + n) (N - (v + n)) =
      Y (v + n) (N - (v + n)) from rfl,
    show substXY (PowerSeries.X * θ) (ent h.turn.xM) v (N - v) = Y v (N - v) from rfl,
    leading, sub_self, mul_zero] at price
  exact sub_eq_zero.mp price

/-- If a genuine actual cut before `u` has no positive item opening there, the minimum's
early word fragment is necessarily the neutral singleton.  The other original word has the
same neutral singleton, by actual word agreement before the direct lag. -/
theorem final_early_no_positive_is_common_neutral {F G : Diagram} {N D u : ℕ}
    (h : Coequal F G N) (hDN : D < N) (u0 : 0 < u) (uD : u < D)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (cutF : IsCut F (u - 1))
    (noPositive : ¬ ∃ e, IsPositiveItem (wordX F) (wordY F) u e) :
    IsNeutralItem (wordX F) (wordY F) u ∧ IsNeutralItem (wordX G) (wordY G) u := by
  have choice := exists_item_of_cut (closedWord_wordX_wordY h.left) (a := u)
    u0 (by rw [h.span_left]; omega) cutF.2
  have neutral : IsNeutralItem (wordX F) (wordY F) u := by
    rcases choice with neutral | ⟨e, _, item⟩
    · exact neutral
    · exact (noPositive ⟨e, item⟩).elim
  have eq₁ := final_early_height_agreement h hDN low ne (u - 1) (by omega)
  have eq₂ := final_early_height_agreement h hDN low ne u uD
  refine ⟨neutral, u0, ?_, ?_⟩
  · change heightB G (u - 1) = 1
    rw [← eq₁]
    exact cutF.2
  · change heightB G u = 1
    rw [← eq₂]
    exact neutral.2.2

/-- An actual strict cost crossing on the other original word, plus the pre-lag cut,
constructs a genuine other-reading owner with both required size and current-entry fit.
The span margin is derived from `K≤p`, `2n≤p`, and `N≥4p`. -/
theorem final_early_other_placed_mover_owner {F G : Diagram} {N D p n u K v : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hu : u < n) (u0 : 0 < u) (uD : u < D) (hDN : D < N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (reach : h.turn.ReachLE 0) (cutF : IsCut F (u - 1))
    (entryG : ent (cM h.right h.span_right) u (N - (u + p)) ≠ 0)
    (Kp : 2 * K ≤ p) (vK : v < K) :
    ∃ (L : ℕ) (A C : Diagram), Nonempty (Matched (D := A) (D' := C) h.turn.rot.swap u L) ∧
      p ≤ L ∧ u + L < N ∧ v + n ≤ N ∧ v + (n - u) < L := by
  have cutG := (final_early_cut_iff h hDN u0 uD low ne).mp cutF
  obtain ⟨L, A, C, M, Lp, LN⟩ :=
    final_early_other_reading_matched h hp u0 (by omega) reach cutG entryG
  exact ⟨L, A, C, M, Lp, LN, by omega, by omega⟩

/-- A genuine cost-owner on the other reading closes the localized `d ∣ n` boundary at
every positive current-cycle representative, with both physical leading samples private.
The earlier owner gauge is derived from the real minimum and actual earlier-grade reads. -/
theorem final_early_other_owner_excludes_mover {F G A C : Diagram}
    {N p n u r d L v : ℕ} (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (wideN : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (zd : n - u ≤ d)
    (fitCarrier : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 a = B a)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (reach : h.turn.ReachLE 0) (M : Matched (D := A) (D' := C) h.turn.rot.swap u L)
    (Lp : p ≤ L)
    (mate : ∀ a, fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
      (n - u) (a + (N - r)) =
        fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) a)
    (v0 : 0 < v)
    (vK : v < listPeriod (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)))
    (dn : d ∣ n) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  have kp := final_mate_current_period_proper hp pN (show r ≤ N by omega) roff
    (fittedCompletion_periodic (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)) mate
  have gauge := final_early_other_owner_earlier_gauge h F₀ hp pN hd h2 hdp hθ hu zd fitCarrier
    roff soff active minimum periodD B odd least initial base step fitPeriod reach M Lp
  have voff : ¬ p ∣ v := Nat.not_dvd_of_pos_of_lt v0 (by omega)
  have vnoff : ¬ p ∣ v + n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact final_early_other_owner_d_weight h F₀ hp hθ hu v0 (by omega) (by omega) reach M gauge
    periodD dn voff vnoff base step fitPeriod

/-- A real pre-lag cut and a nonzero strict crossing on the other word seal the
localized `d ∣ n` boundary.  The crossing is an explicit physical placement
hypothesis, not a consequence of minimum weight. -/
theorem final_early_placed_cut_excludes_mover {F G : Diagram}
    {N D p n u r d v : ℕ} (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (wideN : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu : u < n) (u0 : 0 < u)
    (uD : u < D) (hDN : D < N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (zd : n - u ≤ d) (fitCarrier : r + u ≤ N)
    (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N u r ≠ 0)
    (minimum : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 a = B a)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (reach : h.turn.ReachLE 0) (cutF : IsCut F (u - 1))
    (entryG : ent (cM h.right h.span_right) u (N - (u + p)) ≠ 0)
    (mate : ∀ a, fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
      (n - u) (a + (N - r)) =
        fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) a)
    (v0 : 0 < v)
    (vK : v < listPeriod (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)))
    (dn : d ∣ n) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  have kp := final_mate_current_period_proper hp pN (show r ≤ N by omega) roff
    (fittedCompletion_periodic (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)) mate
  obtain ⟨L, A, C, ⟨M⟩, Lp, _, _, _⟩ :=
    final_early_other_placed_mover_owner h hp wideN hn hu u0 uD hDN low ne reach cutF entryG kp.2.2 vK
  exact final_early_other_owner_excludes_mover h F₀ hp pN wideN hn hd h2 hdp hθ hu zd
    fitCarrier roff soff active minimum periodD B odd least initial base step fitPeriod reach M Lp
    mate v0 vK dn

end SkewExistenceAyb.CyclicPass
