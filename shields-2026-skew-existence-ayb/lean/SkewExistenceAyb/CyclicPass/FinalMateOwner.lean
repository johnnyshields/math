/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateLagBridge
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Closeout.SubstitutedAlignment

/-!
# Physical owner selection at the minimum

The first strict carrier site `Q` and the positive post-span cost `u` are different dates.
The width lemma selects an owner at `Q`; a cost-owner requires its own actual cut and
open interval.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

variable {F G : Diagram} {N : ℕ}

/-- A nonzero positive-cost minimum carrier is a strictly **lower** normalized entry.
It is not a strict visible upper entry to which `exists_item_of_diag` can be applied. -/
theorem final_owner_minimum_entry_is_lower {X : ℕ → ℕ → HField} {N u r : ℕ}
    (u0 : 0 < u) (fit : r + u ≤ N) (active : carrierList X N u r ≠ 0) :
    ∃ i j, j < i ∧ i ≤ N ∧ j ≤ N ∧ X i (N - j) ≠ 0 := by
  refine ⟨N - r, N - (r + u), by omega, by omega, by omega, ?_⟩
  unfold carrierList at active
  simpa [show N - (N - (r + u)) = r + u by omega] using active

/-- The pre-grid width lemma selects an actual owner at the first active strict site `Q`.
The equality-width case is kept on whichever word owns it. -/
theorem final_owner_q_from_leading (h : Coequal F G N) {m p Q : ℕ}
    (hN : N = m + p) (hp : 0 < p) (below : VanishesBelow (ent h.xM) N m)
    (Q0 : 1 ≤ Q) (Qm : Q < m) (active : diagList (ent h.xM) m Q ≠ 0)
    (first : ∀ i < Q, diagList (ent h.xM) m i = 0) :
    ∃ L, p ≤ L ∧ L - p ≤ Q ∧ Q + L < N ∧
      (IsPositiveItem (wordX F) (wordY F) Q (Q + L) ∨
        IsPositiveItem (wordX G) (wordY G) Q (Q + L)) := by
  obtain ⟨L, pL, Lp, cover, _, _⟩ := h.width hN hp below Q0 Qm active first
  exact ⟨L, pL, Lp, cover.2.1, cover.1⟩

/-- The two coequal readings `(F,G*)` and `(G,F*)` define exactly the same physical
opposite contrast. -/
theorem final_owner_opposite_readings_same (h : Coequal F G N) (i j : ℕ) :
    ent h.turn.rot.swap.xM i j = ent h.turn.xM i j := by
  rw [h.turn.rot.ent_swap, h.turn.ent_rot, neg_neg]

/-- The pre-grid owner at `Q` is matched on one of the two genuine opposite readings.
This also covers the equality-width case; the two readings have identical opposite arrays. -/
theorem final_owner_q_matched_on_opposite (h : Coequal F G N) {m p Q : ℕ}
    (hN : N = m + p) (hp : 0 < p) (below : VanishesBelow (ent h.xM) N m)
    (Q0 : 1 ≤ Q) (Qm : Q < m) (active : diagList (ent h.xM) m Q ≠ 0)
    (first : ∀ i < Q, diagList (ent h.xM) m i = 0) (reach : h.turn.ReachLE 0) :
    ∃ L, p ≤ L ∧ Q + L < N ∧
      ((∃ A C, Nonempty (Matched (D := A) (D' := C) h.turn Q L)) ∨
       (∃ A C, Nonempty (Matched (D := A) (D' := C) h.turn.rot.swap Q L))) := by
  obtain ⟨L, pL, _, endfit, itemF | itemG⟩ :=
    final_owner_q_from_leading h hN hp below Q0 Qm active first
  · have endF : Q + L < span F := h.span_left.symm ▸ endfit
    obtain ⟨A, I⟩ := exists_itemOf h.turn.left itemF endF
    have I' : ItemOf F Q L A := by simpa using I
    obtain ⟨C, M, _⟩ := h.turn.reach_match_item reach I' itemF (by omega)
    exact ⟨L, pL, endfit, Or.inl ⟨A, C, ⟨M⟩⟩⟩
  · have itemG' : IsPositiveItem (wordX (rotate (rotate G))) (wordY (rotate (rotate G)))
        Q (Q + L) := by simpa only [rotate_rotate] using itemG
    have reach' : h.turn.rot.swap.ReachLE 0 := by
      intro i j hi hj hij
      rw [final_owner_opposite_readings_same h i j]
      exact reach i j hi hj hij
    have endG : Q + L < span (rotate (rotate G)) := by
      rw [rotate_rotate, h.span_right]
      exact endfit
    obtain ⟨A, I⟩ := exists_itemOf h.turn.rot.swap.left itemG' endG
    have I' : ItemOf (rotate (rotate G)) Q L A := by simpa using I
    obtain ⟨C, M, _⟩ := h.turn.rot.swap.reach_match_item reach' I' itemG' (by omega)
    exact ⟨L, pL, endfit, Or.inr ⟨A, C, ⟨M⟩⟩⟩

/-- On the raw reach-zero opposite reading, the strict individual entry at the proposed
cost-owner is the same on both actual words.  This equality is pre-grid and does not make
that common entry nonzero. -/
theorem final_owner_cost_strict_entries_agree {F G : Diagram} {N p u : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (room : u + p ≤ N)
    (reach : h.turn.ReachLE 0) :
    ent (cM h.turn.left h.turn.span_left) u (N - (u + p)) =
      ent (cM h.turn.right h.turn.span_right) u (N - (u + p)) := by
  have z := reach.entry (i := u) (j := u + p) (by omega) room
  rw [h.turn.ent_xM, sub_eq_zero] at z
  exact z.symm

/-- A single actual strict individual entry at `u` reaches at least `u+p`.  Together with
the genuine cut immediately before `u`, it forces the early interval needed for a
cost-owner.  This is an individual kernel entry, not the zero contrast diagonal. -/
theorem final_owner_open_interval_of_strict_entry {F G : Diagram} {N p u : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (cut : IsCut F (u - 1))
    (entry : ent (cM h.left h.span_left) u (N - (u + p)) ≠ 0) :
    ∀ i, u ≤ i → i < u + p → 1 < heightB F i := by
  obtain ⟨a, b, au, ub, item, _⟩ :=
    exists_item_of_cM_ne_zero h.left h.span_left u0 (by omega) room entry
  have aeq : a = u := by
    by_contra hne
    have aBelow : a ≤ u - 1 := by omega
    have belowB : u - 1 < b := by omega
    have z := item.above (u - 1) aBelow belowB
    have cutEq := cut.2
    change wordHeight (wordX F) (wordY F) (u - 1) = 1 at cutEq
    omega
  subst a
  intro i ui ib
  exact item.above i ui (by omega)

/-- Distinct genuine positive items on the same word cannot overlap: a cost-owner beginning
before the `Q`-owner must finish before the cut at `Q`. -/
theorem final_owner_items_separated {F : Diagram} {u L Q J : ℕ}
    (cost : IsPositiveItem (wordX F) (wordY F) u (u + L))
    (ownerQ : IsPositiveItem (wordX F) (wordY F) Q (Q + J)) (before : u < Q) :
    u + L < Q := by
  by_contra h
  have h1 : u ≤ Q - 1 := by omega
  have h2 : Q - 1 < u + L := by omega
  have openH := cost.above (Q - 1) h1 h2
  have cutH := ownerQ.cut
  omega

/-- In the near-`Q` case, the proposed earlier strict-entry route is impossible on the
same word: its `p`-long interval would cross the genuine cut before the `Q`-owner. -/
theorem final_owner_cost_strict_entry_conflicts_near_Q {F G : Diagram} {N p u Q J : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (cut : IsCut F (u - 1))
    (ownerQ : IsPositiveItem (wordX F) (wordY F) Q (Q + J))
    (before : u < Q) (near : Q ≤ u + p) :
    ent (cM h.left h.span_left) u (N - (u + p)) = 0 := by
  by_contra entry
  have openThrough := final_owner_open_interval_of_strict_entry h hp u0 room cut entry
  have gt := openThrough (Q - 1) (by omega) (by omega)
  change wordHeight (wordX F) (wordY F) (Q - 1) > 1 at gt
  have cutQ := ownerQ.cut
  omega

/-- If the actual `Q`-owner starts at `Q=p` on `F`, the proposed strict-row producer at
the earlier cost is forced to be zero.  Thus that producer is not a universal consequence
of the pre-grid data. -/
theorem final_owner_Q_eq_p_blocks_cost_strict_entry {F G : Diagram} {N p n u J : ℕ}
    (h : Coequal F G N) (hn : 2 * n ≤ p) (u0 : 0 < u) (hu : u < n)
    (room : u + p < N) (cut : IsCut F (u - 1))
    (ownerQ : IsPositiveItem (wordX F) (wordY F) p (p + J)) :
    ent (cM h.left h.span_left) u (N - (u + p)) = 0 :=
  final_owner_cost_strict_entry_conflicts_near_Q h (by omega) u0 room cut ownerQ
    (by omega) (by omega)

/-- In the near-`Q` case, the proposed strict-entry producer is zero on **both** actual
opposite-reading words.  The true contrast-zero statement does not hide a nonzero common
crossing entry. -/
theorem final_owner_near_Q_both_cost_entries_zero {F G : Diagram} {N p u Q J : ℕ}
    (h : Coequal F G N) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (reach : h.turn.ReachLE 0) (cut : IsCut F (u - 1))
    (ownerQ : IsPositiveItem (wordX F) (wordY F) Q (Q + J))
    (before : u < Q) (near : Q ≤ u + p) :
    ent (cM h.turn.left h.turn.span_left) u (N - (u + p)) = 0 ∧
      ent (cM h.turn.right h.turn.span_right) u (N - (u + p)) = 0 := by
  have zero := final_owner_cost_strict_entry_conflicts_near_Q h hp u0 room cut ownerQ before near
  have equal := final_owner_cost_strict_entries_agree (p := p) (u := u) h hp room.le reach
  constructor
  · exact zero
  · rw [← equal]
    exact zero

/-- The cost `u` of the minimum precedes the original strict site `Q≥p`; the owner at `Q`
cannot simply be reused as an owner opening at `u`. -/
theorem final_owner_cost_precedes_Q {p n u Q : ℕ}
    (hn : 2 * n ≤ p) (hu : u < n) (pQ : p ≤ Q) : u < Q := by omega

/-- A `Q`-translated comparison with `p ∣ Q` reads an already measured `p`-multiple step
of the completed list.  It is not the missing `u`-step when `u<Q`. -/
theorem final_owner_Q_step_already_measured {Y : ℕ → ℕ → HField} {N p Q : ℕ}
    (F₀ : ℕ → HField) (pQ : p ∣ Q) (z v : ℕ) :
    fittedCompletion Y N p F₀ z (v + Q) = fittedCompletion Y N p F₀ z v :=
  periodic_of_dvd (fittedCompletion_periodic Y N p F₀ z) pQ v

/-- At a positive minimum cost the actual opposite leading contrast at that cost is zero.
The zero is a true private physical entry, not a filled shared-axis value. -/
theorem final_owner_cost_leading_contrast_zero {X Y : ℕ → ℕ → HField}
    {N p n u r d : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (hp : 0 < p) (pN : p ∣ N) (hn : 2 * n ≤ p) (hu0 : 0 < u) (hu : u < n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList X N u r ≠ 0)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (minimum : MinWeight (carrierList X N) (fittedCompletion Y N p F₀) n p)
    (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b) :
    oppositeList Y N 0 u = 0 ∧ Y u (N - u) = 0 := by
  have du := final_frequency_minimum_cost_floor skX pN (fittedCompletion_periodic Y N p F₀)
    periodD minimum hu fit roff soff active
  have uoff : ¬ p ∣ u := Nat.not_dvd_of_pos_of_lt hu0 (by omega)
  have uN : u ≤ N := by omega
  have raw := final_physical_true_private_grid_zero F₀ hp periodD hzero du uN uoff base step
  refine ⟨raw, ?_⟩
  unfold oppositeList at raw
  simp only [Nat.add_zero] at raw
  rw [skY, raw, neg_zero]

/-- The exact early word condition needed for a cost-owner: a true cut before `u`, followed
by an actual positive interval staying above height one through `u+p-1`.  This creates the
owner and matches it on the raw opposite reading, without using a final grid. -/
theorem final_owner_cost_from_open_interval {F G : Diagram} {N p u : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (reach : h.turn.ReachLE 0) (cut : IsCut F (u - 1))
    (openThrough : ∀ i, u ≤ i → i < u + p → 1 < heightB F i) :
    ∃ (L : ℕ) (A C : Diagram), ∃ M : Matched (D := A) (D' := C) h.turn u L,
      p ≤ L ∧ u + L < N ∧
      ∀ j w, 0 < j → j + w < L →
        ∑ s ∈ range (w + 1), coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) *
          (Closeout.substRx θ h.turn (u + j + w) (u + j + s) -
            Closeout.substRx θ h.turn (j + w - s) j) = 0 := by
  have word := closedWord_wordX_wordY h.left
  have choice := exists_item_of_cut word (a := u) u0 (by rw [h.span_left]; omega) cut.2
  rcases choice with neutral | ⟨e, eN, item⟩
  · have gt := openThrough u le_rfl (by omega)
    change wordHeight (wordX F) (wordY F) u > 1 at gt
    have eq : wordHeight (wordX F) (wordY F) u = 1 := neutral.2.2
    omega
  have eN' : e < N := by rwa [h.span_left] at eN
  have endRoom : u + p ≤ e := by
    by_contra nope
    have gt := openThrough e (by have := item.lt; omega) (by omega)
    change wordHeight (wordX F) (wordY F) e > 1 at gt
    have ret := item.ret
    omega
  obtain ⟨A, I⟩ := exists_itemOf h.turn.left item eN
  let L := e - u
  have IU : ItemOf F u L A := by simpa [L] using I
  have pos : IsPositiveItem (wordX F) (wordY F) u (u + L) := by
    simpa [L, show u + (e - u) = e by have := item.lt; omega] using item
  obtain ⟨C, M, _⟩ := h.turn.reach_match_item reach IU pos (by have := item.lt; dsimp [L]; omega)
  have owner := Closeout.substituted_item hθ reach M
  refine ⟨L, A, C, M, by dsimp [L]; omega, by dsimp [L]; omega, ?_⟩
  intro j w j0 jw
  simpa using owner.conj (j := j) (w := w) j0 (by omega)

/-- The exact replacement for the unavailable cost-owner is a true cut before `u` and a
nonzero strict **individual** kernel entry crossing from `u` to `u+p`.  It yields a matched
cost-owner without assuming the final carrier grid. -/
theorem final_owner_cost_matched_of_strict_entry {F G : Diagram} {N p u : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField}
    (hθ : PowerSeries.constantCoeff θ = 1) (hp : 0 < p) (u0 : 0 < u) (room : u + p < N)
    (reach : h.turn.ReachLE 0) (cut : IsCut F (u - 1))
    (entry : ent (cM h.left h.span_left) u (N - (u + p)) ≠ 0) :
    ∃ (L : ℕ) (A C : Diagram), ∃ M : Matched (D := A) (D' := C) h.turn u L,
      p ≤ L ∧ u + L < N ∧
      ∀ j w, 0 < j → j + w < L →
        ∑ s ∈ range (w + 1), coeff s (Closeout.substGauge θ u (M.left.nu h.turn.left)) *
          (Closeout.substRx θ h.turn (u + j + w) (u + j + s) -
            Closeout.substRx θ h.turn (j + w - s) j) = 0 := by
  exact final_owner_cost_from_open_interval h hθ hp u0 room reach cut
    (final_owner_open_interval_of_strict_entry h hp u0 room cut entry)

/-- Under the explicit earlier cut and strict individual entry, the actual minimum supplies
the cost-owner required by the `d ∣ n` bridge.  The moving representative is fitted on the
owner and both leading samples are proved private from the actual current-period bound. -/
theorem final_owner_d_weight_exit_of_strict_entry {F G : Diagram}
    {N p n u r v d : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (wideN : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hθ : PowerSeries.constantCoeff θ = 1) (hu0 : 0 < u) (hu : u < n) (zd : n - u ≤ d)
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
    (reach : h.turn.ReachLE 0) (cut : IsCut F (u - 1))
    (entry : ent (cM h.left h.span_left) u (N - (u + p)) ≠ 0)
    (mate : ∀ a, fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀
      (n - u) (a + (N - r)) =
        fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) a)
    (v0 : 0 < v)
    (vK : v < listPeriod (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)))
    (dn : d ∣ n) :
    fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) (v + u) =
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u) v := by
  have room : u + p < N := by omega
  obtain ⟨L, A, C, M, Lp, _, _⟩ :=
    final_owner_cost_matched_of_strict_entry h hθ hp hu0 room reach cut entry
  have kp := final_mate_current_period_proper hp pN (show r ≤ N by omega) roff
    (fittedCompletion_periodic (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ (n - u)) mate
  have vpos : 0 < v + n := by omega
  have voff : ¬ p ∣ v := Nat.not_dvd_of_pos_of_lt v0 (by omega)
  have vnoff : ¬ p ∣ v + n := Nat.not_dvd_of_pos_of_lt vpos (by omega)
  exact final_lagbridge_actual_owner_d_weight_exit h F₀ hp pN hd h2 hdp hθ hu zd fitCarrier
    roff soff active minimum periodD B odd least initial base step fitPeriod reach M Lp v0
    (by omega) (by omega) dn voff vnoff

/-- In the localized direct-row branch `D=L_n=N-r`, the minimum cost lies before both the
true lag and the strict owner at `Q`.  The two dates are not interchangeable. -/
theorem final_owner_localized_dates {p n u Q D L : ℕ}
    (uN : u < n) (nL : n < L) (DL : D = L) (hn : 2 * n ≤ p) (pQ : p ≤ Q) :
    u < D ∧ u < Q := by omega

/-- In Sol's localized geometry the actual minimum coefficient is on the true direct lag
row `D` and at its transverse post `u`; this is just the physical entry, not an inferred
width or cap amplitude. -/
theorem final_owner_localized_minimum_entry {X : ℕ → ℕ → HField} {N u r D : ℕ}
    (loc : N - r = D) (active : carrierList X N u r ≠ 0) :
    X D (r + u) ≠ 0 := by
  unfold carrierList at active
  rwa [loc] at active

/-- The four genuine terminal carrier zeros read after the localized lag row.  Their output
coordinates differ from the current opposite-table outputs; an additional cross-array
identity is needed to relate them. -/
theorem final_owner_localized_terminal_coordinates
    {X : ℕ → ℕ → HField} {N n u r D j p : ℕ}
    (skX : ∀ a b, X a b = -X b a) (hu : u < n) (fit : r + u ≤ N)
    (loc : N - r = D)
    (zj : carrierList X N n j = 0) (zjp : carrierList X N n (j + p) = 0)
    (zqj : carrierList X N n ((N - u - r) + j) = 0)
    (zqjp : carrierList X N n ((N - u - r) + j + p) = 0) :
    X (j + n) (N - j) = 0 ∧ X (j + p + n) (N - (j + p)) = 0 ∧
      X (D + (n - u) + j) (N - ((N - u - r) + j)) = 0 ∧
      X (D + (n - u) + j + p) (N - ((N - u - r) + j + p)) = 0 := by
  unfold carrierList at zj zjp zqj zqjp
  rw [skX] at zj zjp zqj zqjp
  have hidx : (N - u - r) + j + n = D + (n - u) + j := by omega
  have hidxp : (N - u - r) + j + p + n = D + (n - u) + j + p := by omega
  rw [hidx] at zqj
  rw [hidxp] at zqjp
  exact ⟨neg_eq_zero.mp zj, neg_eq_zero.mp zjp, neg_eq_zero.mp zqj, neg_eq_zero.mp zqjp⟩

/-- When the current opposite-table rows happen to lie below the localized direct lag, they
are strictly before both tested owner-terminal rows.  This records the real index gap without
claiming any relationship between the direct and opposite matrices. -/
theorem final_owner_localized_row_separation {n u v D j p : ℕ}
    (hu : u < n) (j0 : 0 < j) (cut : v + n < D) :
    v + (n - u) < D ∧ v + n < D ∧
      D < D + (n - u) + j ∧ D < D + (n - u) + j + p := by omega

end SkewExistenceAyb.CyclicPass
