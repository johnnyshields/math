/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedLowerSecondMixed
import SkewExistenceAyb.FirstGrid.HighPhaseAssembly

/-!
# Predecessor reads at a tied lower grade (`subsec:tied-first`)

Only earlier actual cap support, fitted regular steps, and the real leading
grid profile are used. The grid orientation is handled by the singular
producer, not by a private-leg transfer.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {d n a e N M P s : ℕ} {X Y : ℕ → ℕ → HField}
variable {F : ZMod d → HField} {B : ℤ → HField}

/-- Every earlier singular grid read is produced by its actual two-grid
station from the preceding cap family, including the last fitted age. -/
theorem lower_singular_from_caps [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      a < g ∧ (x = d ∨ q = d))
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i)
    {h i : ℕ} (h0 : 0 < h) (hs : h + a < s) (iM : i < M) :
    X (n - i * d) (a + i * d + h) = X n (a + h) := by
  have := S.a_pos
  have off : ¬d ∣ a + h := by
    intro div
    have := Nat.le_of_dvd (by omega : 0 < a + h) div
    omega
  have T : SiteArrays.TiedArrays d n a h N X Y := by
    refine ⟨S, (by omega), off, Xbelow, lead, ?_, ?_⟩
    · intro x y g g0 gh total nz
      exact prior g g0 (by omega) x y total nz
    · intro x y total nz
      exact (prior (a + h) (by omega) (by omega) x y (by omega) nz).2
  exact SiteArrays.tied_singular T grid three pdiv pM sampleB odd periodB firstB active iM

/-- The precise predecessor fields for the active-lower contract. Earlier
regular reads are explicit; every singular read is constructed from the
actual earlier caps by `lower_singular_from_caps`. -/
theorem lower_active_from_history [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (_four : 4 * d ≤ n) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      a < g ∧ (x = d ∨ q = d))
    (regular : ∀ h, 0 < h → h + a < s → ∀ j,
      ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
      X (n + a - j) (j + h) = X (n + a - (j + d)) (j + d + h))
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) :
    ActiveLowerGrades d n a N s X Y := by
  have := S.a_pos
  have := S.a_lt
  refine ⟨S, lead, ?_, ?_⟩
  · intro g v g0 gs off nz
    unfold lift zEntry at nz
    split_ifs at nz with c
    swap
    · exact absurd rfl nz
    rw [Int.toNat_natCast] at nz
    obtain ⟨ag, cap | cap⟩ := prior g g0 gs _ _ (by omega) nz
    · exact ⟨ag, by omega⟩
    · exact absurd (cap ▸ dvd_rfl) off
  · intro g v g0 gs off nz u du uA ow
    have ag : a < g := by
      unfold lift zEntry at nz
      split_ifs at nz with c
      swap
      · exact absurd rfl nz
      rw [Int.toNat_natCast] at nz
      exact (prior g g0 gs _ _ (by omega) nz).1
    set h := s - g with hh
    have h0 : 0 < h := by omega
    have hs : h + a < s := by omega
    by_cases ugrid : d ∣ u
    swap
    · have st := regular h h0 hs (n + a - u)
        (by rwa [show n + a - (n + a - u) = u by omega])
        (by
          intro c
          refine ow ?_
          rw [show n + a + d + h - u = (n + a - u + h) + d by omega]
          exact dvd_add c dvd_rfl)
        (by omega)
      rw [show n + a - (n + a - u) = u by omega,
        show n + a - (n + a - u + d) = u - d by omega] at st
      rw [show n + a + h - (u - d) = n + a - u + d + h by omega,
        show n + a + h - u = n + a - u + h by omega]
      exact st.symm
    have un : u ≤ n := by
      by_contra c
      have z := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub ugrid S.d_n) (by omega : u - n < d)
      omega
    obtain ⟨i, hi⟩ : d ∣ n - u := Nat.dvd_sub S.d_n ugrid
    rw [Nat.mul_comm] at hi
    have iM : i + 1 < M := by
      by_contra c
      have mul := Nat.mul_le_mul_right d (show M ≤ i + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at mul
      omega
    have one := lower_singular_from_caps S sd Xbelow lead prior grid three pdiv pM sampleB
      odd periodB firstB active h0 hs (i := i) (by omega)
    have two := lower_singular_from_caps S sd Xbelow lead prior grid three pdiv pM sampleB
      odd periodB firstB active h0 hs (i := i + 1) iM
    rw [show n - i * d = u by omega,
      show a + i * d + h = n + a + h - u by omega] at one
    rw [Nat.add_mul, Nat.one_mul, show n - (i * d + d) = u - d by omega,
      show a + (i * d + d) + h = n + a + h - (u - d) by omega] at two
    rw [one, two]

/-- An actual private entry below total `n+a+s` is unchanged by a fresh
cost-`s` common substitution. This includes the exceptional older list;
any one-sided source would be an old grid entry, while two shifts would
fall below the old total. -/
theorem lower_private_entry_preserved [NeZero d]
    (S : SiteArrays d n a N X Y)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (as : a < s) (θ : HField) {i j : ℕ}
    (total : i + j < n + a + s) (oi : ¬d ∣ i) (oj : ¬d ∣ j) :
    substXY (shift θ s) X i j = X i j := by
  have s0 : 0 < s := by have := S.a_pos; omega
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ (by omega : 1 ≤ s)
  unfold substXY
  rw [sum_eq_single i, sum_eq_single j, powC_self h0 h1, powC_self h0 h1, one_mul, one_mul]
  · intro q hq ne
    have qj := mem_range.1 hq
    by_cases close : j < q + s
    · rw [powC_shift θ s close, ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
    · by_cases z : X i q = 0
      · rw [z, mul_zero]
      · exfalso
        exact oi ((S.X_old i q (by omega) z).1)
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · intro p hp pne
    have pi := mem_range.1 hp
    refine sum_eq_zero fun q hq => ?_
    have qj := mem_range.1 hq
    by_cases close : i < p + s
    · rw [powC_shift θ s close, ite_eq_right (Ne.symm pne), zero_mul, zero_mul]
    · by_cases closeq : j < q + s
      · rw [powC_shift θ s closeq]
        by_cases eq : j = q
        · subst q
          by_cases z : X p j = 0
          · rw [z, mul_zero]
          · exfalso
            exact oj ((S.X_old p j (by omega) z).2)
        · rw [ite_eq_right eq, mul_zero, zero_mul]
      · rw [Xbelow p q (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c

 
/-- All earlier regular comparisons survive the actual fresh common
change, even when their list total is above `n+s`. -/
theorem lower_regular_history_preserved [NeZero d]
    (S : SiteArrays d n a N X Y)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (as : a < s) (θ : HField)
    {h : ℕ} (hs : h < s)
    (regular : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
      X (n + a - j) (j + h) = X (n + a - (j + d)) (j + d + h)) :
    ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
      substXY (shift θ s) X (n + a - j) (j + h) =
        substXY (shift θ s) X (n + a - (j + d)) (j + d + h) := by
  intro j oj partner room
  have oj' : ¬d ∣ n + a - (j + d) := by
    intro div
    apply oj
    have h := dvd_add div (dvd_rfl : d ∣ d)
    rwa [show n + a - (j + d) + d = n + a - j by omega] at h
  have partner' : ¬d ∣ j + d + h := by
    intro div
    apply partner
    have t := Nat.dvd_sub div (dvd_rfl : d ∣ d)
    rwa [show j + d + h - d = j + h by omega] at t
  rw [lower_private_entry_preserved S Xbelow as θ (by omega) oj partner,
    lower_private_entry_preserved S Xbelow as θ (by omega) oj' partner']
  exact regular j oj partner room

 
/-- Earlier actual cap grades survive a fresh common change at the current
cost, including both cap orientations. -/
theorem lower_cap_history_preserved
    (Ybelow : ∀ x q, x + q < n → Y x q = 0) (s0 : 0 < s)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      a < g ∧ (x = d ∨ q = d)) (θ : HField) :
    ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      substXY (shift θ s) Y x q ≠ 0 → a < g ∧ (x = d ∨ q = d) := by
  intro g g0 gs x q total nz
  rw [substXY_eq_of_lt θ s0 Ybelow (by omega)] at nz
  exact prior g g0 gs x q total nz

/-- An earlier singular grid read survives because its entire list lies
strictly below the current changed total. -/
theorem lower_singular_history_preserved
    (Xbelow : ∀ x q, x + q < n → X x q = 0) (s0 : 0 < s)
    (grid : n = M * d) (θ : HField) {h i : ℕ}
    (hs : h + a < s) (iM : i < M)
    (read : X (n - i * d) (a + i * d + h) = X n (a + h)) :
    substXY (shift θ s) X (n - i * d) (a + i * d + h) =
      substXY (shift θ s) X n (a + h) := by
  have bound : i * d ≤ n := by
    have mul := Nat.mul_le_mul_right d (show i ≤ M by omega)
    rw [grid]
    omega
  rw [substXY_eq_of_lt θ s0 Xbelow (by omega),
    substXY_eq_of_lt θ s0 Xbelow (by omega)]
  exact read

 
/-- One symbolic lower step from the exact earlier cap and regular history.
The fresh common change preserves every earlier regular comparison,
including exceptional old grid sources, and produces the current cap and
regular step. The physical post prefix remains on the same changed table. -/
theorem lower_history_normalized_step [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (as : a < s) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + s - 1 → Y x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      a < g ∧ (x = d ∨ q = d))
    (prevnorm : ∀ g, 0 < g → g < s → Y (n - d) (d + g) = 0)
    (regular : ∀ h, 0 < h → h < s → ∀ j,
      ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
      X (n + a - j) (j + h) = X (n + a - (j + d)) (j + d + h))
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      ActiveLowerGrades d n a N s (substXY (shift θ s) X) (substXY (shift θ s) Y) ∧
      substXY (shift θ s) Y (n - d) (d + s) = 0 ∧
      (∀ g, 0 < g → g ≤ s → ∀ x q, x + q = n + g →
        substXY (shift θ s) Y x q ≠ 0 → a < g ∧ (x = d ∨ q = d)) ∧
      (∀ g, 0 < g → g ≤ s → substXY (shift θ s) Y (n - d) (d + g) = 0) ∧
      (∀ h, 0 < h → h ≤ s → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
        substXY (shift θ s) X (n + a - j) (j + h) =
          substXY (shift θ s) X (n + a - (j + d)) (j + d + h)) ∧
      (∀ h, 0 < h → h + a < s → ∀ i < M,
        substXY (shift θ s) X (n - i * d) (a + i * d + h) =
          substXY (shift θ s) X n (a + h)) ∧
      (∀ x q, x < d → substXY (shift θ s) Y x q = 0) ∧
      (∀ x q, d < x → x ≤ d + s - 1 → substXY (shift θ s) Y x q = 0) ∧
      (∀ i j, i + j < n + s →
        substXY (shift θ s) X i j = X i j ∧ substXY (shift θ s) Y i j = Y i j) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ s) X u v = profile (-(u : ℤ)) := by
  have := S.a_pos
  have := S.a_lt
  have L := lower_active_from_history S four sd Xbelow lead prior
    (fun h h0 hs => regular h h0 (by omega)) grid three pdiv pM sampleB odd periodB firstB active
  have prior' : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      x = d ∨ q = d := fun g g0 gs x q total nz => (prior g g0 gs x q total nz).2
  obtain ⟨θ, norm, caps, step, low, rows, keep, pulse⟩ :=
    lower_raw_normalized_support L four as sd Xbelow rowbelow post prior' pivot disjoint cycle
      values profile slice
  have L' := lower_active_transport L four as Xbelow θ
  refine ⟨θ, L', norm, ?_, ?_, ?_, ?_, low, rows, keep, pulse⟩
  · intro g g0 gs x q total nz
    by_cases now : g = s
    · subst g
      exact ⟨as, caps x q total nz⟩
    · have old := lower_cap_history_preserved S.Y_below (by omega) prior θ
      exact old g g0 (by omega) x q total nz
  · intro g g0 gs
    by_cases now : g = s
    · simpa [now] using norm
    · rw [(keep (n - d) (d + g) (by omega)).2]
      exact prevnorm g g0 (by omega)
  · intro h h0 hs j oj partner room
    by_cases now : h = s
    · subst h
      exact step j oj partner room
    · exact lower_regular_history_preserved S Xbelow as θ (by omega)
        (regular h h0 (by omega)) j oj partner room
  · intro h h0 hs i iM
    have read := lower_singular_from_caps S sd Xbelow lead prior grid three pdiv pM sampleB
      odd periodB firstB active h0 hs iM
    exact lower_singular_history_preserved Xbelow (by omega) grid θ hs iM read

 
/-- The literal common shift composed with the current physical series
retains its normalized linear coefficient on both tables. -/
theorem lower_history_composite {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (s0 : 0 < s) (θ : HField) :
    PowerSeries.constantCoeff (PowerSeries.subst (shift θ s) Ψ) = 0 ∧
      coeff 1 (PowerSeries.subst (shift θ s) Ψ) = 1 := by
  have h0 := constantCoeff_shift θ s
  have val : ∀ i a, powC (PowerSeries.subst (shift θ s) Ψ) i a =
      ∑ p ∈ range (i + 1), powC (shift θ s) i p * powC Ψ p a := powC_subst h0
  constructor
  · have h := val 0 1
    rw [sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt zero (by omega), mul_zero] at h
    rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  · have h := val 1 1
    rw [sum_range_succ, sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt zero (by omega),
      mul_zero, zero_add, powC_self h0 (coeff_one_shift θ s0), one_mul] at h
    simp only [powC, pow_one] at h
    rw [h, one]

 
/-- One symbolic physical lower stage on the two actual coequal tables.
The earlier active contract is produced from caps and regular history; the
current common change, cap/step, and next whole post prefix are conclusions. -/
theorem lower_history_physical_step {F₀ G₀ : Diagram} {N n d a e M P s : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (a0 : 0 < a) (ae : a ≤ e) (es : e < s) (sd : s < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (lead : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (post : ∀ x q, d < x → x ≤ d + s - 1 → substXY Ψ (ent h.xM) x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      substXY Ψ (ent h.xM) x q ≠ 0 → a < g ∧ (x = d ∨ q = d))
    (prevnorm : ∀ g, 0 < g → g < s → substXY Ψ (ent h.xM) (n - d) (d + g) = 0)
    (regular : ∀ g, 0 < g → g < s → ∀ j,
      ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
      substXY Ψ (ent h.turn.xM) (n + a - j) (j + g) =
        substXY Ψ (ent h.turn.xM) (n + a - (j + d)) (j + d + g))
    (sampleB : ∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ))) :
    ∃ θ : HField, ∃ Φ : PowerSeries HField,
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      (∀ (Z : ℕ → ℕ → HField) i j,
        substXY Φ Z i j = substXY (shift θ s) (substXY Ψ Z) i j) ∧
      SiteArrays d n a N (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) ∧
      (∀ i j, i + j < n + s →
        substXY Φ (ent h.turn.xM) i j = substXY Ψ (ent h.turn.xM) i j ∧
          substXY Φ (ent h.xM) i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ g, 0 < g → g ≤ s → substXY Φ (ent h.xM) (n - d) (d + g) = 0) ∧
      (∀ g, 0 < g → g ≤ s → ∀ x q, x + q = n + g →
        substXY Φ (ent h.xM) x q ≠ 0 → a < g ∧ (x = d ∨ q = d)) ∧
      (∀ g, 0 < g → g ≤ s → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
        substXY Φ (ent h.turn.xM) (n + a - j) (j + g) =
          substXY Φ (ent h.turn.xM) (n + a - (j + d)) (j + d + g)) ∧
      (∀ x q, x < d → substXY Φ (ent h.xM) x q = 0) ∧
      (∀ l, 0 < l → l ≤ s → ∀ j, ent h.xM (d + l) j = 0) ∧
      (∀ x q, d < x → x ≤ d + s → substXY Φ (ent h.xM) x q = 0) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY Φ (ent h.turn.xM) u v = profile (-(u : ℤ)) := by
  have rawX : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j ij =>
    belowX i j (by omega) (by omega) ij
  have Xbelow : ∀ i j, i + j < n → substXY Ψ (ent h.turn.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero rawX total
  have skewY := substXY_skew Ψ (ent h.xM) h.ent_skew
  have sampleB' : ∀ i ≤ M, B i = substXY Ψ (ent h.xM) (n - i * d) (i * d) := by
    intro i hi
    have val := sampleB i hi
    unfold zEntry at val
    simpa only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] using val
  have samp1 := sampleB' 1 (by omega)
  have pivot1 : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
    intro z
    simp only [Nat.one_mul, Int.natCast_one] at samp1
    rw [z] at samp1
    exact firstB samp1
  have pivot2 : substXY Ψ (ent h.xM) d (n - d) ≠ 0 := by
    rw [skewY]
    exact neg_ne_zero.2 pivot1
  obtain ⟨A, dA, An, activeA⟩ :=
    lower_repeated_interior skewY nM three pdiv pM sampleB' periodB firstB
  obtain ⟨θ, L', norm, caps, norms, regs, sings, low, rows, keep, pulse⟩ :=
    lower_history_normalized_step S four (by omega) sd Xbelow lead rowbelow post prior prevnorm
      regular pivot2 disjoint cycle values nM three pdiv pM sampleB odd periodB firstB active
      profile slice
  obtain ⟨Φ, Φ0, Φ1, comp0⟩ := lower_first_composite (e := s - 1) zero one θ
  have comp : ∀ (Z : ℕ → ℕ → HField) i j,
      substXY Φ Z i j = substXY (shift θ s) (substXY Ψ Z) i j := by
    intro Z i j
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using comp0 Z i j
  have gridΦ : ∀ i j, i + j = n → substXY Φ (ent h.xM) i j ≠ 0 → d ∣ i := by
    intro i j total nz
    rw [comp, (keep i j (by omega)).2] at nz
    exact lead i j total nz
  have bandΦ : ∀ i j, n < i + j → i + j ≤ n + e → substXY Φ (ent h.xM) i j = 0 := by
    intro i j lo hi
    rw [comp, (keep i j (by omega)).2]
    exact band i j lo hi
  have pivotΦ : substXY Φ (ent h.xM) d (n - d) ≠ 0 := by
    rw [comp, (keep d (n - d) (by omega)).2]
    exact pivot2
  have activeΦ : substXY Φ (ent h.xM) A (n - A) ≠ 0 := by
    rw [comp, (keep A (n - A) (by omega)).2]
    exact activeA
  have normΦ : ∀ u, e < u → u ≤ s → substXY Φ (ent h.xM) (n - d) (d + u) = 0 := by
    intro u ue us
    rw [comp]
    exact norms u (by omega) us
  have capsΦ : ∀ u, e < u → u ≤ s → ∀ x q, x + q = n + u →
      substXY Φ (ent h.xM) x q ≠ 0 → x = d ∨ q = d := by
    intro u ue us x q total nz
    rw [comp] at nz
    exact (caps u (by omega) us x q total nz).2
  have promoted := lower_physical_rows_of_caps h Φ0 Φ1 span_eq (by omega) (by omega) sd S.d_n
    (by omega) belowY gridΦ bandΦ pivotΦ agree ne dA An activeΦ normΦ capsΦ
  have siteΦ : SiteArrays d n a N (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) := by
    have cx : substXY Φ (ent h.turn.xM) = substXY (shift θ s) (substXY Ψ (ent h.turn.xM)) :=
      funext fun i => funext fun j => comp _ i j
    have cy : substXY Φ (ent h.xM) = substXY (shift θ s) (substXY Ψ (ent h.xM)) :=
      funext fun i => funext fun j => comp _ i j
    rw [cx, cy]
    exact L'.toSiteArrays
  refine ⟨θ, Φ, Φ0, Φ1, comp, siteΦ, ?_, ?_, ?_, ?_, ?_, promoted.1, promoted.2, ?_⟩
  · intro i j total
    simpa only [comp] using keep i j total
  · intro g g0 gs
    rw [comp]
    exact norms g g0 gs
  · intro g g0 gs x q total nz
    rw [comp] at nz
    exact caps g g0 gs x q total nz
  · intro g g0 gs j oj partner room
    simp only [comp]
    exact regs g g0 gs j oj partner room
  · intro x q xd
    rw [comp]
    exact low x q xd
  · intro u v u0 v0 total
    rw [comp]
    exact pulse u v u0 v0 total

 
/-- A finite family of successive actual substitutions, one at each
settled lower grade, starting from one common physical substitution. -/
inductive LowerHistoryChain (e : ℕ) (Ψ : PowerSeries HField) :
    ℕ → PowerSeries HField → Prop
  | start : LowerHistoryChain e Ψ 0 Ψ
  | step {k : ℕ} {Φ : PowerSeries HField} (chain : LowerHistoryChain e Ψ k Φ)
      (θ : HField) :
      LowerHistoryChain e Ψ (k + 1) (PowerSeries.subst (shift θ (e + k + 1)) Φ)

/-- Every member of the actual chain is the same substitution on both
matrices, composed in increasing lower-grade order. -/
theorem lower_history_chain_step {e k : ℕ} {Ψ Φ : PowerSeries HField}
    (chain : LowerHistoryChain e Ψ k Φ) (θ : HField) :
    LowerHistoryChain e Ψ (k + 1) (PowerSeries.subst (shift θ (e + k + 1)) Φ) :=
  LowerHistoryChain.step chain θ

 
/-- Symbolic finite induction from the actual band and first physical row:
every lower grade below `d` is normalized, capped, and has the regular
step on a single common substitution obtained by actual successive changes. -/
theorem lower_history_physical_induction {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (ae : a ≤ e) (_ed : e < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (lead : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → substXY Ψ (ent h.xM) x q = 0)
    (regular : ∀ g, 0 < g → g ≤ e → ∀ j,
      ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
      substXY Ψ (ent h.turn.xM) (n + a - j) (j + g) =
        substXY Ψ (ent h.turn.xM) (n + a - (j + d)) (j + d + g))
    (sampleB : ∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ))) :
    ∀ k, e + k < d → ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ k Φ ∧ PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      SiteArrays d n a N (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY Φ (ent h.turn.xM) i j = substXY Ψ (ent h.turn.xM) i j ∧
          substXY Φ (ent h.xM) i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ g, 0 < g → g ≤ e + k → substXY Φ (ent h.xM) (n - d) (d + g) = 0) ∧
      (∀ g, 0 < g → g ≤ e + k → ∀ x q, x + q = n + g →
        substXY Φ (ent h.xM) x q ≠ 0 → a < g ∧ (x = d ∨ q = d)) ∧
      (∀ g, 0 < g → g ≤ e + k → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
        substXY Φ (ent h.turn.xM) (n + a - j) (j + g) =
          substXY Φ (ent h.turn.xM) (n + a - (j + d)) (j + d + g)) ∧
      (∀ x q, x < d → substXY Φ (ent h.xM) x q = 0) ∧
      (∀ x q, d < x → x ≤ d + (e + k) → substXY Φ (ent h.xM) x q = 0) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY Φ (ent h.turn.xM) u v = profile (-(u : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro kd
    refine ⟨Ψ, LowerHistoryChain.start, zero, one, S, ?_, ?_, ?_, ?_, rowbelow, ?_, slice⟩
    · intro i j total
      exact ⟨rfl, rfl⟩
    · intro g g0 ge
      exact band _ _ (by omega) (by omega)
    · intro g g0 ge x q total nz
      exact absurd (band x q (by omega) (by omega)) nz
    · intro g g0 ge
      exact regular g g0 (by omega)
    · intro x q dx bound
      exact post x q dx (by omega)
  | succ k ih =>
    intro kd
    obtain ⟨Φ, chain, Φ0, Φ1, sites, keep, norms, caps, regs, low, rows, pulse⟩ :=
      ih (by omega)
    let t := e + k + 1
    have Xbelow' : ∀ i j, i + j < n → substXY Φ (ent h.turn.xM) i j = 0 := by
      intro i j total
      rw [(keep i j (by omega)).1]
      exact substXY_eq_zero (fun _ _ ij => belowX _ _ (by omega) (by omega) ij) total
    have lead' : ∀ i j, i + j = n → substXY Φ (ent h.xM) i j ≠ 0 → d ∣ i := by
      intro i j total nz
      rw [(keep i j (by omega)).2] at nz
      exact lead i j total nz
    have band' : ∀ i j, n < i + j → i + j ≤ n + e → substXY Φ (ent h.xM) i j = 0 := by
      intro i j lo hi
      rw [(keep i j (by omega)).2]
      exact band i j lo hi
    have sampleB' : ∀ i ≤ M, B i = zEntry (substXY Φ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ) := by
      intro i iM
      have bound : i * d ≤ n := by
        have mult := Nat.mul_le_mul_right d iM
        rw [nM]
        omega
      have old := sampleB i iM
      unfold zEntry at old ⊢
      simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] at old ⊢
      rw [(keep (n - i * d) (i * d) (by omega)).2]
      exact old
    have active' : ∀ i ≤ M, substXY Φ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i := by
      intro i iM nz
      have bound : i * d ≤ n := by
        have mult := Nat.mul_le_mul_right d iM
        rw [nM]
        omega
      rw [(keep (n - i * d) (i * d) (by omega)).1] at nz
      exact active i iM nz
    have disjoint' : ∀ i j, i + j = n → substXY Φ (ent h.turn.xM) i j ≠ 0 →
        substXY Φ (ent h.xM) i j = 0 := by
      intro i j total nz
      rw [(keep i j (by omega)).1] at nz
      rw [(keep i j (by omega)).2]
      exact disjoint i j total nz
    have priorT : ∀ g, 0 < g → g < t → ∀ x q, x + q = n + g →
        substXY Φ (ent h.xM) x q ≠ 0 → a < g ∧ (x = d ∨ q = d) := by
      intro g g0 gt
      exact caps g g0 (by dsimp [t] at gt; omega)
    have normT : ∀ g, 0 < g → g < t → substXY Φ (ent h.xM) (n - d) (d + g) = 0 := by
      intro g g0 gt
      exact norms g g0 (by dsimp [t] at gt; omega)
    have regT : ∀ g, 0 < g → g < t → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
        substXY Φ (ent h.turn.xM) (n + a - j) (j + g) =
          substXY Φ (ent h.turn.xM) (n + a - (j + d)) (j + d + g) := by
      intro g g0 gt
      exact regs g g0 (by dsimp [t] at gt; omega)
    obtain ⟨θ, Φ', Φ'0, Φ'1, comp, sites', keep', norms', caps', regs', low',
      physical', rows', pulse'⟩ :=
      lower_history_physical_step h Φ0 Φ1 sites span_eq (by have := S.a_pos; omega) ae
        (s := t) (by dsimp [t]; omega) (by dsimp [t]; omega) four nM three pdiv pM
        belowX belowY agree ne lead' band' low (by dsimp [t]; omega) priorT normT regT
        sampleB' odd periodB firstB active' disjoint' cycle (by
          intro i i0 iA
          rw [(keep (n + a - i) i (by omega)).1]
          exact values i i0 iA) profile pulse
    let Φnext := PowerSeries.subst (shift θ t) Φ
    have Φnext0 : PowerSeries.constantCoeff Φnext = 0 := (lower_history_composite Φ0 Φ1
      (s := t) (by dsimp [t]; omega) θ).1
    have Φnext1 : coeff 1 Φnext = 1 := (lower_history_composite Φ0 Φ1
      (s := t) (by dsimp [t]; omega) θ).2
    have Xeq : substXY Φnext (ent h.turn.xM) = substXY Φ' (ent h.turn.xM) := by
      funext i j
      rw [comp, substXY_comp (constantCoeff_shift θ t) Φ0]
    have Yeq : substXY Φnext (ent h.xM) = substXY Φ' (ent h.xM) := by
      funext i j
      rw [comp, substXY_comp (constantCoeff_shift θ t) Φ0]
    have chain' : LowerHistoryChain e Ψ (k + 1) Φnext := by
      simpa [Φnext, t] using LowerHistoryChain.step chain θ
    refine ⟨Φnext, chain', Φnext0, Φnext1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Xeq, Yeq] using sites'
    · intro i j total
      rw [Xeq, Yeq]
      have p := keep' i j (by dsimp [t]; omega)
      have q := keep i j total
      exact ⟨p.1.trans q.1, p.2.trans q.2⟩
    · simpa only [Yeq, t, ← Nat.add_assoc] using norms'
    · simpa only [Yeq, t, ← Nat.add_assoc] using caps'
    · simpa only [Xeq, t, ← Nat.add_assoc] using regs'
    · simpa only [Yeq] using low'
    · intro x q dx bound
      rw [Yeq]
      exact rows' x q dx (by dsimp [t]; omega)
    · simpa only [Xeq] using pulse'

 
/-- The original true zero band already gives all regular list reads
through `e` via the actual early-small anchor. -/
theorem lower_initial_regular {F₀ G₀ : Diagram} {N n d a e : ℕ}
    {Ψ : PowerSeries HField} [NeZero d]
    (h : Coequal F₀ G₀ N)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (four : 4 * d ≤ n) (_ae : a ≤ e) (ed : e < d)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (pivot : substXY Ψ (ent h.xM) d (n - d) ≠ 0)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0) :
    ∀ g, 0 < g → g ≤ e → ∀ j,
      ¬d ∣ n + a - j → ¬d ∣ j + g → j + d + g ≤ n + a →
      substXY Ψ (ent h.turn.xM) (n + a - j) (j + g) =
        substXY Ψ (ent h.turn.xM) (n + a - (j + d)) (j + d + g) := by
  have := S.a_pos
  have := S.a_lt
  have anchor : substXY Ψ (ent h.turn.xM) (n - d) d = 0 := by
    by_contra nz
    have y := disjoint (n - d) d (by omega) nz
    have p : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
      rw [S.Y_skew]
      exact neg_ne_zero.2 pivot
    exact p y
  intro g g0 ge j oj op room
  exact S.early_small_step grid (fun _ _ lo hi => band _ _ lo (by omega))
    (rowbelow 0 n (by omega)) pivot anchor room (Or.inl oj) op

 
/-- From the raw same-table physical band and leading profiles, the real
two powers supply the initial rows, and the finite common-change induction
constructs the complete lower `TiedData` contract. -/
theorem tied_lower_physical_complete {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (ae : a ≤ e) (ed : e < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (lead : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (sampleB : ∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (profile : ℤ → HField) (profile_period : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ (d - 1 - e) Φ ∧
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B ∧
      (∀ x q, x < d → substXY Φ (ent h.xM) x q = 0) ∧
      (∀ x q, d < x → x < 2 * d → substXY Φ (ent h.xM) x q = 0) ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY Φ (ent h.turn.xM) i j = substXY Ψ (ent h.turn.xM) i j ∧
          substXY Φ (ent h.xM) i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY Φ (ent h.turn.xM) u v = profile (-(u : ℤ))) ∧
      Periodic profile (d : ℤ) ∧
      (∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) ∧
      ∀ g, 0 < g → g < d → ∀ x q, x + q = n + g →
        substXY Φ (ent h.xM) x q ≠ 0 → a < g ∧ (x = d ∨ q = d) := by
  have := S.a_pos
  have rowbelow := lower_physical_rows_below h (d := d) (by omega) agree Ψ
  have skewY := substXY_skew Ψ (ent h.xM) h.ent_skew
  have skewX := substXY_skew Ψ (ent h.turn.xM) h.turn.ent_skew
  have sampleB' : ∀ i ≤ M, B i = substXY Ψ (ent h.xM) (n - i * d) (i * d) := by
    intro i hi
    have val := sampleB i hi
    unfold zEntry at val
    simpa only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] using val
  have samp1 := sampleB' 1 (by omega)
  have pivot1 : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
    intro z
    simp only [Nat.one_mul, Int.natCast_one] at samp1
    rw [z] at samp1
    exact firstB samp1
  have pivot2 : substXY Ψ (ent h.xM) d (n - d) ≠ 0 := by
    rw [skewY]
    exact neg_ne_zero.2 pivot1
  obtain ⟨A, dA, An, activeA⟩ :=
    lower_repeated_interior skewY nM three pdiv pM sampleB' periodB firstB
  have rows := lower_first_physical_post h zero one span_eq (by omega) ed S.d_n (by omega)
    belowY lead band pivot2 agree ne dA An activeA
  have regular := lower_initial_regular h S four ae ed lead band rowbelow pivot2 disjoint
  obtain ⟨Φ, chain, Φ0, Φ1, sites, keep, norms, caps, regs, low, post, pulse⟩ :=
    lower_history_physical_induction h zero one S span_eq ae ed four nM three pdiv pM belowX
      belowY agree ne lead band rowbelow rows.2 regular sampleB odd periodB firstB active disjoint
      cycle values profile slice (d - 1 - e) (by omega)
  have cutoff : e + (d - 1 - e) + 1 = d := by omega
  have lead' : ∀ i j, i + j = n → substXY Φ (ent h.xM) i j ≠ 0 → d ∣ i := by
    intro i j total nz
    rw [(keep i j (by omega)).2] at nz
    exact lead i j total nz
  have band' : ∀ i j, n < i + j → i + j ≤ n + e → substXY Φ (ent h.xM) i j = 0 := by
    intro i j lo hi
    rw [(keep i j (by omega)).2]
    exact band i j lo hi
  have sampleB'' : ∀ i ≤ M, B i = zEntry (substXY Φ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ) := by
    intro i hi
    have bound : i * d ≤ n := by
      have mult := Nat.mul_le_mul_right d hi
      rw [nM]
      omega
    have old := sampleB i hi
    unfold zEntry at old ⊢
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] at old ⊢
    rw [(keep (n - i * d) (i * d) (by omega)).2]
    exact old
  have active' : ∀ i ≤ M, substXY Φ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i := by
    intro i hi nz
    have bound : i * d ≤ n := by
      have mult := Nat.mul_le_mul_right d hi
      rw [nM]
      omega
    rw [(keep (n - i * d) (i * d) (by omega)).1] at nz
    exact active i hi nz
  have disjoint' : ∀ i j, i + j = n → substXY Φ (ent h.turn.xM) i j ≠ 0 →
      substXY Φ (ent h.xM) i j = 0 := by
    intro i j total nz
    rw [(keep i j (by omega)).1] at nz
    rw [(keep i j (by omega)).2]
    exact disjoint i j total nz
  have values' : ∀ i, 0 < i → i < n + a → substXY Φ (ent h.turn.xM) (n + a - i) i = F i := by
    intro i i0 iA
    rw [(keep (n + a - i) i (by omega)).1]
    exact values i i0 iA
  have Xbelow' : ∀ i j, i + j < n → substXY Φ (ent h.turn.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero (fun _ _ ij => belowX _ _ (by omega) (by omega) ij) total
  have post' : ∀ x q, d < x → x < 2 * d → substXY Φ (ent h.xM) x q = 0 := by
    intro x q dx xd
    apply post x q dx
    omega
  have tied : TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B := by
    refine ⟨sites, ae, Xbelow', lead', nM, three, pdiv, pM, ?_, band', ?_, ?_, disjoint',
      cycle, values', sampleB'', odd, periodB, firstB, active'⟩
    · intro x q xd total
      exact low x q xd
    · intro g g0 gd
      exact norms g g0 (by omega)
    · intro g x q gd dx bound total
      exact post' x q dx (by omega)
  have blank := lower_pulse_negative four S.a_pos ae ed skewX values cycle.odd
    profile slice physical_blank
  refine ⟨Φ, chain, Φ0, Φ1, tied, low, post', keep, pulse, profile_period, blank, ?_⟩
  intro g g0 gd x q total nz
  exact caps g g0 (by omega) x q total nz

 
/-- End-to-end tied high-grade assembly from the raw same-table physical
contracts. The lower `TiedData` fields, intermediate/high normalizations,
whole post rows and actual negative pulse blank are all produced. -/
theorem tied_physical_all_grades {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (ae : a ≤ e) (ed : e < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (lead : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (sampleB : ∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z) (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (profile : ℤ → HField) (profile_period : Periodic profile (d : ℤ))
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ)))
    (physical_blank : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ -(a : ℤ) - 1 → profile z = 0) :
    ∃ Φ : PowerSeries HField,
      LowerHistoryChain e Ψ (d - 1 - e) Φ ∧
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      TiedData d n a e N M P (substXY Φ (ent h.turn.xM)) (substXY Φ (ent h.xM)) F B ∧
      ∃ X₁ Y₁ X₂ Y₂ : ℕ → ℕ → HField,
        IntermediatePostcomposition d a (substXY Φ (ent h.turn.xM))
          (substXY Φ (ent h.xM)) X₁ Y₁ ∧
        HigherPostcomposition d a e X₁ Y₁ X₂ Y₂ ∧
        UpperData d n a e N M P X₂ Y₂ F B ∧
        (∀ l, 0 < l → l < d → ∀ j, ent h.xM (d + l) j = 0) ∧
        (∀ x q, d < x → x < 2 * d → Y₂ x q = 0) ∧
        (∀ i j, i + j < n + (d + 1) →
          X₂ i j = substXY Φ (ent h.turn.xM) i j ∧ Y₂ i j = substXY Φ (ent h.xM) i j) ∧
        (∀ t, 0 < t → t ≤ d + e → t ≠ d → Y₂ (n - d) (d + t) = 0) ∧
        (∀ b, a ≤ b → b ≤ e → ∀ x q,
          x + q = n + (d + b) → Y₂ x q ≠ 0 → x = d ∨ q = d) ∧
        ∀ b, a ≤ b → b ≤ e → ∀ j,
          ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
          X₂ (n + a - j) (j + (d + b)) =
            X₂ (n + a - (j + d)) (j + d + (d + b)) := by
  obtain ⟨Φ, chain, Φ0, Φ1, data, low, post, keep, pulse, per, blank, caps⟩ :=
    tied_lower_physical_complete h zero one S span_eq ae ed four nM three pdiv pM belowX belowY
      agree ne lead band sampleB odd periodB firstB active disjoint cycle values
      profile profile_period slice physical_blank
  refine ⟨Φ, chain, Φ0, Φ1, data, ?_⟩
  have result := physical_tied_high_two_matrices h Φ0 Φ1 data span_eq ed belowY agree ne
    profile per pulse physical_blank
  obtain ⟨physical, X₁, Y₁, X₂, Y₂, chain1, chain2, upper, rows, preserved,
    norms, highcaps, steps⟩ := result
  exact ⟨X₁, Y₁, X₂, Y₂, chain1, chain2, upper, physical, rows, preserved,
    norms, highcaps, steps⟩

 
end SkewExistenceAyb.FirstGrid
