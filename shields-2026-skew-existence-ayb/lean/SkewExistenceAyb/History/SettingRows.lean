/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.FlatWide
import SkewExistenceAyb.History.NeutralOuters

/-!
# `subsec:lag-row`: the rows before the first counted cost from the setting

`lem:width` produces the item at the least active site `Q`.  At exact width, and at positive
excess with unequal weights, `lem:holder-price` makes the tangent trivial below `s`; at equal
weights the item is the matched centered item, and the maximal pitch `f` of its words replaces
`s`.  In every case the whole rows `s + i`, `0 < i < min κ f`, vanish, and if `f ≤ κ` the growth
stops at a divisor of `f`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes SkewExistenceAyb.Clocks
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- **The rows before the first counted cost at `D = s < p`.**  `N = R s + γ`, the arrays
`X`, `Y` are the substitutions by `Ψ` of the physical entries of the two readings, with leading
totals `m` and `n = N - e`; `Q` is the least active site; `p ≥ 2 s` is a period of the leading
support, `s ∣ p`.  There is `f ∣ s` such that the rows `s + i`, `0 < i < min κ f`, of `X` vanish
and, if `f ≤ κ`, every completed cycle of `[Y]` is stable at `f`, its least leading period `d`
divides `f`, and the growth from `d` stops at a divisor of `f`. -/
theorem rows_before_counted (h : Coequal F G N) {R s γ κ m n e Q p : ℕ} (large : 4 ≤ R)
    (s0 : 0 < s) (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    (turnedLag : ∃ τ < s, uA h.turn.right τ ≠ uA h.turn.left τ)
    (sm' : m + s ≤ N) (Nn : N = n + e) (es : e < s) (mn : m ≤ n) (nlarge : 3 * s ≤ n)
    (belowX : ∀ i b, i + b < m → ent h.xM i b = 0)
    (belowY : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    (Q0 : 0 < Q) (Qm : Q < m) (active : ent h.xM Q (m - Q) ≠ 0)
    (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    (sp : s ∣ p) (p2 : 2 * s ≤ p) (lead : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → p ∣ i)
    (hF : FirstMarkBelow N) (hO : OrientedBelow N)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X Y : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (hY : ∀ a c, Y a c = substXY Ψ (ent h.turn.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0) (last : ∀ b < (R - 1) * s, X s b = 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∃ f, 0 < f ∧ f ∣ s ∧
      (∀ i, 0 < i → i < min κ f → ∀ c ≤ N, X (s + i) c = 0) ∧
      (f ≤ κ → ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
        (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
        (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
          Yc v x = Y x (n + v - x)) →
        Stable Yc n f ∧ ∀ d, 0 < d → d ∣ s → (∀ x, Yc 0 (x + d) = Yc 0 x) →
          (∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u) →
          d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
            ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q) := by
  have Rs : 4 * s ≤ R * s := Nat.mul_le_mul_right s large
  have mN : m ≤ N := by omega
  -- the leading entries of `X` are the physical ones
  have diag : ∀ i ≤ m, X i (m - i) = ent h.xM i (m - i) := fun i im => by
    rw [hX]
    exact substXY_eq_of_flat h0 h1 (T := 1) (fun t t2 t1 => absurd (t2.trans t1) (by omega))
      belowX (by omega)
  have onGrid : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → s ∣ i ∧ s ∣ m - i := fun i im nz =>
    grid i (m - i) (by omega) (by rwa [diag i im])
  have mirror : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → ent h.xM (m - i) (m - (m - i)) ≠ 0 :=
    fun i im nz => by
      rw [show m - (m - i) = i by omega, h.ent_skew]
      exact neg_ne_zero.2 nz
  have sQ : s ∣ Q := (onGrid Q Qm.le active).1
  have sm : s ∣ m := by
    have := Nat.dvd_add sQ (onGrid Q Qm.le active).2
    rwa [show Q + (m - Q) = m by omega] at this
  have Q2 : 2 * Q < m := by
    have le : Q ≤ m - Q := by
      by_contra c
      exact mirror Q Qm.le active (first _ (by omega))
    have : Q ≠ m - Q := fun c => by
      have z := h.ent_skew Q Q
      rw [← c] at active
      have two : (2 : HField) * ent h.xM Q Q = 0 := by linear_combination z
      exact active ((mul_eq_zero.1 two).resolve_left two_ne_zero)
    omega
  -- the trivial tangent gives everything at `f = s`
  have trivial : (∀ t, 2 ≤ t → t ≤ s → coeff t Ψ = 0) → ∃ f, 0 < f ∧ f ∣ s ∧
      (∀ i, 0 < i → i < min κ f → ∀ c ≤ N, X (s + i) c = 0) ∧
      (f ≤ κ → ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
        (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
        (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
          Yc v x = Y x (n + v - x)) →
        Stable Yc n f ∧ ∀ d, 0 < d → d ∣ s → (∀ x, Yc 0 (x + d) = Yc 0 x) →
          (∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u) →
          d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
            ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q) := by
    intro flat
    refine ⟨s, s0, dvd_rfl, fun i i0 ib => ?_, fun _ Yc periodic _ _ => ?_⟩
    · exact first_rows_vanish h (by omega) γs NR κs low ne h0 h1 flat hX grid input last counted
        i i0 (lt_of_lt_of_le ib (min_le_left _ _))
    · have stable : Stable Yc n s := fun v _ _ x _ => periodic v x
      exact ⟨stable, fun d d0 ds _ _ =>
        ⟨ds, stopped_step_dvd_pitch d0 s0 ds periodic s0 ds stable⟩⟩
  obtain ⟨l, Hl, Ku, cover, exact_width, matched⟩ := h.width (m := m) (H := N - m) (u := Q)
    (by omega) (by omega) (fun i j _ _ c => belowX i j c) Q0 Qm
    (by rwa [diagList, ite_eq_left Qm.le])
    (fun i iQ => by rw [diagList, ite_eq_left (by omega)]; exact first i iQ)
  have lN : Q + l < N := cover.2.1
  rcases Hl.lt_or_eq with wide | exact_case
  swap
  · -- exact width
    refine trivial ?_
    subst exact_case
    rcases cover.1 with item | item
    · obtain ⟨D, I⟩ := exists_itemOf h.left item (by rw [h.span_left]; exact lN)
      rw [show Q + (N - m) - Q = N - m by omega] at I
      exact flat_of_exact_width h I (by omega) Q0 Q2 s0 (by omega) sQ sm exact_width active low
        ne h0 h1 hX (fun a b ab => by
          rw [hX]
          rw [substXY_eq_of_flat h0 h1 (T := 1) (fun t t2 t1 => absurd (t2.trans t1) (by omega))
            belowX (by omega), belowX a b ab]) grid
    · obtain ⟨D, I⟩ := exists_itemOf h.right item (by rw [h.span_right]; exact lN)
      rw [show Q + (N - m) - Q = N - m by omega] at I
      have neg : ∀ a b, ent h.swap.xM a b = -ent h.xM a b := h.ent_swap
      have hX' : ∀ a b, -X a b = substXY Ψ (ent h.swap.xM) a b := fun a b => by
        rw [hX]
        unfold substXY
        simp only [neg, mul_neg, sum_neg_distrib]
      refine flat_of_exact_width (X := fun a b => -X a b) h.swap I (by omega) Q0 Q2 s0
        (by omega) sQ sm (fun b e' c => exact_width b e' ⟨c.1.symm, c.2⟩)
        (by rw [neg]; exact neg_ne_zero.2 active) (fun i is => (low i is).symm) ne.symm h0 h1 hX'
        (fun a b ab => ?_) (fun a b ab nz => grid a b ab fun c => nz (by rw [c, neg_zero]))
      rw [hX, substXY_eq_of_flat h0 h1 (T := 1) (fun t t2 t1 => absurd (t2.trans t1) (by omega))
        belowX (by omega), belowX a b ab, neg_zero]
  · obtain ⟨D, D', M, ends⟩ := matched wide
    set K := l - (N - m) with hK
    have endActive : ent h.xM (Q + K) (m - (Q + K)) ≠ 0 := by
      have e := ends.end_eq
      rw [diagList, ite_eq_left (by omega), diagList, ite_eq_left Qm.le] at e
      rw [e]
      exact neg_ne_zero.2 active
    have pK : p ∣ K := (Nat.dvd_add_right (lead Q Qm.le active)).1
      (lead (Q + K) (by omega) endActive)
    have K2 : 2 * s ≤ K := le_trans p2 (Nat.le_of_dvd (by omega) pK)
    have sK : s ∣ K := sp.trans pK
    have I : ItemOf F Q (N - m + K) D := by
      rw [show N - m + K = l by omega]
      exact M.left
    have belowXn : ∀ a b, a + b < m → X a b = 0 := fun a b ab => by
      rw [hX, substXY_eq_of_flat h0 h1 (T := 1) (fun t t2 t1 => absurd (t2.trans t1) (by omega))
        belowX (by omega), belowX a b ab]
    by_cases weights : Q = m - Q - K
    swap
    · exact trivial (flat_of_positive_excess h I (by omega) s0 (by omega) (by omega) sQ sm sK
        weights active first h0 h1 hX belowXn grid)
    have centre : 2 * Q + l = N := by omega
    have sD : span D = l := M.left.span_eq
    have lowM := inputs_transfer M belowX (s := s) (by omega) (by omega)
      (fun i is => (low i is).symm) ne.symm
    have T := centered_turn M centre
    have pair : IsNonrotationPair D D' := by
      refine ⟨M.coequal.left, M.coequal.right, M.coequal.schur, fun t => ?_, fun t => ?_⟩
      · have e := uA_congr M.left.connected M.right.connected
          (M.coequal.span_left.trans M.coequal.span_right.symm)
          fun k hk => words_of_isTranslate M.left.connected t hk
        exact lowM.2 (by rw [e])
      · set τ := Nat.find turnedLag with hτ
        have τs : τ < s := (Nat.find_spec turnedLag).1
        have τlow : ∀ j < τ, uA h.turn.right j = uA h.turn.left j := fun j jτ =>
          not_not.1 fun c => Nat.find_min turnedLag jτ ⟨by omega, c⟩
        refine (inputs_transfer T belowY (s := τ) (by omega) (by omega) τlow
          (Nat.find_spec turnedLag).2).2 ?_
        have back : IsTranslate D (rotate D') := by
          obtain ⟨v, ev⟩ := t
          exact ⟨-v, by rw [ev, SkewGluing.rotate_translate_eq, rotate_rotate]⟩
        have e := uA_congr M.left.connected T.right.connected
          (by rw [span_rotate, M.coequal.span_left, M.coequal.span_right])
          fun k hk => words_of_isTranslate M.left.connected back hk
        rw [e]
    have lt : span D < N := by omega
    have chart : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf D :=
      hF (span D) lt D D' pair rfl
    obtain ⟨f, f2, fs, rows, stop⟩ := pitch_stop_of_centered_item h large γs NR κs low ne
      turnedLag M centre (H := N - m) (e := e) (by omega) (by omega) (by omega) Nn es mn nlarge
      belowX belowY pair le_rfl (fun k kl => hF k (by omega)) (fun k kl => hO k (by omega)) chart
      h0 h1 hX hY grid input counted
    exact ⟨f, by omega, fs, rows, stop⟩

end SkewExistenceAyb.History
