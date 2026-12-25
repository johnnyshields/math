/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.PitchMotion
import SkewExistenceAyb.Reach.Alignment

/-!
# `subsec:lag-row`: the centered item

For a matched item `[a, a + l]` the two near gauges of `eq:local-block` are read in the first row
of `[X]`, so they agree as far as `[X]` vanishes there.  Hence the log differences of the item
pair are those of the whole words.  At the centered item, `2 a + l = N`, this holds also against
the turned mate, so the lags and both transfers of the centered pair follow from the parent.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes SkewExistenceAyb.Clocks
open PowerSeries (coeff constantCoeff)

variable {F G D D' : Diagram} {N a l n : ℕ}

/-- **Border agreement.**  If `[X]` vanishes below the total `n`, the near gauges of a matched
item agree below `n + l - N`. -/
theorem border_agree {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (below : ∀ i j, i + j < n → ent h.xM i j = 0) {x : ℕ} (xl : x ≤ l) (xn : x + N < n + l) :
    coeff x (M.left.nu h.left) = coeff x (M.right.nu h.right) := by
  have al : a + l < N := h.span_left ▸ M.left.lt_span
  have value : ∀ {A E : Diagram} (I : ItemOf A a l E) (hA : IsConnectedSkew A)
      (hN : SkewGluing.span A = N),
      ent (cM hA hN) (a + x) (N - (a + l)) = -(coeff x (I.nu hA) * (chi I.connected)⁻¹) := by
    intro A E I hA hN
    have e := I.local_block hA hN (x := x) (y := 0) xl (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    have mu0 : coeff 0 (I.mu hA) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (constantCoeff_nu I hA).2
    rw [e, sum_eq_single 0]
    · rw [sum_range_one, Nat.sub_zero, Nat.sub_zero, mu0, mul_one,
        ent_cM_col_zero I.connected I.span_eq, ite_eq_left ⟨rfl, rfl⟩, zero_sub, mul_neg]
    · intro p _ p0
      rw [sum_range_one, ent_cM_col_zero I.connected I.span_eq,
        ite_eq_right (fun c => p0 c.1), sub_zero, mul_zero]
    · exact fun c => absurd (mem_range.2 (Nat.succ_pos x)) c
  have zero := below (a + x) (N - (a + l)) (by omega)
  rw [h.ent_xM, value M.right h.right h.span_right, value M.left h.left h.span_left, M.chi_eq,
    sub_eq_zero, neg_inj] at zero
  exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) zero).symm

/-- **`eq:local-block` transfer.**  The log differences of the matched item are those of the whole
words below `b`, where `b + N ≤ n + l`. -/
theorem log_transfer {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (below : ∀ i j, i + j < n → ent h.xM i j = 0) {b : ℕ} (bl : b ≤ l) (bn : b + N ≤ n + l)
    {k : ℕ} (kb : k < b) :
    coeff k (zlog h.right) - coeff k (zlog h.left)
      = coeff k (zlog M.right.connected) - coeff k (zlog M.left.connected) := by
  have c : ∀ {A E : Diagram} (I : ItemOf A a l E) (hA : IsConnectedSkew A),
      constantCoeff (I.nu hA) ≠ 0 := fun I hA => by
    rw [(constantCoeff_nu I hA).1]; exact one_ne_zero
  have agree : Agree k (M.left.nu h.left) (M.right.nu h.right) := fun j jk =>
    border_agree M below (by omega) (by omega)
  rw [M.zlog_diff k, agree.zl (c M.left h.left) (c M.right h.right) k le_rfl, sub_self, add_zero]

/-- The inputs of the item pair agree where those of the words do. -/
theorem inputs_transfer {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (below : ∀ i j, i + j < n → ent h.xM i j = 0) {s : ℕ} (sl : s < l) (sn : s + N < n + l)
    (low : ∀ i < s, uA h.right i = uA h.left i) (ne : uA h.right s ≠ uA h.left s) :
    (∀ i < s, uA M.right.connected i = uA M.left.connected i) ∧
      uA M.right.connected s ≠ uA M.left.connected s := by
  have c : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (uS hA) = 1 := fun hA => by
    rw [uS, PowerSeries.coeff_mk, uA_zero]
  have cf : ∀ {A : Diagram} (hA : IsConnectedSkew A) (k : ℕ), coeff k (uS hA) = uA hA k :=
    fun hA k => by rw [uS, PowerSeries.coeff_mk]
  have prod : ∀ {A E : Diagram} (I : ItemOf A a l E) (hA : IsConnectedSkew A),
      uS I.connected = uS hA * I.nu hA := fun I hA => by
    rw [ItemOf.nu, mul_left_comm, uS_mul_inv, mul_one]
  have gauge : ∀ k ≤ s, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := fun k ks =>
    border_agree M below (by omega) (by omega)
  have split : ∀ k ≤ s, uA M.right.connected k - uA M.left.connected k
      = coeff k ((uS h.right - uS h.left) * M.right.nu h.right) := by
    intro k ks
    have z : coeff k (uS h.left * (M.right.nu h.right - M.left.nu h.left)) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [map_sub, gauge p.2 (by omega), sub_self, mul_zero]
    have e : uS M.right.connected - uS M.left.connected
        = (uS h.right - uS h.left) * M.right.nu h.right
          + uS h.left * (M.right.nu h.right - M.left.nu h.left) := by
      rw [prod M.right h.right, prod M.left h.left]
      ring
    rw [← cf, ← cf, ← map_sub, e, map_add, z, add_zero]
  have diff : ∀ j < s, coeff j (uS h.right - uS h.left) = 0 := fun j js => by
    rw [map_sub, cf, cf, low j js, sub_self]
  have only : ∀ k ≤ s, coeff k ((uS h.right - uS h.left) * M.right.nu h.right)
      = if k = s then uA h.right s - uA h.left s else 0 := by
    intro k ks
    rw [PowerSeries.coeff_mul]
    split_ifs with e
    · rw [sum_eq_single (s, 0)]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.right h.right).1,
          mul_one, map_sub, cf, cf]
      · rintro ⟨x, y⟩ hxy hne
        rw [HasAntidiagonal.mem_antidiagonal] at hxy
        have hxy : x + y = k := hxy
        have : x ≠ s := fun c => hne (by rw [c, show y = 0 by omega])
        rw [diff x (by omega), zero_mul]
      · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.2 (by omega)) c
    · refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [diff p.1 (by omega), zero_mul]
  refine ⟨fun i is => ?_, fun c' => ?_⟩
  · have := split i is.le
    rw [only i is.le, ite_eq_right is.ne, sub_eq_zero] at this
    exact this
  · have := split s le_rfl
    rw [only s le_rfl, ite_eq_left rfl, c', sub_self] at this
    exact ne (sub_eq_zero.1 this.symm)

/-- The centered item of the turned mate. -/
theorem centered_turn {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (centre : 2 * a + l = N) : Matched (D := D) (D' := rotate D') h.turn a l where
  left := M.left
  right := by
    have := M.right.turn h.right h.span_right
    rwa [show N - (a + l) = a by omega] at this
  chi_eq := (chi_rotate M.right.connected).trans M.chi_eq

/-- **`subsec:lag-row`, the centered case from the centered item.**  `[a, a + l]`, `2 a + l = N`,
is a matched item of width `l ≥ 3 s`, `l ≥ H + 2 s`,
`H = N - m`.  There is a pitch `f ∣ s` such that the
rows `s + i`, `0 < i < min κ f`, of the normalized array vanish and, if `f ≤ κ`, every completed
cycle of `[Y]` is stable at the step `f`. -/
theorem pitch_stable_of_centered_item (h : Coequal F G N) {R s γ κ m : ℕ} (large : 4 ≤ R)
    (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    (turnedLag : ∃ τ < s, uA h.turn.right τ ≠ uA h.turn.left τ)
    (M : Matched (D := D) (D' := D') h a l) (centre : 2 * a + l = N)
    {H e : ℕ} (Nm : N = m + H) (width : H + 2 * s ≤ l) (long : 3 * s ≤ l)
    {n : ℕ} (Nn : N = n + e) (es : e < s) (mn : m ≤ n) (nlarge : 3 * s ≤ n)
    (belowX : ∀ i b, i + b < m → ent h.xM i b = 0)
    (belowY : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    (P : IsNonrotationPair D D') {B : ℕ} (hM : span D ≤ B) (hF : FirstMarkBelow B)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf D)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X Y : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (hY : ∀ a c, Y a c = substXY Ψ (ent h.turn.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∃ f, 2 ≤ f ∧ f ∣ s ∧
      (∀ i, 0 < i → i < min κ f → ∀ c ≤ N, X (s + i) c = 0) ∧
      (f ≤ κ → ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
        (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
        (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
          Yc v x = Y x (n + v - x)) → Stable Yc n f) := by
  have s0 : 0 < s := by omega
  have Rs : 4 * s ≤ R * s := Nat.mul_le_mul_right s large
  have al : a + l < N := h.span_left ▸ M.left.lt_span
  have lowM := inputs_transfer M belowX (s := s) (by omega) (by omega)
    (fun i is => (low i is).symm) ne.symm
  -- the opposed lag of the pair
  have T := centered_turn M centre
  have opposed : ∃ τ < s, uA (isConnectedSkew_rotate P.right) τ ≠ uA P.left τ := by
    have ex := turnedLag
    set τ := Nat.find ex with hτ
    have τs : τ < s := (Nat.find_spec ex).1
    have τne : uA h.turn.right τ ≠ uA h.turn.left τ := (Nat.find_spec ex).2
    have τlow : ∀ j < τ, uA h.turn.right j = uA h.turn.left j := fun j jτ =>
      not_not.1 fun c => Nat.find_min ex jτ ⟨by omega, c⟩
    exact ⟨τ, τs, (inputs_transfer T belowY (s := τ) (by omega) (by omega) τlow τne).2⟩
  obtain ⟨f, f0, f2, fs, -, ⟨χ, χ', p, p', om, chA, chB, per, spanD⟩, S, ratio⟩ :=
    pitch_of_lags P hM hF hχ lowM.1 lowM.2 opposed
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have sD : span D = l := M.left.span_eq
  have rows := rows_of_physical_rows h (by omega) γs NR (min_le_left κ f) κs low h0 h1 hX grid
    input counted fun i i0 ib c cN => by
      refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_) c cN
      rw [log_transfer M belowX (b := 2 * s) (by omega) (by omega) (by omega), sub_eq_zero]
      exact zlog_coeff_of_ratio M.left.connected M.right.connected (b := s + i + 1) f0 S
        (fun k hk => ratio k (by omega)) (by omega) fun d =>
          Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right fs).1 d)
  refine ⟨f, f2, fs, fun i i0 ib => (rows i i0 ib).2, fun fκ Yc periodic skew agree => ?_⟩
  -- at `f = s` the period is the one of the completed cycles
  rcases fle.lt_or_eq with fs' | fs'
  swap
  · intro v _ _ x _
    rw [fs']
    exact periodic v x
  have f2s : 2 * f ≤ s := by
    obtain ⟨k, hk⟩ := fs
    have : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    have := Nat.mul_le_mul_left f this
    omega
  have flat : ∀ t, 2 ≤ t → t ≤ f → coeff t Ψ = 0 := fun t t2 tf => by
    have := (rows (t - 1) (by omega) (by omega)).1
    rwa [show t - 1 + 1 = t by omega] at this
  have reach : s + 2 * f ≤ span χ.D * f := by
    obtain ⟨sp, -, -, wf⟩ := chart_numbers p chA per
    omega
  have opposedTransfer : ∀ i < s + 2 * f,
      logRow h.left (isConnectedSkew_rotate h.right) i
        = logRow P.left (isConnectedSkew_rotate P.right) i := fun i ib => by
    unfold logRow
    congr 1
    exact log_transfer T belowY (b := 2 * s) (by omega) (by omega) (by omega)
  exact stable_of_translation nlarge s0 fs periodic skew agree fun v vf x x0 xf vx xs =>
    pitch_translation h P.left P.right p p' om chA chB per spanD Nn nlarge fle reach
      opposedTransfer h0 h1 flat belowY hY vf x0 xf vx xs

end SkewExistenceAyb.History
