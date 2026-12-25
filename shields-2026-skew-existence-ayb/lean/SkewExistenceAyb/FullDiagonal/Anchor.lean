/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Period
import SkewExistenceAyb.Algebra.SkewSums

/-!
# The full period at the first site equal to the divisor

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:all-earlier`, when `q = p` and `E < p`.

* `Meas`: the transfers at the measured divisor.
* `zread`, `yval`: the zero class is read modulo `p`, up to the correction of `eq:gamma`.
* `small`: `eq:separate-small`.
* `landing`: `eq:landing-correction`.
* `zero_hom`, `reg_hom`: `eq:homogeneous-average` on the zero class and on the private classes.
* `full_period_anchor`: every `y^v`, `0 < v < E`, has period `E`.

**Differs from the paper's route.**  `eq:landing-correction` is proved once, at a position `a` with
`τ = N - p - a` on a cycle of length `g ∣ p`; it covers both the principal pairs (`g = p`) and the
far member of an exterior pair (`g = gcd (p, τ)`).
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

variable {K : Type*} [Field K] [CharZero K] {N p E H : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K} {v : ℕ}

/-- The list `y^s` read modulo `p`. -/
def cyc (y : ℕ → ℤ → K) (p : ℤ) (s : ℕ) (t : ℤ) : K := y s (t % p)

omit [Field K] [CharZero K] in
theorem cyc_add_mul (y : ℕ → ℤ → K) (p : ℤ) (s : ℕ) (t c : ℤ) :
    cyc y p s (t + c * p) = cyc y p s t := by
  rw [cyc, cyc, Int.add_mul_emod_self_right]

omit [Field K] [CharZero K] in
theorem cyc_congr (y : ℕ → ℤ → K) {p : ℤ} (s : ℕ) {t t' : ℤ} (h : p ∣ t - t') :
    cyc y p s t = cyc y p s t' := by
  obtain ⟨c, hc⟩ := h
  rw [show t = t' + c * p by linear_combination hc, cyc_add_mul]

/-- The data of `sec:top` at the measured divisor `E < p`, with `q = p`, and the grade `v < E`. -/
structure Meas (N p E H : ℤ) (G : ℤ → K) (x y : ℕ → ℤ → K) (v : ℕ) : Prop where
  top : TopData N p E H p G x y
  lt : E < p
  transfers : ∀ s : ℕ, 0 < s → (s : ℤ) < p → XRegular E x s ∧ XGrid N p E p x s ∧
    YRegular N p E H y s ∧ YSingular N p E H p y s ∧ Gamma x y N p E H s
  vanish : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0
  v_pos : 0 < v
  v_lt : (v : ℤ) < E

namespace Meas

variable (M : Meas N p E H G x y v)
include M

theorem five : 5 * p ≤ N := M.top.five

theorem two_mul : 2 * E ≤ p := by
  obtain ⟨c, hc⟩ := M.top.d_dvd
  have hE := M.top.d_pos
  have := M.lt
  have : 1 < c := by
    by_contra h
    have : E * c ≤ E * 1 := mul_le_mul_of_nonneg_left (by omega) hE.le
    omega
  have : E * 2 ≤ E * c := mul_le_mul_of_nonneg_left (by omega) hE.le
  omega

theorem dvd_N : E ∣ N := M.top.d_dvd.trans M.top.p_dvd_N

/-- Below `p`, a carrier entry at a multiple of `E` other than the far cap has a cost divisible
by `E`. -/
theorem cost {w : ℕ} (hw : (w : ℤ) < p) {a : ℤ} (hx : x w a ≠ 0) (ha : E ∣ a)
    (haN : a ≠ N - p) : E ∣ (w : ℤ) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · exact dvd_zero E
  rcases (M.transfers w hw0 hw).2.1 a hx with ⟨-, h⟩ | ⟨-, h | h⟩
  · exact h
  · have := ha.sub M.top.d_dvd
    rw [h, show p - (w : ℤ) - p = -w by ring] at this
    exact dvd_neg.1 this
  · exact absurd h haN

/-- A carrier entry at a position prime to `E` is a cap entry. -/
theorem cap {w : ℕ} (hw : (w : ℤ) < p) {k : ℤ} (hx : x w k ≠ 0) (hk : ¬E ∣ k) :
    0 < w ∧ k = p - w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · exact absurd (M.top.d_dvd.trans (M.top.x_zero k hx)) hk
  refine ⟨hw0, ?_⟩
  rcases (M.transfers w hw0 hw).2.1 k hx with ⟨h, -⟩ | ⟨-, h | h⟩
  · exact absurd h hk
  · exact h
  · exact absurd (h ▸ M.dvd_N.sub M.top.d_dvd) hk

theorem not_dvd_sub (hv : (v : ℤ) ≠ H) {s : ℤ} (hs : E ∣ s - v) : ¬E ∣ s - H := by
  intro c
  have := M.top.H_nonneg
  have := M.top.H_lt
  have := M.v_pos
  have := M.v_lt
  have h1 : E ∣ (v : ℤ) - H := by
    have := c.sub hs
    rwa [sub_sub_sub_cancel_left] at this
  exact hv (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)))

/-- A grade congruent to `v` is not divisible by `E`. -/
theorem not_dvd_grade {s : ℤ} (hs : E ∣ s - v) : ¬E ∣ s := by
  intro c
  have := M.v_pos
  have h := c.sub hs
  rw [sub_sub_cancel] at h
  have := Int.le_of_dvd (by omega) h
  have := M.v_lt
  omega

/-- On the zero class a position is read modulo `p`, away from the corrected positions. -/
theorem zread (hv : (v : ℤ) ≠ H) {s : ℕ} (hs0 : 0 < s) (hsp : (s : ℤ) < p)
    (hsv : E ∣ (s : ℤ) - v) {i : ℤ} (hi : E ∣ i) (hi0 : 0 ≤ i) (hiH : i ≤ N + H - s)
    (hc : ∀ m, E ∣ m → 0 < m → m < s - H → i ≠ N - p - m) : y s i = cyc y p s i := by
  have T := M.top
  have hp := T.p_pos
  have hHE := T.H_lt
  have hH0 := T.H_nonneg
  have hfive := M.five
  have h2 := M.two_mul
  have hsH := M.not_dvd_sub hv hsv
  by_cases hiN : N < i
  · have h1 : y s i = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    have h3 : i % p = i - N := by
      obtain ⟨c, hc⟩ := T.p_dvd_N
      rw [show i = (i - N) + p * c by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h1, cyc, h3]
    by_contra h
    have := (T.y_supp _ _ (Ne.symm h)).2.1
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i.toNat = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hip : i < p
    · rw [cyc, Int.emod_eq_of_lt hi0 hip]
    have hEp := T.d_dvd
    set t := i - p with ht
    have hEt : E ∣ t := hi.sub hEp
    have h1 : y s (t + p) = y s t := by
      refine (M.transfers s hs0 hsp).2.2.2.1 hsH t (by omega) (by omega) (by omega)
        (fun ⟨_, m, hm, hm0, hms, e⟩ => hc m hm hm0 hms (by omega))
        (fun ⟨_, m, hm, _, _, e⟩ => hsH ?_)
      have := (hEt.sub hEp).sub hm
      rw [show t - p - m = H - s by omega] at this
      rw [show (s : ℤ) - H = -(H - s) by ring]
      exact this.neg_right
    have h3 := ih t.toNat (by omega) hEt (by omega) (by omega)
      (fun m hm hm0 hms e => by omega) (by omega) rfl
    rw [show t + p = i by omega] at h1
    rw [h1, h3]
    exact cyc_congr y s ⟨-1, by omega⟩

/-- On the zero class a fitted position is its value modulo `p`, less the correction of
`eq:gamma`. -/
theorem yval (hv : (v : ℤ) ≠ H) {s : ℕ} (hs0 : 0 < s) (hsp : (s : ℤ) < p)
    (hsv : E ∣ (s : ℤ) - v) {i : ℤ} (hi : E ∣ i) (hi0 : 0 ≤ i) (hiH : i ≤ N + H - s) :
    y s i = cyc y p s i -
      if 0 < N - p - i ∧ N - p - i < s - H then
        x (s - H - (N - p - i)).toNat (p - (s - H - (N - p - i)))
          * gam x y N p H (N - p - i).toNat
      else 0 := by
  have T := M.top
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hfive := M.five
  have hEm : E ∣ N - p - i := (M.dvd_N.sub T.d_dvd).sub hi
  split_ifs with h
  swap
  · rw [sub_zero]
    exact M.zread hv hs0 hsp hsv hi hi0 hiH (fun m _ h1 h2 e => h ⟨by omega, by omega⟩)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = N - p - i := ⟨(N - p - i).toNat, by omega⟩
  have hg := (M.transfers s hs0 hsp).2.2.2.2 (M.not_dvd_sub hv hsv) m (hm ▸ hEm) (by omega)
    (by omega)
  have h1 : y s (N - 2 * p - m) = cyc y p s (N - 2 * p - m) := by
    refine M.zread hv hs0 hsp hsv ?_ (by omega) (by omega) (fun m' _ h1 h2 e => by omega)
    exact (M.dvd_N.sub (T.d_dvd.mul_left 2)).sub (hm ▸ hEm)
  have e1 : (m : ℤ) = N - p - i := hm
  have e2 : (N - p - i).toNat = m := by omega
  have e3 : (((s - H.toNat - m : ℕ)) : ℤ) = s - H - (N - p - i) := by omega
  have e4 : (s - H - (N - p - i)).toNat = s - H.toNat - m := by omega
  rw [diff, show N - 2 * p - (m : ℤ) + p = i by omega, h1, e3] at hg
  rw [e2, e4, ← hg, cyc_congr y s (t := N - 2 * p - m) (t' := i) ⟨-1, by omega⟩]
  ring

/-- The private period at grade `H`: `y^H` has period `p` off `p ℤ`. -/
theorem gradeH {i : ℤ} (hi : ¬p ∣ i) (hi0 : 0 ≤ i) (hiN : i + p ≤ N) :
    y H.toNat (i + p) = y H.toNat i := by
  have T := M.top
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hlt := M.lt
  have hfive := M.five
  have h := T.full_sum H.toNat (by omega) p i (N - p - i) (by omega) (by omega) hi0 (by omega)
    (by omega) (by omega) (by omega)
  have hx0 : ∀ j, ¬p ∣ j → x 0 j = 0 := fun j hj => by
    by_contra c
    exact hj (T.x_zero j c)
  have hk : ¬p ∣ N - p - i := fun c => hi (by
    have := (T.p_dvd_N.sub (dvd_refl p)).sub c
    rwa [sub_sub_cancel] at this)
  rw [sum_eq_single 0 (fun u hu h0 => by
    rw [mem_range] at hu
    rw [M.vanish u (by omega) (by omega), M.vanish u (by omega) (by omega),
      M.vanish u (by omega) (by omega)]
    ring) (fun h => absurd (mem_range.2 (Nat.succ_pos _)) h),
    hx0 i hi, hx0 _ hk, zero_mul, zero_mul, add_zero, add_zero, Nat.sub_zero, Nat.cast_zero,
    add_zero] at h
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left T.x_zero_lag)).symm

/-- **`eq:separate-small`**: on the zero class a carrier entry at a position below `p` is a shift
of the lists. -/
theorem small (hv : (v : ℤ) ≠ H) {u s : ℕ} (hs0 : 0 < s) (hsv : E ∣ (s : ℤ) - v)
    (hus : (u : ℤ) + s < p) (hu : E ∣ (u : ℤ)) {a : ℤ} (ha : E ∣ a) (ha0 : 0 ≤ a) (hap : a < p)
    {j : ℤ} (hj : E ∣ j) : x u a * (cyc y p s (j + a + u) - cyc y p s j) = 0 := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := M.five
  have h2E := M.two_mul
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = E := ⟨E.toNat, by omega⟩
  have he0 : 0 < e := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * E = p := by
    obtain ⟨c, hc⟩ := T.d_dvd
    have : 0 ≤ c := by
      by_contra h
      have : E * c ≤ E * (-1) := mul_le_mul_of_nonneg_left (by omega) hE.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
  have : NeZero n := ⟨fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hn
    omega⟩
  have hen : E ∣ p := T.d_dvd
  -- positions on the cycle
  set pos : ZMod n → ℤ := fun z => E * z.val with hpos
  have hpos0 : ∀ z, 0 ≤ pos z ∧ pos z < p ∧ E ∣ pos z := fun z => by
    have h1 : (z.val : ℤ) < n := by exact_mod_cast z.val_lt
    have h2 : E * (z.val : ℤ) < E * n := mul_lt_mul_of_pos_left h1 hE
    rw [mul_comm E (n : ℤ), hn] at h2
    exact ⟨mul_nonneg hE.le (Int.natCast_nonneg _), h2, dvd_mul_right _ _⟩
  have hcast : ∀ t : ℤ, p ∣ pos (t : ZMod n) - E * t := fun t => by
    have h1 : ((n : ℕ) : ℤ) ∣ t - ((t : ZMod n).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 := mul_dvd_mul_left E h1
    rw [mul_comm E (n : ℤ), hn, mul_sub] at h2
    exact dvd_sub_comm.1 h2
  have hrep : ∀ t : ℤ, E ∣ t → ∃ z : ZMod n, p ∣ pos z - t := by
    rintro t ⟨c, rfl⟩
    exact ⟨c, hcast c⟩
  -- the statement at every total
  suffices key : ∀ r : ℕ, ∀ u s : ℕ, u + s = r → 0 < s → E ∣ (s : ℤ) - v → (r : ℤ) < p →
      E ∣ (u : ℤ) → ∀ i j : ZMod n,
      x u (pos i) * (cyc y p s (pos j + pos i + u) - cyc y p s (pos j)) = 0 by
    obtain ⟨zj, hzj⟩ := hrep j hj
    obtain ⟨c, rfl⟩ := ha
    have h1 : pos (c : ZMod n) = E * c := by
      have h2 := Int.eq_zero_of_abs_lt_dvd (hcast c) (abs_lt.2 ⟨by
        have := (hpos0 (c : ZMod n)).1
        omega, by
        have := (hpos0 (c : ZMod n)).2.1
        omega⟩)
      omega
    have := key (u + s) u s rfl hs0 hsv (by omega) hu c zj
    rw [h1] at this
    rwa [cyc_congr y s (t := j + E * c + u) (t' := pos zj + E * c + u) (by
        rw [show j + E * c + (u : ℤ) - (pos zj + E * c + u) = -(pos zj - j) by ring]
        exact hzj.neg_right),
      cyc_congr y s (t := j) (t' := pos zj) (by
        rw [show j - pos zj = -(pos zj - j) by ring]
        exact hzj.neg_right)]
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro u s hur hs0 hsv hrp hu i j
    have hr0 : 0 < r := by omega
    have hrv : E ∣ (r : ℤ) - v := by
      have := hsv.add hu
      rwa [show (s : ℤ) - v + u = r - v by omega] at this
    set m := (r - 1) / e + 1 with hm
    have hmlt : ∀ k, k < m → e * k < r := fun k hk => by
      have h1 : e * k ≤ e * ((r - 1) / e) := Nat.mul_le_mul_left _ (by omega)
      have h2 := Nat.mul_div_le (r - 1) e
      omega
    have hltm : ∀ k, e * k < r → k < m := fun k hk => by
      have : k ≤ (r - 1) / e := (Nat.le_div_iff_mul_le he0).2 (by
        rw [Nat.mul_comm]
        omega)
      omega
    have hek : ∀ k : ℕ, ((e * k : ℕ) : ℤ) = E * k := fun k => by rw [Nat.cast_mul, he]
    have hsk : ∀ k, k < m → 0 < r - e * k ∧ E ∣ ((r - e * k : ℕ) : ℤ) - v
        ∧ (((r - e * k : ℕ)) : ℤ) = r - E * k := fun k hk => by
      have h1 := hmlt k hk
      have h2 : (((r - e * k : ℕ)) : ℤ) = r - E * k := by
        rw [Nat.cast_sub h1.le, hek]
      refine ⟨by omega, ?_, h2⟩
      rw [h2, show (r : ℤ) - E * k - v = r - v - E * k by ring]
      exact hrv.sub (dvd_mul_right _ _)
    set A : Fin m → ZMod n → K := fun k z => x (e * k) (pos z) with hA
    set F : Fin m → ZMod n → K := fun k z => cyc y p (r - e * k) (pos z) with hF
    set c : Fin m → ZMod n := fun k => ((k : ℕ) : ZMod n) with hc
    have hF3 : ∀ (k : Fin m) (i j : ZMod n),
        F k (j + i + c k) = cyc y p (r - e * k) (pos j + pos i + (e * k : ℕ)) := by
      intro k i j
      simp only [hF]
      refine cyc_congr y _ ?_
      have h1 : j + i + c k = (((j.val : ℤ) + i.val + (k : ℕ) : ℤ) : ZMod n) := by
        simp only [hc, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      have h2 := hcast ((j.val : ℤ) + i.val + (k : ℕ))
      rw [← h1] at h2
      rw [hek]
      convert h2 using 1
      simp only [hpos]
      ring
    have hD := skew_sum_eq_zero A F c 0 (fun i j hij => ?_) (fun w w' hww s' hs' i j => ?_)
    · rcases lt_or_ge 0 0 with h | -
      · exact absurd h (lt_irrefl _)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, u = e * k := by
        rw [← he, Int.natCast_dvd_natCast] at hu
        exact hu
      have hkm : k < m := hltm k (by omega)
      have := hD ⟨k, hkm⟩ i j
      rw [diffMatrix, hF3] at this
      simp only [hA, hF] at this
      rw [show r - e * k = s by omega, ← hk] at this
      exact this
    · -- the equation at the total `r`
      have h0 : ∀ z : ZMod n, z ≠ 0 → E ≤ pos z := fun z hz => by
        have : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).1 h)
        have : E * 1 ≤ E * (z.val : ℤ) := mul_le_mul_of_nonneg_left (by omega) hE.le
        simpa [hpos] using this
      obtain ⟨hai, hai', hai''⟩ := hpos0 i
      obtain ⟨haj, haj', haj''⟩ := hpos0 j
      have hsum : E ≤ pos i + pos j := by
        by_cases hi : i = 0
        · have hj : j ≠ 0 := fun h => hij (by rw [hi, h])
          have := h0 j hj
          omega
        · have := h0 i hi
          omega
      set a := pos i with ha'
      set b := pos j with hb'
      set k : ℤ := N + H - r - a - b with hk
      have hEk : ¬E ∣ k := fun c' => (M.not_dvd_sub hv hrv) (by
        have := ((M.dvd_N.sub c').sub hai'').sub haj''
        rwa [show N - k - a - b = r - H by omega] at this)
      have h := T.full_sum r hrp.le a b k hai (by omega) haj (by omega) (by omega) (by omega)
        (by omega)
      have hxk : ∀ w ∈ range (r + 1), x w k = 0 := fun w hw => by
        rw [mem_range] at hw
        by_contra c'
        have := (M.cap (by omega) c' hEk).2
        omega
      set f : ℕ → K := fun w => x w a * (cyc y p (r - w) b - cyc y p (r - w) (b + a + w))
        + x w b * (cyc y p (r - w) a - cyc y p (r - w) (a + b + w)) with hf
      have hzero : ∀ w, w ≤ r → ∀ c', 0 ≤ c' → c' < p → E ∣ c' → x w c' ≠ 0 → E ∣ (w : ℤ) :=
        fun w hw c' _ h1 h2 h3 => M.cost (by omega) h3 h2 (by omega)
      have hxr : ∀ c', 0 ≤ c' → c' < p → E ∣ c' → x r c' = 0 := fun c' h1 h2 h3 => by
        by_contra c''
        exact M.not_dvd_grade hrv (hzero r le_rfl c' h1 h2 h3 c'')
      have h1 : ∑ w ∈ range (r + 1), f w = 0 := by
        refine (sum_congr rfl fun w hw => ?_).trans h
        rw [hxk w hw, zero_mul, add_zero]
        rw [mem_range] at hw
        simp only [hf]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hw) with rfl | hwr
        · rw [hxr a hai hai' hai'', hxr b haj haj' haj'']
          ring
        have hterm : ∀ a b : ℤ, 0 ≤ a → a < p → E ∣ a → 0 ≤ b → b < p → E ∣ b →
            x w a * (cyc y p (r - w) b - cyc y p (r - w) (b + a + w))
              = x w a * (y (r - w) b - y (r - w) (b + a + w)) := by
          intro a b ha1 ha2 ha3 hb1 hb2 hb3
          by_cases hx : x w a = 0
          · rw [hx, zero_mul, zero_mul]
          have hEw := hzero w (by omega) a ha1 ha2 ha3 hx
          have hsv' : E ∣ (((r - w : ℕ)) : ℤ) - v := by
            have := hrv.sub hEw
            rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
          rw [← M.zread hv (by omega) (by omega) hsv' hb3 hb1 (by omega) (fun m' _ _ _ => by omega),
            ← M.zread hv (by omega) (by omega) hsv' ((hb3.add ha3).add hEw) (by omega) (by omega)
              (fun m' _ _ _ => by omega)]
        rw [hterm a b hai hai' hai'' haj haj' haj'', hterm b a haj haj' haj'' hai hai' hai'']
        congr 1
        have o1 : y (r - w) k = -y (r - w) (a + b + w) := by
          rw [show k = N + H - ((r - w : ℕ) : ℤ) - (a + b + w) by omega, T.y_odd]
        have o2 : y (r - w) (k + b + w) = -y (r - w) a := by
          rw [show k + b + (w : ℤ) = N + H - ((r - w : ℕ) : ℤ) - a by omega, T.y_odd]
        rw [o1, o2]
        ring
      have h2 : ∑ w ∈ range (r + 1), f w = ∑ k ∈ range m, f (e * k) := by
        rw [← sum_image (f := f) (g := fun k => e * k) (s := range m)
          fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he0 h]
        symm
        refine sum_subset (fun w hw => ?_) fun w hw hw' => ?_
        · obtain ⟨k, hk, rfl⟩ := mem_image.1 hw
          rw [mem_range] at hk ⊢
          have := hmlt k hk
          omega
        rw [mem_range] at hw
        simp only [hf]
        have hz : ∀ c', 0 ≤ c' → c' < p → E ∣ c' → x w c' = 0 := fun c' h1 h2 h3 => by
          by_contra c''
          have hEw := hzero w (by omega) c' h1 h2 h3 c''
          rw [← he, Int.natCast_dvd_natCast] at hEw
          obtain ⟨k, hk⟩ := hEw
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hw) with h | h
          · rw [h] at c''
            exact c'' (hxr c' h1 h2 h3)
          exact hw' (mem_image.2 ⟨k, mem_range.2 (hltm k (by omega)), hk.symm⟩)
        rw [hz a hai hai' hai'', hz b haj haj' haj'', zero_mul, zero_mul, add_zero]
      rw [h2, ← Fin.sum_univ_eq_sum_range (fun k => f (e * k))] at h1
      rw [← neg_eq_zero, ← sum_neg_distrib, ← h1]
      refine sum_congr rfl fun w _ => ?_
      simp only [diffMatrix]
      rw [hF3, hF3]
      simp only [hf, hA, hF, ← ha', ← hb']
      ring
    · -- the earlier rows act on the later ones
      have hinv : shiftGroup (A w) (c w) ≤
          { carrier := {s' | ∀ z, F w' (z + s') = F w' z}
            zero_mem' := fun z => by rw [add_zero]
            add_mem' := fun {s t} hs ht z => by rw [← add_assoc, ht, hs]
            neg_mem' := fun {s} hs z => by
              have := hs (z + -s)
              rwa [neg_add_cancel_right, eq_comm] at this } := by
        refine (AddSubgroup.closure_le _).2 ?_
        rintro t ⟨i', hi', rfl⟩ z
        have h1 := hsk w' w'.2
        have hwlt : e * (w : ℕ) < e * (w' : ℕ) := Nat.mul_lt_mul_of_pos_left hww he0
        have h3 := hmlt w' w'.2
        have := ih (e * w + (r - e * w')) (by omega) (e * w) (r - e * w') rfl h1.1 h1.2.1
          (by omega) (by rw [hek]; exact dvd_mul_right _ _) i' z
        have h4 := (mul_eq_zero.1 this).resolve_left hi'
        rw [sub_eq_zero] at h4
        have h5 : F w' (z + (i' + c w)) = cyc y p (r - e * w') (pos z + pos i' + (e * w : ℕ)) := by
          simp only [hF]
          refine cyc_congr y _ ?_
          have h1 : z + (i' + c w) = (((z.val : ℤ) + i'.val + (w : ℕ) : ℤ) : ZMod n) := by
            simp only [hc, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_assoc]
          have h2 := hcast ((z.val : ℤ) + i'.val + (w : ℕ))
          rw [← h1] at h2
          rw [hek]
          convert h2 using 1
          simp only [hpos]
          ring
        rw [h5, h4]
      have := hinv hs' (j + i + c w')
      simp only [diffMatrix]
      rw [show j + s' + i + c w' = j + i + c w' + s' by abel, this, hinv hs' j]

/-- **`eq:landing-correction`** at a position `a = N - p - τ ≥ p` of the zero class, on the
position `j` of the zero class. -/
theorem landing (hv : (v : ℤ) ≠ H) {a τ : ℤ} (ha : E ∣ a) (hpa : p ≤ a) (hτ : τ = N - p - a)
    (hτ0 : 0 < τ) {r : ℕ} (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p) {j : ℤ} (hj : E ∣ j)
    (hj0 : 0 ≤ j) (hjp : j < p) (hk : j + r ≤ p + τ + H) (hjτ : (r : ℤ) ≤ τ ∨ j < τ) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w))
      = -(if 0 < τ - j ∧ τ - j < r - H then
          x (r - H - (τ - j)).toNat (p - (r - H - (τ - j)))
            * (diff y (H + (τ - j)).toNat a p
              + ∑ w ∈ range (τ - j).toNat,
                (x w a + x w j) * gam x y N p H (τ - j - w).toNat)
          else 0) := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := M.five
  have h2E := M.two_mul
  have hEp : E ∣ p := T.d_dvd
  have hEτ : E ∣ τ := hτ ▸ (M.dvd_N.sub hEp).sub ha
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => M.not_dvd_grade hrv (by
    rw [h]
    exact dvd_zero E)
  set m := τ - j with hm
  have hEm : E ∣ m := hEτ.sub hj
  set k : ℤ := N + H - r - a - j with hk'
  have hkm : k = p + H + m - r := by omega
  have hEk : ¬E ∣ k := fun c => (M.not_dvd_sub hv hrv) (by
    have := ((M.dvd_N.sub c).sub ha).sub hj
    rwa [show N - k - a - j = r - H by omega] at this)
  have h := T.full_sum r hrp.le a j k (by omega) (by omega) hj0 (by omega) (by omega) (by omega)
    (by omega)
  rw [sum_add_distrib, sum_add_distrib] at h
  set A : K := x (r - H - m).toNat (p - (r - H - m)) with hA
  set C : ℕ → K := fun w => if (w : ℤ) < m ∧ m < r - H then A * gam x y N p H (m - w).toNat
    else 0 with hC
  -- the costs at the two legs of the zero class
  have hxa : ∀ w : ℕ, w ≤ r → x w a ≠ 0 → w < r ∧ E ∣ (w : ℤ) := fun w hw hx => by
    have h1 := M.cost (w := w) (by omega) hx ha (by omega)
    refine ⟨lt_of_le_of_ne hw fun e => M.not_dvd_grade hrv (e ▸ h1), h1⟩
  have hxj : ∀ w : ℕ, w ≤ r → x w j ≠ 0 → 0 < w ∧ w < r ∧ E ∣ (w : ℤ) := fun w hw hx => by
    have h1 := M.cost (w := w) (by omega) hx hj (by omega)
    have h2 := (T.x_supp w j hx).1
    exact ⟨by omega, lt_of_le_of_ne hw fun e => M.not_dvd_grade hrv (e ▸ h1), h1⟩
  have hsv : ∀ w : ℕ, w < r → E ∣ (w : ℤ) → 0 < r - w ∧ (((r - w : ℕ)) : ℤ) < p
      ∧ E ∣ (((r - w : ℕ)) : ℤ) - v := fun w hw hEw => by
    refine ⟨by omega, by omega, ?_⟩
    have := hrv.sub hEw
    rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
  -- the value at a common landing position
  have land : ∀ w : ℕ, w < r → E ∣ (w : ℤ) → ∀ i, i = a + j + w →
      y (r - w) i = cyc y p (r - w) i - C w := by
    intro w hw hEw i hi
    have h1 := hsv w hw hEw
    rw [M.yval hv h1.1 h1.2.1 h1.2.2 (i := i) (hi ▸ (ha.add hj).add hEw) (by omega) (by omega)]
    congr 1
    simp only [hC, hA]
    have e : N - p - i = m - w := by omega
    rw [e]
    by_cases hc : (w : ℤ) < m ∧ m < r - H
    · rw [ite_eq_left (show 0 < m - w ∧ m - w < ((r - w : ℕ) : ℤ) - H by omega), ite_eq_left hc,
        show ((r - w : ℕ) : ℤ) - H - (m - w) = r - H - m by omega]
    · rw [ite_eq_right (show ¬(0 < m - w ∧ m - w < ((r - w : ℕ) : ℤ) - H) by omega),
        ite_eq_right hc]
  have S1 : ∑ w ∈ range (r + 1), x w a * (y (r - w) j - y (r - w) (j + a + w))
      = ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w))
        + ∑ w ∈ range r, x w a * C w := by
    rw [sum_range_succ, show x r a = 0 from by_contra fun c => (lt_irrefl r (hxa r le_rfl c).1),
      zero_mul, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    by_cases hx : x w a = 0
    · rw [hx]
      ring
    have h1 := (hxa w hw.le hx).2
    rw [land w hw h1 (j + a + w) (by ring), show y (r - w) j = cyc y p (r - w) j by
      rw [cyc, Int.emod_eq_of_lt hj0 hjp]]
    ring
  have S2 : ∑ w ∈ range (r + 1), x w j * (y (r - w) k - y (r - w) (k + j + w))
      = ∑ w ∈ range r, x w j * C w := by
    rw [sum_range_succ, show x r j = 0 from by_contra fun c => (lt_irrefl r (hxj r le_rfl c).2.1),
      zero_mul, add_zero]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    by_cases hx : x w j = 0
    · rw [hx, zero_mul, zero_mul]
    obtain ⟨hw0, -, hEw⟩ := hxj w hw.le hx
    have h1 := hsv w hw hEw
    have o1 : y (r - w) k = -y (r - w) (a + j + w) := by
      rw [show k = N + H - ((r - w : ℕ) : ℤ) - (a + j + w) by omega, T.y_odd]
    have o2 : y (r - w) (k + j + w) = -y (r - w) a := by
      rw [show k + j + (w : ℤ) = N + H - ((r - w : ℕ) : ℤ) - a by omega, T.y_odd]
    have h2 : y (r - w) a = cyc y p (r - w) a := by
      refine M.zread hv h1.1 h1.2.1 h1.2.2 ha (by omega) (by omega) (fun m' _ h3 h4 e => ?_)
      have h5 := (T.x_supp w j hx).1
      omega
    have h3 := M.small hv (u := w) (s := r - w) h1.1 h1.2.2 (by omega) hEw hj hj0 hjp (j := a) ha
    have h4 := (mul_eq_zero.1 h3).resolve_left hx
    rw [sub_eq_zero] at h4
    rw [o1, o2, h2, land w hw hEw (a + j + w) rfl, h4]
    ring
  have S3 : ∑ w ∈ range (r + 1), x w k * (y (r - w) a - y (r - w) (a + k + w))
      = if 0 < m ∧ m < r - H then A * diff y (H + m).toNat a p else 0 := by
    have hcap : ∀ w ∈ range (r + 1), x w k ≠ 0 → (w : ℤ) = r - H - m := fun w hw hx => by
      rw [mem_range] at hw
      have := (M.cap (w := w) (by omega) hx hEk).2
      omega
    by_cases hmr : 0 ≤ m ∧ m < r - H
    swap
    · rw [sum_eq_zero fun w hw => ?_, ite_eq_right (fun c => hmr ⟨c.1.le, c.2⟩)]
      refine mul_eq_zero_of_left (by_contra fun c => hmr ?_) _
      have h1 := hcap w hw c
      rw [mem_range] at hw
      have h2 := (M.cap (w := w) (by omega) c hEk).1
      refine ⟨?_, by omega⟩
      by_contra h3
      have := Int.le_of_dvd (by omega) hEm.neg_right
      omega
    set w0 := (r - H - m).toNat with hw0
    have e0 : (w0 : ℤ) = r - H - m := by omega
    rw [sum_eq_single_of_mem w0 (mem_range.2 (by omega)) fun w hw hne => ?_]
    swap
    · refine mul_eq_zero_of_left (by_contra fun c => hne ?_) _
      have := hcap w hw c
      omega
    rw [show x w0 k = A by rw [hA, show k = p - (r - H - m) by omega],
      show r - w0 = (H + m).toNat by omega, show a + k + (w0 : ℤ) = a + p by omega]
    by_cases hm0 : 0 < m
    · rw [ite_eq_left ⟨hm0, hmr.2⟩, diff]
    have hm0' : m = 0 := by omega
    rw [ite_eq_right (fun c => hm0 c.1), show (H + m).toNat = H.toNat by rw [hm0', add_zero]]
    have hpa' : ¬p ∣ a := fun c => by
      have h1 : p ∣ τ := hτ ▸ (T.p_dvd_N.sub (dvd_refl p)).sub c
      have := Int.le_of_dvd hτ0 h1
      omega
    rw [M.gradeH hpa' (by omega) (by omega), sub_self, mul_zero]
  rw [S1, S2, S3] at h
  have S4 : ∑ w ∈ range r, x w a * C w + ∑ w ∈ range r, x w j * C w
      = if 0 < m ∧ m < r - H then
          A * ∑ w ∈ range m.toNat, (x w a + x w j) * gam x y N p H (m - w).toNat else 0 := by
    rw [← sum_add_distrib]
    split_ifs with hc
    swap
    · refine sum_eq_zero fun w _ => ?_
      simp only [hC]
      rw [ite_eq_right (fun c => hc ⟨by omega, c.2⟩), mul_zero, mul_zero, add_zero]
    rw [mul_sum]
    symm
    refine sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
    · rw [mem_range] at hw ⊢
      omega
    · rw [mem_sdiff, mem_range, mem_range] at hw
      simp only [hC]
      rw [ite_eq_right (fun c => hw.2 (by omega)), mul_zero, mul_zero, add_zero]
    · rw [mem_range] at hw
      simp only [hC]
      rw [ite_eq_left ⟨by omega, hc.2⟩]
      ring
  split_ifs at h S4 ⊢ with hc
  · rw [mul_add]
    linear_combination h - S4
  · rw [neg_zero]
    linear_combination h - S4

omit M in
/-- A list of period `g` on the multiples of `E` has no total increment on a cycle of length `g`. -/
theorem sum_cycle {E g c : ℤ} {n : ℕ} [NeZero n] (hg : (n : ℤ) * E = g) (hc : E ∣ c) (f : ℤ → K)
    (hf : ∀ t t', E ∣ t → g ∣ t' - t → f t' = f t) :
    ∑ i ∈ range n, (f (E * i) - f (E * i + c)) = 0 := by
  obtain ⟨b, rfl⟩ := hc
  set φ : ZMod n → K := fun z => f (E * z.val) with hφ
  have h1 : ∀ i ∈ range n, f (E * i) - f (E * i + E * b) = φ i - φ (i + (b : ZMod n)) := by
    intro i hi
    rw [mem_range] at hi
    simp only [hφ]
    rw [ZMod.val_natCast_of_lt hi]
    congr 1
    symm
    refine hf _ _ ((dvd_mul_right _ _).add (dvd_mul_right _ _)) ?_
    have h2 : (n : ℤ) ∣ (i : ℤ) + b - (((i : ZMod n) + (b : ZMod n)).val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have h3 := mul_dvd_mul_left E h2
    rw [mul_comm E (n : ℤ), hg] at h3
    have h4 := h3.neg_right
    convert h4 using 1
    ring
  have h2 : ∀ F : ZMod n → K, ∑ i ∈ range n, F i = ∑ z, F z := fun F => by
    refine sum_bij' (fun i _ => (i : ZMod n)) (fun z _ => z.val) (fun _ _ => mem_univ _)
      (fun z _ => mem_range.2 z.val_lt) (fun i hi => ?_) (fun z _ => ?_) fun _ _ => rfl
    · exact ZMod.val_natCast_of_lt (mem_range.1 hi)
    · exact ZMod.natCast_zmod_val z
  rw [sum_congr rfl h1, h2 (fun z => φ z - φ (z + (b : ZMod n))), sum_sub_distrib, sub_eq_zero]
  exact (Fintype.sum_equiv (Equiv.addRight (b : ZMod n)) (fun z => φ (z + b)) φ fun _ => rfl).symm

/-- **`eq:homogeneous-average` on the zero class** at a position `a = N - p - τ ≥ p`, when the
lists at the active costs have period `g` there. -/
theorem zero_hom (hv : (v : ℤ) ≠ H) {a τ g : ℤ} (ha : E ∣ a) (hpa : p ≤ a) (hτ : τ = N - p - a)
    (hτ0 : 0 < τ) (hg0 : 0 < g) (hEg : E ∣ g) (hgp : g ∣ p) {R : ℕ} (hRp : (R : ℤ) < p)
    (hcase : (R : ℤ) ≤ τ ∨ g ≤ τ)
    (hper : ∀ r ≤ R, E ∣ (r : ℤ) - v → ∀ w < r, x w a ≠ 0 → ∀ t, E ∣ t →
      cyc y p (r - w) (t + g) = cyc y p (r - w) t)
    {r : ℕ} (hr : r ≤ R) (hrv : E ∣ (r : ℤ) - v) {j : ℤ} (hj : E ∣ j) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hEp : E ∣ p := T.d_dvd
  have hEτ : E ∣ τ := hτ ▸ (M.dvd_N.sub hEp).sub ha
  have hgle : g ≤ p := Int.le_of_dvd hp hgp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * E = g := by
    obtain ⟨c, hc⟩ := hEg
    have : 0 ≤ c := by
      by_contra h
      have : E * c ≤ E * (-1) := mul_le_mul_of_nonneg_left (by omega) hE.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
  have : NeZero n := ⟨fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hn
    omega⟩
  set Hs : ℕ → ℤ → K := fun r t =>
    ∑ w ∈ range r, x w a * (cyc y p (r - w) t - cyc y p (r - w) (t + a + w)) with hHs
  set A : ℤ → K := fun c => x c.toNat (p - c) with hA
  set C : ℤ → K := fun m => diff y (H + m).toNat a p
    + ∑ w ∈ range m.toNat, (x w a + x w (τ - m)) * gam x y N p H (m - w).toNat with hC
  -- the lists are periodic on the cycle of length `g`
  have hperg : ∀ r ≤ R, E ∣ (r : ℤ) - v → ∀ w < r, x w a ≠ 0 → ∀ t t', E ∣ t → g ∣ t' - t →
      cyc y p (r - w) t' = cyc y p (r - w) t := by
    intro r hr hrv w hw hx t t' ht ⟨c, hc⟩
    have h1 : Function.Periodic (fun c : ℤ => cyc y p (r - w) (t + c * g)) 1 := fun c => by
      change cyc y p (r - w) (t + (c + 1) * g) = cyc y p (r - w) (t + c * g)
      rw [show t + (c + 1) * g = t + c * g + g by ring]
      exact hper r hr hrv w hw hx _ (ht.add (hEg.mul_left c))
    have h2 := h1.int_mul c 0
    simp only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] at h2
    rwa [show t' = t + c * g by linear_combination hc]
  have hEw : ∀ r ≤ R, ∀ w < r, x w a ≠ 0 → E ∣ (w : ℤ) := fun r hr w hw hx =>
    M.cost (by omega) hx ha (by omega)
  have hHper : ∀ r ≤ R, E ∣ (r : ℤ) - v → ∀ t t', E ∣ t → g ∣ t' - t → Hs r t' = Hs r t := by
    intro r hr hrv t t' ht htt
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    by_cases hx : x w a = 0
    · rw [hx, zero_mul, zero_mul]
    rw [hperg r hr hrv w hw hx t t' ht htt, hperg r hr hrv w hw hx (t + a + w) (t' + a + w)
      ((ht.add ha).add (hEw r hr w hw hx)) (by
        rwa [show t' + a + (w : ℤ) - (t + a + w) = t' - t by ring])]
  have hsum : ∀ r ≤ R, E ∣ (r : ℤ) - v → ∑ i ∈ range n, Hs r (E * i) = 0 := by
    intro r hr hrv
    simp only [hHs]
    rw [sum_comm]
    refine sum_eq_zero fun w hw => ?_
    rw [mem_range] at hw
    by_cases hx : x w a = 0
    · exact sum_eq_zero fun _ _ => by rw [hx, zero_mul]
    rw [← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    have := sum_cycle hn (ha.add (hEw r hr w hw hx)) (cyc y p (r - w)) (hperg r hr hrv w hw hx)
    simpa only [add_assoc] using this
  have hland : ∀ r ≤ R, E ∣ (r : ℤ) - v → ∀ i < n, Hs r (E * i)
      = -(if 0 < τ - E * i ∧ τ - E * i < r - H then
          A (r - H - (τ - E * i)) * C (τ - E * i) else 0) := by
    intro r hr hrv i hi
    have h1 : E * (i : ℤ) < g := by
      have : E * (i : ℤ) < E * n := mul_lt_mul_of_pos_left (by exact_mod_cast hi) hE
      rwa [mul_comm E (n : ℤ), hn] at this
    have h2 : 0 ≤ E * (i : ℤ) := mul_nonneg hE.le (Int.natCast_nonneg _)
    have := M.landing hv ha hpa hτ hτ0 (r := r) hrv (by omega) (j := E * i) (dvd_mul_right _ _)
      h2 (by omega) (by omega) (by omega)
    simp only [hHs, hA, hC, sub_sub_cancel]
    exact this
  -- each product vanishes, by the least cost and the least position
  have prod : ∀ (c m : ℤ), 0 < c → 0 < m → (∃ i < n, m = τ - E * i) → H + m + c ≤ R →
      E ∣ H + m + c - v → A c * C m = 0 := by
    intro c m hc0 hm0 hmi hle hdv
    by_contra hne
    have hAc : A c ≠ 0 := left_ne_zero_of_mul hne
    have hCm : C m ≠ 0 := right_ne_zero_of_mul hne
    have hEm : ∀ m', (∃ i < n, m' = τ - E * i) → E ∣ m' := fun m' ⟨i, _, e⟩ =>
      e ▸ hEτ.sub (dvd_mul_right _ _)
    have hEc : E ∣ H + c - v := by
      have := hdv.sub (hEm m hmi)
      rwa [show H + m + c - v - m = H + c - v by ring] at this
    classical
    have hPc : ∃ k : ℕ, 0 < k ∧ A k ≠ 0 ∧ E ∣ H + (k : ℤ) - v :=
      ⟨c.toNat, by omega, by rwa [Int.toNat_of_nonneg hc0.le],
        by rwa [Int.toNat_of_nonneg hc0.le]⟩
    have hPm : ∃ k : ℕ, 0 < k ∧ C k ≠ 0 ∧ ∃ i < n, (k : ℤ) = τ - E * i :=
      ⟨m.toNat, by omega, by rwa [Int.toNat_of_nonneg hm0.le],
        by rwa [Int.toNat_of_nonneg hm0.le]⟩
    have hmin : ∀ k : ℤ, 0 < k → A k ≠ 0 → E ∣ H + k - v → (Nat.find hPc : ℤ) ≤ k := by
      intro k h1 h2 h3
      have := Nat.find_min' hPc (m := k.toNat) ⟨by omega, by rwa [Int.toNat_of_nonneg h1.le],
        by rwa [Int.toNat_of_nonneg h1.le]⟩
      omega
    have hminm : ∀ k : ℤ, 0 < k → C k ≠ 0 → (∃ i < n, k = τ - E * i) →
        (Nat.find hPm : ℤ) ≤ k := by
      intro k h1 h2 h3
      have := Nat.find_min' hPm (m := k.toNat) ⟨by omega, by rwa [Int.toNat_of_nonneg h1.le],
        by rwa [Int.toNat_of_nonneg h1.le]⟩
      omega
    obtain ⟨c1, c2, c3⟩ := Nat.find_spec hPc
    obtain ⟨m1, m2, i0, hi0, m3⟩ := Nat.find_spec hPm
    have hc_le := hmin c hc0 hAc hEc
    have hm_le := hminm m hm0 hCm hmi
    set c0 : ℤ := (Nat.find hPc : ℤ) with hc0'
    set m0 : ℤ := (Nat.find hPm : ℤ) with hm0'
    have hc0p : 0 < c0 := by omega
    have hm0p : 0 < m0 := by omega
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = H + m0 + c0 := ⟨(H + m0 + c0).toNat, by omega⟩
    have hrR : r ≤ R := by omega
    have hrv : E ∣ (r : ℤ) - v := by
      have := c3.add (hEm m0 ⟨i0, hi0, m3⟩)
      rwa [show H + c0 - v + m0 = r - v by omega] at this
    have h1 := hsum r hrR hrv
    rw [sum_congr rfl fun i hi => hland r hrR hrv i (mem_range.1 hi),
      sum_eq_single_of_mem i0 (mem_range.2 hi0) fun i hi hne => ?_] at h1
    · rw [ite_eq_left (show 0 < τ - E * i0 ∧ τ - E * i0 < r - H by omega), ← m3,
        show (r : ℤ) - H - m0 = c0 by omega, neg_eq_zero] at h1
      exact (mul_eq_zero.1 h1).elim c2 m2
    rw [neg_eq_zero]
    split_ifs with hw
    swap
    · rfl
    by_contra hne'
    rw [mem_range] at hi
    have h2 := hminm _ hw.1 (right_ne_zero_of_mul hne') ⟨i, hi, rfl⟩
    have h3 := hmin (r - H - (τ - E * i)) (by omega) (left_ne_zero_of_mul hne') (by
      have := hrv.sub (hEm _ ⟨i, hi, rfl⟩)
      rwa [show (r : ℤ) - v - (τ - E * i) = H + (r - H - (τ - E * i)) - v by ring] at this)
    refine hne (mul_left_cancel₀ hE.ne' ?_ |> fun h : (i : ℤ) = i0 => by exact_mod_cast h)
    omega
  -- conclude at an arbitrary position
  have hjg : E ∣ j % g := by
    rw [Int.emod_def]
    exact hj.sub (hEg.mul_right _)
  obtain ⟨b, hb⟩ := hjg
  have hb0 : 0 ≤ b := by
    by_contra h
    have : E * b ≤ E * (-1) := mul_le_mul_of_nonneg_left (by omega) hE.le
    have := Int.emod_nonneg j hg0.ne'
    omega
  have hbn : b.toNat < n := by
    have h1 := Int.emod_lt_of_pos j hg0
    rw [hb, ← hn, mul_comm (n : ℤ)] at h1
    have := lt_of_mul_lt_mul_left h1 hE.le
    omega
  have e1 : E * (b.toNat : ℤ) = j % g := by rw [Int.toNat_of_nonneg hb0, hb]
  change Hs r j = 0
  rw [hHper r hr hrv (E * b.toNat) j (dvd_mul_right _ _) (by
    rw [e1, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _), hland r hr hrv _ hbn, neg_eq_zero]
  split_ifs with hw
  swap
  · rfl
  refine prod _ _ (by omega) hw.1 ⟨b.toNat, hbn, rfl⟩ (by omega) ?_
  rwa [show H + (τ - E * (b.toNat : ℤ)) + (r - H - (τ - E * b.toNat)) - v = r - v by ring]

/-- **`eq:homogeneous-average` on a private class**, at a position `a` of the zero class whose
equation exists. -/
theorem reg_hom {a : ℤ} (ha : E ∣ a) (haH : H < a) (haN : a < N - p) {r : ℕ}
    (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p) {j : ℤ} (hj1 : ¬E ∣ j) (hj2 : ¬E ∣ H - v - j)
    (hj0 : 0 ≤ j) (hjp : j < p) (hk : 0 ≤ N + H - r - a - j) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  have T := M.top
  have hp := T.p_pos
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => M.not_dvd_grade hrv (by
    rw [h]
    exact dvd_zero E)
  have S : AnchorStep N p E H p G x y r :=
    { lists := T
      anchor := rfl
      lt := M.lt
      le := hrp
      regular := fun w a b => (M.transfers w a (by omega)).1
      period := fun w a b => (M.transfers w a (by omega)).2.2.1
      grid := fun w a b => (M.transfers w a (by omega)).2.1
      singular := fun w a b => (M.transfers w a (by omega)).2.2.2.1
      gamma := fun w a b => (M.transfers w a (by omega)).2.2.2.2 }
  obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
  have c2 : ¬E ∣ H - r - j := fun e => hj2 (by
    have := e.add hrv
    rwa [show H - (r : ℤ) - j + (r - v) = H - v - j by ring] at this)
  have h := S.mixed_read hnp hr0 le_rfl ha haH haN hj1 c2 hj0 hjp hk
  have he := S.err_eq_zero hr0 ha haH haN hj1 c2 hj0 hjp hk
  have hxr : x r a = 0 := by
    by_contra c
    exact M.not_dvd_grade hrv (M.cost hrp c ha (by omega))
  rw [he, hxr, zero_mul, add_zero, add_zero] at h
  refine (sum_congr rfl fun w _ => ?_).trans h
  have hval : ∀ b : ℤ, (((b : ZMod np)).val : ℤ) = b % p := fun b => by
    have : NeZero np := ⟨by omega⟩
    rw [ZMod.val_intCast, hnp]
  rw [cyc, cyc, ← Int.cast_add, hval, hval, add_assoc]

/-- The first-frequency step: `eq:homogeneous-average` on a class at every total gives the
period. -/
theorem of_hom {a : ℤ} (ha : E ∣ a) (haN : a ≠ N - p) {u s : ℕ} (hs0 : 0 < s)
    (hsv : E ∣ (s : ℤ) - v) (hus : (u : ℤ) + s < p) (hx : x u a ≠ 0) (c0 : ℤ)
    (h : ∀ r ≤ u + s, E ∣ (r : ℤ) - v → ∀ j, E ∣ j - c0 → 0 ≤ j → j < p →
      ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0)
    {j : ℤ} (hj : E ∣ j - c0) : cyc y p s (j + (a + u)) = cyc y p s j := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hv0 := M.v_pos
  have hvE := M.v_lt
  have hEu : E ∣ (u : ℤ) := M.cost (by omega) hx ha haN
  obtain ⟨np, hnp⟩ : ∃ k : ℕ, (k : ℤ) = p := ⟨p.toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ k : ℕ, (k : ℤ) = E := ⟨E.toNat, by omega⟩
  have : NeZero np := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hdvd : n ∣ np := by
    rw [← Int.natCast_dvd_natCast, hn, hnp]
    exact T.d_dvd
  obtain ⟨mm, hmm⟩ := hdvd
  have : NeZero mm := ⟨fun h => by
    rw [h, mul_zero] at hmm
    exact NeZero.ne np hmm⟩
  set π := ZMod.castHom (show n ∣ np from ⟨mm, hmm⟩) (ZMod n) with hπ
  set Z : ℕ → ZMod np → K := fun w t => y w t.val with hZ
  have hZc : ∀ (w : ℕ) (b : ℤ), Z w (b : ZMod np) = cyc y p w b := fun w b => by
    simp only [hZ, cyc]
    rw [ZMod.val_intCast, hnp]
  have hmod : ∀ k : ℕ, E ∣ (k : ℤ) - v → k % n = v := fun k hk => by
    rw [← hn] at hk
    have h1 : v ≡ k [MOD n] := Nat.modEq_iff_dvd.2 hk
    rw [← h1, Nat.mod_eq_of_lt (by omega)]
  have hRv : E ∣ ((u + s : ℕ) : ℤ) - v := by
    have := hsv.add hEu
    rwa [show (s : ℤ) - v + u = ((u + s : ℕ) : ℤ) - v by push_cast; ring] at this
  have key := progression_period (np := np) (n := n) (mm := mm) hmm π (j : ZMod np)
    (fun w => x w a) a (hn ▸ ha) Z (u + s) (by rw [hmod _ hRv]; omega)
    (fun w hw hxw => by
      rw [← Int.natCast_dvd_natCast, hn]
      exact M.cost (by omega) hxw ha haN)
    (fun r hr hrmod t ht => ?_) (u := u) (by omega) hx (t := (j : ZMod np)) rfl
  · rw [show u + s - u = s by omega, ← Int.cast_add, hZc, hZc] at key
    exact key
  rw [hmod _ hRv] at hrmod
  have hrv : E ∣ (r : ℤ) - v := by
    have h1 : v ≡ r [MOD n] := by
      change v % n = r % n
      rw [hrmod, Nat.mod_eq_of_lt (by omega)]
    rw [← hn]
    exact Nat.modEq_iff_dvd.1 h1
  have ht0 : (((t.val : ℤ)) : ZMod np) = t := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have htp : (t.val : ℤ) < p := by
    have := t.val_lt
    omega
  have htj : E ∣ (t.val : ℤ) - c0 := by
    rw [← ht0, map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub, hn] at ht
    have := hj.sub ht
    rwa [show j - c0 - (j - (t.val : ℤ)) = t.val - c0 by ring] at this
  refine (sum_congr rfl fun w _ => ?_).trans
    (h r hr hrv t.val htj (Int.natCast_nonneg _) htp)
  rw [← ht0, ← Int.cast_add, hZc, hZc, ht0, add_assoc]

/-- The period of a pair on a class, when `a` lies below `p`, or when the lists at the active costs
have period `g` on that class. -/
theorem pair_period {a τ g c0 : ℤ} (ha : E ∣ a) (haH : H < a) (haN : a < N - p) (hτ : τ = N - p - a)
    (hg0 : 0 < g) (hEg : E ∣ g) (hgp : g ∣ p) {u s : ℕ} (hs0 : 0 < s) (hsv : E ∣ (s : ℤ) - v)
    (hus : (u : ℤ) + s < p) (hx : x u a ≠ 0) (hcase : (u : ℤ) + s ≤ τ ∨ g ≤ τ)
    (hc0 : ¬E ∣ H - v - c0) (hpa : ¬E ∣ c0 ∨ p ≤ a ∨ a < p)
    (hper : p ≤ a → ∀ r ≤ u + s, E ∣ (r : ℤ) - v → ∀ w < r, x w a ≠ 0 → ∀ t, E ∣ t - c0 →
      cyc y p (r - w) (t + g) = cyc y p (r - w) t)
    {j : ℤ} (hj : E ∣ j - c0) : cyc y p s (j + (a + u)) = cyc y p s j := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hEu : E ∣ (u : ℤ) := M.cost (by omega) hx ha (by omega)
  have hτ0 : 0 < τ := by omega
  have hgle : g ≤ p := Int.le_of_dvd hp hgp
  by_cases hz : E ∣ c0
  swap
  · refine M.of_hom ha (by omega) hs0 hsv hus hx c0 (fun r hr hrv i hi hi0 hip => ?_) hj
    have h1 : ¬E ∣ i := fun c => hz (by
      have := c.sub hi
      rwa [sub_sub_cancel] at this)
    have h2 : ¬E ∣ H - v - i := fun c => hc0 (by
      have := c.add hi
      rwa [show H - (v : ℤ) - i + (i - c0) = H - v - c0 by ring] at this)
    by_cases hig : i < τ + H ∨ (r : ℤ) ≤ τ + H
    · exact M.reg_hom ha haH haN hrv (by omega) h1 h2 hi0 hip (by omega)
    -- the positions past the cycle of length `g` are read on it
    have hg : g ≤ τ := by omega
    have hpa' : p ≤ a := by
      by_contra h
      have := M.five
      omega
    have h3 : E ∣ i % g - c0 := by
      rw [Int.emod_def, show i - g * (i / g) - c0 = i - c0 - g * (i / g) by ring]
      exact hi.sub (hEg.mul_right _)
    have h4 := Int.emod_nonneg i hg0.ne'
    have h5 := Int.emod_lt_of_pos i hg0
    have h6 := M.reg_hom ha haH haN (r := r) hrv (by omega) (j := i % g) (fun c => hz (by
        have := c.sub h3
        rwa [sub_sub_cancel] at this)) (fun c => hc0 (by
        have := c.add h3
        rwa [show H - (v : ℤ) - i % g + (i % g - c0) = H - v - c0 by ring] at this)) h4
      (by omega) (by omega)
    refine (sum_congr rfl fun w hw => ?_).trans h6
    rw [mem_range] at hw
    by_cases hxw : x w a = 0
    · rw [hxw, zero_mul, zero_mul]
    have hEw : E ∣ (w : ℤ) := M.cost (by omega) hxw ha (by omega)
    have hall : ∀ t t', E ∣ t - c0 → g ∣ t' - t → cyc y p (r - w) t' = cyc y p (r - w) t := by
      intro t t' ht ⟨c, hc⟩
      have h1 : Function.Periodic (fun c : ℤ => cyc y p (r - w) (t + c * g)) 1 := fun c => by
        change cyc y p (r - w) (t + (c + 1) * g) = cyc y p (r - w) (t + c * g)
        rw [show t + (c + 1) * g = t + c * g + g by ring]
        refine hper hpa' r hr hrv w hw hxw _ ?_
        rw [show t + c * g - c0 = t - c0 + c * g by ring]
        exact ht.add (hEg.mul_left c)
      have h2 := h1.int_mul c 0
      simp only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] at h2
      rwa [show t' = t + c * g by linear_combination hc]
    have hig' : g ∣ i - i % g := by
      rw [Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [hall (i % g) i h3 hig', hall (i % g + a + w) (i + a + w) (by
      rw [show i % g + a + (w : ℤ) - c0 = i % g - c0 + a + w by ring]
      exact (h3.add ha).add hEw) (by
      rwa [show i + a + (w : ℤ) - (i % g + a + w) = i - i % g by ring])]
  have hv : (v : ℤ) ≠ H := fun c => hc0 (by
    rw [c, sub_self, zero_sub]
    exact dvd_neg.2 hz)
  have hEj : E ∣ j := by
    have := hj.add hz
    rwa [sub_add_cancel] at this
  by_cases hap : a < p
  · have h := M.small hv (u := u) (s := s) hs0 hsv hus hEu ha (by omega) hap (j := j) hEj
    rw [← add_assoc]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hx)
  have hpa' : p ≤ a := by omega
  refine M.of_hom ha (by omega) hs0 hsv hus hx c0 (fun r hr hrv i hi _ _ => ?_) hj
  have hEi : E ∣ i := by
    have := hi.add hz
    rwa [sub_add_cancel] at this
  refine M.zero_hom hv ha hpa' hτ hτ0 hg0 hEg hgp (R := u + s) (by omega) (by omega)
    (fun r hr hrv w hw hxw t ht => hper hpa' r hr hrv w hw hxw t (ht.sub hz)) hr hrv hEi

/-- The period at a member `a` of a pair which lies below `p`, or whose partner lies above `p`. -/
theorem near_period {a c0 : ℤ} (ha : E ∣ a) (haH : H < a) {u s : ℕ} (hs0 : 0 < s)
    (hsv : E ∣ (s : ℤ) - v) (hus : (u : ℤ) + s < p) (hx : x u a ≠ 0)
    (haN : a + u + s + p ≤ N) (hc0 : ¬E ∣ H - v - c0) {j : ℤ} (hj : E ∣ j - c0) :
    cyc y p s (j + (a + u)) = cyc y p s j := by
  have T := M.top
  have hp := T.p_pos
  refine M.pair_period (τ := N - p - a) (g := p) ha haH (by omega) rfl hp T.d_dvd dvd_rfl hs0 hsv
    hus hx (Or.inl (by omega)) hc0 (Or.inr (by omega)) (fun _ r _ _ w _ _ t _ => ?_) hj
  have := cyc_add_mul y p (r - w) t 1
  rwa [one_mul] at this

/-- **Both periods of a counted pair** on every class other than that of `H - v`. -/
theorem counted_period {a c0 : ℤ} {u : ℕ} (hu0 : 0 < u) (hup : (u : ℤ) < p) (hx : x u a ≠ 0)
    (ha : E ∣ a) (haN : a ≠ N - p) (haq : a + u ≠ p) (hc0 : ¬E ∣ H - v - c0) {j : ℤ}
    (hj : E ∣ j - c0) : cyc y p v (j + (a + u)) = cyc y p v j := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := M.five
  have h2E := M.two_mul
  have hv0 := M.v_pos
  have hvE := M.v_lt
  have hEp : E ∣ p := T.d_dvd
  have hEu : E ∣ (u : ℤ) := M.cost hup hx ha haN
  have hs := T.x_supp u a hx
  have hvv : E ∣ (v : ℤ) - v := by
    rw [sub_self]
    exact dvd_zero E
  have hEpos : ∀ c : ℤ, E ∣ c → 0 < c → E ≤ c := fun c h1 h2 => Int.le_of_dvd h2 h1
  have huE : (u : ℤ) + E ≤ p := by
    have := hEpos _ (hEp.sub hEu) (by omega)
    omega
  have haE : E ≤ a := hEpos a ha (by omega)
  have hb : x u (N - u - a) ≠ 0 := by
    rw [T.x_odd]
    exact neg_ne_zero.2 hx
  have hEb : E ∣ N - u - a := (M.dvd_N.sub hEu).sub ha
  have hap : a ≠ p := fun h => hx (h ▸ T.x_norm u hu0 hup)
  have hbp : N - u - a ≠ p := fun h => hb (h ▸ T.x_norm u hu0 hup)
  by_cases hfar : a + u + v + p ≤ N
  · exact M.near_period ha (by omega) hv0 hvv (by omega) hx hfar hc0 hj
  -- the far member of an exterior pair
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = N - p - a := ⟨_, rfl⟩
  have hEτ : E ∣ τ := hτ ▸ (M.dvd_N.sub hEp).sub ha
  have hτ0 : 0 < τ := by omega
  have hτu : τ < u := by
    have h1 : τ < u + v := by omega
    by_contra h
    have h2 := hEτ.sub hEu
    rcases eq_or_lt_of_le (not_lt.1 h) with e | e
    · have hb' : N - u - a = p := by omega
      exact hbp hb'
    have := hEpos _ h2 (by omega)
    omega
  set g : ℤ := (Int.gcd p τ : ℤ) with hg
  have hg0 : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_left τ hp.ne'
    omega
  have hEg : E ∣ g := Int.dvd_coe_gcd hEp hEτ
  have hgp : g ∣ p := Int.gcd_dvd_left _ _
  have hgτ : g ≤ τ := Int.le_of_dvd hτ0 (Int.gcd_dvd_right _ _)
  have haH : H < a := by omega
  refine M.pair_period ha haH (by omega) hτ hg0 hEg hgp hv0 hvv (by omega) hx (Or.inr hgτ) hc0
    (Or.inr (by omega)) (fun _ r hr hrv w hw hxw t ht => ?_) hj
  have hwp : (w : ℤ) < p := by omega
  have hEw : E ∣ (w : ℤ) := M.cost hwp hxw ha (by omega)
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h] at hxw
    have h1 : p ∣ τ := hτ ▸ (T.p_dvd_N.sub (dvd_refl p)).sub (T.x_zero a hxw)
    have := Int.le_of_dvd hτ0 h1
    omega
  -- the partner of the term of cost `w`
  set b : ℤ := N - w - a with hbdef
  have hxb : x w b ≠ 0 := by
    rw [hbdef, T.x_odd]
    exact neg_ne_zero.2 hxw
  have hEb' : E ∣ b := (M.dvd_N.sub hEw).sub ha
  have hbp' : b ≠ p := fun h => hxb (h ▸ T.x_norm w hw0 hwp)
  have hsv' : E ∣ (((r - w : ℕ)) : ℤ) - v := by
    have := hrv.sub hEw
    rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
  have hsb := T.x_supp w b hxb
  have hbE : E ≤ b := hEpos b hEb' (by omega)
  have h1 := M.near_period hEb' (by omega) (u := w) (s := r - w) (by omega) hsv' (by omega) hxb
    (by omega) hc0 ht
  have hbw : b + w = p + τ := by omega
  rw [hbw] at h1
  have h2 : cyc y p (r - w) (t + τ) = cyc y p (r - w) t := by
    rw [← h1]
    exact cyc_congr y _ ⟨-1, by ring⟩
  -- the periods `τ` and `p` give the period `gcd (p, τ)`
  have h3 : ∀ c : ℤ, cyc y p (r - w) (t + c * τ) = cyc y p (r - w) t := by
    have h4 : ∀ t', E ∣ t' - c0 → cyc y p (r - w) (t' + τ) = cyc y p (r - w) t' := by
      intro t' ht'
      have h5 := M.near_period hEb' (by omega) (u := w) (s := r - w) (by omega) hsv' (by omega) hxb
        (by omega) hc0 ht'
      rw [hbw] at h5
      rw [← h5]
      exact cyc_congr y _ ⟨-1, by ring⟩
    have h6 : Function.Periodic (fun c : ℤ => cyc y p (r - w) (t + c * τ)) 1 := fun c => by
      change cyc y p (r - w) (t + (c + 1) * τ) = cyc y p (r - w) (t + c * τ)
      rw [show t + (c + 1) * τ = t + c * τ + τ by ring]
      refine h4 _ ?_
      rw [show t + c * τ - c0 = t - c0 + c * τ by ring]
      exact ht.add (hEτ.mul_left c)
    intro c
    have h7 := h6.int_mul c 0
    simp only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] at h7
    exact h7
  have hbez : g = p * Int.gcdA p τ + τ * Int.gcdB p τ := Int.gcd_eq_gcd_ab p τ
  rw [← h3 (Int.gcdB p τ)]
  exact cyc_congr y _ ⟨Int.gcdA p τ, by rw [hbez]; ring⟩

end Meas

end SkewExistenceAyb.FullDiagonal
