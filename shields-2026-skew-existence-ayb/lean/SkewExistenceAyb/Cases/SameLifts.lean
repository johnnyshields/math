/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.ActiveGuard

/-!
# The two lifts of the first support site (`eq:same-lifts`)

For `n < m` the layers `C^s_x = Y'_{n-x,x+s}` of the second reading agree at the two private lifts
`x = t` and `x = t + p` of its first support site, for every `s < q₀`, after further common
changes of variable above the first nonzero layer of `X`.  Up to the cost `r` of that layer they
agree already: the homogeneous equations hold there (`Guard.homogeneous`).  Above `r` one change of
variable at each cost sets them equal (`substXY_shift_at`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Finset Function
  SkewExistenceAyb.Layers
open PowerSeries (coeff)

/-! ## The first coefficient moved by one change of variable -/

private theorem coeff_pow_shift (θ : HField) {s : ℕ} (s1 : 1 ≤ s) (p : ℕ) :
    coeff 0 ((1 + PowerSeries.C θ * PowerSeries.X ^ s) ^ p) = 1 ∧
      coeff s ((1 + PowerSeries.C θ * PowerSeries.X ^ s) ^ p) = p * θ := by
  have c0 : PowerSeries.constantCoeff (1 + PowerSeries.C θ * PowerSeries.X ^ s) = 1 := by
    rw [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      mul_zero, add_zero]
  have h0 : ∀ p, coeff 0 ((1 + PowerSeries.C θ * PowerSeries.X ^ s) ^ p) = 1 := fun p => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, c0, one_pow]
  refine ⟨h0 p, ?_⟩
  induction p with
  | zero => rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), Nat.cast_zero, zero_mul]
  | succ p ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih, mul_left_comm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, h0, mul_one, Nat.cast_succ]
    ring

private theorem powC_shift_at (θ : HField) {s : ℕ} (s1 : 1 ≤ s) (p : ℕ) :
    powC (shift θ s) (p + s) p = p * θ := by
  rw [powC, shift_eq, mul_pow, add_comm p s, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega), Nat.add_sub_cancel]
  exact (coeff_pow_shift θ s1 p).2

/-- **The change of variable `z + θ z^{s+1}` at total `L + s`**, on an array vanishing below the
total `L`. -/
theorem substXY_shift_at (θ : HField) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → HField} {L i j : ℕ}
    (below : ∀ a b, a + b < L → M a b = 0) (ij : i + j = L + s) :
    substXY (shift θ s) M i j
      = M i j + θ * (((i - s : ℕ) : HField) * M (i - s) j
        + ((j - s : ℕ) : HField) * M i (j - s)) := by
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ s1
  have key : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
      powC (shift θ s) i a * powC (shift θ s) j b * M a b
        = (if a = i then (if b = j then M i j else 0) else 0)
          + (if a + s = i then (if b = j then (a : HField) * θ * M a j else 0) else 0)
          + (if a = i then (if b + s = j then (b : HField) * θ * M i b else 0) else 0) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    have big : ∀ x y : ℕ, y ≤ x → x < y + s ∨ x = y + s ∨ y + s < x := fun x y _ => by omega
    have pw : ∀ x y : ℕ, x < y + s → powC (shift θ s) x y = if x = y then 1 else 0 :=
      fun x y c => powC_shift θ s c
    have pa : ∀ x y : ℕ, x = y + s → powC (shift θ s) x y = (y : HField) * θ := fun x y c => by
      rw [c]
      exact powC_shift_at θ s1 y
    by_cases low : a + b < L
    · rw [below a b low, mul_zero]
      have e1 : ¬(a = i ∧ b = j) := by omega
      have z1 : (if a = i then (if b = j then M i j else 0) else 0) = 0 := by
        split_ifs with x y
        exacts [absurd ⟨x, y⟩ e1, rfl, rfl]
      have z2 : (if a + s = i then (if b = j then (a : HField) * θ * M a j else 0) else 0) = 0 := by
        split_ifs with x y
        · rw [show M a j = 0 from below _ _ (by omega), mul_zero]
        all_goals rfl
      have z3 : (if a = i then (if b + s = j then (b : HField) * θ * M i b else 0) else 0) = 0 := by
        split_ifs with x y
        · rw [show M i b = 0 from below _ _ (by omega), mul_zero]
        all_goals rfl
      rw [z1, z2, z3, add_zero, add_zero]
    rcases big i a (by omega) with ca | ca | ca
    · rcases big j b (by omega) with cb | cb | cb
      · rw [pw i a ca, pw j b cb, ite_eq_right (show a + s ≠ i by omega),
          ite_eq_right (show b + s ≠ j by omega), ite_self, add_zero, add_zero]
        by_cases e1 : a = i
        · by_cases e2 : b = j
          · subst e1 e2
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, one_mul,
              one_mul]
          · rw [ite_eq_right (Ne.symm e2), mul_zero, zero_mul, ite_eq_left e1, ite_eq_right e2]
        · rw [ite_eq_right (Ne.symm e1), zero_mul, zero_mul, ite_eq_right e1]
      · have ea : a = i := by omega
        subst ea
        rw [pa j b cb, powC_self h0 h1, one_mul, ite_eq_left rfl,
          ite_eq_right (show b ≠ j by omega), ite_eq_right (show a + s ≠ a by omega),
          ite_eq_left rfl, ite_eq_left (show b + s = j from cb.symm), zero_add, zero_add]
      · omega
    · have eb : b = j := by omega
      subst eb
      rw [pa i a ca, powC_self h0 h1, mul_one]
      simp [show a ≠ i by omega, show a + s = i from ca.symm]
    · omega
  rw [substXY, sum_congr rfl fun a ha => sum_congr rfl fun b hb => key a ha b hb]
  have pick : ∀ (x y : ℕ) (f : ℕ → ℕ → HField), x ≤ i → y ≤ j →
      ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        (if a = x then (if b = y then f a b else 0) else 0) = f x y := by
    intro x y f xi yj
    rw [sum_eq_single x, sum_eq_single y, ite_eq_left rfl, ite_eq_left rfl]
    · exact fun b _ ne => by rw [ite_eq_left rfl, ite_eq_right ne]
    · exact fun c => absurd (mem_range.2 (by omega)) c
    · exact fun a _ ne => sum_eq_zero fun b _ => ite_eq_right ne
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have second : ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        (if a + s = i then (if b = j then (a : HField) * θ * M a j else 0) else 0)
      = ((i - s : ℕ) : HField) * θ * M (i - s) j := by
    by_cases c : s ≤ i
    · rw [← pick (i - s) j (fun a _ => (a : HField) * θ * M a j) (Nat.sub_le _ _) le_rfl]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul, zero_mul]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (by omega)
  have third : ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
        (if a = i then (if b + s = j then (b : HField) * θ * M i b else 0) else 0)
      = ((j - s : ℕ) : HField) * θ * M i (j - s) := by
    by_cases c : s ≤ j
    · rw [← pick i (j - s) (fun _ b => (b : HField) * θ * M i b) le_rfl (Nat.sub_le _ _)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact ite_congr rfl (fun _ => ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl))
        (fun _ => rfl)
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul, zero_mul]
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (show b + s ≠ j by omega), ite_self]
  simp only [sum_add_distrib]
  rw [pick i j (fun _ _ => M i j) le_rfl le_rfl, second, third]
  ring

/-- Below the total `L + s` the change of variable `z + θ z^{s+1}` moves nothing. -/
theorem substXY_eq_of_lt (θ : HField) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → HField} {L i j : ℕ}
    (below : ∀ a b, a + b < L → M a b = 0) (ij : i + j < L + s) :
    substXY (shift θ s) M i j = M i j := by
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ s1
  rw [substXY, sum_eq_single i, sum_eq_single j, powC_self h0 h1, powC_self h0 h1, one_mul,
    one_mul]
  · intro b hb ne
    rw [mem_range] at hb
    rcases lt_or_ge j (b + s) with c | c
    · rw [powC_shift θ s c, ite_eq_right (Ne.symm ne), mul_zero, zero_mul]
    · rw [below i b (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c
  · intro a ha ne
    rw [mem_range] at ha
    refine sum_eq_zero fun b hb => ?_
    rw [mem_range] at hb
    rcases lt_or_ge i (a + s) with c | c
    · rw [powC_shift θ s c, ite_eq_right (Ne.symm ne), zero_mul, zero_mul]
    · rw [below a b (by omega), mul_zero]
  · exact fun c => absurd (mem_range.2 (by omega)) c

/-! ## The homogeneous equations through the first nonzero layer -/

/-- **The homogeneous equations at the cost `s ≤ r`** (`lem:whole-layer`): the lower layers of
`X` vanish and at `s = r` the two terms of the slice cancel against the leading list of `Y`. -/
theorem Guard.homogeneous {X Y : ℕ → ℕ → HField} {m n v p r k : ℕ} (G : Guard X Y m n v p)
    {f : ℤ → HField} (per : Periodic f k) (kn : k ∣ n)
    (leading : ∀ c ≤ n, Y c (n - c) ≠ 0 → k ∣ c)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X u w = f (-u))
    {a b c s : ℕ} (sr : s ≤ r) (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (am : a ≤ m) (bm : b ≤ m)
    (cm : c ≤ m) (sum : a + b + c = m + n + s) :
    (X a (m - a) + X b (m - b)) * Guard.layer Y n s c
      + (X b (m - b) + X c (m - c)) * Guard.layer Y n s a
      + (X c (m - c) + X a (m - a)) * Guard.layer Y n s b = 0 := by
  have one : ∀ a b c : ℕ, 0 < a → 0 < b → a ≤ m → b ≤ m → a + b + c = m + n + s →
      ∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q)
        = -((X a (m - a) + X b (m - b)) * Guard.layer Y n s c) := by
    intro a b c a0 b0 am bm sum
    rw [G.half am bm sum, sum_eq_single 0]
    · rw [Nat.add_zero, Nat.sub_zero, G.skX (m - b) b]
      ring
    · intro u hu u0
      rw [mem_range] at hu
      rcases lt_or_eq_of_le (show u ≤ r by omega) with c' | c'
      · rw [lower (m + u - b) b (by omega) (by omega), lower a (m + u - a) (by omega) (by omega),
          sub_self, zero_mul]
      -- the two terms of the slice
      have us : u = s := by omega
      subst us
      rw [Nat.sub_self]
      by_cases z : Guard.layer Y n 0 c = 0
      · rw [z, mul_zero]
      have cn : c ≤ n := by
        by_contra h'
        exact z (ite_eq_right (by omega))
      have kc : k ∣ c := by
        refine leading c cn ?_
        unfold Guard.layer at z
        rwa [ite_eq_left (by omega), Nat.add_zero] at z
      have e : f (-((m + u - b : ℕ) : ℤ)) = f (-(a : ℤ)) := by
        obtain ⟨w, hw⟩ : (k : ℤ) ∣ (n : ℤ) - c :=
          dvd_sub (by exact_mod_cast kn) (by exact_mod_cast kc)
        have := per.int_mul (-w) (-((m + u - b : ℕ) : ℤ))
        rw [← this]
        congr 1
        have : ((m + u - b : ℕ) : ℤ) = (m : ℤ) + u - b := by omega
        rw [this, Int.cast_id, neg_mul, mul_comm, ← hw]
        have : (a : ℤ) + b + c = m + n + u := by exact_mod_cast sum
        linear_combination this
      rw [slice (m + u - b) b (by omega) (by omega) (by omega),
        slice a (m + u - a) a0 (by omega) (by omega), e, sub_self, zero_mul]
    · exact fun c' => absurd (mem_range.2 (by omega)) c'
  have pol := G.pol a am b bm c cm
  rw [one a b c a0 b0 am bm sum, one b c a b0 c0 bm cm (by omega),
    one c a b c0 a0 cm am (by omega)] at pol
  linear_combination -pol

/-- **The two lifts through the cost `r`**: `V_s(n - t) = V_s(n - t - p)` for `s ≤ r`. -/
theorem Guard.same_lifts_low {X Y : ℕ → ℕ → HField} {m n v p r k t s : ℕ}
    (G : Guard X Y m n v p) {f : ℤ → HField} (per : Periodic f k) (kn : k ∣ n)
    (leading : ∀ c ≤ n, Y c (n - c) ≠ 0 → k ∣ c)
    (lower : ∀ i j, m < i + j → i + j < m + r → X i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X u w = f (-u))
    (sr : s ≤ r) (t0 : 0 < t) (st : s + t < p) (Ht : m - n + t < p) :
    Guard.layer Y n s (n - t) = Guard.layer Y n s (n - t - p) := by
  have p0 : 0 < p := by omega
  have nm := G.nm
  have mM : p * (m / p) = m := Nat.mul_div_cancel' G.p_dvd
  have M3 : 3 ≤ m / p := (Nat.le_div_iff_mul_le p0).2 G.three
  have three := G.three
  set H := m - n with hH
  have compl : ∀ x ≤ m, X (m - x) (m - (m - x)) = -X x (m - x) := fun x xm => by
    rw [Nat.sub_sub_self xm, G.skX]
  have notdvd : ∀ c : ℕ, ∀ w : ℤ, (p : ℤ) ∣ (c : ℤ) - w → 0 < w → w < p → c ≤ m →
      X c (m - c) = 0 := by
    intro c w dw w0 w1 cm
    by_contra ne
    have := dvd_sub (Int.natCast_dvd_natCast.2 (G.supp c cm ne)) dw
    rw [show (c : ℤ) - ((c : ℤ) - w) = w by ring] at this
    have := Int.le_of_dvd w0 this
    omega
  -- translation by an old active site in the class of `n - t`
  have shift : ∀ x I : ℕ, 0 < x → x < I → I ≤ m → X x (m - x) ≠ 0 →
      (p : ℤ) ∣ (I : ℤ) - (-(H : ℤ) - t) →
      Guard.layer Y n s I = Guard.layer Y n s (I - x) := by
    intro x I x0 xI Im ne dz
    have px : (p : ℤ) ∣ x := by exact_mod_cast G.supp x (by omega) ne
    have dz' : (p : ℤ) ∣ ((I - x : ℕ) : ℤ) - (-(H : ℤ) - t) := by
      rw [show ((I - x : ℕ) : ℤ) - (-(H : ℤ) - t) = (I : ℤ) - (-(H : ℤ) - t) - x by omega]
      exact dvd_sub dz px
    by_cases big : n + s < I - x
    · rw [Guard.layer, Guard.layer, ite_eq_right (by omega), ite_eq_right (by omega)]
    have pos : (s : ℤ) - H ≤ ((I - x : ℕ) : ℤ) := by
      have d : (p : ℤ) ∣ ((I - x : ℕ) : ℤ) - ((p : ℤ) - H - t) := by
        rw [show ((I - x : ℕ) : ℤ) - ((p : ℤ) - H - t)
          = (((I - x : ℕ) : ℤ) - (-(H : ℤ) - t)) - p by ring]
        exact dvd_sub dz' dvd_rfl
      by_contra c
      have d' := dvd_neg.2 d
      rw [neg_sub] at d'
      have := Int.le_of_dvd (by omega) d'
      omega
    set c3 := n + s - (I - x) with hc3
    have c3m : c3 ≤ m := by omega
    have dc : (p : ℤ) ∣ (c3 : ℤ) - ((s : ℤ) + t) := by
      rw [show (c3 : ℤ) - ((s : ℤ) + t)
        = (m : ℤ) - (((I - x : ℕ) : ℤ) - (-(H : ℤ) - t)) by omega]
      exact dvd_sub (by exact_mod_cast G.p_dvd) dz'
    have c30 : 0 < c3 := by
      refine Nat.pos_of_ne_zero fun c => ?_
      rw [c, Nat.cast_zero, zero_sub] at dc
      have := Int.le_of_dvd (by omega) (dvd_neg.1 dc)
      omega
    have mx : X (m - x) (m - (m - x)) ≠ 0 := by
      rw [compl x (by omega)]
      exact neg_ne_zero.2 ne
    have eq := G.homogeneous per kn leading lower slice (a := m - x) (b := I) (c := c3) sr
      (by omega) (by omega) c30 (Nat.sub_le _ _) Im c3m (by omega)
    have aI : X I (m - I) = 0 := by
      by_contra c
      have h1 := Int.natCast_dvd_natCast.2 (G.supp I Im c)
      have h2 := dvd_sub h1 dz
      rw [show (I : ℤ) - ((I : ℤ) - (-(H : ℤ) - t)) = -((H : ℤ) + t) by ring] at h2
      have := Int.le_of_dvd (by omega) (dvd_neg.1 h2)
      omega
    have a3 : X c3 (m - c3) = 0 := notdvd c3 ((s : ℤ) + t) dc (by omega) (by omega) c3m
    rw [aI, a3, add_zero, zero_add, zero_add, zero_mul, add_zero] at eq
    have : X (m - x) (m - (m - x)) * (Guard.layer Y n s c3 + Guard.layer Y n s I) = 0 := by
      linear_combination eq
    have both := (mul_eq_zero.1 this).resolve_left mx
    have rf := G.layer_skew (s := s) (c := c3) (by omega)
    rw [show n + s - c3 = I - x by omega] at rf
    linear_combination both - rf
  -- the cycle of the class
  set r0 : ℕ := p - H - t with hr0
  have site : ∀ q < m / p, r0 + p * q ≤ m ∧
      (p : ℤ) ∣ ((r0 + p * q : ℕ) : ℤ) - (-(H : ℤ) - t) := by
    intro q qM
    constructor
    · have : p * (q + 1) ≤ p * (m / p) := Nat.mul_le_mul_left _ qM
      rw [mul_add, mul_one] at this
      omega
    · have e : ((r0 + p * q : ℕ) : ℤ) - (-(H : ℤ) - t) = (p : ℤ) * (q + 1) := by
        have : ((r0 : ℕ) : ℤ) = (p : ℤ) - H - t := by omega
        rw [Nat.cast_add, Nat.cast_mul, this]
        ring
      rw [e]
      exact dvd_mul_right _ _
  set g : ℕ → HField := fun q => Guard.layer Y n s (r0 + p * q) with hg
  have cst := G.constant_of_shifts g (fun j q jM qM ne => by
    have j0 : 0 < j := by
      refine Nat.pos_of_ne_zero fun c => ne ?_
      rw [c, mul_zero]
      exact G.rowX _
    have pj : 0 < p * j := Nat.mul_pos p0 j0
    obtain ⟨sm, sz⟩ := site q qM
    split_ifs with c
    · have le : p * j ≤ p * q := Nat.mul_le_mul_left _ c
      have := shift (p * j) (r0 + p * q) pj (by omega) sm ne sz
      simp only [hg]
      rw [this, Nat.mul_sub, show r0 + p * q - p * j = r0 + (p * q - p * j) by omega]
    · have le : p * j ≤ p * (m / p) := Nat.mul_le_mul_left _ jM.le
      have lt : p * q < p * j := Nat.mul_lt_mul_of_pos_left (by omega) p0
      have e : r0 + p * (q + m / p - j) = r0 + p * q + (m - p * j) := by
        rw [Nat.mul_sub, Nat.mul_add, mM]
        omega
      have mj : X (m - p * j) (m - (m - p * j)) ≠ 0 := by
        rw [compl _ (by omega)]
        exact neg_ne_zero.2 ne
      have qM' : q + m / p - j < m / p := by omega
      obtain ⟨sm', sz'⟩ := site _ qM'
      have := shift (m - p * j) (r0 + p * (q + m / p - j)) (by
        have : p * (j + 1) ≤ p * (m / p) := Nat.mul_le_mul_left _ jM
        rw [mul_add, mul_one] at this
        omega) (by omega) sm' mj sz'
      simp only [hg]
      rw [this, show r0 + p * (q + m / p - j) - (m - p * j) = r0 + p * q by omega])
  -- the two lifts on the cycle
  have big : p * 3 ≤ p * (m / p) := Nat.mul_le_mul_left _ M3
  set q0 := m / p - 1 with hq0
  have e0 : p * q0 = m - p := by rw [hq0, Nat.mul_sub, mM, mul_one]
  have e1 : p * (q0 - 1) = m - p - p := by rw [Nat.mul_sub, e0, mul_one]
  have v0 : r0 + p * q0 = n - t := by omega
  have v1 : r0 + p * (q0 - 1) = n - t - p := by omega
  have := (cst q0 (by omega)).trans (cst (q0 - 1) (by omega)).symm
  simpa only [hg, v0, v1] using this

/-! ## `eq:same-lifts` -/

/-- **`eq:same-lifts`**: after further common changes of variable above the cost `r` of the first
layer, `Y''_{n-t,t+s} = Y''_{n-t-p,t+p+s}` for every `s < q₀`.  The new arrays agree with the old
ones through the total `m + r` of `X` and `n + r` of `Y`. -/
theorem exists_same_lifts {F B : Diagram} {N m n Q t D q₀ p l r k : ℕ} {W : ℤ → HField}
    {h : Coequal F B N} (data : Entry h m n Q t D q₀) (nm : n < m)
    (LD : LeadingData h m n p l W) (pQ : p ∣ Q) (room : 2 * Q + p ≤ m) (tl : t < l)
    (q0l : q₀ ∣ l) {X' Y' : ℕ → ℕ → HField} (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    {f : ℤ → HField} (per : Periodic f k) (kq : k ∣ q₀) (rt : r + t < p) (mr : m + r ≤ N)
    (lower : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0)
    (slice : ∀ u w : ℕ, 0 < u → u < m + r → u + w = m + r → X' u w = f (-u)) :
    ∃ X'' Y'' : ℕ → ℕ → HField, Changed (ent h.xM) (ent h.turn.xM) X'' Y'' ∧
      (∀ i j, i + j ≤ m + r → X'' i j = X' i j) ∧
      (∀ i j, i + j ≤ n + r → Y'' i j = Y' i j) ∧
      ∀ s < q₀, Y'' (n - t) (t + s) = Y'' (n - t - p) (t + p + s) := by
  obtain ⟨qH, qn, qt, bound⟩ := higherData_bounds data nm LD tl q0l
  have p0 := LD.p_pos
  have lp : l ≤ p := Nat.le_of_dvd p0 LD.l_dvd
  have Q0 : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) data.order
  have pleQ : p ≤ Q := Nat.le_of_dvd Q0 pQ
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have q00 : 0 < q₀ := Nat.pos_of_dvd_of_pos q0l LD.l_pos
  have kn : k ∣ n := kq.trans qn
  have qm : q₀ ∣ m := q0l.trans (LD.l_dvd.trans LD.p_dvd)
  have qp : q₀ ∣ p := q0l.trans LD.l_dvd
  have pm : p * 3 ≤ m := by omega
  have nN := data.nN
  have vY0 : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j c =>
    data.vY i j (by omega) (by omega) c
  -- the second array below its lowest total and its leading list
  have facts : ∀ X Y, Changed (ent h.xM) (ent h.turn.xM) X Y →
      (∀ i j, i + j < m → X i j = 0) ∧ (∀ i j, i + j < n → Y i j = 0) ∧
      (∀ i j, i + j = n → Y i j = ent h.turn.xM i j) ∧ ∀ i j, Y i j = -Y j i := by
    intro X Y c
    have keep := changed_keeps (v := 0) data c (fun i hi => by omega)
    refine ⟨keep.2.2.2.2.1, keep.2.2.2.2.2.1, ?_, keep.2.1⟩
    clear keep
    induction c with
    | refl => exact fun _ _ _ => rfl
    | step θ r' hr c' ih =>
      intro i j e
      have h0 := constantCoeff_shift θ r'
      have h1 := coeff_one_shift θ hr
      rw [substXY_diag h0 h1 (changed_keeps (v := 0) data c' (fun i hi => by omega)).2.2.2.2.2.1 e]
      exact ih i j e
  have leading : ∀ X Y, Changed (ent h.xM) (ent h.turn.xM) X Y → ∀ c ≤ n, Y c (n - c) ≠ 0 →
      q₀ ∣ c := by
    intro X Y c j jn ne
    rw [(facts X Y c).2.2.1 j (n - j) (by omega)] at ne
    have : (j : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
      rw [← data.gcdY]
      refine AddSubgroup.subset_closure ?_
      rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast, diagList,
        ite_eq_left jn]
      exact ne
    exact_mod_cast Int.mem_zmultiples_iff.1 this
  -- the induction on the cost
  have main : ∀ S ≤ q₀, ∃ X Y, Changed (ent h.xM) (ent h.turn.xM) X Y ∧
      (∀ i j, i + j ≤ m + r → X i j = X' i j) ∧ (∀ i j, i + j ≤ n + r → Y i j = Y' i j) ∧
      ∀ s < S, Y (n - t) (t + s) = Y (n - t - p) (t + p + s) := by
    intro S
    induction S with
    | zero => exact fun _ => ⟨X', Y', ch, fun _ _ _ => rfl, fun _ _ _ => rfl, fun s hs => by omega⟩
    | succ S ih =>
      intro Sq
      obtain ⟨X, Y, c, eX, eY, same⟩ := ih (by omega)
      have fc := facts X Y c
      by_cases now : Y (n - t) (t + S) = Y (n - t - p) (t + p + S)
      · refine ⟨X, Y, c, eX, eY, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with a | rfl
        exacts [same s a, now]
      -- the values are the layers at the two lifts
      have val : ∀ Z : ℕ → ℕ → HField, Guard.layer Z n S (n - t) = Z (n - t) (t + S) ∧
          Guard.layer Z n S (n - t - p) = Z (n - t - p) (t + p + S) := by
        intro Z
        constructor
        · rw [Guard.layer, ite_eq_left (by omega), show n + S - (n - t) = t + S by omega]
        · rw [Guard.layer, ite_eq_left (by omega),
            show n + S - (n - t - p) = t + p + S by omega]
      have rS : r < S := by
        by_contra c'
        have G := guard_of_changed (v := 1) data nm LD pQ room c one_pos (fun i hi j _ => by
          obtain rfl : i = 0 := by omega
          unfold ent
          split_ifs
          exacts [h.turn.xM_zero_row _, rfl]) (by omega)
        have low := G.same_lifts_low (r := r) (k := k) (t := t) (s := S) per kn
          (fun j jn ne => kq.trans (leading X Y c j jn ne))
          (fun i j a b => by
            rw [eX i j (by omega)]
            exact lower i (by omega) j (by omega) a b)
          (fun u w u0 um uw => by
            rw [eX u w (by omega)]
            exact slice u w u0 um uw)
          (by omega) t0 (by omega) (by omega)
        rw [(val Y).1, (val Y).2] at low
        exact now low
      have S1 : 1 ≤ S := by omega
      -- one change of variable at the cost `S`
      set Δ := Y (n - t) (t + S) - Y (n - t - p) (t + p + S) with hΔ
      set C := Y (n - t) t with hC
      have dn : n - t + t = n := by omega
      have C2 : Y (n - t - p) (t + p) = C := by
        have G := guard_of_changed (v := 1) data nm LD pQ room c one_pos (fun i hi j _ => by
          obtain rfl : i = 0 := by omega
          unfold ent
          split_ifs
          exacts [h.turn.xM_zero_row _, rfl]) (by omega)
        have low := G.same_lifts_low (r := r) (k := k) (t := t) (s := 0) per kn
          (fun j jn ne => kq.trans (leading X Y c j jn ne))
          (fun i j a b => by
            rw [eX i j (by omega)]
            exact lower i (by omega) j (by omega) a b)
          (fun u w u0 um uw => by
            rw [eX u w (by omega)]
            exact slice u w u0 um uw)
          (Nat.zero_le _) t0 (by omega) (by omega)
        rw [Guard.layer, Guard.layer, ite_eq_left (by omega), ite_eq_left (by omega),
          show n + 0 - (n - t) = t by omega, show n + 0 - (n - t - p) = t + p by omega] at low
        exact low.symm
      have C0 : C ≠ 0 := by
        rw [hC, fc.2.2.1 _ _ dn, h.turn.ent_skew]
        exact neg_ne_zero.2 data.activeY
      have p0' : (p : HField) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      set θ : HField := Δ / ((p : HField) * C) with hθ
      refine ⟨_, _, Changed.step θ S S1 c, fun i j ij => ?_, fun i j ij => ?_, fun s hs => ?_⟩
      · rw [← eX i j ij]
        exact substXY_eq_of_lt θ S1 fc.1 (by omega)
      · rw [← eY i j ij]
        exact substXY_eq_of_lt θ S1 fc.2.1 (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with a | rfl
      · rw [substXY_eq_of_lt θ S1 fc.2.1 (by omega), substXY_eq_of_lt θ S1 fc.2.1 (by omega)]
        exact same s a
      -- the source terms of the change vanish except the leading value
      have other : ∀ x : ℕ, p ∣ x → x + t + s ≤ n → x = 0 ∨ x = p →
          Y (n - (x + t) - s) (x + t + s) = 0 := by
        intro x px xn _
        by_contra ne
        have e : n - (n - (x + t) - s) = x + t + s := by omega
        have neg : Y (x + t + s) (n - (x + t + s)) ≠ 0 := by
          rw [fc.2.2.2, show n - (x + t + s) = n - (x + t) - s by omega]
          exact neg_ne_zero.2 ne
        have d := leading X Y c (x + t + s) xn neg
        have : q₀ ∣ s := by
          have h1 : q₀ ∣ x + t := Nat.dvd_add (qp.trans px) (by
            have := leading X Y c t (by omega) (by
              rw [fc.2.2.1 t (n - t) (by omega)]
              exact data.activeY)
            exact this)
          exact (Nat.dvd_add_right h1).1 d
        have := Nat.le_of_dvd (by omega) this
        omega
      have tn2 : p + t + s ≤ n := by omega
      rw [substXY_shift_at θ S1 fc.2.1 (i := n - t) (j := t + s) (by omega),
        substXY_shift_at θ S1 fc.2.1 (i := n - t - p) (j := t + p + s) (by omega)]
      have o0 := other 0 (dvd_zero _) (by omega) (Or.inl rfl)
      have o1 := other p dvd_rfl tn2 (Or.inr rfl)
      rw [zero_add] at o0
      rw [show n - (p + t) - s = n - t - p - s by omega,
        show p + t + s = t + p + s by omega] at o1
      rw [o0, o1, mul_zero, mul_zero, zero_add, zero_add,
        show t + s - s = t by omega, show t + p + s - s = t + p by omega, C2, ← hC]
      have key : θ * ((p : HField) * C) = Δ := by
        rw [hθ, div_mul_cancel₀ _ (mul_ne_zero p0' C0)]
      rw [Nat.cast_add]
      linear_combination -key
  exact main q₀ le_rfl

end SkewExistenceAyb.Induction
