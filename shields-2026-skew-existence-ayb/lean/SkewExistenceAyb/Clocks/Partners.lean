/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Older

/-!
# The periods of the older partners

"The two older sums" of `subsec:clock-high`, and the corresponding step of `subsec:clock-low`:
the `p`-steps of the partners of the two histories, derived from `eq:higher-histories` and the
probe equalities.

The first table is `U`, the second `V`, whose grades start at `-H`.  Older grades of `U` are
those below `α`, of `V` below `β`.  A site `w` is *regular* at the grade `t` when neither `w` nor
`w + t` is a multiple of `h`.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-! ## Two facts on lists -/

omit [Field K] in
/-- **Periods on an interval.**  If a list on `[lo, hi]` has the step `P` and each step `τ` of a
set, and the interval holds `P + τ` sites for every such `τ`, then the list has as periods the
whole group generated. -/
theorem interval_periods {D : ℤ → K} {lo hi P : ℤ} {T : Set ℤ} (hP : 0 < P)
    (hT : ∀ τ ∈ T, 0 ≤ τ ∧ lo + P + τ ≤ hi + 1) (hhi : lo + P ≤ hi + 1)
    (stepP : ∀ x, lo ≤ x → x + P ≤ hi → D (x + P) = D x)
    (step : ∀ τ ∈ T, ∀ x, lo ≤ x → x + τ ≤ hi → D (x + τ) = D x)
    {x y : ℤ} (hx : lo ≤ x) (hx' : x ≤ hi) (hy : lo ≤ y) (hy' : y ≤ hi)
    (hxy : x - y ∈ AddSubgroup.closure (insert P T)) : D x = D y := by
  set F : ℤ → K := fun z => D (lo + (z - lo) % P) with hF
  have rep : ∀ z, lo ≤ lo + (z - lo) % P ∧ lo + (z - lo) % P < lo + P := fun z => by
    have h1 := Int.emod_nonneg (z - lo) hP.ne'
    have h2 := Int.emod_lt_of_pos (z - lo) hP
    omega
  have walk : ∀ n : ℕ, ∀ z, lo ≤ z → z + n * P ≤ hi → D (z + n * P) = D z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz hz'
      have e : z + ((n + 1 : ℕ) : ℤ) * P = z + n * P + P := by push_cast; ring
      have hn : (0 : ℤ) ≤ n * P := mul_nonneg (Int.natCast_nonneg _) hP.le
      rw [e] at hz' ⊢
      rw [stepP _ (by omega) hz', ih z hz (by omega)]
  have agree : ∀ z, lo ≤ z → z ≤ hi → F z = D z := by
    intro z hz hz'
    have e : lo + (z - lo) % P + (((z - lo) / P).toNat : ℤ) * P = z := by
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hP.le)]
      have := Int.emod_add_mul_ediv (z - lo) P
      rw [mul_comm P] at this
      omega
    have := walk ((z - lo) / P).toNat _ (rep z).1 (by rw [e]; exact hz')
    rw [e] at this
    exact this.symm
  have Fadd : ∀ a b z : ℤ, (a - b) % P = 0 → F (a + z) = F (b + z) := by
    intro a b z h
    have : (a + z - lo) % P = (b + z - lo) % P :=
      Int.ModEq.eq (Int.modEq_iff_dvd.2 (by
        rw [show b + z - lo - (a + z - lo) = -(a - b) by ring]
        exact (Int.dvd_of_emod_eq_zero h).neg_right))
    simp only [hF, this]
  have per : ∀ g ∈ AddSubgroup.closure (insert P T), ∀ z, F (z + g) = F z := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      intro z
      rcases Set.mem_insert_iff.1 hg with rfl | hg
      · rw [add_comm, ← zero_add z, ← add_assoc, add_zero]
        exact Fadd g 0 z (by rw [sub_zero, Int.emod_self])
      obtain ⟨τ0, τb⟩ := hT g hg
      set r := lo + (z - lo) % P with hr
      have rb := rep z
      have zr : (z - r) % P = 0 := by
        rw [hr]
        have := Int.emod_add_mul_ediv (z - lo) P
        exact Int.emod_eq_zero_of_dvd ⟨(z - lo) / P, by omega⟩
      have h1 : F (z + g) = F (r + g) := Fadd z r g zr
      have h2 : F z = F r := by simpa using Fadd z r 0 zr
      rw [h1, h2, agree (r + g) (by omega) (by omega), agree r rb.1 (by omega)]
      exact step g hg r rb.1 (by omega)
    | zero => simp
    | add a b _ _ ha hb => exact fun z => by rw [← add_assoc, hb, ha]
    | neg a _ ha =>
      intro z
      have h := ha (z + -a)
      rwa [neg_add_cancel_right, eq_comm] at h
  rw [← agree x hx hx', ← agree y hy hy']
  have := per _ hxy y
  rwa [add_sub_cancel] at this

/-- The sum of a list of period `q n` over a progression of step `q` is unchanged by a shift on
`q ℤ`. -/
theorem sum_progression_shift {F : ℤ → K} {x0 : ℤ} {q n s : ℕ}
    (per : ∀ m : ℕ, q * m ≤ s → F (x0 + q * m + (q * n : ℕ)) = F (x0 + q * m)) (hs : q ∣ s) :
    ∑ m ∈ range n, F (x0 + q * m + s) = ∑ m ∈ range n, F (x0 + q * m) := by
  obtain ⟨t, rfl⟩ := hs
  have main : ∀ t' ≤ t, ∑ m ∈ range n, F (x0 + q * m + (q * t' : ℕ))
      = ∑ m ∈ range n, F (x0 + q * m) := by
    intro t'
    induction t' with
    | zero => simp
    | succ t' ih =>
      intro ht
      rw [← ih (by omega), ← sub_eq_zero, ← sum_sub_distrib]
      have tele : ∀ m : ℕ, F (x0 + q * m + (q * (t' + 1) : ℕ)) - F (x0 + q * m + (q * t' : ℕ))
          = F (x0 + q * (m + 1 + t' : ℕ)) - F (x0 + q * (m + t' : ℕ)) := fun m => by
        congr 2 <;> push_cast <;> ring
      simp only [tele]
      have := sum_range_sub (fun m => F (x0 + q * (m + t' : ℕ))) n
      rw [show (∑ m ∈ range n, (F (x0 + q * (m + 1 + t' : ℕ)) - F (x0 + q * (m + t' : ℕ))))
        = ∑ m ∈ range n, (F (x0 + q * (m + 1 + t' : ℕ)) - F (x0 + q * (m + t' : ℕ))) from rfl,
        this, sub_eq_zero, Nat.zero_add]
      have := per t' (Nat.mul_le_mul_left _ (by omega))
      rw [← this]
      congr 1
      push_cast
      ring
  exact main t le_rfl

/-! ## The equation of one leg -/

/-- The two histories on the leg of the site `i`, with their differences at the partner site. -/
def legSum (U V : ℤ → ℤ → K) (hU hV lam α β i j : ℤ) : K :=
  firstOld U V hU hV lam α i j + secondOld U V hU hV lam α β i j

/-- The products past both thresholds, on the three legs. -/
def midTotal (U V : ℤ → ℤ → K) (hU hV lam α β i j l : ℤ) : K :=
  midSum U V hU hV lam α β i j l + midSum U V hU hV lam α β j l i
    + midSum U V hU hV lam α β l i j

/-- Below the total `α + β` there is no product past both thresholds. -/
theorem midTotal_eq_zero (U V : ℤ → ℤ → K) {hU hV lam α β : ℤ} (h : lam < α + β) (i j l : ℤ) :
    midTotal U V hU hV lam α β i j l = 0 := by
  have e : ∀ i j l : ℤ, midSum U V hU hV lam α β i j l = 0 := fun i j l => by
    unfold midSum
    rw [filter_false_of_mem (fun u _ => by omega), sum_empty]
  simp only [midTotal, e, add_zero]

/-- With the partner sites `j`, `l` off `h`, only the leg of `i` carries older terms. -/
theorem leg_equation {U V : ℤ → ℤ → K} {M₀ N α β h : ℕ} {hU hV lam i j l : ℤ}
    (D : ChronPair U V M₀ N hU hV) (gU : OlderGrid U α h) (gV : OlderGrid V β h)
    (hj : ¬ (h : ℤ) ∣ j) (hl : ¬ (h : ℤ) ∣ l) (bi : (M₀ : ℤ) - N ≤ i) (bi' : i ≤ M₀)
    (bj : (M₀ : ℤ) - N ≤ j) (bj' : j ≤ M₀) (bl : (M₀ : ℤ) - N ≤ l) (bl' : l ≤ M₀)
    (sum : i + j + l = M₀ - lam) :
    legSum U V hU hV lam α β i j + midTotal U V hU hV lam α β i j l = 0 := by
  have H := histories_of_pairSum (α := α) (β := β) D.reflU D.reflV sum
    (D.cyc _ i j l bi bi' bj bj' bl bl' sum)
  have e1 := older_leg_eq_zero (hU := hU) (hV := hV) (lam := lam) gU gV hj l
  have e2 := older_leg_eq_zero (hU := hU) (hV := hV) (lam := lam) gU gV hl i
  unfold legSum midTotal
  linear_combination H - e1 - e2

/-- **The translation step**: at a fixed site `i`, moving the partner site by `p`, the only
partner without a known step is that of the lowest grade of `V`. -/
theorem legSum_translate {U V : ℤ → ℤ → K} {α β p : ℕ} {hU hV lam i j : ℤ}
    (hlow : -hV < β) (htop : (α : ℤ) ≤ lam + hV) (hlo : -hU ≤ lam + hV)
    (perV : ∀ u, -hU ≤ u → u < (α : ℤ) → U u i ≠ 0 → V (lam - u) (j + p) = V (lam - u) j
      ∧ V (lam - u) (i + j + u + p) = V (lam - u) (i + j + u))
    (perU : ∀ v, -hV < v → v < (β : ℤ) → v ≤ lam - α → V v i ≠ 0 →
      U (lam - v) (j + p) = U (lam - v) j
        ∧ U (lam - v) (i + j + v + p) = U (lam - v) (i + j + v)) :
    legSum U V hU hV lam α β i j - legSum U V hU hV lam α β i (j + p)
      = V (-hV) i * ((U (lam + hV) (i + j - hV + p) - U (lam + hV) (i + j - hV))
          - (U (lam + hV) (j + p) - U (lam + hV) j)) := by
  have f : firstOld U V hU hV lam α i j = firstOld U V hU hV lam α i (j + p) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_filter, mem_Icc] at hu
    by_cases h0 : U u i = 0
    · rw [h0, zero_mul, zero_mul]
    obtain ⟨h1, h2⟩ := perV u hu.1.1 hu.2 h0
    rw [h1, show i + (j + p) + u = i + j + u + p by ring, h2]
  have s : secondOld U V hU hV lam α β i j - secondOld U V hU hV lam α β i (j + p)
      = V (-hV) i * ((U (lam + hV) (i + j - hV + p) - U (lam + hV) (i + j - hV))
          - (U (lam + hV) (j + p) - U (lam + hV) j)) := by
    unfold secondOld
    rw [← sum_sub_distrib, sum_eq_single_of_mem (-hV)]
    · rw [show lam - -hV = lam + hV by ring, show i + j + -hV = i + j - hV by ring,
        show i + (j + p) + -hV = i + j - hV + p by ring]
      ring
    · rw [mem_filter, mem_Icc]
      omega
    intro v hv hne
    rw [mem_filter, mem_Icc] at hv
    by_cases h0 : V v i = 0
    · rw [h0, zero_mul, zero_mul, sub_zero]
    obtain ⟨h1, h2⟩ := perU v (by omega) hv.2.1 hv.2.2 h0
    rw [h1, show i + (j + p) + v = i + j + v + p by ring, h2, sub_self]
  unfold legSum
  rw [f, add_sub_add_left_eq_sub, s]

/-- **`eq:higher-drift`**: comparing the probes `z + p`, `z` with a common landing. -/
theorem legSum_drift {U V : ℤ → ℤ → K} {α β p : ℕ} {hU hV lam z j : ℤ}
    (hlow : -hV < β) (htop : (α : ℤ) ≤ lam + hV) (hlo : -hU ≤ lam + hV)
    (probeU : ∀ u < (α : ℤ), U u (z + p) = U u z)
    (perV : ∀ u, -hU ≤ u → u < (α : ℤ) → U u z ≠ 0 → V (lam - u) (j + p) = V (lam - u) j)
    (perU : ∀ v, -hV < v → v < (β : ℤ) → v ≤ lam - α → V v z ≠ 0 →
      U (lam - v) (j + p) = U (lam - v) j) :
    legSum U V hU hV lam α β (z + p) j - legSum U V hU hV lam α β z (j + p)
      = (∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < (β : ℤ) ∧ v ≤ lam - α),
          (V v (z + p) - V v z) * (U (lam - v) j - U (lam - v) (j + (z + p + v))))
        - V (-hV) z * (U (lam + hV) (j + p) - U (lam + hV) j) := by
  have f : firstOld U V hU hV lam α (z + p) j = firstOld U V hU hV lam α z (j + p) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_filter, mem_Icc] at hu
    rw [probeU u hu.2, show z + p + j + u = z + (j + p) + u by ring]
    by_cases h0 : U u z = 0
    · rw [h0, zero_mul, zero_mul]
    rw [perV u hu.1.1 hu.2 h0]
  have mem : -hV ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < (β : ℤ) ∧ v ≤ lam - α) := by
    rw [mem_filter, mem_Icc]
    omega
  have last : V (-hV) z * (U (lam + hV) (j + p) - U (lam + hV) j)
      = ∑ v ∈ (Icc (-hV) (lam + hU)).filter (fun v => v < (β : ℤ) ∧ v ≤ lam - α),
          V v z * (U (lam - v) (j + p) - U (lam - v) j) := by
    rw [sum_eq_single_of_mem (-hV) mem, show lam - -hV = lam + hV by ring]
    intro v hv hne
    rw [mem_filter, mem_Icc] at hv
    by_cases h0 : V v z = 0
    · rw [h0, zero_mul]
    rw [perU v (by omega) hv.2.1 hv.2.2 h0, sub_self, mul_zero]
  unfold legSum
  rw [f, add_sub_add_left_eq_sub, last]
  unfold secondOld
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [show z + p + j + v = j + (z + p + v) by ring,
    show z + (j + p) + v = j + (z + p + v) by ring]
  ring

/-! ## The inductions on the grade -/

/-- The site `w` is regular at the grade `t`. -/
def Regular (h : ℕ) (t w : ℤ) : Prop := ¬ (h : ℤ) ∣ w ∧ ¬ (h : ℤ) ∣ w + t

theorem Regular.add {h : ℕ} {t w d : ℤ} (r : Regular h t w) (hd : (h : ℤ) ∣ d) :
    Regular h t (w + d) :=
  ⟨fun c => r.1 ((dvd_add_left hd).1 c), fun c => r.2 (by
    rw [add_right_comm] at c
    exact (dvd_add_left hd).1 c)⟩

omit [Field K] in
/-- A list with the step `p` on the regular sites has the period `p` there. -/
theorem periodReg_of_step {F : ℤ → K} {t : ℤ} {p h R : ℕ} (hp : h ∣ p)
    (step : ∀ w : ℤ, 0 < w → w + p ≤ R → Regular h t w → F (w + p) = F w) :
    PeriodReg F t p h R := by
  have key : ∀ (n : ℕ) (w : ℤ), 0 < w → w + p * n ≤ R → Regular h t w → F (w + p * n) = F w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w hw hR r
      have e : w + (p : ℤ) * ((n + 1 : ℕ) : ℤ) = w + p * n + p := by push_cast; ring
      have hn : (0 : ℤ) ≤ p * n := by positivity
      rw [e] at hR ⊢
      rw [step _ (by omega) hR (r.add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hp) _)),
        ih w hw (by omega) r]
  have up : ∀ (x y : ℤ), 0 < x → y ≤ R → Regular h t x → x ≤ y → (p : ℤ) ∣ y - x →
      F y = F x := by
    intro x y x0 yR r hxy hd
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have : y = x := by
        rw [Nat.cast_zero, zero_dvd_iff] at hd
        omega
      rw [this]
    obtain ⟨k, hk⟩ := hd
    have k0 : 0 ≤ k := by
      have : (0 : ℤ) < p := by exact_mod_cast hp0
      exact nonneg_of_mul_nonneg_right (by omega) this
    have e : x + (p : ℤ) * k.toNat = y := by rw [Int.toNat_of_nonneg k0]; omega
    rw [← e]
    exact key _ x x0 (by omega) r
  intro w w' w0 wR w0' wR' r1 r2 hd
  have r : Regular h t w := ⟨r1, r2⟩
  have hhp : (h : ℤ) ∣ p := Int.natCast_dvd_natCast.2 hp
  rcases le_total w w' with hle | hle
  · exact (up w w' w0 wR' r hle (dvd_sub_comm.1 hd)).symm
  · have r' : Regular h t w' := by
      have := r.add (d := w' - w) (hhp.trans (dvd_sub_comm.1 hd))
      rwa [add_sub_cancel] at this
    exact up w' w w0' wR r' hle hd

/-! ### The partners of the second history -/

/-- The data of the first half of "the two older sums": the active shifts of `U^0`, the carrier
multipliers, and agreement of the remaining terms at the two placements.  The grade `s` of a list
lives on the sites `(0, R - s]`. -/
structure SecondPartnerData (U V : ℤ → ℤ → K) (M₀ N H α β p h P R smax : ℕ) (T : Set ℤ) :
    Prop where
  pair : ChronPair U V M₀ N 0 H
  older_first : OlderGrid U α h
  older_second : OlderGrid V β h
  base : h ∣ M₀
  period_grid : h ∣ p
  period_pos : 0 < p
  /-- The active shifts of `U^0`. -/
  active : ∀ x ∈ T, 0 < x ∧ x ≤ p ∧ U 0 x ≠ 0
  first_shift : (P : ℤ) ∈ T
  generates : (p : ℤ) ∈ AddSubgroup.closure T
  age_pos : 0 < α
  /-- The carrier vanishes at the site `0`. -/
  zero_site : U 0 0 = 0
  /-- The positive carrier multipliers agree. -/
  carrier : ∀ x ∈ T, ∀ u : ℤ, 0 < u → u < α → U u x = U u 0
  window : smax + 2 * p ≤ R
  window_le : R ≤ M₀
  window_span : R ≤ N
  shift_le : p ≤ M₀
  /-- The other history agrees at the two placements. -/
  second : ∀ s : ℕ, s ≤ smax → β ≤ s → ∀ x ∈ T, ∀ y : ℤ, Regular h s y →
    secondOld U V 0 H s α β x y = secondOld U V 0 H s α β 0 y
  /-- The products past both thresholds agree at the two placements. -/
  mid : ∀ s : ℕ, s ≤ smax → β ≤ s → ∀ x ∈ T, ∀ y : ℤ, Regular h s y →
    midTotal U V 0 H s α β x y (M₀ - s - x - y) = midTotal U V 0 H s α β 0 y (M₀ - s - 0 - y)

/-- **The `p`-steps of the older partners of `V`.** -/
theorem SecondPartnerData.step {U V : ℤ → ℤ → K} {M₀ N H α β p h P R smax : ℕ} {T : Set ℤ}
    (D : SecondPartnerData U V M₀ N H α β p h P R smax T) :
    ∀ s ≤ smax, ∀ w : ℤ, 0 < w → w + p ≤ R - s → Regular h s w → V s (w + p) = V s w := by
  have hhp : (h : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.period_grid
  have hhM : (h : ℤ) ∣ M₀ := Int.natCast_dvd_natCast.2 D.base
  have hx : ∀ x ∈ T, (h : ℤ) ∣ x := fun x hx =>
    (D.older_first 0 (by exact_mod_cast D.age_pos) x (D.active x hx).2.2).1
  -- each active shift is a step
  have shifts : ∀ s ≤ smax, ∀ x ∈ T, ∀ y : ℤ, 0 < y → y + x ≤ R - s → Regular h s y →
      V s (y + x) = V s y := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs x xT y y0 yR reg
      obtain ⟨x0, xp, xne⟩ := D.active x xT
      have hhx := hx x xT
      have r1 : Regular h s (y + x) := reg.add hhx
      by_cases hsβ : s < β
      · have z : ∀ w : ℤ, ¬ (h : ℤ) ∣ w → V s w = 0 := fun w hw =>
          by_contra fun hne => hw (D.older_second s (by omega) w hne).1
        rw [z _ r1.1, z _ reg.1]
      have wl := D.window_le
      have ws := D.window_span
      have pm := D.shift_le
      have le := D.pair.le
      have E : ∀ i : ℤ, (h : ℤ) ∣ i → 0 ≤ i → i ≤ x →
          legSum U V 0 H s α β i y + midTotal U V 0 H s α β i y (M₀ - s - i - y) = 0 := by
        intro i hi i0 ix
        have hl : ¬ (h : ℤ) ∣ (M₀ : ℤ) - s - i - y := fun c => reg.2 (by
          have := dvd_sub (dvd_sub hhM hi) c
          rwa [show (M₀ : ℤ) - i - (M₀ - s - i - y) = y + s by ring] at this)
        exact leg_equation D.pair D.older_first D.older_second reg.1 hl (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by ring)
      have E1 := E x hhx x0.le le_rfl
      have E2 := E 0 (dvd_zero _) le_rfl x0.le
      have S := D.second s hs (by omega) x xT y reg
      have M := D.mid s hs (by omega) x xT y reg
      have F : firstOld U V 0 H s α x y - firstOld U V 0 H s α 0 y
          = U 0 x * (V s y - V s (y + x)) := by
        unfold firstOld
        have mem : (0 : ℤ) ∈ (Icc (-(0 : ℤ)) (s + H)).filter (· < (α : ℤ)) := by
          rw [mem_filter, mem_Icc]
          have := D.age_pos
          omega
        rw [← sum_sub_distrib, sum_eq_single_of_mem 0 mem]
        · rw [D.zero_site, zero_mul, sub_zero, sub_zero, show x + y + 0 = y + x by ring]
        intro u hu hne
        rw [mem_filter, mem_Icc] at hu
        rw [D.carrier x xT u (by omega) hu.2, ← mul_sub]
        by_cases h0 : U u 0 = 0
        · rw [h0, zero_mul]
        have hu' : (h : ℤ) ∣ u := by
          have := (D.older_first u hu.2 0 h0).2
          rwa [zero_add] at this
        have key : V (s - u) (y + u + x) = V (s - u) (y + u) := by
          have reg' : Regular h (s - u) (y + u) :=
            ⟨fun c => reg.1 ((dvd_add_left hu').1 c), fun c => reg.2 (by
              rwa [show y + u + (s - u) = y + s by ring] at c)⟩
          by_cases hneg : (s : ℤ) - u < 0
          · have z : ∀ w : ℤ, ¬ (h : ℤ) ∣ w → V (s - u) w = 0 := fun w hw =>
              by_contra fun hne => hw (D.older_second _ (by omega) w hne).1
            rw [z _ (reg'.add hhx).1, z _ reg'.1]
          obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
          rw [hs'] at reg' ⊢
          exact ih s' (by omega) (by omega) x xT (y + u) (by omega) (by omega) reg'
        rw [show x + y + u = y + u + x by ring, show 0 + y + u = y + u by ring, key]
        ring
      have Z : U 0 x * (V s y - V s (y + x)) = 0 := by
        unfold legSum at E1 E2
        linear_combination E1 - E2 - F - S - M
      exact (sub_eq_zero.1 ((mul_eq_zero.1 Z).resolve_left xne)).symm
  intro s hs w w0 wR reg
  -- the steps generate `p`
  have sw := D.window
  classical
  set Δ : ℤ → K := fun x => if Regular h s x then V s x else 0 with hΔ
  have inv : ∀ x ∈ T, ∀ y : ℤ, 1 ≤ y → y + x ≤ R - s → Δ (y + x) = Δ y := by
    intro x xT y y1 yR
    have hhx := hx x xT
    by_cases r : Regular h s y
    · simp only [hΔ, ite_eq_left r, ite_eq_left (r.add hhx)]
      exact shifts s hs x xT y (by omega) yR r
    · have r' : ¬ Regular h s (y + x) := fun c => r (by
        have := c.add (d := -x) hhx.neg_right
        rwa [add_neg_cancel_right] at this)
      simp only [hΔ, ite_eq_right r, ite_eq_right r']
  obtain ⟨P0, Pp, -⟩ := D.active _ D.first_shift
  have pp := D.period_pos
  have G := interval_periods (D := Δ) (lo := 1) (hi := R - s) (P := P) (T := T) P0
    (fun x xT => by
      have := D.active x xT
      omega) (by omega) (fun y y1 yR => inv _ D.first_shift y y1 yR)
    (fun x xT y y1 yR => inv x xT y y1 yR) (x := w + p) (y := w) (by omega) (by omega)
    (by omega) (by omega) (by
      rw [add_sub_cancel_left]
      exact AddSubgroup.closure_mono (Set.subset_insert _ _) D.generates)
  simpa only [hΔ, ite_eq_left reg, ite_eq_left (reg.add hhp)] using G

/-! ### The partners of the first history -/

/-- The data of the second half of "the two older sums": the active shifts of the lowest grade of
`V`, one probe, the steps of the partners of the second history, and agreement of the products
past both thresholds.  The grade `t` of a list lives on the sites `(0, R - t]`. -/
structure FirstPartnerData (U V : ℤ → ℤ → K) (M₀ N H α β p q h P P₀ R tmax : ℕ) (hU : ℤ)
    (T : Set ℤ) : Prop where
  pair : ChronPair U V M₀ N hU H
  older_first : OlderGrid U α h
  older_second : OlderGrid V β h
  neg_first : ∀ u w, w + u < 0 → U u w = 0
  /-- The first history starts no lower than the second. -/
  start_le : hU ≤ H
  lowest : -(H : ℤ) < β
  start : -hU ≤ (α : ℤ)
  base : h ∣ M₀
  low_grid : h ∣ H
  period_grid : h ∣ p
  period_pos : 0 < p
  /-- The active shifts of the lowest grade of `V`. -/
  active : ∀ τ ∈ T, 0 < τ ∧ τ ≤ p ∧ V (-H) (H + τ) ≠ 0
  first_shift : (P : ℤ) ∈ T
  generates : (q : ℤ) ∈ AddSubgroup.closure T
  step_pos : 0 < q
  step_dvd : q ∣ p
  /-- The probe `z = H + P₀`. -/
  probe_pos : 0 < P₀
  probe_le : P₀ ≤ p
  probe_live : V (-H) (H + P₀) ≠ 0
  probe_low : V (-H) (H + P₀ + p) = V (-H) (H + P₀)
  probe_first : ∀ u < (α : ℤ), U u (H + P₀ + p) = U u (H + P₀)
  probe_second : ∀ v < (β : ℤ), V v (H + P₀ + p) ≠ V v (H + P₀) → (q : ℤ) ∣ H + P₀ + v
  window : tmax + 4 * p ≤ R
  window_le : R ≤ M₀
  window_span : R + p ≤ N
  low_le : H + 2 * p ≤ M₀
  /-- The partners of the second history have the step `p`. -/
  partner : ∀ t ≤ tmax, ∀ u, -hU ≤ u → u < (α : ℤ) → ∀ w : ℤ, 0 < w →
    w + p ≤ R - ((t : ℤ) - H - u) → Regular h ((t : ℤ) - H - u) w →
    V ((t : ℤ) - H - u) (w + p) = V ((t : ℤ) - H - u) w
  /-- The products past both thresholds agree under the translation. -/
  mid_translate : ∀ t : ℕ, t ≤ tmax → α ≤ t → ∀ τ ∈ T, ∀ j : ℤ, Regular h ((t : ℤ) - H) j →
    midTotal U V hU H ((t : ℤ) - H) α β (H + τ) j (M₀ - ((t : ℤ) - H) - (H + τ) - j)
      = midTotal U V hU H ((t : ℤ) - H) α β (H + τ) (j + p)
          (M₀ - ((t : ℤ) - H) - (H + τ) - (j + p))
  /-- The products past both thresholds agree at the two probes. -/
  mid_probe : ∀ t : ℕ, t ≤ tmax → α ≤ t → ∀ j : ℤ, Regular h ((t : ℤ) - H) j →
    midTotal U V hU H ((t : ℤ) - H) α β (H + P₀ + p) j
        (M₀ - ((t : ℤ) - H) - (H + P₀ + p) - j)
      = midTotal U V hU H ((t : ℤ) - H) α β (H + P₀) (j + p)
          (M₀ - ((t : ℤ) - H) - (H + P₀) - (j + p))

/-- **The `p`-steps of the older partners of `U`** ("the two older sums"): at every grade up to
`tmax` the list `U^t` has the step `p` on its regular sites. -/
theorem FirstPartnerData.step [CharZero K] {U V : ℤ → ℤ → K}
    {M₀ N H α β p q h P P₀ R tmax : ℕ} {hU : ℤ} {T : Set ℤ}
    (D : FirstPartnerData U V M₀ N H α β p q h P P₀ R tmax hU T) :
    ∀ t ≤ tmax, ∀ w : ℤ, 0 < w → w + p ≤ R - t → Regular h t w → U t (w + p) = U t w := by
  have hhp : (h : ℤ) ∣ p := Int.natCast_dvd_natCast.2 D.period_grid
  have hhH : (h : ℤ) ∣ H := Int.natCast_dvd_natCast.2 D.low_grid
  have hhM : (h : ℤ) ∣ M₀ := Int.natCast_dvd_natCast.2 D.base
  have hτ : ∀ τ ∈ T, (h : ℤ) ∣ τ := fun τ hτ => by
    have := (D.older_second (-H) D.lowest _ (D.active τ hτ).2.2).1
    exact (dvd_add_right hhH).1 this
  have hhq : (h : ℤ) ∣ q := by
    have : AddSubgroup.closure T ≤ AddSubgroup.zmultiples (h : ℤ) :=
      (AddSubgroup.closure_le _).2 fun τ h' => Int.mem_zmultiples_iff.2 (hτ τ h')
    exact Int.mem_zmultiples_iff.1 (this D.generates)
  have hhz : (h : ℤ) ∣ H + P₀ := (D.older_second (-H) D.lowest _ D.probe_live).1
  have wl := D.window_le
  have ws := D.window_span
  have lw := D.low_le
  have sw := D.window
  have P0 := D.probe_pos
  have Pp := D.probe_le
  have le := D.pair.le
  have sl := D.start_le
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht w w0 wR reg
    have r1 : Regular h t (w + p) := reg.add hhp
    by_cases htα : t < α
    · have z : ∀ x : ℤ, ¬ (h : ℤ) ∣ x → U t x = 0 := fun x hx =>
        by_contra fun hne => hx (D.older_first t (by omega) x hne).1
      rw [z _ r1.1, z _ reg.1]
    set μ : ℤ := (t : ℤ) - H with hμ
    have regμ : ∀ x : ℤ, Regular h t x → Regular h μ x := fun x r => ⟨r.1, fun c => r.2 (by
      have := dvd_add c hhH
      rwa [show x + μ + (H : ℤ) = x + t by omega] at this)⟩
    have regt : ∀ x : ℤ, Regular h μ x → Regular h t x := fun x r => ⟨r.1, fun c => r.2 (by
      have := dvd_sub c hhH
      rwa [show x + (t : ℤ) - H = x + μ by omega] at this)⟩
    -- lower grades have the step `p`
    have lower : ∀ v : ℤ, -(H : ℤ) < v → (h : ℤ) ∣ v → ∀ x : ℤ, 0 < x →
        x + p ≤ R - (μ - v) → Regular h μ x → U (μ - v) (x + p) = U (μ - v) x := by
      intro v hv hhv x x0 xR rx
      have reg' : Regular h (μ - v) x := ⟨rx.1, fun c => rx.2 (by
        have := dvd_add c hhv
        rwa [show x + (μ - v) + v = x + μ by ring] at this)⟩
      by_cases hneg : μ - v < 0
      · have z : ∀ y : ℤ, ¬ (h : ℤ) ∣ y → U (μ - v) y = 0 := fun y hy =>
          by_contra fun hne => hy (D.older_first _ (by omega) y hne).1
        rw [z _ (rx.add hhp).1, z _ rx.1]
      obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
      rw [hs] at reg' xR ⊢
      exact ih s (by omega) (by omega) x x0 xR reg'
    have E : ∀ i y : ℤ, (h : ℤ) ∣ i → 0 < y → y ≤ M₀ → 0 ≤ i → i ≤ M₀ → μ + i + y ≤ N →
        0 ≤ μ + i + y → Regular h μ y →
        legSum U V hU H μ α β i y + midTotal U V hU H μ α β i y (M₀ - μ - i - y) = 0 := by
      intro i y hi y0 yM i0 iM sN s0 ry
      have hl : ¬ (h : ℤ) ∣ (M₀ : ℤ) - μ - i - y := fun c => ry.2 (by
        have := dvd_sub (dvd_sub hhM hi) c
        rwa [show (M₀ : ℤ) - i - (M₀ - μ - i - y) = y + μ by ring] at this)
      exact leg_equation D.pair D.older_first D.older_second ry.1 hl (by omega) iM
        (by omega) yM (by omega) (by omega) (by ring)
    set Δ : ℤ → K := fun x => U t (x + p) - U t x with hΔ
    have eμ : μ + H = t := by omega
    -- the translation step
    have trans : ∀ τ ∈ T, ∀ x : ℤ, 0 < x → x + τ + p ≤ R - t → Regular h μ x →
        Δ (x + τ) = Δ x := by
      intro τ hτT x x0 xR rx
      obtain ⟨τ0, τp, τne⟩ := D.active τ hτT
      have hhτ := hτ τ hτT
      have hhi : (h : ℤ) ∣ H + τ := dvd_add hhH hhτ
      have T1 := E (H + τ) x hhi x0 (by omega) (by omega) (by omega) (by omega) (by omega) rx
      have T2 := E (H + τ) (x + p) hhi (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (rx.add hhp)
      have M := D.mid_translate t ht (by omega) τ hτT x rx
      have S := legSum_translate (U := U) (V := V) (α := α) (β := β) (p := p) (hU := hU)
        (hV := H) (lam := μ) (i := H + τ) (j := x) D.lowest (by omega)
        (by have := D.start; omega)
        (fun u u1 u2 hne => by
          have hu := D.older_first u u2 _ hne
          have hu' : (h : ℤ) ∣ u := (dvd_add_right hu.1).1 hu.2
          have reg' : ∀ y : ℤ, Regular h μ y → Regular h (μ - u) y := fun y ry =>
            ⟨ry.1, fun c => ry.2 (by
              have := dvd_add c hu'
              rwa [show y + (μ - u) + u = y + μ by ring] at this)⟩
          have s0 : 0 ≤ (H : ℤ) + τ + u := by
            by_contra hc
            exact hne (D.neg_first _ _ (by omega))
          refine ⟨D.partner t ht u u1 u2 x x0 (by omega) (reg' x rx), ?_⟩
          have rx' : Regular h μ (H + τ + x + u) := by
            have := rx.add (dvd_add hhi hu')
            rwa [show x + (H + τ + u) = H + τ + x + u by ring] at this
          exact D.partner t ht u u1 u2 _ (by omega) (by omega) (reg' _ rx'))
        (fun v v1 v2 _ hne => by
          have hv := D.older_second v v2 _ hne
          have hv' : (h : ℤ) ∣ v := (dvd_add_right hv.1).1 hv.2
          have rx' : Regular h μ (H + τ + x + v) := by
            have := rx.add (dvd_add hhi hv')
            rwa [show x + (H + τ + v) = H + τ + x + v by ring] at this
          exact ⟨lower v v1 hv' x x0 (by omega) rx,
            lower v v1 hv' _ (by omega) (by omega) rx'⟩)
      have Z : V (-H) (H + τ) * (Δ (x + τ) - Δ x) = 0 := by
        have e : (H : ℤ) + τ + x - H = x + τ := by ring
        rw [e, eμ] at S
        simp only [hΔ]
        unfold legSum at S T1 T2
        linear_combination -S + T1 - T2 - M
      exact sub_eq_zero.1 ((mul_eq_zero.1 Z).resolve_left τne)
    classical
    -- `Δ` is constant on the classes of the generated group
    set Δ' : ℤ → K := fun x => if Regular h μ x then Δ x else 0 with hΔ'
    have inv : ∀ τ ∈ T, ∀ y : ℤ, 1 ≤ y → y + τ ≤ R - t - p → Δ' (y + τ) = Δ' y := by
      intro τ τT y y1 yR
      have hhτ := hτ τ τT
      by_cases r : Regular h μ y
      · simp only [hΔ', ite_eq_left r, ite_eq_left (r.add hhτ)]
        exact trans τ τT y (by omega) (by omega) r
      · have r' : ¬ Regular h μ (y + τ) := fun c => r (by
          have := c.add (d := -τ) hhτ.neg_right
          rwa [add_neg_cancel_right] at this)
        simp only [hΔ', ite_eq_right r, ite_eq_right r']
    have regw := regμ w reg
    set j0 : ℤ := (w - 1) % q + 1 with hj0
    have q0 : (0 : ℤ) < q := by exact_mod_cast D.step_pos
    have qp : q ≤ p := Nat.le_of_dvd D.period_pos D.step_dvd
    have j0b : 0 < j0 ∧ j0 ≤ q := by
      have h1 := Int.emod_nonneg (w - 1) q0.ne'
      have h2 := Int.emod_lt_of_pos (w - 1) q0
      omega
    have wj : (q : ℤ) ∣ w - j0 := by
      have := Int.emod_add_mul_ediv (w - 1) q
      exact ⟨(w - 1) / q, by omega⟩
    have reg0 : Regular h μ j0 := by
      have := regw.add (d := j0 - w) (hhq.trans (dvd_sub_comm.1 wj))
      rwa [add_sub_cancel] at this
    obtain ⟨Pp0, Ppp, -⟩ := D.active _ D.first_shift
    have const : ∀ x : ℤ, 1 ≤ x → x ≤ R - t - p → (q : ℤ) ∣ x - j0 → Δ' x = Δ' j0 := by
      intro x x1 xR hd
      refine interval_periods (D := Δ') (lo := 1) (hi := R - t - p) (P := P) (T := T) Pp0
        (fun τ τT => by
          have := D.active τ τT
          omega) (by omega) (fun y y1 yR => inv _ D.first_shift y y1 yR)
        (fun τ τT y y1 yR => inv τ τT y y1 yR) x1 xR (by omega) (by omega) ?_
      obtain ⟨k, hk⟩ := hd
      rw [hk, mul_comm, ← smul_eq_mul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.closure_mono (Set.subset_insert _ _)
        D.generates) _
    -- the drift at the sites of one class in a `p`-block
    obtain ⟨n, hn⟩ := D.step_dvd
    have n0 : 0 < n := Nat.pos_of_ne_zero fun c => by
      rw [c, mul_zero] at hn
      exact D.period_pos.ne' hn
    have site : ∀ m < n, 0 < j0 + q * m ∧ j0 + q * m ≤ p ∧ Regular h μ (j0 + q * m) := by
      intro m hm
      have h1 : q * (m + 1) ≤ p := hn ▸ Nat.mul_le_mul_left _ hm
      have h2 : (q : ℤ) * (m + 1) ≤ p := by exact_mod_cast h1
      have h3 : (0 : ℤ) ≤ q * m := by positivity
      exact ⟨by omega, by rw [mul_add, mul_one] at h2; omega,
        reg0.add (dvd_mul_of_dvd_left hhq _)⟩
    have drift : ∀ m < n, V (-H) (H + P₀) * Δ (j0 + q * m)
        = ∑ v ∈ (Icc (-(H : ℤ)) (μ + hU)).filter (fun v => v < (β : ℤ) ∧ v ≤ μ - α),
          (V v (H + P₀ + p) - V v (H + P₀))
            * (U (μ - v) (j0 + q * m) - U (μ - v) (j0 + q * m + (H + P₀ + p + v))) := by
      intro m hm
      obtain ⟨y0, yp, ry⟩ := site m hm
      set y := j0 + (q : ℤ) * m with hy
      have T1 := E (H + P₀ + p) y (dvd_add hhz hhp) y0 (by omega) (by omega) (by omega)
        (by omega) (by omega) ry
      have T2 := E (H + P₀) (y + p) hhz (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (ry.add hhp)
      have M := D.mid_probe t ht (by omega) y ry
      have S := legSum_drift (U := U) (V := V) (α := α) (β := β) (p := p) (hU := hU)
        (hV := H) (lam := μ) (z := H + P₀) (j := y) D.lowest (by omega)
        (by have := D.start; omega) D.probe_first
        (fun u u1 u2 hne => by
          have hu := D.older_first u u2 _ hne
          have hu' : (h : ℤ) ∣ u := (dvd_add_right hu.1).1 hu.2
          have reg' : Regular h (μ - u) y := ⟨ry.1, fun c => ry.2 (by
            have := dvd_add c hu'
            rwa [show y + (μ - u) + u = y + μ by ring] at this)⟩
          exact D.partner t ht u u1 u2 y y0 (by omega) reg')
        (fun v v1 v2 _ hne => by
          have hv := D.older_second v v2 _ hne
          have hv' : (h : ℤ) ∣ v := (dvd_add_right hv.1).1 hv.2
          exact lower v v1 hv' y y0 (by omega) ry)
      rw [eμ] at S
      simp only [hΔ]
      unfold legSum at S T1 T2
      linear_combination S - T1 + T2 + M
    have total : ∑ m ∈ range n, V (-H) (H + P₀) * Δ (j0 + q * m) = 0 := by
      rw [sum_congr rfl fun m hm => drift m (mem_range.1 hm), sum_comm]
      refine sum_eq_zero fun v hv => ?_
      rw [mem_filter, mem_Icc] at hv
      rw [← mul_sum]
      by_cases hd : V v (H + P₀ + p) = V v (H + P₀)
      · rw [hd, sub_self, zero_mul]
      have hhv : (h : ℤ) ∣ v := by
        by_cases h1 : V v (H + P₀) = 0
        · have h2 : V v (H + P₀ + p) ≠ 0 := fun c => hd (c.trans h1.symm)
          have := D.older_second v hv.2.1 _ h2
          exact (dvd_add_right this.1).1 this.2
        · have := D.older_second v hv.2.1 _ h1
          exact (dvd_add_right this.1).1 this.2
      have hq := D.probe_second v hv.2.1 hd
      obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ H + P₀ + p + v by omega)
      have qs : q ∣ s := by
        have : (q : ℤ) ∣ (s : ℤ) := by
          rw [← hs, show (H : ℤ) + P₀ + p + v = H + P₀ + v + p by ring]
          exact dvd_add hq (Int.natCast_dvd_natCast.2 ⟨n, hn⟩)
        exact Int.natCast_dvd_natCast.1 this
      rw [sum_sub_distrib, hs, sum_progression_shift (F := U (μ - v)) (n := n) ?_ qs, sub_self,
        mul_zero]
      intro m hm
      have m0 : (0 : ℤ) ≤ q * m := by positivity
      have m1 : (q : ℤ) * m ≤ s := by exact_mod_cast hm
      have rm : Regular h μ (j0 + q * m) := reg0.add (dvd_mul_of_dvd_left hhq _)
      rw [← hn]
      have e : -(H : ℤ) < v := lt_of_le_of_ne hv.1.1 fun c => hd (by rw [← c]; exact D.probe_low)
      exact lower v e hhv _ (by omega) (by omega) rm
    have Δj0 : Δ j0 = 0 := by
      have each : ∀ m ∈ range n, V (-H) (H + P₀) * Δ (j0 + q * m)
          = V (-H) (H + P₀) * Δ j0 := by
        intro m hm
        obtain ⟨y0, yp, ry⟩ := site m (mem_range.1 hm)
        have := const (j0 + q * m) (by omega) (by omega) (by
          rw [add_sub_cancel_left]
          exact dvd_mul_right _ _)
        simp only [hΔ', ite_eq_left ry, ite_eq_left reg0] at this
        rw [this]
      rw [sum_congr rfl each, sum_const, card_range, nsmul_eq_mul] at total
      exact (mul_eq_zero.1 ((mul_eq_zero.1 total).resolve_left
        (Nat.cast_ne_zero.2 n0.ne'))).resolve_left D.probe_live
    have := const w (by omega) (by omega) wj
    simp only [hΔ', ite_eq_left regw, ite_eq_left reg0, Δj0] at this
    exact sub_eq_zero.1 this

/-- The first half supplies the partner steps of the second: the input `partner` of
`FirstPartnerData` when the first history starts at grade `0`. -/
theorem SecondPartnerData.partner {U V : ℤ → ℤ → K} {M₀ N H α β p h P R smax tmax : ℕ}
    {T : Set ℤ} (D : SecondPartnerData U V M₀ N H α β p h P R smax T)
    (hle : tmax ≤ smax + H) :
    ∀ t ≤ tmax, ∀ u : ℤ, -(0 : ℤ) ≤ u → u < (α : ℤ) → ∀ w : ℤ, 0 < w →
      w + p ≤ R - ((t : ℤ) - H - u) → Regular h ((t : ℤ) - H - u) w →
      V ((t : ℤ) - H - u) (w + p) = V ((t : ℤ) - H - u) w := by
  intro t ht u u0 _ w w0 wR reg
  by_cases hneg : (t : ℤ) - H - u < 0
  · have z : ∀ x : ℤ, ¬ (h : ℤ) ∣ x → V ((t : ℤ) - H - u) x = 0 := fun x hx =>
      by_contra fun hne => hx (D.older_second _ (by omega) x hne).1
    rw [z _ (reg.add (Int.natCast_dvd_natCast.2 D.period_grid)).1, z _ reg.1]
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
  rw [hs] at wR reg ⊢
  exact D.step s (by omega) w w0 wR reg

/-! ## Consistency instances

In each instance one of the two tables is zero, so the conclusion is trivial; the instances show
that the hypotheses are jointly satisfiable with active shifts. -/

/-- An alternating list on the even sites of `[0, 18]`, at grade `0`. -/
private def witnessV (v w : ℤ) : ℚ :=
  if v = 0 ∧ 2 ∣ w ∧ 0 ≤ w ∧ w ≤ 18 then (if 4 ∣ w then 1 else -1) else 0

private theorem witnessV_of_ne {v : ℤ} (hv : v ≠ 0) (w : ℤ) : witnessV v w = 0 :=
  ite_eq_right fun h => hv h.1

example : FirstPartnerData (fun _ _ => (0 : ℚ)) witnessV 18 22 0 1 1 4 2 2 4 2 18 2 0
    {2, 4} := by
  have zero_of : ∀ v w : ℤ, witnessV v w ≠ 0 → v = 0 ∧ 2 ∣ w ∧ 0 ≤ w := by
    intro v w h
    unfold witnessV at h
    split_ifs at h with c d
    · exact ⟨c.1, c.2.1, c.2.2.1⟩
    · exact ⟨c.1, c.2.1, c.2.2.1⟩
    · exact absurd rfl h
  have refl : ∀ v i, witnessV v i = -witnessV v ((18 : ℕ) - v - i) := by
    intro v i
    by_cases hv : v = 0
    swap
    · rw [witnessV_of_ne hv, witnessV_of_ne hv, neg_zero]
    subst hv
    have e : ((18 : ℕ) : ℤ) - 0 - i = 18 - i := by push_cast; ring
    rw [e]
    unfold witnessV
    simp only [true_and]
    by_cases h : 2 ∣ i ∧ 0 ≤ i ∧ i ≤ 18
    · have h' : 2 ∣ 18 - i ∧ 0 ≤ 18 - i ∧ 18 - i ≤ 18 := ⟨by omega, by omega, by omega⟩
      rw [ite_eq_left h, ite_eq_left h']
      by_cases h4 : (4 : ℤ) ∣ i
      · have h4' : ¬ (4 : ℤ) ∣ 18 - i := by omega
        rw [ite_eq_left h4, ite_eq_right h4', neg_neg]
      · have h4' : (4 : ℤ) ∣ 18 - i := by omega
        rw [ite_eq_right h4, ite_eq_left h4']
    · have h' : ¬ (2 ∣ 18 - i ∧ 0 ≤ 18 - i ∧ 18 - i ≤ 18) := fun c => h (by omega)
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  have mid : ∀ lam α β i j l : ℤ,
      midTotal (fun _ _ => (0 : ℚ)) witnessV 0 0 lam α β i j l = 0 := by
    intro lam α β i j l
    simp [midTotal, midSum]
  have live : witnessV 0 2 ≠ 0 := by
    unfold witnessV
    rw [ite_eq_left ⟨rfl, by omega, by omega, by omega⟩, ite_eq_right (by omega)]
    norm_num
  have live4 : witnessV 0 4 ≠ 0 := by
    unfold witnessV
    rw [ite_eq_left ⟨rfl, by omega, by omega, by omega⟩, ite_eq_left (by omega)]
    norm_num
  have per : ∀ v w : ℤ, 0 < w → w + 4 ≤ 18 → witnessV v (w + 4) = witnessV v w := by
    intro v w w0 wR
    by_cases hv : v = 0
    swap
    · rw [witnessV_of_ne hv, witnessV_of_ne hv]
    subst hv
    unfold witnessV
    by_cases h : (2 : ℤ) ∣ w
    · have c1 : (0 : ℤ) = 0 ∧ 2 ∣ w + 4 ∧ 0 ≤ w + 4 ∧ w + 4 ≤ 18 :=
        ⟨rfl, by omega, by omega, by omega⟩
      have c2 : (0 : ℤ) = 0 ∧ 2 ∣ w ∧ 0 ≤ w ∧ w ≤ 18 := ⟨rfl, h, by omega, by omega⟩
      rw [ite_eq_left c1, ite_eq_left c2]
      congr 1
      exact propext (by omega)
    · rw [ite_eq_right (fun c => h (by omega)), ite_eq_right (fun c => h c.2.1)]
  refine
    { pair := ⟨by omega, fun _ _ => by simp, refl, fun _ _ _ _ _ _ _ _ _ _ _ => by
        simp [pairSum]⟩
      older_first := fun _ _ _ h => absurd rfl h
      older_second := fun v _ w h => ?_
      neg_first := fun _ _ _ => rfl
      start_le := by omega
      lowest := by omega
      start := by omega
      base := by omega
      low_grid := by omega
      period_grid := by omega
      period_pos := by omega
      active := fun τ hτ => ?_
      first_shift := Or.inr rfl
      generates := AddSubgroup.subset_closure (Or.inl rfl)
      step_pos := by omega
      step_dvd := by omega
      probe_pos := by omega
      probe_le := by omega
      probe_live := by simpa using live
      probe_low := by simpa using per 0 2 (by omega) (by omega)
      probe_first := fun _ _ => rfl
      probe_second := fun v _ h => absurd (by simpa using per v 2 (by omega) (by omega)) h
      window := by omega
      window_le := by omega
      window_span := by omega
      low_le := by omega
      partner := fun t _ u _ _ w w0 wR _ => per _ w w0 (by omega)
      mid_translate := fun _ _ _ _ _ _ _ => by simp [mid]
      mid_probe := fun _ _ _ _ _ => by simp [mid] }
  · have := zero_of _ _ h
    push_cast
    omega
  · rcases hτ with rfl | rfl
    · exact ⟨by omega, by omega, by simpa using live⟩
    · exact ⟨by omega, by omega, by simpa using live4⟩

/-- An odd list of period `8` on the even sites of `[0, 24]`, at grade `0`. -/
private def witnessCarrier (u w : ℤ) : ℚ :=
  if u = 0 ∧ 0 ≤ w ∧ w ≤ 24 then (if w % 8 = 2 then 1 else if w % 8 = 6 then -1 else 0) else 0

example : SecondPartnerData witnessCarrier (fun _ _ => (0 : ℚ)) 24 24 0 1 0 8 2 2 18 2 {2, 6} := by
  have refl : ∀ u i, witnessCarrier u i = -witnessCarrier u ((24 : ℕ) - u - i) := by
    intro u i
    by_cases hu : u = 0
    swap
    · have z : ∀ w, witnessCarrier u w = 0 := fun w => ite_eq_right fun h => hu h.1
      rw [z, z, neg_zero]
    subst hu
    have e : ((24 : ℕ) : ℤ) - 0 - i = 24 - i := by push_cast; ring
    rw [e]
    unfold witnessCarrier
    simp only [true_and]
    by_cases h : 0 ≤ i ∧ i ≤ 24
    · have h' : 0 ≤ 24 - i ∧ 24 - i ≤ 24 := ⟨by omega, by omega⟩
      rw [ite_eq_left h, ite_eq_left h']
      by_cases h2 : i % 8 = 2
      · have a : ¬ (24 - i) % 8 = 2 := by omega
        have b : (24 - i) % 8 = 6 := by omega
        rw [ite_eq_left h2, ite_eq_right a, ite_eq_left b, neg_neg]
      by_cases h6 : i % 8 = 6
      · have a : (24 - i) % 8 = 2 := by omega
        rw [ite_eq_right h2, ite_eq_left h6, ite_eq_left a]
      have a : ¬ (24 - i) % 8 = 2 := by omega
      have b : ¬ (24 - i) % 8 = 6 := by omega
      rw [ite_eq_right h2, ite_eq_right h6, ite_eq_right a, ite_eq_right b, neg_zero]
    · have h' : ¬ (0 ≤ 24 - i ∧ 24 - i ≤ 24) := fun c => h (by omega)
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  have live : ∀ x : ℤ, x = 2 ∨ x = 6 → witnessCarrier 0 x ≠ 0 := by
    rintro x (rfl | rfl) <;> simp [witnessCarrier]
  refine
    { pair := ⟨le_rfl, refl, fun _ _ => by simp, fun _ _ _ _ _ _ _ _ _ _ _ => by
        simp [pairSum]⟩
      older_first := fun u _ w h => ?_
      older_second := fun _ _ _ h => absurd rfl h
      base := by omega
      period_grid := by omega
      period_pos := by omega
      active := fun x hx => ?_
      first_shift := Or.inl rfl
      generates := ?_
      age_pos := by omega
      zero_site := by simp [witnessCarrier]
      carrier := fun _ _ u h0 h1 => by omega
      window := by omega
      window_le := by omega
      window_span := by omega
      shift_le := by omega
      second := fun _ _ _ _ _ _ _ => by simp [secondOld]
      mid := fun _ _ _ _ _ _ _ => by simp [midTotal, midSum] }
  · unfold witnessCarrier at h
    split_ifs at h with c d e
    · obtain ⟨rfl, -, -⟩ := c
      push_cast
      omega
    · obtain ⟨rfl, -, -⟩ := c
      push_cast
      omega
    all_goals exact absurd rfl h
  · rcases hx with rfl | rfl
    · exact ⟨by omega, by omega, live _ (Or.inl rfl)⟩
    · exact ⟨by omega, by omega, live _ (Or.inr rfl)⟩
  · have h2 : (2 : ℤ) ∈ AddSubgroup.closure ({2, 6} : Set ℤ) :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h6 : (6 : ℤ) ∈ AddSubgroup.closure ({2, 6} : Set ℤ) :=
      AddSubgroup.subset_closure (Or.inr rfl)
    exact add_mem h2 h6

end SkewExistenceAyb
