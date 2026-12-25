/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.EquationsLate.HomogeneousAverage
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# The homogeneous averages: the remaining positions

`eq:homogeneous-average`.

* At `q = p`, on the zero class, at every position `a < N - p`: where the total exceeds
  `c = N - p - a`, the mirrors of the active pairs give the period `c` of the lower lists
  (`lem:product`), and the landing calculation runs on the cycle of length `gcd(p, c)`.
* At `q ≠ p`, on the class `j ≡ H - v`, by reflecting the zero class.
-/

namespace SkewExistenceAyb.SmallRes

open Function Finset SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal
open SkewExistenceAyb.EquationsLate

variable {K : Type*} [Field K] [CharZero K] {N p d E H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}
  {v : ℕ}

/-- **The first-frequency step at a mirror position.**  Let `a = N - p - c` with `0 < c < p`, and
let `x^w_a` be a nonzero earlier pair.  Then the list at cost `r - w` has period `c` on the zero
class, for every total `r < p` in the residue of `v`. -/
theorem mirror_period (M : Meas N p E H G x y v) (hv : (v : ℤ) ≠ H) {c : ℤ} (hc0 : 0 < c)
    (hcp : c < p) (hEc : E ∣ c) {r w : ℕ} (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p)
    (hwr : w < r) (hx : x w (N - p - c) ≠ 0) {t : ℤ} (ht : E ∣ t) :
    cyc y p (r - w) (t + c) = cyc y p (r - w) t := by
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hfive := M.five
  have h2 := M.two_mul
  have hvE := M.v_lt
  have hv0 := M.v_pos
  have hEp : E ∣ p := T.d_dvd
  have hEa : E ∣ N - p - c := (M.dvd_N.sub hEp).sub hEc
  have hEw : E ∣ (w : ℤ) := M.cost (by omega) hx hEa (by omega)
  have hw0 : 0 < w := by
    refine Nat.pos_of_ne_zero fun e => ?_
    subst e
    have h1 := T.x_zero _ hx
    have h3 : p ∣ c := by
      have := (T.p_dvd_N.sub (dvd_refl p)).sub h1
      rwa [sub_sub_cancel] at this
    have := Int.le_of_dvd hc0 h3
    omega
  -- the mirror of the pair
  set a' : ℤ := p + c - w with ha'
  have hmirror : x w a' ≠ 0 := by
    have h := T.x_odd w (N - p - c)
    rw [show N - (w : ℤ) - (N - p - c) = a' by omega] at h
    rw [h]
    exact neg_ne_zero.2 hx
  have hEa' : E ∣ a' := (hEp.add hEc).sub hEw
  have ha'0 : 0 < a' := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * E = p := by
    obtain ⟨k, hk⟩ := hEp
    have : 0 ≤ k := by
      by_contra h
      have : E * k ≤ E * (-1) := mul_le_mul_of_nonneg_left (by omega) hE.le
      omega
    exact ⟨k.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hk]⟩
  have : NeZero n := ⟨fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hn
    omega⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, E = e := ⟨E.toNat, by omega⟩
  have he0 : 0 < e := by omega
  -- reading a list on the cycle
  have dvd : ∀ (z : ZMod n) (k : ℤ), (k : ZMod n) = z → p ∣ E * (z.val : ℤ) - E * k := by
    intro z k hk
    have h1 : (n : ℤ) ∣ (z.val : ℤ) - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hk, sub_self]
    obtain ⟨l, hl⟩ := h1
    exact ⟨l, by rw [← mul_sub, hl, ← hn]; ring⟩
  have read : ∀ (s : ℕ) (z : ZMod n) (k t' : ℤ), (k : ZMod n) = z → E * k = t' →
      cyc y p s (E * (z.val : ℤ)) = cyc y p s t' := fun s z k t' hk ht' =>
    cyc_congr y s (ht' ▸ dvd z k hk)
  obtain ⟨α, hα⟩ : ∃ α : ℕ, e * α = w := by
    rw [he, Int.natCast_dvd_natCast] at hEw
    obtain ⟨k, hk⟩ := hEw
    exact ⟨k, hk.symm⟩
  have hsv : E ∣ ((r - w : ℕ) : ℤ) - v := by
    have := hrv.sub hEw
    rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
  have hvs : v ≤ r - w := by
    by_contra h
    have h1 : E ∣ (v : ℤ) - ((r - w : ℕ) : ℤ) := by
      have := hsv.neg_right
      rwa [neg_sub] at this
    have := Int.le_of_dvd (by omega) h1
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, v + e * β = r - w := by
    have h1 : e ∣ r - w - v := by
      rw [← Int.natCast_dvd_natCast, ← he]
      rwa [show ((r - w - v : ℕ) : ℤ) = ((r - w : ℕ) : ℤ) - v by omega]
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by omega⟩
  obtain ⟨b, hb⟩ := hEa'
  set F : ℕ → ZMod n → K := fun β z => cyc y p (v + e * β) (E * (z.val : ℤ)) with hF
  set cc : ℕ → K := fun α => x (e * α) a' with hcc
  set sh : ℕ → ZMod n := fun α => ((b + α : ℤ) : ZMod n) with hsh
  have hshift : ∀ (s α' : ℕ) (z : ZMod n), cyc y p s (E * (((z + sh α').val : ℕ) : ℤ))
      = cyc y p s (E * (z.val : ℤ) + a' + ((e * α' : ℕ) : ℤ)) := by
    intro s α' z
    refine read s _ ((z.val : ℤ) + (b + α')) _ ?_ ?_
    · rw [hsh]
      push_cast
      rw [ZMod.natCast_zmod_val]
    · rw [hb, Nat.cast_mul, ← he]
      ring
  have key : ∀ m ≤ α + β, ∃ γ : K, ∀ z : ZMod n,
      ∑ pr ∈ antidiagonal m, cc pr.1 * (F pr.2 (z + sh pr.1) - F pr.2 z) = γ := by
    intro m hm
    refine ⟨0, fun z => ?_⟩
    have htot : v + e * m ≤ r := by
      have : e * m ≤ e * (α + β) := Nat.mul_le_mul_left e hm
      rw [mul_add] at this
      omega
    have hEm : E ∣ ((v + e * m : ℕ) : ℤ) - v := by
      rw [he]
      exact ⟨m, by push_cast; ring⟩
    have havg := homogeneous_average_zero M hv (a := a') ⟨b, hb⟩ ha'0.le hEm (by omega)
      (by
        rcases lt_or_ge a' p with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
      (j := E * (z.val : ℤ)) (dvd_mul_right _ _)
    have hsum : ∑ w' ∈ range (v + e * m), x w' a' * (cyc y p (v + e * m - w') (E * (z.val : ℤ))
          - cyc y p (v + e * m - w') (E * (z.val : ℤ) + a' + w'))
        = ∑ α' ∈ range (m + 1), x (e * α') a'
          * (cyc y p (v + e * m - e * α') (E * (z.val : ℤ))
            - cyc y p (v + e * m - e * α') (E * (z.val : ℤ) + a' + ((e * α' : ℕ) : ℤ))) := by
      symm
      refine sum_of_injOn (fun α' => e * α') (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he0 h)
        (fun α' hα' => ?_) (fun w' hw' hn' => ?_) (fun _ _ => rfl)
      · rw [coe_range, Set.mem_Iio] at hα' ⊢
        have : e * α' ≤ e * m := Nat.mul_le_mul_left e (by omega)
        change e * α' < v + e * m
        omega
      · rw [mem_range] at hw'
        by_cases h0 : x w' a' = 0
        · rw [h0, zero_mul]
        have hEw' : E ∣ (w' : ℤ) := M.cost (by omega) h0 ⟨b, hb⟩ (by omega)
        rw [he, Int.natCast_dvd_natCast] at hEw'
        obtain ⟨k, hk⟩ := hEw'
        refine absurd ⟨k, ?_, hk.symm⟩ hn'
        rw [coe_range, Set.mem_Iio]
        have h3 : e * k < e * (m + 1) := by
          rw [← hk, mul_add, mul_one]
          omega
        exact Nat.lt_of_mul_lt_mul_left h3
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => cc i * (F k (z + sh i) - F k z))]
    rw [hsum] at havg
    rw [← neg_eq_zero, ← sum_neg_distrib]
    refine (sum_congr rfl fun α' hα' => ?_).trans havg
    rw [mem_range] at hα'
    have hidx : v + e * (m - α') = v + e * m - e * α' := by
      have : e * α' ≤ e * m := Nat.mul_le_mul_left e (by omega)
      rw [Nat.mul_sub]
      omega
    simp only [hcc, hF]
    rw [hshift, hidx]
    ring
  have z0 : ∀ z : ZMod n, F β (z + sh α) = F β z := by
    intro z
    have h := mul_diff_eq_zero cc sh F (α + β) key (a := α) (b := β) le_rfl z
    have hne : cc α ≠ 0 := by rw [hcc]; simpa only [hα] using hmirror
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)
  obtain ⟨k, hk⟩ := ht
  have h := z0 (k : ZMod n)
  simp only [hF] at h
  rw [hshift, hβ, read (r - w) (k : ZMod n) k t rfl hk.symm, hα] at h
  rw [← h]
  refine cyc_congr y _ ?_
  have h3 := dvd (k : ZMod n) k rfl
  rw [← hk] at h3
  have e : t + c - (E * ((k : ZMod n).val : ℤ) + a' + w)
      = -(E * ((k : ZMod n).val : ℤ) - t) - p := by rw [ha']; ring
  rw [e]
  exact h3.neg_right.sub (dvd_refl p)

/-- **`eq:homogeneous-average`, `q = p`, the zero class**, at every position `a < N - p`, with no
hypothesis on the periods of the lower lists. -/
theorem homogeneous_average_zero_all (M : Meas N p E H G x y v) (hv : (v : ℤ) ≠ H) {a : ℤ}
    (ha : E ∣ a) (ha0 : 0 ≤ a) (haN : a < N - p) {r : ℕ} (hrv : E ∣ (r : ℤ) - v)
    (hrp : (r : ℤ) < p) {j : ℤ} (hj : E ∣ j) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  by_cases hfit : a < p ∨ (r : ℤ) ≤ N - p - a
  · exact homogeneous_average_zero M hv ha ha0 hrv hrp hfit hj
  rw [not_or, not_lt, not_le] at hfit
  obtain ⟨hpa, hr⟩ := hfit
  have T := M.top
  have hp := T.p_pos
  have hE := T.d_pos
  have hEp : E ∣ p := T.d_dvd
  set c : ℤ := N - p - a with hc
  have hc0 : 0 < c := by omega
  have hcp : c < p := by omega
  have hEc : E ∣ c := (M.dvd_N.sub hEp).sub ha
  set g : ℤ := (Int.gcd p c : ℤ) with hg
  have hg0 : 0 < g := by
    rw [hg]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left c hp.ne'
  have hgc : g ≤ c := Int.le_of_dvd hc0 (Int.gcd_dvd_right p c)
  refine M.zero_hom hv ha hpa hc hc0 hg0 (Int.dvd_coe_gcd hEp hEc) (Int.gcd_dvd_left p c)
    (R := r) hrp (Or.inr hgc) (fun r' hr' hrv' w hw hx t ht => ?_) le_rfl hrv hj
  have hx' : x w (N - p - c) ≠ 0 := by
    rwa [show N - p - c = a by omega]
  set f : ℤ → K := cyc y p (r' - w) with hf
  have hper : ∀ t, E ∣ t → f (t + c) = f t := fun t ht =>
    mirror_period M hv hc0 hcp hEc hrv' (by omega) hw hx' ht
  have hmul : ∀ (l t : ℤ), E ∣ t → f (t + l * c) = f t := by
    intro l t ht
    have h1 : Function.Periodic (fun l : ℤ => f (t + l * c)) 1 := fun l => by
      change f (t + (l + 1) * c) = f (t + l * c)
      rw [show t + (l + 1) * c = t + l * c + c by ring]
      exact hper _ (ht.add (hEc.mul_left l))
    have h2 := h1.int_mul l 0
    simpa only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] using h2
  have hbez := Int.gcd_eq_gcd_ab p c
  rw [show t + g = t + Int.gcdB p c * c + Int.gcdA p c * p by rw [hg, hbez]; ring]
  rw [hf, cyc_add_mul, ← hf]
  exact hmul _ t ht

/-- The cyclic lists are skew about `H - s` when `q ≠ p` and `s` is not congruent to `H`. -/
theorem cyc_reflect (T : TopData N p E H q G x y) (hqp : q ≠ p) {s : ℕ} (hsp : (s : ℤ) < p)
    (hreg : YRegular N p E H y s) (hsing : YSingular N p E H q y s) (hsH : ¬E ∣ (s : ℤ) - H)
    (t : ℤ) : cyc y p s (H - s - t) = -cyc y p s t := by
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have h2p := T.two_mul_le hqp
  have hroom := T.room
  have h0 := Int.emod_nonneg t hp.ne'
  have h1 := Int.emod_lt_of_pos t hp
  have hskew := T.y_odd s (t % p)
  have hread := FullDiagonal.read_mod T hqp hreg hsing (Or.inl hsH)
    (m := N + H - s - t % p) (by omega) (by omega)
  rw [cyc, cyc, ← hskew, hread]
  congr 1
  obtain ⟨k, hk⟩ := T.p_dvd_N
  have e : N + H - s - t % p = H - s - t + p * (k + t / p) := by
    have := Int.mul_ediv_add_emod t p
    linear_combination hk - this
  rw [e, Int.add_mul_emod_self_left]

/-- **`eq:homogeneous-average`, `q ≠ p`, the class `j ≡ H - v`** (`v ≠ H`): it is the zero class
reflected.  The hypotheses are those of `homogeneous_average_later`. -/
theorem homogeneous_average_reflected (T : TopData N p E H q G x y) (hqp : q ≠ p)
    (hgrid : ∀ (w : ℕ) (i : ℤ), 0 < w → (w : ℤ) < p → x w i ≠ 0 → E ∣ i ∧ E ∣ (w : ℤ))
    (trans : ∀ s : ℕ, 0 < s → (s : ℤ) < p → YRegular N p E H y s ∧ YSingular N p E H q y s)
    (hv0 : 0 < v) (hvE : (v : ℤ) < E) (hv : (v : ℤ) ≠ H) {a : ℤ} (ha : E ∣ a) (ha0 : 0 ≤ a)
    {r : ℕ} (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p) {j : ℤ} (hj : E ∣ H - v - j) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  by_cases hall : ∀ w < r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0
  · exact sum_eq_zero fun w hw => hall w (mem_range.1 hw)
  push Not at hall
  obtain ⟨w0, hw0, hne⟩ := hall
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hEp : E ∣ p := T.d_dvd
  have h2p := T.two_mul_le hqp
  have hroom := T.room
  have hx0 : x w0 a ≠ 0 := left_ne_zero_of_mul hne
  have hw00 : 0 < w0 := by
    refine Nat.pos_of_ne_zero fun e => right_ne_zero_of_mul hne ?_
    subst e
    obtain ⟨k, hk⟩ := T.x_zero a hx0
    rw [Nat.cast_zero, add_zero, sub_eq_zero]
    exact cyc_congr y _ ⟨-k, by rw [hk]; ring⟩
  have hsupp := T.x_supp w0 a hx0
  have haH : H < a := by
    have : E ≤ a := Int.le_of_dvd (by omega) ha
    omega
  have hsH : ∀ w < r, x w a ≠ 0 → ¬E ∣ ((r - w : ℕ) : ℤ) - H := by
    intro w hw hx c
    have hEw : E ∣ (w : ℤ) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw1
      · exact dvd_zero E
      exact (hgrid w a hw1 (by omega) hx).2
    have h1 : E ∣ (v : ℤ) - H := by
      have := (c.sub hrv).add hEw
      rwa [show ((r - w : ℕ) : ℤ) - H - (r - v) + w = v - H by omega] at this
    exact hv (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)))
  set J : ℤ := (H - r - j - a) % p with hJ
  have hJ0 : 0 ≤ J := Int.emod_nonneg _ hp.ne'
  have hJp : J < p := Int.emod_lt_of_pos _ hp
  have hEJ : E ∣ J := by
    rw [hJ, Int.emod_def]
    refine Int.dvd_sub ?_ (hEp.mul_right _)
    have := (hj.sub hrv).sub ha
    rwa [show H - (v : ℤ) - j - (r - v) - a = H - r - j - a by ring] at this
  have h := homogeneous_average_later T hqp hgrid trans hv0 hvE ha ha0 hrv hrp (j := J) hJ0 hJp
    (by omega) (by omega) (by omega) (Or.inl ⟨hEJ, hv⟩)
  refine (sum_congr rfl fun w hw => ?_).trans h
  rw [mem_range] at hw
  by_cases hx : x w a = 0
  · rw [hx, zero_mul, zero_mul]
  have hs0 : 0 < r - w := by omega
  have hsp : ((r - w : ℕ) : ℤ) < p := by omega
  have refl := cyc_reflect T hqp hsp (trans _ hs0 hsp).1 (trans _ hs0 hsp).2 (hsH w hw hx)
  have hJdvd : p ∣ (H - r - j - a) - J := by
    rw [hJ]
    exact Int.dvd_self_sub_emod
  have h1 : cyc y p (r - w) j = -cyc y p (r - w) (J + a + w) := by
    rw [← neg_neg (cyc y p (r - w) j), ← refl j]
    refine congrArg _ (cyc_congr y _ ?_)
    rwa [show H - ((r - w : ℕ) : ℤ) - j - (J + a + w) = (H - r - j - a) - J by omega]
  have h2 : cyc y p (r - w) (j + a + w) = -cyc y p (r - w) J := by
    rw [← neg_neg (cyc y p (r - w) (j + a + w)), ← refl (j + a + w)]
    refine congrArg _ (cyc_congr y _ ?_)
    rwa [show H - ((r - w : ℕ) : ℤ) - (j + a + w) - J = (H - r - j - a) - J by omega]
  rw [h1, h2]
  ring

/-- **`eq:homogeneous-average`, `q ≠ p`, the class `j ≡ H - v`**, with the measured divisor
produced, as in `homogeneous_average_q_ne_p`. -/
theorem homogeneous_average_q_ne_p_reflected (T : TopLists N p d H q G x y) (hqp : q ≠ p) :
    ∃ E : ℤ, 0 < E ∧ AddSubgroup.closure (insert p (countedExponents x N p q))
        = AddSubgroup.zmultiples E ∧ d ∣ E ∧ E ∣ p ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → (v : ℤ) ≠ H → ∀ a : ℤ, E ∣ a → 0 ≤ a → ∀ r : ℕ,
        E ∣ (r : ℤ) - v → (r : ℤ) < p → ∀ j : ℤ, E ∣ H - v - j →
        ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  obtain ⟨E, hE0, hE, hdE, hEp, -⟩ := T.measured_step (fun h => hqp h.1)
  refine ⟨E, hE0, hE, hdE, hEp, fun v hv0 hvE hv a ha ha0 r hrv hrp j hj => ?_⟩
  have hp := T.p_pos
  have hHd := T.H_lt
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  have TE : TopData N p E H q G x y :=
    { T.toTopData with
      d_pos := hE0
      d_dvd := hEp
      H_lt := by omega
      G_periodic := fun i => by
        obtain ⟨c, hc⟩ := hdE
        have := Periodic.int_mul T.G_periodic c i
        simp only [Int.cast_id] at this
        rwa [show i + E = i + c * d by rw [hc]; ring] }
  have hmem : ∀ e ∈ countedExponents x N p q, E ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
  have hcount : ∀ (u : ℕ) (b : ℤ), 0 < u → (u : ℤ) < p → x u b ≠ 0 →
      N - b ∈ countedExponents x N p q ∧ b + u ∈ countedExponents x N p q := fun u b h1 h2 h3 =>
    ⟨⟨u, b, h1, h2, h3, fun h => absurd h hqp, Or.inl rfl⟩,
      ⟨u, b, h1, h2, h3, fun h => absurd h hqp, Or.inr rfl⟩⟩
  have hgrid : ∀ (u : ℕ) (b : ℤ), 0 < u → (u : ℤ) < p → x u b ≠ 0 → E ∣ b ∧ E ∣ (u : ℤ) := by
    intro u b h1 h2 h3
    have c := hcount u b h1 h2 h3
    have hb : E ∣ b := by
      have := hEN.sub (hmem _ c.1)
      rwa [sub_sub_cancel] at this
    refine ⟨hb, ?_⟩
    have := (hmem _ c.2).sub hb
    rwa [add_sub_cancel_left] at this
  have trans := transfers_of_grid TE hqp fun u h1 h2 b hb => Or.inl (hgrid u b h1 h2 hb)
  exact homogeneous_average_reflected TE hqp hgrid trans hv0 hvE hv ha ha0 hrv hrp hj

end SkewExistenceAyb.SmallRes
