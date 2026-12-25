/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Growth

/-!
# The stable period of the lists and the two caps

Applies the calculations of `shields-2026-skew-existence-ayb.tex`, `subsec:physical-growth`, to
the lists of the full diagonal.  `TopLists.stable_step`: in both alternatives there is a step `g`
with `d ∣ g ∣ p`, `g ∣ q`, `2 g ≤ q` or `g = q = p`, at which every `y^v`, `0 < v < g`, has period
`g` on its fitted range (off `g ℤ` when `v = H`); and when `q = p` and `g < p` every cap entry of
cost below `g` vanishes.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- **The stable step over the lists**, given a period `E` of the lists below `E`, the fact that
below `E` only cap entries survive when `q = p`, and the vanishing of the carrier up to grade `H`
when `q = p` and `d < p`. -/
theorem stable_of_period_with_chain (T : TopData N p d H q G x y) (hG : ∀ s, Periodic G s → d ∣ s)
    {E : ℤ} (hE0 : 0 < E) (hdE : d ∣ E) (hEp : E ∣ p)
    (hper : ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i + E ≤ N →
      i + E ≤ N + H - v → y v (i + E) = y v i)
    (hcap : q = p → ∀ w : ℕ, 0 < w → (w : ℤ) < E → ∀ i, x w i ≠ 0 → i = p - w ∨ i = N - p)
    (hvan : q = p → d < p → ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0) :
    ∃ g : ℤ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧
      (∀ v : ℕ, 0 < v → (v : ℤ) < g → ∀ i, ((v : ℤ) = H → ¬g ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + H - v → y v (i + g) = y v i) ∧
      StablePeriodChain (fun v t => if v = 0 then -G t else y v (t % p)) H d g ∧
      (q = p → g < p → ∀ u : ℕ, 0 < u → (u : ℤ) < g → x u (p - u) = 0 ∧ x u (N - p) = 0) := by
  have hp := T.p_pos
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hroom := T.room
  have hpq := T.p_le_q
  have hfive : 3 * p ≤ N := by omega
  have hdN : d ∣ N := T.d_dvd.trans T.p_dvd_N
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hEp' : E ≤ p := Int.le_of_dvd hp hEp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * E = p := by
    obtain ⟨c, hc⟩ := hEp
    have : 0 ≤ c := by
      by_contra h
      have : E * c ≤ E * (-1) := mul_le_mul_of_nonneg_left (by omega) hE0.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, ← hc]⟩
  -- steps of length `E`
  have iter : ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ (k : ℕ) (i : ℤ), ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i →
      i + k * E ≤ N → i + k * E ≤ N + H - v → y v (i + k * E) = y v i := by
    intro v hv0 hv k i hi hi0
    induction k with
    | zero => simp
    | succ k ih =>
      intro h1 h2
      have e : i + ((k + 1 : ℕ) : ℤ) * E = i + k * E + E := by push_cast; ring
      rw [e] at h1 h2 ⊢
      have h0 : 0 ≤ (k : ℤ) * E := mul_nonneg (Int.natCast_nonneg _) hE0.le
      rw [hper v hv0 hv _ (fun h c => hi h ?_) (by omega) h1 h2, ih (by omega) (by omega)]
      have := c.sub (dvd_mul_left E k)
      rwa [add_sub_cancel_right] at this
  -- reading modulo `p`
  have read : ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i ≤ N →
      i ≤ N + H - v → y v i = y v (i % p) := by
    intro v hv0 hv i hi hi0 hiN hiH
    have h1 := Int.emod_nonneg i hp.ne'
    have h2 : 0 ≤ i / p := Int.ediv_nonneg hi0 hp.le
    have e : i % p + ((i / p).toNat * n : ℕ) * E = i := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg h2, mul_assoc, hn]
      exact Int.emod_add_ediv_mul i p
    conv_lhs => rw [← e]
    refine iter v hv0 hv _ _ (fun h c => hi h ?_) h1 (by rw [e]; exact hiN) (by rw [e]; exact hiH)
    have := c.add (hEp.mul_right (i / p))
    rwa [Int.emod_add_mul_ediv] at this
  set F : ℕ → ℤ → K := fun v t => if v = 0 then -G t else y v (t % p) with hF
  have hF0 : ∀ s : ℤ, Periodic (F 0) s ↔ d ∣ s := by
    intro s
    have : Periodic (F 0) s ↔ Periodic G s := by
      simp only [hF, ite_true, Periodic, neg_inj]
    rw [this]
    refine ⟨hG s, fun ⟨c, hc⟩ t => ?_⟩
    have := T.G_periodic.int_mul c t
    simp only [Int.cast_id] at this
    rwa [hc, mul_comm]
  have hFpos : ∀ v : ℕ, v ≠ 0 → ∀ t, F v t = y v (t % p) := fun v hv t => ite_eq_right hv
  have hFE : ∀ v : ℕ, (v : ℤ) < E → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬E ∣ t) → F v (t + E) = F v t := by
    intro v hv t ht
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · exact (hF0 E).2 hdE t
    rw [hFpos v hv0.ne', hFpos v hv0.ne']
    set s := t % p with hs
    have hs0 : 0 ≤ s := Int.emod_nonneg _ hp.ne'
    have hsp : s < p := Int.emod_lt_of_pos _ hp
    have hsE : (v : ℤ) = H → ¬E ∣ s := fun h c => by
      rcases ht with h1 | h1 | h1
      · exact h1 h
      · omega
      refine h1 ?_
      have := c.add (hEp.mul_right (t / p))
      rwa [hs, Int.emod_add_mul_ediv] at this
    have hsum : (t + E) % p = (s + E) % p := by rw [hs, Int.emod_add_emod]
    rw [hsum]
    by_cases h : s + E < p
    · rw [Int.emod_eq_of_lt (by omega) h]
      exact hper v hv0 hv s hsE hs0 (by omega) (by omega)
    have h1 : (s + E) % p = s + E - p := by
      rw [show s + E = s + E - p + p by ring, Int.add_emod_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    have h2 := iter v hv0 hv n (s + E - p) (fun h c => hsE h (by
      have := (c.add (hEp)).sub (dvd_refl E)
      rwa [show s + E - p + p - E = s by ring] at this)) (by omega) (by rw [hn]; omega)
      (by rw [hn]; omega)
    rw [hn, sub_add_cancel] at h2
    rw [h1, ← h2]
    exact hper v hv0 hv s hsE hs0 (by omega) (by omega)
  obtain ⟨g, hg0, hdg, hgE, hFg, hα, hchain⟩ :=
    stable_period_with_chain hd hE0 hH0 hHd hF0 hFE
  have hgE' : g ≤ E := Int.le_of_dvd hE0 hgE
  -- the period on the fitted range
  have hyg : ∀ v : ℕ, 0 < v → (v : ℤ) < g → ∀ i, ((v : ℤ) = H → ¬g ∣ i) → 0 ≤ i → i + g ≤ N →
      i + g ≤ N + H - v → y v (i + g) = y v i := by
    intro v hv0 hv i hi hi0 hiN hiH
    have h1 : (v : ℤ) = H → ¬E ∣ i := fun h c => hi h (hgE.trans c)
    have h2 : (v : ℤ) = H → ¬E ∣ i + g := fun h c => hi h (by
      have := (hgE.trans c).sub (dvd_refl g)
      rwa [add_sub_cancel_right] at this)
    rw [read v hv0 (by omega) i h1 hi0 (by omega) (by omega),
      read v hv0 (by omega) (i + g) h2 (by omega) hiN hiH, ← hFpos v hv0.ne', ← hFpos v hv0.ne']
    refine hFg v hv i ?_
    by_cases h : (v : ℤ) = H
    · exact Or.inr (Or.inr (hi h))
    · exact Or.inl h
  refine ⟨g, hg0, hdg, hgE, hyg, by simpa only [hF] using hchain, fun hqp hgp => ?_⟩
  have hgp' : g ∣ p := hgE.trans hEp
  have h2g : 2 * g ≤ p := by
    obtain ⟨c, hc⟩ := hgp'
    have : 1 < c := by
      by_contra h
      have : g * c ≤ g * 1 := mul_le_mul_of_nonneg_left (by omega) hg0.le
      omega
    have : g * 2 ≤ g * c := mul_le_mul_of_nonneg_left (by omega) hg0.le
    omega
  have hdg' : d ≤ g := Int.le_of_dvd hg0 hdg
  have hdp : d < p := by omega
  have van := hvan hqp hdp
  -- the private period at grade `H`
  have gradeH : ∀ i, ¬p ∣ i → 0 ≤ i → i + p ≤ N → y H.toNat (i + p) = y H.toNat i := by
    intro i hi hi0 hiN
    have h := T.full_sum H.toNat (by omega) p i (N - p - i) (by omega) (by omega) hi0 (by omega)
      (by omega) (by omega) (by omega)
    have hx0 : ∀ j, ¬p ∣ j → x 0 j = 0 := fun j hj => by
      by_contra c
      exact hj (T.x_zero j c)
    have hk : ¬p ∣ N - p - i := fun c => hi (by
      have := (T.p_dvd_N.sub (dvd_refl p)).sub c
      rwa [sub_sub_cancel] at this)
    have hlag : x 0 p ≠ 0 := hqp ▸ T.x_zero_lag
    rw [sum_eq_single 0 (fun u hu h0 => by
      rw [mem_range] at hu
      rw [van u (by omega) (by omega), van u (by omega) (by omega), van u (by omega) (by omega)]
      ring) (fun h => absurd (mem_range.2 (Nat.succ_pos _)) h),
      hx0 i hi, hx0 _ hk, zero_mul, zero_mul, add_zero, add_zero, Nat.sub_zero, Nat.cast_zero,
      add_zero] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlag)).symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) * p = N - p := by
    obtain ⟨c, hc⟩ := T.p_dvd_N.sub (dvd_refl p)
    have : 0 ≤ c := by
      by_contra h
      have : p * c ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hp.le
      omega
    exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, ← hc]⟩
  have gradeH_iter : ∀ i, ¬p ∣ i → 0 ≤ i → i < p → y H.toNat (i + (N - p)) = y H.toNat i := by
    intro i hi hi0 hip
    have : ∀ k : ℕ, k ≤ m → y H.toNat (i + k * p) = y H.toNat i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have h1 : ((k : ℤ) + 1) * p ≤ m * p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hp.le
        rw [add_mul, one_mul] at h1
        have h0 : 0 ≤ (k : ℤ) * p := mul_nonneg (Int.natCast_nonneg _) hp.le
        have e : i + ((k + 1 : ℕ) : ℤ) * p = i + k * p + p := by push_cast; ring
        rw [e, gradeH _ (fun c => hi (by
          have := c.sub (dvd_mul_left p k)
          rwa [add_sub_cancel_right] at this)) (by omega) (by omega), ih (by omega)]
    rw [← hm]
    exact this m le_rfl
  have hG0 : ∀ t, G (t + (N - p)) = G t := fun t =>
    (hF0 (N - p)).2 (hdN.sub T.d_dvd) t |> fun h => by
      simpa only [hF, ite_true, neg_inj] using h
  -- the far cap leg is read at the near one
  have near : ∀ s : ℕ, (s : ℤ) < E → ∀ i, 0 < i → i < p → i + s ≤ p + H →
      y s i = F s i ∧ y s (i + (N - p)) = F s i := by
    intro s hs i hi0 hip his
    have hpi : ¬p ∣ i := fun c => by
      have := Int.le_of_dvd hi0 c
      omega
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h1 : F 0 i = -G i := ite_eq_left rfl
      rw [h1]
      refine ⟨T.y_zero i hi0.le (by omega) (fun _ => hpi), ?_⟩
      rw [T.y_zero _ (by omega) (by omega) (fun _ c => hpi (by
        have := c.sub (T.p_dvd_N.sub (dvd_refl p))
        rwa [add_sub_cancel_right] at this)), hG0]
    have h1 : F s i = y s i := by rw [hFpos s hs0.ne', Int.emod_eq_of_lt hi0.le hip]
    rw [h1]
    refine ⟨rfl, ?_⟩
    by_cases hsH : (s : ℤ) = H
    · rw [show s = H.toNat by omega]
      exact gradeH_iter i hpi hi0.le hip
    have e : i + (N - p) = i + ((m * n : ℕ) : ℤ) * E := by
      rw [Nat.cast_mul, mul_assoc, hn, hm]
    rw [e]
    exact iter s hs0 hs _ i (fun h => absurd h hsH) hi0.le (by rw [← e]; omega)
      (by rw [← e]; omega)
  set α : ℕ → K := fun w => x w (p - w) with hαdef
  have main := hα α (fun r hr0 hrg j hj1 hjg => ?_)
  · intro u hu0 hug
    have h := main u hu0 hug
    refine ⟨h, ?_⟩
    have := T.x_odd u (p - u)
    rw [show N - (u : ℤ) - (p - u) = N - p by ring] at this
    rw [this]
    exact neg_eq_zero.2 h
  have hjp : j < p := by omega
  have h := T.full_sum r (by omega) (N - p) j (p + H - r - j) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hx0 : ∀ i, ¬p ∣ i → x 0 i = 0 := fun i hi => by
    by_contra c
    exact hi (T.x_zero i c)
  -- the small leg
  have hj0 : ∀ w ∈ range (r + 1), x w j = 0 := fun w hw => by
    rw [mem_range] at hw
    by_contra c
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · refine c (hx0 j fun c' => ?_)
      have := Int.le_of_dvd (by omega) c'
      omega
    rcases hcap hqp w hw0 (by omega) j c with h | h <;> omega
  -- the last leg
  have hk0 : ∀ w ∈ range (r + 1), x w (p + H - r - j)
      * (y (r - w) (N - p) - y (r - w) (N - p + (p + H - r - j) + w)) = 0 := by
    intro w hw
    rw [mem_range] at hw
    by_cases c : x w (p + H - r - j) = 0
    · rw [c, zero_mul]
    have hw' : (w : ℤ) = r + j - H := by
      rcases Nat.eq_zero_or_pos w with rfl | hw0
      · have h1 := T.x_zero _ (by simpa using c)
        have h2 : p ∣ p + H - r - j - p := h1.sub (dvd_refl p)
        have := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
        omega
      rcases hcap hqp w hw0 (by omega) _ c with h | h <;> omega
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have hend : y (r - w) N = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    rw [show N - p + (p + H - r - j) + (w : ℤ) = N by omega, hend]
    have hs : (((r - w : ℕ)) : ℤ) = H - j := by omega
    rcases Nat.eq_zero_or_pos (r - w) with h0 | h0
    · rw [h0, T.y_zero _ (by omega) (by omega) (fun h => by omega)]
      have h1 := hG0 0
      rw [zero_add, T.G_blank 0 le_rfl hH0] at h1
      rw [h1, neg_zero]
    have h1 := T.y_odd (r - w) (p + j)
    rw [show N + H - ((r - w : ℕ) : ℤ) - (p + j) = N - p by omega] at h1
    have h2 := iter (r - w) h0 (by omega) n j (fun h => by omega) (by omega) (by rw [hn]; omega)
      (by rw [hn]; omega)
    rw [hn, add_comm] at h2
    have h3 : y (r - w) j = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.1
      omega
    rw [h1, h2, h3, neg_zero]
  rw [sum_add_distrib, sum_add_distrib, sum_eq_zero hk0, add_zero,
    sum_eq_zero (s := range (r + 1)) (f := fun w => x w j * _) (fun w hw => by
      rw [hj0 w hw, zero_mul]), add_zero, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos r)] at h
  -- the leading term
  have hlead : x 0 (N - p) * (y (r - 0) j - y (r - 0) (j + (N - p) + (0 : ℕ))) = 0 := by
    have h1 := near r (by omega) j (by omega) hjp (by omega)
    rw [Nat.sub_zero, Nat.cast_zero, add_zero, h1.1, h1.2, sub_self, mul_zero]
  rw [hlead, zero_add, zero_add] at h
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine (sum_congr rfl fun w hw => ?_).trans h
  rw [mem_Ico] at hw
  have hxw : x w (N - p) = -α w := by
    have := T.x_odd w (p - w)
    rwa [show N - (w : ℤ) - (p - w) = N - p by ring] at this
  have hs : (((r - w : ℕ)) : ℤ) < E := by omega
  have h1 := near (r - w) hs j (by omega) hjp (by omega)
  have h2 := near (r - w) hs (j + w) (by omega) (by omega) (by omega)
  rw [hxw, show j + (N - p) + (w : ℤ) = j + w + (N - p) by ring, h1.1, h2.2]
  ring

/-- The stable step, projected from the same least-shift construction. -/
theorem stable_of_period (T : TopData N p d H q G x y) (hG : ∀ s, Periodic G s → d ∣ s)
    {E : ℤ} (hE0 : 0 < E) (hdE : d ∣ E) (hEp : E ∣ p)
    (hper : ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i + E ≤ N →
      i + E ≤ N + H - v → y v (i + E) = y v i)
    (hcap : q = p → ∀ w : ℕ, 0 < w → (w : ℤ) < E → ∀ i, x w i ≠ 0 → i = p - w ∨ i = N - p)
    (hvan : q = p → d < p → ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0) :
    ∃ g : ℤ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧
      (∀ v : ℕ, 0 < v → (v : ℤ) < g → ∀ i, ((v : ℤ) = H → ¬g ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + H - v → y v (i + g) = y v i) ∧
      (q = p → g < p → ∀ u : ℕ, 0 < u → (u : ℤ) < g → x u (p - u) = 0 ∧ x u (N - p) = 0) := by
  obtain ⟨g, g0, dg, gE, per, _, cap⟩ :=
    stable_of_period_with_chain T hG hE0 hdE hEp hper hcap hvan
  exact ⟨g, g0, dg, gE, per, cap⟩

/-- **The stable step of the full diagonal**, in both alternatives of `sec:top`. -/
theorem stable_step (T : TopLists N p d H q G x y) :
    ∃ g : ℤ, 0 < g ∧ d ∣ g ∧ g ∣ p ∧ g ∣ q ∧ (2 * g ≤ q ∨ g = p ∧ q = p) ∧
      (∀ v : ℕ, 0 < v → (v : ℤ) < g → ∀ i, ((v : ℤ) = H → ¬g ∣ i) → 0 ≤ i → i + g ≤ N →
        i + g ≤ N + H - v → y v (i + g) = y v i) ∧
      (q = p → g < p → ∀ u : ℕ, 0 < u → (u : ℤ) < g → x u (p - u) = 0 ∧ x u (N - p) = 0) ∧
      (∀ u : ℕ, 0 < u → (u : ℤ) < g → ∀ i, x u i ≠ 0 → q = p ∧ (i = p - u ∨ i = N - p)) := by
  have hp := T.p_pos
  have hpq := T.p_le_q
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hvan : q = p → d < p → ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0 :=
    fun hqp hdp u h0 h => (T.low_grades hqp hdp u h0 (by omega)).2.2.2.2
  by_cases hA : CaseA x N p q
  · have hqp := hA.1
    obtain ⟨g, hg0, hdg, hgp, h1, h2⟩ := stable_of_period T.toTopData T.G_least hp T.d_dvd dvd_rfl
      (fun v hv0 hv i hi _ hiN hiH => (T.caseA_period hA v hv0 hv).1 i hi (by assumption) hiN hiH)
      (fun _ w hw0 hw _ hi => T.cap_only hA hw0 hw hi)
      hvan
    have hg : g ≤ p := Int.le_of_dvd hp hgp
    refine ⟨g, hg0, hdg, hgp, hqp ▸ hgp, ?_, h1, h2, fun u h0 h i hi =>
      ⟨hqp, T.cap_only hA h0 (by omega) hi⟩⟩
    rcases eq_or_lt_of_le hg with h | h
    · exact Or.inr ⟨h, hqp⟩
    obtain ⟨c, hc⟩ := hgp
    have : 1 < c := by
      by_contra h'
      have : g * c ≤ g * 1 := mul_le_mul_of_nonneg_left (by omega) hg0.le
      omega
    have : g * 2 ≤ g * c := mul_le_mul_of_nonneg_left (by omega) hg0.le
    omega
  obtain ⟨E, hE0, hE, hdE, hEp, h2E, hper⟩ := full_period_of_not_caseA T hA
  have only : ∀ w : ℕ, 0 < w → (w : ℤ) < E → ∀ i, x w i ≠ 0 →
      q = p ∧ (i = p - w ∨ i = N - p) := by
    intro w hw0 hw i hi
    by_contra hcon
    have hEp' : E ≤ p := Int.le_of_dvd hp hEp
    have hmem : ∀ e ∈ countedExponents x N p q, E ∣ e := fun e he =>
      Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
    have hne : q = p → N - i ≠ p ∧ i + w ≠ p := fun hqp =>
      ⟨fun c => hcon ⟨hqp, Or.inr (by omega)⟩, fun c => hcon ⟨hqp, Or.inl (by omega)⟩⟩
    have c1 : N - i ∈ countedExponents x N p q := ⟨w, i, hw0, by omega, hi, hne, Or.inl rfl⟩
    have c2 : i + w ∈ countedExponents x N p q := ⟨w, i, hw0, by omega, hi, hne, Or.inr rfl⟩
    have h1 : E ∣ (w : ℤ) := by
      have := ((hmem _ c1).add (hmem _ c2)).sub (hEp.trans T.p_dvd_N)
      rwa [show N - i + (i + w) - N = w by ring] at this
    have := Int.le_of_dvd (by omega) h1
    omega
  have hcap : q = p → ∀ w : ℕ, 0 < w → (w : ℤ) < E → ∀ i, x w i ≠ 0 → i = p - w ∨ i = N - p :=
    fun _ w h0 h i hi => (only w h0 h i hi).2
  obtain ⟨g, hg0, hdg, hgE, h1, h2⟩ :=
    stable_of_period T.toTopData T.G_least hE0 hdE hEp hper hcap hvan
  have hgE' : g ≤ E := Int.le_of_dvd hE0 hgE
  exact ⟨g, hg0, hdg, hgE.trans hEp, (hgE.trans hEp).trans T.p_dvd_q, Or.inl (by omega), h1, h2,
    fun u h0 h i hi => only u h0 (by omega) i hi⟩

end SkewExistenceAyb.FullDiagonal
