/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateRises.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCaseA

/-!
# `prop:private-period`: every rise is a multiple of `m`

Formalizes "Every rise has `m ∣ r`. Indeed if it moves a mode through depth `v_* - 1`, take its
greatest reach `t` there and use `eq:private-scan` on the `m` representatives starting at
`max(0, -t)`. They fit since `v_* < m - 1` and `2m ≤ d`. For `n > b_*` the second reach is at least
`d - v_* ≥ m` and the first entry crosses zero. The same mode comparison gives a contradiction."

* `scan_levels_gen`: `eq:private-scan` for a general column `j`.
* `rise_invariant`: lists of the levels `≤ T` with a joint period `c` (`g ∣ c`, `T + c + 1 ≤ d`)
  are invariant under the rise `r` in each residue class (`descent_invariant` with a window of
  `c / g` consecutive rows; no restoration is needed).
* `rise_joint`, `rise_dvd`: `r` is a joint period of the levels `≤ T`, so `e(T) ∣ r`.

Sorry-free; the rise data are hypotheses.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- `eq:private-scan` for a general column `j`, in the levels `(y - j) - g κ`. -/
theorem scan_levels_gen (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (j : ℕ) {y : ℕ} (hy : ¬ g ∣ y) (hyd : y + 2 ≤ d)
    (hreach : ∀ n : ℕ, d - 1 ≤ n →
      sLevel (cycProj S.L jtSeries S.û) (((y : ℤ) - j) - n) (j + r + n) = 0) :
    ∑ κ ∈ Finset.range ((d - 2) / g + 1), coeff (g * κ) (f * S.û⁻¹) *
      (sLevel (cycProj S.L jtSeries S.û) (((y : ℤ) - j) - ((g * κ : ℕ) : ℤ)) j -
        sLevel (cycProj S.L jtSeries S.û) (((y : ℤ) - j) - ((g * κ : ℕ) : ℤ))
          (j + r + g * κ)) = 0 := by
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  have hdp' : d ≤ p := Nat.le_of_dvd hp hdp
  have h := scan_identity hp S hd hgd hdp hrp hgr hJ f hXA hHB j hy hyd
  set P := cycProj S.L jtSeries S.û with hP
  have hterm : ∀ n, n ∈ Finset.range (y + p) →
      coeff n (f * S.û⁻¹) *
        ((if n ≤ y then coeff (y - n) (cycApply P (X ^ j)) else 0) -
          coeff (r + y) (cycApply P (X ^ (r + n + j)))) =
      coeff n (f * S.û⁻¹) * (sLevel P (((y : ℤ) - j) - n) j -
        sLevel P (((y : ℤ) - j) - n) (j + r + n)) := by
    intro n _
    congr 1
    congr 1
    · split_ifs with hn
      · rw [coeff_cycApply_monomial hp]
        congr 1
        push_cast [Nat.cast_sub hn]
        ring
      · rw [sLevel_neg_zero]
        push_cast
        omega
    · rw [coeff_cycApply_monomial hp, show r + n + j = j + r + n by ring]
      congr 1
      push_cast
      ring
  rw [Finset.sum_congr rfl hterm] at h
  have hsub : Finset.range (d - 1) ⊆ Finset.range (y + p) := by
    intro n hn
    simp only [Finset.mem_range] at hn ⊢
    omega
  have hzero : ∀ n ∈ Finset.range (y + p), n ∉ Finset.range (d - 1) →
      coeff n (f * S.û⁻¹) * (sLevel P (((y : ℤ) - j) - n) j -
        sLevel P (((y : ℤ) - j) - n) (j + r + n)) = 0 := by
    intro n _ hn
    have hn' : d - 1 ≤ n := by simpa using hn
    rw [sLevel_neg_zero P (by omega), hreach n hn']
    ring
  rw [← Finset.sum_subset hsub hzero] at h
  have hfilt : ∑ n ∈ Finset.range (d - 1), coeff n (f * S.û⁻¹) *
      (sLevel P (((y : ℤ) - j) - n) j - sLevel P (((y : ℤ) - j) - n) (j + r + n)) =
      ∑ n ∈ (Finset.range (d - 2 + 1)).filter (fun n => g ∣ n), coeff n (f * S.û⁻¹) *
      (sLevel P (((y : ℤ) - j) - n) j - sLevel P (((y : ℤ) - j) - n) (j + r + n)) := by
    have hd1 : d - 1 = d - 2 + 1 := by omega
    rw [hd1]
    refine (Finset.sum_filter_of_ne fun n hn hne => ?_).symm
    by_contra hng
    exact hne (by
      rw [hGpf n (by simpa [Nat.lt_succ_iff] using hn) hng, zero_mul])
  rw [hfilt, sum_filter_dvd_reindex hg0] at h
  exact h

/-- **Each residue class of lists of the levels `≤ T` is invariant under the shift `r`.** -/
theorem rise_invariant (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {c N ρ : ℕ} (hc : c = g * N) (hρ : r = g * ρ) (hN0 : 0 < N)
    {T : ℕ} (hJc : PrivJoint g c (cycProj S.L jtSeries S.û) (T : ℤ)) (hTc : T + c + 1 ≤ d)
    (L0 : ℤ) (hL0 : L0 ≤ T) {σ i₀ : ℕ} (hσL : L0 ≤ σ) (hσg : ¬ g ∣ σ)
    (hi₀ : (i₀ : ℤ) = σ - L0) (hwin : σ + g * (N - 1) + 2 ≤ d) (s z : ℕ) :
    sLevel (cycProj S.L jtSeries S.û) (L0 - ((g * s : ℕ) : ℤ)) (i₀ + g * (z + ρ)) =
      sLevel (cycProj S.L jtSeries S.û) (L0 - ((g * s : ℕ) : ℤ)) (i₀ + g * z) := by
  set P := cycProj S.L jtSeries S.û with hP
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  have hgc : g ∣ c := ⟨N, hc⟩
  have hc0 : 0 < c := by rw [hc]; exact Nat.mul_pos hg0 hN0
  have hprivσ : ∀ a : ℤ, ¬ (g : ℤ) ∣ ((σ : ℤ) + g * a) := by
    intro a h
    apply hσg
    have := (dvd_add_left (⟨a, rfl⟩ : (g : ℤ) ∣ g * a)).1 h
    exact Int.natCast_dvd_natCast.1 this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → LambdaField, ∀ s z,
      Φ s z = sLevel P (L0 - ((g * s : ℕ) : ℤ)) (i₀ + g * z) := ⟨_, fun _ _ => rfl⟩
  have hprivΦ : ∀ s z : ℕ,
      ¬ (g : ℤ) ∣ (((i₀ + g * z : ℕ) : ℤ) + (L0 - ((g * s : ℕ) : ℤ))) := by
    intro s z
    have e : (((i₀ + g * z : ℕ) : ℤ) + (L0 - ((g * s : ℕ) : ℤ))) =
        (σ : ℤ) + g * ((z : ℤ) - s) := by push_cast; rw [hi₀]; ring
    rw [e]
    exact hprivσ _
  have hlev : ∀ s : ℕ, L0 - ((g * s : ℕ) : ℤ) ≤ T := by
    intro s
    have : (0 : ℤ) ≤ ((g * s : ℕ) : ℤ) := by positivity
    omega
  have hper : ∀ s z, Φ s (z + N) = Φ s z := by
    intro s z
    rw [hΦ, hΦ, show i₀ + g * (z + N) = (i₀ + g * z) + c by rw [hc]; ring]
    exact hJc _ _ (hlev s) (hprivΦ s z)
  have htop : ∃ S₀ : ℕ, ∀ s, S₀ ≤ s → ∀ z, Φ s z = 0 := by
    refine ⟨T + c, fun s hs z => ?_⟩
    rw [hΦ]
    have : s ≤ g * s := Nat.le_mul_of_pos_left s hg0
    exact priv_reach_zero hgc hc0 hJc (by push_cast; omega) (hlev s) _ (hprivΦ s z)
  set K := (d - 2) / g + 1 with hK
  have heq : ∀ s0 z, ∑ κ ∈ Finset.range K, coeff (g * κ) (f * S.û⁻¹) *
      (Φ (s0 + κ) z - Φ (s0 + κ) (z + ρ + κ)) = 0 := by
    intro s0
    set Ψ : ℕ → LambdaField := fun z => ∑ κ ∈ Finset.range K, coeff (g * κ) (f * S.û⁻¹) *
      (Φ (s0 + κ) z - Φ (s0 + κ) (z + ρ + κ)) with hΨ
    have hΨper : ∀ z, Ψ (z + N) = Ψ z := by
      intro z
      simp only [hΨ]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [hper, show z + N + ρ + κ = (z + ρ + κ) + N by ring, hper]
    have hΨq : ∀ z q, Ψ (z + N * q) = Ψ z := by
      intro z q
      induction q with
      | zero => simp
      | succ q ih => rw [show z + N * (q + 1) = (z + N * q) + N by ring, hΨper, ih]
    have hdir : ∀ z', z' < N → Ψ (s0 + z') = 0 := by
      intro z' hz'
      have hy : ¬ g ∣ σ + g * z' := fun h => hσg ((Nat.dvd_add_left (dvd_mul_right g z')).1 h)
      have hyd : σ + g * z' + 2 ≤ d := by
        have : g * z' ≤ g * (N - 1) := Nat.mul_le_mul_left g (by omega)
        omega
      have hreach : ∀ n : ℕ, d - 1 ≤ n →
          sLevel P (((σ + g * z' : ℕ) : ℤ) - ((i₀ + g * (s0 + z') : ℕ) : ℤ) - n)
            (i₀ + g * (s0 + z') + r + n) = 0 := by
        intro n hn
        refine priv_reach_zero hgc hc0 hJc (v := _) ?_ ?_ _ ?_
        · have : (0 : ℤ) ≤ ((g * s0 : ℕ) : ℤ) := by positivity
          push_cast
          rw [show (σ : ℤ) + g * z' - (i₀ + g * (s0 + z')) - n = L0 - g * s0 - n by
            rw [hi₀]; ring]
          omega
        · have : (0 : ℤ) ≤ ((g * s0 : ℕ) : ℤ) := by positivity
          push_cast
          rw [show (σ : ℤ) + g * z' - (i₀ + g * (s0 + z')) - n = L0 - g * s0 - n by
            rw [hi₀]; ring]
          omega
        · intro h
          apply hy
          have e : ((i₀ + g * (s0 + z') + r + n : ℕ) : ℤ) +
              (((σ + g * z' : ℕ) : ℤ) - ((i₀ + g * (s0 + z') : ℕ) : ℤ) - n) =
              ((σ + g * z' : ℕ) : ℤ) + g * ρ := by push_cast; rw [hρ]; push_cast; ring
          rw [e] at h
          have := (dvd_add_left (⟨ρ, rfl⟩ : (g : ℤ) ∣ g * ρ)).1 h
          exact Int.natCast_dvd_natCast.1 this
      have hsc := scan_levels_gen hp S hd hgd hdp hrp hgr hJ f hXA hHB hGpf
        (i₀ + g * (s0 + z')) hy hyd hreach
      simp only [hΨ]
      refine Eq.trans (Finset.sum_congr rfl fun κ _ => ?_) hsc
      rw [hΦ, hΦ]
      have e1 : (((σ + g * z' : ℕ) : ℤ) - ((i₀ + g * (s0 + z') : ℕ) : ℤ)) -
          ((g * κ : ℕ) : ℤ) = L0 - ((g * (s0 + κ) : ℕ) : ℤ) := by
        push_cast; rw [hi₀]; ring
      have e3 : i₀ + g * (s0 + z') + r + g * κ = i₀ + g * (s0 + z' + ρ + κ) := by
        rw [hρ]; ring
      rw [e1, e3]
    intro z
    show Ψ z = 0
    have hNs : s0 ≤ N * s0 := Nat.le_mul_of_pos_left s0 hN0
    have hw : z + N * s0 = s0 + ((z + N * s0 - s0) % N) + N * ((z + N * s0 - s0) / N) := by
      have := Nat.mod_add_div (z + N * s0 - s0) N
      omega
    rw [← hΨq z s0, hw, hΨq, hdir _ (Nat.mod_lt _ hN0)]
  have hG0' : (fun κ => coeff (g * κ) (f * S.û⁻¹)) 0 ≠ 0 := by simpa using hG0
  have key := descent_invariant (ρ := ρ) hN0 (fun κ => coeff (g * κ) (f * S.û⁻¹)) hG0'
    (Nat.succ_pos _) Φ hper htop heq s z
  rw [hΦ, hΦ] at key
  exact key

/-- **`r` is a joint period of the levels `≤ T`.** -/
theorem rise_joint (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {c : ℕ} (hgc : g ∣ c) (hc0 : 0 < c)
    {T : ℕ} (hJc : PrivJoint g c (cycProj S.L jtSeries S.û) (T : ℤ)) (hTc : T + c + 1 ≤ d) :
    PrivJoint g r (cycProj S.L jtSeries S.û) (T : ℤ) := by
  set P := cycProj S.L jtSeries S.û with hP
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  obtain ⟨N, hc⟩ := hgc
  obtain ⟨ρ, hρ⟩ := hgr
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hc; omega
    · exact h
  intro v i hv hpriv
  -- the class of `v`
  obtain ⟨s, L0, hL0v, hL0T⟩ : ∃ (s : ℕ) (L0 : ℤ), L0 = v + ((g * s : ℕ) : ℤ) ∧ L0 ≤ T := by
    refine ⟨((T : ℤ) - v) / g |>.toNat, v + ((((T : ℤ) - v) / g |>.toNat : ℕ) : ℤ) * g, ?_, ?_⟩
    · push_cast; ring
    · have h1 : (0 : ℤ) ≤ ((T : ℤ) - v) / g := Int.ediv_nonneg (by omega) (by positivity)
      have h2 := Int.mul_ediv_self_le (show (g : ℤ) ≠ 0 by exact_mod_cast hg0.ne')
        (x := (T : ℤ) - v)
      rw [Int.toNat_of_nonneg h1]
      nlinarith
  -- the residue `σ` of the output
  obtain ⟨σ, hσL, hσT, k, hσk⟩ : ∃ σ : ℕ, L0 ≤ σ ∧ σ + 1 ≤ T + g ∧ ∃ k : ℤ,
      (σ : ℤ) = i + L0 + g * k := by
    refine ⟨L0.toNat + (((i : ℤ) + L0 - L0.toNat) % g).toNat, ?_, ?_, ?_⟩
    · have : 0 ≤ ((i : ℤ) + L0 - L0.toNat) % g :=
        Int.emod_nonneg _ (by exact_mod_cast hg0.ne')
      omega
    · have h2 := Int.emod_lt_of_pos ((i : ℤ) + L0 - L0.toNat) (show (0 : ℤ) < g by exact_mod_cast hg0)
      have h3 : 0 ≤ ((i : ℤ) + L0 - L0.toNat) % g :=
        Int.emod_nonneg _ (by exact_mod_cast hg0.ne')
      omega
    · refine ⟨-(((i : ℤ) + L0 - L0.toNat) / g), ?_⟩
      have h3 : 0 ≤ ((i : ℤ) + L0 - L0.toNat) % g :=
        Int.emod_nonneg _ (by exact_mod_cast hg0.ne')
      have h4 := Int.emod_add_mul_ediv ((i : ℤ) + L0 - L0.toNat) g
      push_cast [Int.toNat_of_nonneg h3]
      linarith
  have hσg : ¬ g ∣ σ := by
    intro h
    apply hpriv
    have h1 : (g : ℤ) ∣ (σ : ℤ) := Int.natCast_dvd_natCast.2 h
    have e : (i : ℤ) + v = σ - g * (k + s) := by
      rw [hσk, hL0v]; push_cast; ring
    rw [e]
    exact dvd_sub h1 ⟨_, rfl⟩
  have hσ0 : 0 ≤ (σ : ℤ) := by positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, (i₀ : ℤ) = σ - L0 := ⟨(σ - L0).toNat, by omega⟩
  have hwin : σ + g * (N - 1) + 2 ≤ d := by
    have h1 : g * (N - 1) + g = c := by
      rw [hc, ← Nat.mul_succ]; congr 1; omega
    omega
  -- move the input up by a multiple of `c`
  have hpriv_r : ¬ (g : ℤ) ∣ (((i + r : ℕ) : ℤ) + v) := by
    intro h
    apply hpriv
    have e : (((i + r : ℕ) : ℤ) + v) = ((i : ℤ) + v) + g * ρ := by
      push_cast; rw [hρ]; push_cast; ring
    rw [e] at h
    exact (dvd_add_left (⟨ρ, rfl⟩ : (g : ℤ) ∣ g * ρ)).1 h
  have h1 := joint_iter (⟨N, hc⟩ : g ∣ c) hJc hv hpriv i₀
  have h2 := joint_iter (⟨N, hc⟩ : g ∣ c) hJc hv hpriv_r i₀
  rw [show i + r + c * i₀ = (i + c * i₀) + r by ring] at h2
  rw [← h1, ← h2]
  set i' := i + c * i₀ with hi'
  have hii : i₀ ≤ i' := by
    have : i₀ ≤ c * i₀ := Nat.le_mul_of_pos_left i₀ hc0
    omega
  have hL0v' : L0 - ((g * s : ℕ) : ℤ) = v := by rw [hL0v]; ring
  have hi₀2 : (i₀ : ℤ) = i + g * k := by rw [hi₀, hσk]; ring
  have hdiff : (i' : ℤ) - i₀ = g * ((N : ℤ) * i₀ - k) := by
    rw [hi']
    push_cast
    rw [hc]
    push_cast
    linear_combination (-1 : ℤ) * hi₀2
  have hnn : 0 ≤ (N : ℤ) * i₀ - k := by
    by_contra hneg
    push Not at hneg
    have : (g : ℤ) * ((N : ℤ) * i₀ - k) < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast hg0) hneg
    have : (0 : ℤ) ≤ (i' : ℤ) - i₀ := by have := hii; omega
    linarith
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℕ, i' = i₀ + g * z0 := by
    refine ⟨((N : ℤ) * i₀ - k).toNat, ?_⟩
    have h3 : ((((N : ℤ) * i₀ - k).toNat : ℕ) : ℤ) = (N : ℤ) * i₀ - k := Int.toNat_of_nonneg hnn
    have : (i' : ℤ) = i₀ + g * ((((N : ℤ) * i₀ - k).toNat : ℕ) : ℤ) := by
      rw [h3]; linarith
    exact_mod_cast this
  have key := rise_invariant hp S hd hgd hdp hrp ⟨ρ, hρ⟩ hJ f hXA hHB hGpf hG0 hc hρ hN0 hJc hTc
    L0 hL0T hσL hσg hi₀ hwin s z0
  rw [hL0v'] at key
  rw [hz0, show i₀ + g * z0 + r = i₀ + g * (z0 + ρ) by rw [hρ]; ring]
  exact key

/-- **Every rise has `m ∣ r`** (`m = e(T)`, `T + m + 1 ≤ d`). -/
theorem rise_dvd (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r) (hr0 : 0 < r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {T m : ℕ}
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = m) (hTm : T + m + 1 ≤ d) : m ∣ r := by
  have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) c :=
    ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hmem := eLev_mem hne
  rw [hM] at hmem
  obtain ⟨hm0, hgm, hJm⟩ := hmem
  have hJr := rise_joint hp S hd hgd hdp hrp hgr hJ f hXA hHB hGpf hG0 hgm hm0 hJm hTm
  have := eLev_dvd hne (show IsJoint g (cycProj S.L jtSeries S.û) (T : ℤ) r from ⟨hr0, hgr, hJr⟩)
  rwa [hM] at this

end SkewRestorationClock.Domino
