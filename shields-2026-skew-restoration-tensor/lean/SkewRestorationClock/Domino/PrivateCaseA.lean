/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateCaseA.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateClose
import SkewRestorationClock.Domino.PrivateFourier
import SkewRestorationClock.Domino.PrivateWide

/-!
# `prop:private-period`: the case `e(0) = d`

Formalizes, in `shields-2026-skew-restoration-clock.tex`, the first case of the closing proof: "If
`e(0) = d`, some Fourier mode on a private residue under the `g`-steps modulo `d` is moved by `r`.
Choose its greatest upper reach `t` on that residue. In `eq:private-scan` the terms `n > b_*` vanish
... The retained sum over a complete private residue totals zero term by term ... This restores the
one possible missing representative `y = d - 1`. Project onto the chosen mode. All higher reaches
disappear, leaving `G_0 = 1` times a nonzero increment, impossible."

* `scan_levels`: `eq:private-scan` in the levels `v = -(t + n)` of the lists, over `n = g κ`.
* `phi_invariant`: for each residue class the lists `Φ_s(z) = P_{-(t_0 + g s)}(t_0 + σ + g z)` of
  period `d / g` in `z` are invariant under the shift `r / g`: descending induction on `s` (the
  top reach), the characters `x` of `ℤ/(d/g)` with `x^{r/g} ≠ 1`, and the zero mode of every other
  character.
* `eLev_zero_ne`: `e(0) = d` is impossible when a rise `0 < r < d` with its solution exists.

Sorry-free; the rise data (the solution `z^r f` of the repeated union with its masks and the
vanishing of the private coefficients of `G = f / û`) are hypotheses.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- `eq:private-scan` in the levels of the lists, over the multiples `n = g κ`. -/
theorem scan_levels (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (t : ℕ) {y : ℕ} (hy : ¬ g ∣ y) (hyd : y + 2 ≤ d) :
    ∑ κ ∈ Finset.range ((d - 2) / g + 1), coeff (g * κ) (f * S.û⁻¹) *
      (sLevel (cycProj S.L jtSeries S.û) (-((t + g * κ : ℕ) : ℤ)) (y + t) -
        sLevel (cycProj S.L jtSeries S.û) (-((t + g * κ : ℕ) : ℤ)) (y + t + r + g * κ)) = 0 := by
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  have hdp' : d ≤ p := Nat.le_of_dvd hp hdp
  have h := scan_identity hp S hd hgd hdp hrp hgr hJ f hXA hHB (y + t) hy hyd
  set P := cycProj S.L jtSeries S.û with hP
  have hgs : ¬ (g : ℤ) ∣ (((r + y : ℕ)) : ℤ) := fun h' => hy (by
    have h2 : g ∣ r + y := Int.natCast_dvd_natCast.1 h'
    exact (Nat.dvd_add_right hgr).1 h2)
  -- the terms in the levels
  have hterm : ∀ n, n ∈ Finset.range (y + p) →
      coeff n (f * S.û⁻¹) *
        ((if n ≤ y then coeff (y - n) (cycApply P (X ^ (y + t))) else 0) -
          coeff (r + y) (cycApply P (X ^ (r + n + (y + t))))) =
      coeff n (f * S.û⁻¹) * (sLevel P (-((t + n : ℕ) : ℤ)) (y + t) -
        sLevel P (-((t + n : ℕ) : ℤ)) (y + t + r + n)) := by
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
    · rw [coeff_cycApply_monomial hp, show r + n + (y + t) = y + t + r + n by ring]
      congr 1
      push_cast
      ring
  rw [Finset.sum_congr rfl hterm] at h
  -- restrict to `n < d - 1`
  have hsub : Finset.range (d - 1) ⊆ Finset.range (y + p) := by
    intro n hn
    simp only [Finset.mem_range] at hn ⊢
    omega
  have hzero : ∀ n ∈ Finset.range (y + p), n ∉ Finset.range (d - 1) →
      coeff n (f * S.û⁻¹) * (sLevel P (-((t + n : ℕ) : ℤ)) (y + t) -
        sLevel P (-((t + n : ℕ) : ℤ)) (y + t + r + n)) = 0 := by
    intro n _ hn
    have hn' : d - 1 ≤ n := by simpa using hn
    rw [sLevel_neg_zero P (by push_cast; omega)]
    have : sLevel P (-((t + n : ℕ) : ℤ)) (y + t + r + n) = 0 :=
      priv_reach_zero hgd hd hJ (by push_cast; omega) (by omega) _ (by
        intro h'
        apply hgs
        have e : (((y + t + r + n : ℕ) : ℤ) + -((t + n : ℕ) : ℤ)) = ((r + y : ℕ) : ℤ) := by
          push_cast; ring
        rwa [e] at h')
    rw [this]; ring
  rw [← Finset.sum_subset hsub hzero] at h
  -- keep the multiples of `g`
  have hfilt : ∑ n ∈ Finset.range (d - 1), coeff n (f * S.û⁻¹) *
      (sLevel P (-((t + n : ℕ) : ℤ)) (y + t) - sLevel P (-((t + n : ℕ) : ℤ)) (y + t + r + n)) =
      ∑ n ∈ (Finset.range (d - 2 + 1)).filter (fun n => g ∣ n), coeff n (f * S.û⁻¹) *
      (sLevel P (-((t + n : ℕ) : ℤ)) (y + t) - sLevel P (-((t + n : ℕ) : ℤ)) (y + t + r + n)) := by
    have hd1 : d - 1 = d - 2 + 1 := by omega
    rw [hd1]
    refine (Finset.sum_filter_of_ne fun n hn hne => ?_).symm
    by_contra hng
    exact hne (by
      rw [hGpf n (by simpa [Nat.lt_succ_iff] using hn) hng, zero_mul])
  rw [hfilt, sum_filter_dvd_reindex hg0] at h
  exact h

section Descent

variable {F : Type*} [Field F] [CharZero F]

/-- **Descending induction on the top reach, and the zero mode of every other character.**
Lists `Φ_s` of period `N` that vanish for `s ≥ S₀` and satisfy
`∑_κ G_κ (Φ_{s+κ}(z) - Φ_{s+κ}(z + ρ + κ)) = 0` for every `s`, `z` (`G_0 ≠ 0`) are invariant
under the shift `ρ`. -/
theorem descent_invariant {N ρ K : ℕ} (hN : 0 < N) (Gc : ℕ → F) (hG0 : Gc 0 ≠ 0) (hK : 0 < K)
    (Φ : ℕ → ℕ → F) (hper : ∀ s z, Φ s (z + N) = Φ s z)
    (htop : ∃ S₀ : ℕ, ∀ s, S₀ ≤ s → ∀ z, Φ s z = 0)
    (heq : ∀ s z, ∑ κ ∈ Finset.range K, Gc κ * (Φ (s + κ) z - Φ (s + κ) (z + ρ + κ)) = 0) :
    ∀ s z, Φ s (z + ρ) = Φ s z := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : F) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) N
  set φ := algebraMap F (AlgebraicClosure F) with hφ
  have hφinj : Function.Injective φ := (algebraMap F (AlgebraicClosure F)).injective
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  obtain ⟨S₀, hS₀⟩ := htop
  intro s z
  -- every transform is invariant
  have hmodes : ∀ a < N, (1 - ((ζ ^ a)⁻¹) ^ ρ) *
      ∑ y ∈ range N, (ζ ^ a) ^ y * φ (Φ s y) = 0 := by
    intro a ha
    set x := ζ ^ a with hx
    have hxn : x ^ N = 1 := by
      rw [hx, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hx0 : x ≠ 0 := pow_ne_zero _ hζ0
    set T : ℕ → AlgebraicClosure F := fun s' => ∑ y ∈ range N, x ^ y * φ (Φ s' y) with hT
    -- the shifted transforms
    have hshift : ∀ s' c : ℕ, ∑ y ∈ range N, x ^ y * φ (Φ s' (y + c)) = (x⁻¹) ^ c * T s' := by
      intro s' c
      have h1 := sum_shift hxn (fun y => φ (Φ s' y)) (fun y => by beta_reduce; rw [hper]) c
      beta_reduce at h1
      rw [hT]
      simp only []
      rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
    have hmode : ∀ s', ∑ κ ∈ range K, φ (Gc κ) * (1 - (x⁻¹) ^ (ρ + κ)) * T (s' + κ) = 0 := by
      intro s'
      have h1 : ∀ y, ∑ κ ∈ range K, φ (Gc κ) *
          (φ (Φ (s' + κ) y) - φ (Φ (s' + κ) (y + ρ + κ))) = 0 := fun y => by
        have := congrArg φ (heq s' y)
        simpa [map_sum, map_mul, map_sub] using this
      have h2 : ∑ y ∈ range N, x ^ y * ∑ κ ∈ range K, φ (Gc κ) *
          (φ (Φ (s' + κ) y) - φ (Φ (s' + κ) (y + ρ + κ))) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [h1 y, mul_zero]
      rw [← h2]
      have hterm : ∀ κ ∈ range K, φ (Gc κ) * (1 - (x⁻¹) ^ (ρ + κ)) * T (s' + κ) =
          ∑ y ∈ range N, x ^ y * (φ (Gc κ) *
            (φ (Φ (s' + κ) y) - φ (Φ (s' + κ) (y + ρ + κ)))) := by
        intro κ _
        have e : ∑ y ∈ range N, x ^ y * (φ (Gc κ) *
            (φ (Φ (s' + κ) y) - φ (Φ (s' + κ) (y + ρ + κ)))) =
            φ (Gc κ) * (T (s' + κ) - ∑ y ∈ range N, x ^ y * φ (Φ (s' + κ) (y + (ρ + κ)))) := by
          rw [hT]
          simp only []
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [add_assoc]; ring
        rw [e, hshift]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    by_cases hρ : ((x⁻¹) ^ ρ) = 1
    · rw [hρ, sub_self, zero_mul]
    -- the transforms vanish by descending induction
    have hdesc : ∀ n s', S₀ ≤ s' + n → T s' = 0 := by
      intro n
      induction n with
      | zero =>
        intro s' h
        rw [hT]
        simp only []
        exact Finset.sum_eq_zero fun y _ => by rw [hS₀ s' (by omega) y, map_zero, mul_zero]
      | succ n ih =>
        intro s' h
        have hm := hmode s'
        rw [Finset.sum_eq_single 0] at hm
        · simp only [add_zero] at hm
          have hφG : φ (Gc 0) ≠ 0 := fun h0 => hG0 (hφinj (by rw [h0, map_zero]))
          have hne : (1 - (x⁻¹) ^ ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
          have := mul_eq_zero.1 hm
          rcases this with h1 | h1
          · exact absurd h1 (mul_ne_zero hφG hne)
          · exact h1
        · intro κ hκ hκ0
          rw [ih (s' + κ) (by omega), mul_zero]
        · intro hK'
          exact absurd (Finset.mem_range.2 hK) hK'
    show (1 - (x⁻¹) ^ ρ) * T s = 0
    rw [hdesc S₀ s (by omega), mul_zero]
  have hz := fourier_zero hN hζ (fun y => φ (Φ s y) - φ (Φ s (y + ρ)))
    (fun y => by beta_reduce; rw [hper, show y + N + ρ = (y + ρ) + N by ring, hper])
    (fun a ha => by
      have hm := hmodes a ha
      have hxn : (ζ ^ a) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hx0 : ζ ^ a ≠ 0 := pow_ne_zero _ hζ0
      have h1 := sum_shift hxn (fun y => φ (Φ s y)) (fun y => by beta_reduce; rw [hper]) ρ
      beta_reduce at h1
      have hS' : ∑ y ∈ range N, (ζ ^ a) ^ y * φ (Φ s (y + ρ)) =
          ((ζ ^ a)⁻¹) ^ ρ * ∑ y ∈ range N, (ζ ^ a) ^ y * φ (Φ s y) := by
        rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hS']
      linear_combination hm) z
  have : φ (Φ s z - Φ s (z + ρ)) = 0 := by simpa [map_sub] using hz
  exact (sub_eq_zero.1 ((map_eq_zero_iff φ hφinj).1 this)).symm

end Descent

/-- **Each residue class of lists is invariant under the shift `r`.** The lists
`Φ_s(z) = P_{-(t₀ + g s)}(t₀ + σ + g z)` (`0 < σ < g`) are invariant under `z ↦ z + r / g`. -/
theorem phi_invariant (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {N ρ : ℕ} (hN : d = g * N) (hρ : r = g * ρ)
    (t₀ σ : ℕ) (hσ0 : 0 < σ) (hσg : σ < g) (s z : ℕ) :
    sLevel (cycProj S.L jtSeries S.û) (-((t₀ + g * s : ℕ) : ℤ)) (t₀ + σ + g * (z + ρ)) =
      sLevel (cycProj S.L jtSeries S.û) (-((t₀ + g * s : ℕ) : ℤ)) (t₀ + σ + g * z) := by
  set P := cycProj S.L jtSeries S.û with hP
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN; omega
    · exact h
  have hd2 : 2 ≤ d := by
    have : g ≤ d := Nat.le_of_dvd hd hgd
    omega
  have hprivσ : ∀ a : ℤ, ¬ (g : ℤ) ∣ ((σ : ℤ) + g * a) := by
    intro a h
    have h1 : (g : ℤ) ∣ (σ : ℤ) := by
      have := (dvd_add_left (⟨a, rfl⟩ : (g : ℤ) ∣ g * a)).1 h
      exact this
    have h2 : g ∣ σ := Int.natCast_dvd_natCast.1 h1
    exact absurd (Nat.le_of_dvd hσ0 h2) (by omega)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → LambdaField, ∀ s z,
      Φ s z = sLevel P (-((t₀ + g * s : ℕ) : ℤ)) (t₀ + σ + g * z) := ⟨_, fun _ _ => rfl⟩
  have hprivΦ : ∀ s z : ℕ, ¬ (g : ℤ) ∣ (((t₀ + σ + g * z : ℕ) : ℤ) + -((t₀ + g * s : ℕ) : ℤ)) := by
    intro s z
    have e : (((t₀ + σ + g * z : ℕ) : ℤ) + -((t₀ + g * s : ℕ) : ℤ)) =
        (σ : ℤ) + g * ((z : ℤ) - s) := by push_cast; ring
    rw [e]
    exact hprivσ _
  have hper : ∀ s z, Φ s (z + N) = Φ s z := by
    intro s z
    rw [hΦ, hΦ, show t₀ + σ + g * (z + N) = (t₀ + σ + g * z) + d by rw [hN]; ring]
    exact hJ _ _ (by omega) (hprivΦ s z)
  have htop : ∃ S₀ : ℕ, ∀ s, S₀ ≤ s → ∀ z, Φ s z = 0 := by
    refine ⟨d, fun s hs z => ?_⟩
    rw [hΦ]
    have : s ≤ g * s := Nat.le_mul_of_pos_left s hg0
    refine priv_reach_zero hgd hd hJ (by push_cast; omega) (by push_cast; omega) _ (hprivΦ s z)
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
    have hdir : ∀ z', z' + 1 < N → Ψ (s0 + z') = 0 := by
      intro z' hz'
      have hy : ¬ g ∣ σ + g * z' := fun h => by
        have : g ∣ σ := (Nat.dvd_add_left (dvd_mul_right g z')).1 h
        exact absurd (Nat.le_of_dvd hσ0 this) (by omega)
      have hyd : σ + g * z' + 2 ≤ d := by
        have : g * (z' + 1) ≤ g * (N - 1) := Nat.mul_le_mul_left g (by omega)
        have h2 : g * (N - 1) + g = g * N := by
          rw [← Nat.mul_succ]; congr 1; omega
        nlinarith
      have hsc := scan_levels hp S hd hgd hdp hrp hgr hJ f hXA hHB hGpf (t₀ + g * s0) hy hyd
      simp only [hΨ]
      refine Eq.trans (Finset.sum_congr rfl fun κ _ => ?_) hsc
      rw [hΦ, hΦ]
      have e1 : t₀ + g * s0 + g * κ = t₀ + g * (s0 + κ) := by ring
      have e2 : σ + g * z' + (t₀ + g * s0) = t₀ + σ + g * (s0 + z') := by ring
      have e3 : t₀ + σ + g * (s0 + z') + r + g * κ = t₀ + σ + g * (s0 + z' + ρ + κ) := by
        rw [hρ]; ring
      rw [e1, e2, e3]
    have hshift : ∀ (D : ℕ → LambdaField), (∀ y, D (y + N) = D y) → ∀ c,
        ∑ y ∈ Finset.range N, D (y + c) = ∑ y ∈ Finset.range N, D y := by
      intro D hD c
      have := sum_shift (x := (1 : LambdaField)) (n := N) (by simp) D hD c
      simpa using this
    have hsum0 : ∑ z ∈ Finset.range N, Ψ z = 0 := by
      simp only [hΨ]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun κ _ => ?_
      have h := hshift (Φ (s0 + κ)) (hper _) (ρ + κ)
      have h' : ∑ y ∈ Finset.range N, Φ (s0 + κ) (y + ρ + κ) =
          ∑ y ∈ Finset.range N, Φ (s0 + κ) y := by
        rw [← h]
        exact Finset.sum_congr rfl fun y _ => by rw [add_assoc]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h', sub_self, mul_zero]
    have hlast : Ψ (s0 + (N - 1)) = 0 := by
      have h1 := hshift Ψ hΨper s0
      have h2 : ∑ z' ∈ Finset.range N, Ψ (z' + s0) = 0 := by rw [h1]; exact hsum0
      rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ] at h2
      rw [Finset.sum_eq_zero (fun z' hz' => by
        rw [add_comm]; exact hdir z' (by have := Finset.mem_range.1 hz'; omega)), zero_add] at h2
      rw [add_comm]
      exact h2
    have hall : ∀ z', z' < N → Ψ (s0 + z') = 0 := by
      intro z' hz'
      by_cases h : z' + 1 < N
      · exact hdir z' h
      · have : z' = N - 1 := by omega
        rw [this]; exact hlast
    intro z
    show Ψ z = 0
    have hNs : s0 ≤ N * s0 := Nat.le_mul_of_pos_left s0 hN0
    have hw : z + N * s0 = s0 + ((z + N * s0 - s0) % N) + N * ((z + N * s0 - s0) / N) := by
      have := Nat.mod_add_div (z + N * s0 - s0) N
      omega
    rw [← hΨq z s0, hw, hΨq, hall _ (Nat.mod_lt _ hN0)]
  have hG0' : (fun κ => coeff (g * κ) (f * S.û⁻¹)) 0 ≠ 0 := by simpa using hG0
  have key := descent_invariant (ρ := ρ) hN0 (fun κ => coeff (g * κ) (f * S.û⁻¹)) hG0'
    (Nat.succ_pos _) Φ hper htop heq s z
  rw [hΦ, hΦ] at key
  exact key

theorem joint_iter {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g d : ℕ} {n : ℤ} (hgd : g ∣ d)
    (hJ : PrivJoint g d M n) {v : ℤ} (hv : v ≤ n) {i : ℕ} (hpriv : ¬ (g : ℤ) ∣ ((i : ℤ) + v))
    (q : ℕ) : sLevel M v (i + d * q) = sLevel M v i := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hp' : ¬ (g : ℤ) ∣ (((i + d * q : ℕ) : ℤ) + v) := by
      have : ((i + d * q : ℕ) : ℤ) + v = ((i : ℤ) + v) + d * q := by push_cast; ring
      rw [this]
      intro h
      apply hpriv
      exact (dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hgd) _)).1 h
    rw [show i + d * (q + 1) = (i + d * q) + d by ring, hJ v _ hv hp', ih]

/-- **The case `e(0) = d` of the closing proof** (`prop:private-period`): with a rise `0 < r < d`
and its solution `z^r f`, the least joint period of the levels `v ≤ 0` is not `d`. -/
theorem eN_zero_ne (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) (hg2 : 2 ≤ g) (hr0 : 0 < r) (hrd : r < d) :
    eN g (cycProj S.L jtSeries S.û) 0 ≠ d := by
  intro heq
  set P := cycProj S.L jtSeries S.û with hP
  have hg0 : 0 < g := by omega
  obtain ⟨N, hN⟩ := hgd
  obtain ⟨ρ, hρ⟩ := hgr
  have hd2 : 2 ≤ d := le_trans hg2 (Nat.le_of_dvd hd ⟨N, hN⟩)
  have hJr : PrivJoint g r P ((0 : ℕ) : ℤ) := by
    intro v i hv hpriv
    have hv0 : v ≤ 0 := by simpa using hv
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, v = -(t : ℤ) := ⟨(-v).toNat, by omega⟩
    -- move the input up by a multiple of `d`
    have hpriv_r : ¬ (g : ℤ) ∣ (((i + r : ℕ) : ℤ) + -(t : ℤ)) := by
      intro h
      apply hpriv
      have e : (((i + r : ℕ) : ℤ) + -(t : ℤ)) = ((i : ℤ) + -(t : ℤ)) + g * ρ := by
        push_cast; rw [hρ]; push_cast; ring
      rw [e] at h
      exact (dvd_add_left (⟨ρ, rfl⟩ : (g : ℤ) ∣ g * ρ)).1 h
    have h1 := joint_iter (⟨N, hN⟩ : g ∣ d) hJ (v := -(t : ℤ)) (by omega) hpriv t
    have h2 := joint_iter (⟨N, hN⟩ : g ∣ d) hJ (v := -(t : ℤ)) (by omega) hpriv_r t
    rw [show i + r + d * t = (i + d * t) + r by ring] at h2
    rw [← h1, ← h2]
    -- now `i' = i + d t ≥ t`
    set i' := i + d * t with hi'
    have hti : t ≤ i' := by
      have : t ≤ d * t := Nat.le_mul_of_pos_left t hd
      omega
    obtain ⟨σ, z0, hσg, hi''⟩ : ∃ σ z0 : ℕ, σ < g ∧ i' = t + σ + g * z0 :=
      ⟨(i' - t) % g, (i' - t) / g, Nat.mod_lt _ hg0, by
        have := Nat.mod_add_div (i' - t) g
        omega⟩
    have hσ0 : 0 < σ := by
      rcases Nat.eq_zero_or_pos σ with h | h
      · exfalso
        apply hpriv
        have e : ((i : ℤ) + -(t : ℤ)) = ((i' : ℤ) - t) - d * t := by
          rw [hi']; push_cast; ring
        rw [e, hi'', h]
        rw [hN]
        push_cast
        exact ⟨z0 - N * t, by ring⟩
      · exact h
    obtain ⟨t₀, s, hts⟩ : ∃ t₀ s : ℕ, t = t₀ + g * s := ⟨t % g, t / g, by
      have := Nat.mod_add_div t g; omega⟩
    have key := phi_invariant hp S hd ⟨N, hN⟩ hdp hrp ⟨ρ, hρ⟩ hJ f hXA hHB hGpf hG0 hN hρ t₀ σ hσ0 hσg
      s (z0 + s)
    rw [← hts] at key
    rw [hi'', show t + σ + g * z0 + r = t₀ + σ + g * (z0 + s + ρ) by rw [hts, hρ]; ring,
      show t + σ + g * z0 = t₀ + σ + g * (z0 + s) by rw [hts]; ring]
    exact key
  have hne : ∃ c, IsJoint g P ((0 : ℕ) : ℤ) c := ⟨d, hd, ⟨N, hN⟩, privJoint_mono (by omega) hJ⟩
  have hdvd := eLev_dvd hne (show IsJoint g P ((0 : ℕ) : ℤ) r from ⟨hr0, ⟨ρ, hρ⟩, hJr⟩)
  have : eLev g P ((0 : ℕ) : ℤ) = d := heq
  rw [this] at hdvd
  exact absurd (Nat.le_of_dvd hr0 hdvd) (by omega)

end SkewRestorationClock.Domino
