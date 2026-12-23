/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Identification.lean (neutral strip)
import SkewRestorationClock.Domino.CyclicMotion
import SkewRestorationClock.Domino.PeriodMotion
import SkewRestorationClock.Domino.AdjointPhase
import SkewRestorationClock.Domino.StripData
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The finite strip signal is the cyclic signal modulo `t^2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, "Their first `2p` positions are the signals of the original domino").

`signal_unique`: over a commutative ring, a vector supported on `C ∪ {s}` (`s ∉ C`) whose image
under `M` vanishes on the prohibited seats `I` is the multiple `u_s (e_s - L M e_s)` of the
normalized signal, for `L` a padded inverse of `M` for `(C, I)`.

`finite_signal_eq_cycSig`: a finite prefix `u_0, …, u_{2p-1}` supported on the positions of the
allowed phases `C` (two levels) and the seat `s`, with `𝓗 u` vanishing on the positions
`j p + i`, `i ∈ I`, `j < 2`, has `u_k = a · (cycSig L 𝓗 s)_k` for `k < 2p`, with `a = u_s`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

section Unique

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem mulVec_eq_zero_of_vanish {L : Matrix n n R} {C I : Finset n} {M : Matrix n n R}
    (hL : IsPaddedInverse M L C I) {w : n → R} (hw : ∀ i ∈ I, w i = 0) : L *ᵥ w = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [hw i hi, mul_zero]
  · rw [hL.col_eq_zero c i hi, zero_mul]

/-- **A signal supported on `C ∪ {s}` with `M u` zero on `I` is a multiple of `e_s - L M e_s`.** -/
theorem signal_unique {M L : Matrix n n R} {C I : Finset n} (hL : IsPaddedInverse M L C I)
    {s : n} (hs : s ∉ C) {u : n → R} (hsupp : ∀ i, i ∉ C → i ≠ s → u i = 0)
    (hvan : ∀ i ∈ I, (M *ᵥ u) i = 0) :
    u = u s • (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1)) := by
  set e : n → R := Pi.single s 1 with he
  set v : n → R := u - u s • e with hv
  have hvC : ∀ c ∉ C, v c = 0 := by
    intro c hc
    by_cases h : c = s
    · subst h; simp [hv, he]
    · simp [hv, he, hsupp c hc h, Pi.single_apply, h]
  have h1 := mulVec_eq_of_supp hL hvC
  have h2 : L *ᵥ (M *ᵥ v) = -(u s • (L *ᵥ (M *ᵥ e))) := by
    have : M *ᵥ v = M *ᵥ u - u s • (M *ᵥ e) := by
      rw [hv, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_eq_zero_of_vanish hL hvan, zero_sub]
  rw [h1] at h2
  have h3 : u = v + u s • e := by rw [hv]; abel
  calc u = v + u s • e := h3
    _ = -(u s • (L *ᵥ (M *ᵥ e))) + u s • e := by rw [h2]
    _ = u s • (e - L *ᵥ (M *ᵥ e)) := by rw [smul_sub]; abel

end Unique

section Finite

variable {K : Type*} [Field K] {p : ℕ}

/-- The polynomial `Σ_{k < 2p} u_k X^k` of a finite prefix. -/
noncomputable def prefixSeries (p : ℕ) (uf : ℕ → K) : K⟦X⟧ :=
  ∑ k ∈ Finset.range (2 * p), C (uf k) * X ^ k

theorem coeff_prefixSeries (uf : ℕ → K) (k : ℕ) :
    coeff k (prefixSeries p uf) = if k < 2 * p then uf k else 0 := by
  unfold prefixSeries
  simp only [map_sum, coeff_C_mul, coeff_X_pow]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- Two series agree modulo `t²` (in the quotient `K⟦t⟧/(t²)`) iff their coefficients below `2`
agree. -/
theorem quotient_eq_iff {f g : K⟦X⟧} :
    Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ 2}) f =
      Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ 2}) g ↔ ∀ n, n < 2 → coeff n f = coeff n g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h n hn; have := h n hn; rw [map_sub, sub_eq_zero] at this; exact this
  · intro h n hn; rw [map_sub, h n hn, sub_self]

/-- **The finite strip signal is the cyclic signal modulo `t²`.** -/
theorem finite_signal_eq_cycSig (hp : 0 < p) {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C' I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C' I) {s : Fin p}
    (hs : s ∉ C') (uf : ℕ → K) {a : K}
    (hsupp : ∀ k, k < 2 * p → uf k ≠ 0 → (∃ c ∈ C', (c : ℕ) = k % p) ∨ k = s)
    (ha : uf s = a)
    (hvan : ∀ i ∈ I, ∀ j, j < 2 → coeff (j * p + i) (H * prefixSeries p uf) = 0) :
    ∀ k, k < 2 * p → uf k = a * coeff k (cycSig L H s) := by
  set U := prefixSeries p uf with hU
  set π := Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ 2}) with hπ
  have hphase : ∀ i j : ℕ, i < p → coeff j (phase p U i) =
      if j * p + i < 2 * p then uf (j * p + i) else 0 := by
    intro i j hi; rw [coeff_phase, hU, coeff_prefixSeries]
  -- support
  have hsupp' : ∀ i, i ∉ C' → i ≠ s → π (phase p U i) = 0 := by
    intro i hi his
    have : phase p U i = 0 := by
      ext j
      rw [hphase i j i.2, map_zero]
      split_ifs with h
      · by_contra hne
        rcases hsupp _ h hne with ⟨c, hc, hcm⟩ | hk
        · have : (c : ℕ) = i := by
            rw [hcm]; have := i.2; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt this]
          exact hi (Fin.ext this ▸ hc)
        · have := s.2; have := i.2
          apply his; apply Fin.ext
          have hj : j = 0 := by
            by_contra hj
            have : p ≤ j * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hj)
            omega
          subst hj; omega
      · rfl
    rw [this, map_zero]
  -- the phase of `s`
  have hsU : phase p U s = C a := by
    ext j
    rw [hphase s j s.2, coeff_C]
    by_cases hj : j = 0
    · subst hj
      have := s.2
      simp [ha, show (s : ℕ) < 2 * p by omega]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
      split_ifs with h
      · by_contra hne
        rcases hsupp _ h hne with ⟨c, hc, hcm⟩ | hk
        · have : (c : ℕ) = s := by
            rw [hcm]; have := s.2; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt this]
          exact hs (Fin.ext this ▸ hc)
        · have := s.2
          have : p ≤ j * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hj)
          omega
      · rfl
  -- vanishing
  have hvan' : ∀ i ∈ I, ((phaseMat p H).map π *ᵥ fun i => π (phase p U i)) i = 0 := by
    intro i hi
    have h1 : (((phaseMat p H).map π) *ᵥ fun i => π (phase p U i)) i =
        π ((phaseMat p H *ᵥ phaseVec p U) i) := by
      simp [Matrix.mulVec, dotProduct, map_sum, phaseVec]
    rw [h1]
    have h2 : (phaseMat p H *ᵥ phaseVec p U) i = phase p (H * U) i := by
      rw [← phaseVec_mul]; rfl
    rw [h2, ← map_zero π, quotient_eq_iff]
    intro j hj
    rw [coeff_phase, hvan i hi j hj, map_zero]
  have hL2 := isPaddedInverse_map π hL
  have key := signal_unique hL2 hs (u := fun i => π (phase p U i)) hsupp' hvan'
  have hmap : ∀ (A : Matrix (Fin p) (Fin p) K⟦X⟧) (w : Fin p → K⟦X⟧) (i : Fin p),
      π ((A *ᵥ w) i) = (A.map π *ᵥ fun j => π (w j)) i := by
    intro A w i
    simp [Matrix.mulVec, dotProduct, map_sum]
  have he : (fun j => π (phaseVec p (X ^ (s : ℕ) : K⟦X⟧) j)) = Pi.single s 1 := by
    funext j
    simp only [phaseVec, phase_X_pow]
    by_cases h : j = s
    · subst h; simp
    · simp [h, Pi.single_apply]
  have hcyc : ∀ i : Fin p, π (phase p (cycSig L H s) i) =
      ((Pi.single s 1 : Fin p → K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ 2}) -
        (L.map π) *ᵥ ((phaseMat p H).map π *ᵥ Pi.single s 1)) i := by
    intro i
    have h1 := congrFun (phaseVec_cycSig L H s) i
    have h2 := congrArg π h1
    simp only [phaseVec, Pi.sub_apply, map_sub] at h2 ⊢
    have hv : (fun j => π ((phaseMat p H *ᵥ phaseVec p (X ^ (s : ℕ) : K⟦X⟧)) j)) =
        (phaseMat p H).map π *ᵥ Pi.single s 1 := by
      funext j; rw [hmap, he]
    have hi' : π (phase p (X ^ (s : ℕ) : K⟦X⟧) i) =
        (Pi.single s 1 : Fin p → K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ 2}) i := by
      have := congrFun he i
      simpa [phaseVec] using this
    rw [h2, hmap, hv, hi']
  intro k hk
  set i : Fin p := ⟨k % p, Nat.mod_lt _ hp⟩ with hi
  have hk' : k / p * p + (i : ℕ) = k := by
    simp only [hi]; rw [mul_comm]; exact Nat.div_add_mod k p
  have hj : k / p < 2 := by
    by_contra h; have : 2 * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega); omega
  have h3 := congrFun key i
  simp only [Pi.smul_apply, smul_eq_mul, hsU, hcyc] at h3
  have h4 : π (phase p U i) = π (C a * phase p (cycSig L H s) i) := by
    rw [h3, map_mul]
    simp only [hcyc]
  rw [quotient_eq_iff] at h4
  have h5 := h4 (k / p) hj
  rw [coeff_C_mul, coeff_phase, coeff_phase, hk', hU, coeff_prefixSeries, if_pos hk] at h5
  exact h5

/-- Congruence of power series through degree `N - 1` is multiplicative. -/
theorem coeff_mul_congr_lt {f f' g g' : K⟦X⟧} {N : ℕ}
    (hf : ∀ n, n < N → coeff n f = coeff n f') (hg : ∀ n, n < N → coeff n g = coeff n g') :
    ∀ n, n < N → coeff n (f * g) = coeff n (f' * g') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

/-- **`hW` for the cyclic strips from the finite one.**  If the four finite signals agree with the
cyclic ones `a_k û_k` through degree `2p - 1`, and `H U₁ U₂ ≡ H U₃ U₄` through degree `2p - 1`
(finite paired product of the original dominoes), then the same holds for the cyclic signals. -/
theorem hW_cyc_of_finite {H U₁ U₂ U₃ U₄ V₁ V₂ V₃ V₄ : K⟦X⟧}
    (h₁ : ∀ n, n < 2 * p → coeff n U₁ = coeff n V₁) (h₂ : ∀ n, n < 2 * p → coeff n U₂ = coeff n V₂)
    (h₃ : ∀ n, n < 2 * p → coeff n U₃ = coeff n V₃) (h₄ : ∀ n, n < 2 * p → coeff n U₄ = coeff n V₄)
    (hW : ∀ n, n < 2 * p → coeff n (H * (U₁ * U₂)) = coeff n (H * (U₃ * U₄))) :
    ∀ n, n < 2 * p → coeff n (H * (V₁ * V₂)) = coeff n (H * (V₃ * V₄)) := by
  intro n hn
  have hH : ∀ n, n < 2 * p → coeff n H = coeff n H := fun _ _ => rfl
  have e12 := coeff_mul_congr_lt h₁ h₂
  have e34 := coeff_mul_congr_lt h₃ h₄
  have l := coeff_mul_congr_lt hH e12 n hn
  have r := coeff_mul_congr_lt hH e34 n hn
  rw [← l, ← r]
  exact hW n hn

/-- **The finite strip signal `U = 1 - L_fin 𝓗` is the cyclic signal modulo `t²`.**  For a finite
padded inverse of `M_𝓗[I_fin, C_fin]` with `0 ∉ C_fin` whose selected columns below `2p` lie in the
positions of the allowed phases `C` or at the seat `s`, and whose rows contain the positions
`j p + i`, `i ∈ I`, `j < 2`: `U_k = U_s · (cycSig L 𝓗 s)_k` for `k < 2p`. -/
theorem finite_unitU_eq_cycSig (hp : 0 < p) {m : ℕ} (hm : 2 * p ≤ m + 1) {H : K⟦X⟧}
    {Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {Cf If : Finset (Fin (m + 1))}
    (hLf : IsPaddedInverse (mulMat m H) Lf Cf If) (h0 : (0 : Fin (m + 1)) ∉ Cf)
    {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C' I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p H) L C' I) {s : Fin p} (hs : s ∉ C')
    (hCf : ∀ k : Fin (m + 1), (k : ℕ) < 2 * p → k ∈ Cf →
      (∃ c ∈ C', (c : ℕ) = k % p) ∨ (k : ℕ) = s)
    (hzero : (∃ c ∈ C', (c : ℕ) = 0) ∨ (0 : ℕ) = s)
    (hIf : ∀ i ∈ I, ∀ j, j < 2 → ∃ k ∈ If, (k : ℕ) = j * p + i) :
    ∀ k, k < 2 * p → coeff k (unitU m Lf H) =
      coeff s (unitU m Lf H) * coeff k (cycSig L H s) := by
  have hS := isStripSignal_smul_unitU hLf h0 (a := 1) one_ne_zero
  simp only [map_one, one_mul] at hS
  refine finite_signal_eq_cycSig hp hL hs (fun k => coeff k (unitU m Lf H)) ?_ rfl ?_
  · intro k hk hne
    by_cases hk0 : k = 0
    · subst hk0; simpa using hzero
    · have hkm : k < m + 1 := by omega
      by_cases hkC : (⟨k, hkm⟩ : Fin (m + 1)) ∈ Cf
      · exact hCf ⟨k, hkm⟩ hk hkC
      · exact absurd (hS.supp ⟨k, hkm⟩ (fun h => hk0 (by simpa using congrArg Fin.val h)) hkC) hne
  · intro i hi j hj
    have hcongr : ∀ n, n < 2 * p → coeff n (prefixSeries p (fun k => coeff k (unitU m Lf H))) =
        coeff n (unitU m Lf H) := fun n hn => by rw [coeff_prefixSeries, if_pos hn]
    have hprod := coeff_mul_congr_lt (f := H) (f' := H) (g := prefixSeries p _)
      (g' := unitU m Lf H) (N := 2 * p) (fun _ _ => rfl) hcongr
    obtain ⟨k, hk, hkv⟩ := hIf i hi j hj
    rw [hprod _ (by have := i.2; have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
                    rw [Nat.succ_mul] at this; omega), ← hkv]
    exact hS.vanish k hk

end Finite

end SkewRestorationClock.Domino
