/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleCoarseCount
import SkewRestorationBash.Exit.SingleTheta
import SkewRestorationBash.Exit.SingleFiltered

/-!
# The kernel coordinates as triangular affine polynomials

The physical raws are the variables `H_m = h_{(m+1) p + w}` of weight `m + 1`; every other raw is a
constant of the coefficient field.  The determinant of the repeated-row board is affine in the
top variable with constant coefficient `(-1)^N e^n a₋ a₊ 𝓜^{n-1}`, involves only smaller
variables otherwise, and has grid weight at most `n`.
-/

namespace SkewRestorationBash

namespace Gamma

open MvPolynomial

variable {K : Type*} [Field K] {J : ℕ}

theorem vars_det_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*} [DecidableEq σ]
    (M : Matrix ι ι (MvPolynomial σ K)) (S : Finset σ)
    (hM : ∀ i j, (M i j).vars ⊆ S) : M.det.vars ⊆ S := by
  classical
  rw [Matrix.det_apply]
  refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun π _ => ?_)
  have h1 : (Equiv.Perm.sign π • ∏ i, M (π i) i).vars ⊆ (∏ i, M (π i) i).vars := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · rw [h]; simp
    · rw [h]; simp
  refine h1.trans ((MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr
    fun i _ => hM _ _))

/-- The physical raws: `H_m = h_{(m+1) p + w}` is the variable `X m`, every other raw a constant. -/
noncomputable def rawPoly (p wN : ℕ) (b : ℤ → K) (J : ℕ) : ℤ → MvPolynomial (Fin J) K :=
  fun d => if h : ∃ m : Fin J, d = (((m : ℕ) + 1 : ℕ) : ℤ) * p + wN then X h.choose else C (b d)

theorem rawPoly_var {p wN : ℕ} (hp : 0 < p) (b : ℤ → K) (m : Fin J) :
    rawPoly p wN b J ((((m : ℕ) + 1 : ℕ) : ℤ) * p + wN) = X m := by
  have h : ∃ m' : Fin J, (((m : ℕ) + 1 : ℕ) : ℤ) * p + wN = (((m' : ℕ) + 1 : ℕ) : ℤ) * p + wN :=
    ⟨m, rfl⟩
  unfold rawPoly
  rw [dif_pos h]
  congr 1
  have hs := h.choose_spec
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have : (((m : ℕ) + 1 : ℕ) : ℤ) = (((h.choose : ℕ) + 1 : ℕ) : ℤ) := by
    have := mul_right_cancel₀ hp'.ne' (add_right_cancel hs)
    exact this
  exact (Fin.ext (by omega)).symm

theorem rawPoly_const {p wN : ℕ} (b : ℤ → K) (d : ℤ)
    (hd : ∀ m : Fin J, d ≠ (((m : ℕ) + 1 : ℕ) : ℤ) * p + wN) :
    rawPoly p wN b J d = C (b d) := by
  unfold rawPoly
  rw [dif_neg]
  rintro ⟨m, hm⟩
  exact hd m hm

theorem rawPoly_neg {p wN : ℕ} (b : ℤ → K) (hb : ∀ d < 0, b d = 0) (d : ℤ) (hd : d < 0) :
    rawPoly p wN b J d = 0 := by
  rw [rawPoly_const b d (fun m h => by
    have h1 : (0 : ℤ) ≤ (((m : ℕ) + 1 : ℕ) : ℤ) * p + wN := by positivity
    omega), hb d hd]
  simp

open PeriodBand Filtered in
/-- Entry weights of the raw polynomials (the entry at the top difference replaced by `0`). -/
theorem rawPoly_entry_weight {p wN : ℕ} (hp : 0 < p) (b : ℤ → K) (k : ℤ) (x y : ℕ) (hyx : y ≤ x) :
    WDeg.LE (gridWeight (J := J)) (entryWeight p wN x y)
      (Function.update (rawPoly p wN b J) k 0 ((x : ℤ) - y)) := by
  by_cases hk : (x : ℤ) - y = k
  · rw [hk, Function.update_self]
    exact WDeg.zero
  · rw [Function.update_of_ne hk]
    by_cases hd : ∃ m : Fin J, (x : ℤ) - y = (((m : ℕ) + 1 : ℕ) : ℤ) * p + wN
    · obtain ⟨m, hm⟩ := hd
      rw [hm, rawPoly_var hp]
      have hxy : x - y = ((m : ℕ) + 1) * p + wN := by
        have : ((x - y : ℕ) : ℤ) = (((m : ℕ) + 1) * p + wN : ℕ) := by
          push_cast
          rw [Nat.cast_sub hyx]
          push_cast at hm
          linarith
        exact_mod_cast this
      have hw : entryWeight p wN x y = (m : ℕ) + 1 := by
        unfold entryWeight
        have h1 : y ≤ x ∧ wN + p ≤ x - y ∧ (x - y - wN) % p = 0 := by
          refine ⟨hyx, ?_, ?_⟩
          · rw [hxy]
            have : p ≤ ((m : ℕ) + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos _)
            omega
          · rw [hxy, Nat.add_sub_cancel]
            exact Nat.mul_mod_left _ _
        rw [if_pos h1, hxy, Nat.add_sub_cancel, Nat.mul_div_cancel _ hp]
      rw [hw]
      exact WDeg.X m
    · push Not at hd
      rw [rawPoly_const b _ hd]
      exact WDeg.mono (Nat.zero_le _) (WDeg.C _)

open PeriodBand Filtered in
/-- The numerator of the kernel coordinate is affine in the top variable with a constant
coefficient, involves only smaller variables otherwise, and has grid weight at most `n' + 1`. -/
theorem numerator_triangular {p n' a t wN : ℕ} (hp : 0 < p) (hwp : wN < p) (hn : n' < J)
    (b : ℤ → K) (hb : ∀ d < 0, b d = 0)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : StrictMono Rr) (hRr0 : ∀ j, 0 ≤ Rr j) (hRrp : ∀ j, Rr j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) (hRtw : ∀ j, Rt j < wN)
    (hC₀ : StrictMono C₀) (hC₀pos : ∀ j, 0 < C₀ j) (hC₀p : ∀ j, C₀ j < p)
    (hCm : StrictMono Cm) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) (hCtp : ∀ j, Ct j < p) :
    ∃ c : K, ∃ q : MvPolynomial (Fin J) K,
      (rawMatrix (rawPoly p wN b J) (boardRows p n' a t (((n' + 1 : ℕ) : ℤ) * p + wN) Rr Rt)
        (boardCols p n' a t C₀ Cm Ct)).det = C c * X ⟨n', hn⟩ + q ∧
      (∀ m ∈ q.vars, m < (⟨n', hn⟩ : Fin J)) ∧ WDeg.LE gridWeight (n' + 1) q ∧
      c = (-1) ^ (a * (n' + 1) + t) *
        ((rawMatrix b Rr C₀).det * (rawMatrix b Rr Cm).det ^ n' * (rawMatrix b Rt Ct).det) := by
  classical
  set k : ℤ := ((n' + 1 : ℕ) : ℤ) * p + wN with hk
  set E : ℤ → MvPolynomial (Fin J) K := rawPoly p wN b J with hE
  have hkp : (p : ℤ) ≤ k := by
    have : (1 : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n'
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    simp only [hk]
    nlinarith [(by positivity : (0 : ℤ) ≤ wN)]
  have hEtop : E k = X ⟨n', hn⟩ := by
    have := rawPoly_var (J := J) (p := p) (wN := wN) hp b ⟨n', hn⟩
    simpa [hk, hE] using this
  have hupd : Function.update E k (X ⟨n', hn⟩) = E := by
    rw [← hEtop]; exact Function.update_eq_self k E
  have hneg : ∀ d < 0, E d = 0 := fun d hd => rawPoly_neg b hb d hd
  have hcoef := top_raw_coefficient_board (n' := n') E hneg hp (wN : ℤ) (by positivity)
    Rr C₀ Cm Rt Ct hRr hRr0 hRrp hRt hRt0 (fun j => by exact_mod_cast hRtw j) hC₀ hC₀pos hC₀p hCm
    hCm0 hCmp hCt hCt0 hCtp (X ⟨n', hn⟩)
  rw [hupd] at hcoef
  set E0 : ℤ → MvPolynomial (Fin J) K := Function.update E k 0 with hE0
  have hconst : ∀ {m : ℕ} (r c : Fin m → ℤ), (∀ i j, r i - c j < p) →
      rawMatrix E0 r c = (C : K →+* MvPolynomial (Fin J) K).mapMatrix (rawMatrix b r c) := by
    intro m r c hrc
    refine Matrix.ext fun i j => ?_
    have hd := hrc i j
    have hne : r i - c j ≠ k := by omega
    have hne2 : ∀ m' : Fin J, r i - c j ≠ (((m' : ℕ) + 1 : ℕ) : ℤ) * p + wN := by
      intro m' h
      have : (p : ℤ) ≤ (((m' : ℕ) + 1 : ℕ) : ℤ) * p := by
        have h1 : (1 : ℤ) ≤ (((m' : ℕ) + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos _
        have hp' : (0 : ℤ) < p := by exact_mod_cast hp
        nlinarith
      have : (0 : ℤ) ≤ wN := by positivity
      omega
    simp only [rawMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hE0,
      Function.update_of_ne hne, hE]
    exact rawPoly_const b _ hne2
  have hD0 : (rawMatrix E0 Rr C₀).det = C (rawMatrix b Rr C₀).det := by
    rw [hconst Rr C₀ (fun i j => by have := hRrp i; have := hC₀pos j; omega),
      ← RingHom.map_det]
  have hDm : (rawMatrix E0 Rr Cm).det = C (rawMatrix b Rr Cm).det := by
    rw [hconst Rr Cm (fun i j => by have := hRrp i; have := hCm0 j; omega), ← RingHom.map_det]
  have hDt : (rawMatrix E0 Rt Ct).det = C (rawMatrix b Rt Ct).det := by
    rw [hconst Rt Ct (fun i j => by
      have := hRtw i; have := hCt0 j; have : (wN : ℤ) < p := by exact_mod_cast hwp
      omega), ← RingHom.map_det]
  rw [hD0, hDm, hDt] at hcoef
  -- shape of the board
  have hrowmono := periodRows_strictMono_key (p := p) (n' := n') Rr Rt hRr hRr0 hRrp hRt hRt0
  have hcolmono := periodCols_strictMono_key (p := p) (n' := n') C₀ Cm Ct hC₀ hC₀p hCm hCm0
    hCmp hCt hCt0
  have htop := periodRows_lt_top (p := p) (n' := n') hp (wN : ℤ) (by positivity) Rr Rt hRrp
    (fun j => by exact_mod_cast hRtw j)
  have hpos := periodCols_pos (p := p) (n' := n') hp C₀ Cm Ct hC₀pos hCm0 hCt0
  have hr := boardRows_strictMono (p := p) (n' := n') k Rr Rt hrowmono htop
  have hc := boardCols_strictMono (p := p) (n' := n') C₀ Cm Ct hcolmono hpos
  have hrk : boardRows p n' a t k Rr Rt (Fin.last _) = k := by simp [boardRows]
  have hc0 : boardCols p n' a t C₀ Cm Ct 0 = 0 := by simp [boardCols]
  have hrle : ∀ i, boardRows p n' a t k Rr Rt i ≤ k := fun i => by
    have := hr.monotone (Fin.le_last i)
    rwa [hrk] at this
  have hcge : ∀ j, 0 ≤ boardCols p n' a t C₀ Cm Ct j := fun j => by
    have := hc.monotone (Fin.zero_le j)
    rwa [hc0] at this
  refine ⟨(-1) ^ (a * (n' + 1) + t) *
    ((rawMatrix b Rr C₀).det * (rawMatrix b Rr Cm).det ^ n' * (rawMatrix b Rt Ct).det),
    (rawMatrix E0 (boardRows p n' a t k Rr Rt) (boardCols p n' a t C₀ Cm Ct)).det, ?_, ?_, ?_, rfl⟩
  · rw [hcoef]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  · intro m hm
    have hsub : (rawMatrix E0 (boardRows p n' a t k Rr Rt) (boardCols p n' a t C₀ Cm Ct)).det.vars
        ⊆ Finset.univ.filter (fun m : Fin J => m < ⟨n', hn⟩) := by
      refine vars_det_subset _ _ (fun i j => ?_)
      simp only [rawMatrix, Matrix.of_apply]
      by_cases hkd : boardRows p n' a t k Rr Rt i - boardCols p n' a t C₀ Cm Ct j = k
      · rw [hE0, hkd, Function.update_self]
        simp
      · rw [hE0, Function.update_of_ne hkd]
        by_cases hd : ∃ m' : Fin J, boardRows p n' a t k Rr Rt i - boardCols p n' a t C₀ Cm Ct j =
            (((m' : ℕ) + 1 : ℕ) : ℤ) * p + wN
        · obtain ⟨m', hm'⟩ := hd
          rw [hm', hE, rawPoly_var hp, vars_X]
          intro x hx
          rw [Finset.mem_singleton] at hx
          subst hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hrle i
          have h2 := hcge j
          have hlt : (((x : ℕ) + 1 : ℕ) : ℤ) * p + wN < ((n' + 1 : ℕ) : ℤ) * p + wN := by
            rw [← hm']
            omega
          have hp' : (0 : ℤ) < p := by exact_mod_cast hp
          have : (((x : ℕ) + 1 : ℕ) : ℤ) < ((n' + 1 : ℕ) : ℤ) := by
            by_contra hcon
            push Not at hcon
            have := mul_le_mul_of_nonneg_right hcon hp'.le
            omega
          show (x : ℕ) < n'
          have : (x : ℕ) + 1 < n' + 1 := by exact_mod_cast this
          omega
        · push Not at hd
          rw [hE, rawPoly_const b _ hd, vars_C]
          exact Finset.empty_subset _
    have := hsub hm
    simpa using this
  · have := repeated_board_weight_le (w' := gridWeight (J := J)) (p := p) (n' := n') (a := a)
      (t := t) (wN := wN) hp hwp Rr C₀ Cm Rt Ct (fun j => ⟨hRr0 j, hRrp j⟩)
      (fun j => ⟨hC₀pos j, hC₀p j⟩) (fun j => ⟨hCm0 j, hCmp j⟩)
      (fun j => ⟨hRt0 j, lt_trans (hRtw j) (by exact_mod_cast hwp)⟩)
      (fun j => ⟨hCt0 j, hCtp j⟩) E0
      (fun d hd => by
        rw [hE0, Function.update_of_ne (by omega)]
        exact hneg d hd)
      (fun x y hyx => by
        rw [hE0]
        exact rawPoly_entry_weight hp b k x y hyx)
    exact this

open PeriodBand Filtered in
/-- Each raw `H_i` is a polynomial of grid weight at most `i + 1` in the kernel coordinates
`Γ_i = den_i · s_{E_{i+1}}`, from the repeated-row boards alone: the coefficient `θ_i` of the top
variable is a nonzero constant by the block determinants. -/
theorem gamma_filtered_inverse {p a t wN : ℕ} (hp : 0 < p) (hwp : wN < p)
    (b : ℤ → K) (hb : ∀ d < 0, b d = 0)
    (Rr C₀ Cm : Fin a → ℤ) (Rt Ct : Fin t → ℤ)
    (hRr : StrictMono Rr) (hRr0 : ∀ j, 0 ≤ Rr j) (hRrp : ∀ j, Rr j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) (hRtw : ∀ j, Rt j < wN)
    (hC₀ : StrictMono C₀) (hC₀pos : ∀ j, 0 < C₀ j) (hC₀p : ∀ j, C₀ j < p)
    (hCm : StrictMono Cm) (hCm0 : ∀ j, 0 ≤ Cm j) (hCmp : ∀ j, Cm j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) (hCtp : ∀ j, Ct j < p)
    (den : Fin J → K) (hden : ∀ i, den i ≠ 0)
    (hcne : ∀ i : Fin J, ((-1) ^ (a * ((i : ℕ) + 1) + t) *
      ((rawMatrix b Rr C₀).det * (rawMatrix b Rr Cm).det ^ (i : ℕ) *
        (rawMatrix b Rt Ct).det) : K) ≠ 0) :
    ∃ P : Fin J → MvPolynomial (Fin J) K,
      (∀ i : Fin J, WDeg.LE gridWeight ((i : ℕ) + 1) (P i)) ∧
      ∀ i : Fin J, aeval (fun m : Fin J => (C (den m) *
        (rawMatrix (rawPoly p wN b J)
          (boardRows p (m : ℕ) a t ((((m : ℕ) + 1 : ℕ) : ℤ) * p + wN) Rr Rt)
          (boardCols p (m : ℕ) a t C₀ Cm Ct)).det : MvPolynomial (Fin J) K)) (P i) = X i := by
  classical
  choose c q hs hqv hqw hc using fun i : Fin J =>
    numerator_triangular (J := J) (n' := (i : ℕ)) (hn := i.isLt) hp hwp b hb Rr C₀ Cm Rt Ct hRr
      hRr0 hRrp hRt hRt0 hRtw hC₀ hC₀pos hC₀p hCm hCm0 hCmp hCt hCt0 hCtp
  have hθ : ∀ i : Fin J, den i * c i ≠ 0 := fun i => by
    have := hcne i
    rw [← hc i] at this
    exact mul_ne_zero (hden i) this
  obtain ⟨P, hPw, hPe⟩ := filtered_inverse (J := J) (fun i => den i * c i) hθ
    (fun i => C (den i) * q i)
    (fun i m hm => by
      have := (MvPolynomial.vars_mul (C (den i)) (q i)) hm
      rw [vars_C, Finset.empty_union] at this
      exact hqv i m this)
    (fun i => by
      have h1 := WDeg.mul (WDeg.C (w := gridWeight (J := J)) (den i)) (hqw i)
      simpa using h1)
  refine ⟨P, hPw, fun i => ?_⟩
  have hfun : (fun m : Fin J => (C (den m) *
        (rawMatrix (rawPoly p wN b J)
          (boardRows p (m : ℕ) a t ((((m : ℕ) + 1 : ℕ) : ℤ) * p + wN) Rr Rt)
          (boardCols p (m : ℕ) a t C₀ Cm Ct)).det : MvPolynomial (Fin J) K)) =
      fun m => (C (den m * c m) * X m + C (den m) * q m : MvPolynomial (Fin J) K) := by
    funext m
    rw [hs m]
    simp only [map_mul]
    ring
  rw [hfun]
  exact hPe i

end Gamma


end SkewRestorationBash
