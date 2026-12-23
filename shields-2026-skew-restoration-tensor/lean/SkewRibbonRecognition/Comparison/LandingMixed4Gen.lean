-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Gen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Gen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Gen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Cross

/-!
# The mixed crossings over a commutative ring

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block` (`ph:one`,
`ph:two`) at a mixed finer.  The wave chart of a keyed current has coefficients in the wave ring
`L[[T₀, T₁]]`, which is not a field, so the mixed responses and the crossings are restated over a
commutative ring.  Over a field `mixedFPc`, `mixedFGc`, `mixedKindFc` are `mixedFP`, `mixedFG`,
`mixedKindF` (`mixedKindFc_eq`).  The row of the inverse `mixedRowX` and every crossing are
restated, with the neutral premise at the raised fixed rows.

* `mixedFPc`, `mixedFGc`, `mixedKindFc`, `mixedKindFc_eq`: the responses over a commutative ring.
* `map_mixedKindFc`: a ring map carries the responses.
* `mixed_pulse_crossing_one_kind'`, `mixed_pulse_crossing_two_kind'`: the live crossings.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison.Gen

open PowerSeries Matrix SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

/-- The numerator response over a commutative ring: `F_{P_i} = ℓ_{i - δ}`. -/
noncomputable def mixedFPc {K : Type*} [CommRing K] {k : ℕ} (h : ℤ → K) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ i : ℤ) : PowerSeries K :=
  if hb : ∃ b, B₀ b = i - δ then mixedEll h r B₀ C₀ σ hb.choose else 0

/-- The denominator response over a commutative ring: `F_{G_j} = -Θ_{j - δ}`. -/
noncomputable def mixedFGc {K : Type*} [CommRing K] {k : ℕ} (h : ℤ → K) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ j : ℤ) : PowerSeries K :=
  -mixedTheta h r B₀ C₀ σ (j - δ)

/-- The response of an input of kind `κ` over a commutative ring. -/
noncomputable def mixedKindFc {R : Type*} [CommRing R] {k : ℕ} (κ : Bool) (h : ℤ → R) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ i : ℤ) : PowerSeries R :=
  if κ then mixedFPc h r B₀ C₀ σ δ i else mixedFGc h r B₀ C₀ σ δ i

theorem mixedKindFc_eq {R : Type*} [Field R] {k : ℕ} (κ : Bool) (h : ℤ → R) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ i : ℤ) :
    mixedKindFc κ h r B₀ C₀ σ δ i = mixedKindF κ h r B₀ C₀ σ δ i := by
  unfold mixedKindFc mixedKindF mixedFPc mixedFGc mixedFP mixedFG
  congr

section Maps

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {k : ℕ}

/-- **A ring map carries the mixed responses of either kind.** -/
theorem map_mixedKindFc (κ : Bool) (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ i : ℤ) :
    mixedKindFc κ (fun m => φ (h m)) r B₀ C₀ σ δ i
      = PowerSeries.map φ (mixedKindFc κ h r B₀ C₀ σ δ i) := by
  unfold mixedKindFc mixedFPc mixedFGc
  cases κ
  · simp only [Bool.false_eq_true, ite_false, map_neg]
    rw [map_mixedTheta φ h r B₀ C₀ hD]
  · simp only [ite_true]
    by_cases hb : ∃ b, B₀ b = i - δ
    · rw [dite_eq_left hb, dite_eq_left hb]
      exact map_mixedEll φ h r B₀ C₀ hD σ _
    · rw [dite_eq_right hb, dite_eq_right hb, map_zero]

end Maps

section Crossings

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*}

/-- The row of the inverse of the actual mixed baseline at the coarse block `jj`:
`X_{(j', b)} = [j' ≤ jj] [u^{jj - j'}] ℓ_b`. -/
noncomputable def mixedRowX (h : ℤ → Kc) (r M v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (jj : ℕ) (p : FixIdx M v B₀) : Kc :=
  if p.1.1.val ≤ jj then coeff (jj - p.1.1.val)
    (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0

omit [Algebra ℚ Kc] in
/-- **The numerator pulse meets one row of the mixed baseline.**  The row `X` against the single
raised row met by the numerator pulse of cutoff `a` at the input `i` is `[a ≤ k] F_{jj - k + a, i}`,
`F_{P_i} = ℓ_{i - δ}`. -/
theorem mixed_numer_meets (ev : Kc →+* K) (h : ℤ → Kc) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (k₀ : m) (jj : ℕ) :
    ∑ p : FixIdx M v B₀, ev (mixedRowX h r M v B₀ C₀ σ jj p)
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then 1 else 0)
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFPc h r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ i)) else 0 := by
  classical
  have hr : (0 : ℤ) < r := by omega
  have hmet := met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀
    (fun n b => ev (if n ≤ jj then coeff (jj - n)
      (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) else 0))
  have e1 : ∀ p : FixIdx M v B₀, ev (mixedRowX h r M v B₀ C₀ σ jj p)
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then 1 else 0)
      = if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then
          ev (if p.1.1.val ≤ jj then coeff (jj - p.1.1.val)
            (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0) else 0 :=
    fun p => by unfold mixedRowX; split_ifs <;> simp
  simp only [e1]
  rw [hmet]
  by_cases hak : a ≤ ky k₀
  · rw [ite_eq_left hak, ite_eq_left hak]
    set z : ℤ := (i : ℤ) - δ with hzdef
    set q := z / r
    set β := z % r
    by_cases hzr : z < r
    · have hq : q = 0 := Int.ediv_eq_zero_of_lt hi0 hzr
      have hβ : β = z := Int.emod_eq_of_lt hi0 hzr
      rw [hq, hβ]
      unfold mixedFPc
      by_cases hex : ∃ b, (B₀ b : ℤ) = i - δ
      · obtain ⟨b₀, hb₀⟩ := hex
        have hch : (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose = b₀ :=
          hBinj (by have := (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose_spec; omega)
        have hb₀' : (B₀ b₀ : ℤ) = z := hb₀
        rw [dite_eq_left ⟨b₀, hb₀⟩, hch, Finset.sum_eq_single b₀]
        · unfold coeffZ
          by_cases hn : (jj : ℤ) + a - ky k₀ < 0
          · rw [ite_eq_left hn, map_zero, ite_eq_left hb₀', ite_eq_right (by omega)]
            simp
          · rw [ite_eq_right hn, ite_eq_left hb₀', ite_eq_left (by omega)]
            have e : jj - (0 + (ky k₀ : ℤ) - a).toNat = ((jj : ℤ) + a - ky k₀).toNat := by omega
            rw [e]
        · intro b _ hb
          exact ite_eq_right fun h' => absurd (hBinj (by omega)) hb
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [dite_eq_right hex, coeffZ_zero_series, map_zero]
        refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
        exact absurd ⟨b, hb⟩ hex
    · have hq : q = 1 := by
        have : 1 ≤ z / r := by
          apply (Int.le_ediv_iff_mul_le hr).mpr; omega
        have : z / r < 2 := by
          apply (Int.ediv_lt_iff_lt_mul hr).mpr; omega
        omega
      have hβ : β = z - r := by
        have h : z % r = z - r * (z / r) := Int.emod_def z r
        have h2 : z / r = 1 := hq
        rw [h2] at h
        linarith
      unfold mixedFPc
      have hex : ¬ ∃ b, (B₀ b : ℤ) = i - δ := by
        rintro ⟨b, hb⟩; have := hB b; omega
      rw [dite_eq_right hex, coeffZ_zero_series, map_zero]
      refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
      exact absurd (by omega) (hwrap b)
  · rw [ite_eq_right hak, ite_eq_right hak]


/-- The residual of the omitted column read through the mixed record: for `a ≤ k`, the raised
entries at the column `(k + M - a) r + j` against the baseline row `(jx, σ)` give the coefficient
`[u^{jx - k + a}] Θ_{j - δ}`. -/
theorem mixed_omitted_residual (H : Kc⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx kk : ℕ) (hjx : jx ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ) (haM : a ≤ M) (hak : a ≤ kk)
    (hj0 : 0 ≤ (jp : ℤ) - δ) :
    ∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jx p
        * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (kk * r + ((M - a) * r + jp))
      = coeffZ ((jx : ℤ) + a - kk) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) σ ((jp : ℤ) - δ)) := by
  classical
  set h := alphabet H with hh
  set d' : ℤ := (jp : ℤ) - δ with hd'
  have hr : (0 : ℤ) < r := by omega
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  have hMa : ((M - a : ℕ) : ℤ) = M - a := by omega
  -- the raised entries as letters
  have hidx : ∀ x : ℕ, hEntry H (Q + x) (kk * r + ((M - a) * r + jp))
      = h ((x : ℤ) - ((kk : ℤ) - a) * r - d') := by
    intro x
    rw [hEntry_eq_alphabet]
    congr 1
    push_cast [hMa]
    rw [hQ, hd']
    ring
  simp only [hidx]
  simp only [mixedRowX]
  set L := mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ with hL
  set f : ℕ → Fin k' → Kc := fun p₁ b =>
    (if p₁ ≤ jx then coeff (jx - p₁) (L b) else 0)
      * h (((p₁ * r + B₀ b : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d') with hf
  -- the sum over the retained blocks is the sum over all blocks
  have hS1 : ∑ p : FixIdx M v B₀,
      (if p.1.1.val ≤ jx then coeff (jx - p.1.1.val) (L p.1.2) else 0)
        * h (((p.1.1.val * r + B₀ p.1.2 : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d')
      = ∑ b : Fin k', ∑ p₁ ∈ Finset.range (M + 1), f p₁ b := by
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun p₁ => ∑ b : Fin k', f p₁ b)]
    rw [← Fintype.sum_prod_type' (fun (p₁ : Fin (M + 1)) (b : Fin k') => f p₁ b)]
    rw [← Fintype.sum_subtype_add_sum_subtype (Retained M v B₀)]
    have hdrop : ∑ q : {q : Fin (M + 1) × Fin k' // ¬Retained M v B₀ q}, f q.1.1.val q.1.2 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hq := q.2
      simp only [Retained, not_or, not_lt, not_le] at hq
      simp only [hf]
      split_ifs with hle
      · have : jx = M := by have := q.1.1.isLt; omega
        rw [show jx - q.1.1.val = 0 by omega, mixedEll_coeff_zero_of_high H M r v B₀ C₀ σ hB hC
          hσ hlo hDu hD q.1.2 hq.2, zero_mul]
      · rw [zero_mul]
    rw [hdrop, add_zero]
  rw [hS1]
  unfold coeffZ mixedTheta
  by_cases hn : (jx : ℤ) + a - kk < 0
  · -- the coefficient lies below zero: every letter has a negative index
    rw [ite_eq_left hn]
    have hfz : ∀ b, ∀ p₁ ∈ Finset.range (M + 1), f p₁ b = 0 := by
      intro b p₁ _
      simp only [hf]
      split_ifs with hle
      · rw [hneg _ ?_, mul_zero]
        have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
          have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
          nlinarith
        have := hB b
        push_cast
        nlinarith
      · rw [zero_mul]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero (hfz b)
  · rw [ite_eq_right hn]
    set n := ((jx : ℤ) + a - kk).toNat with hndef
    have hnn : (n : ℤ) = (jx : ℤ) + a - kk := by omega
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- restrict the blocks to `k - a ≤ p₁ ≤ j_x`
    have hsub : Finset.Ico (kk - a) (jx + 1) ⊆ Finset.range (M + 1) := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (fun p₁ _ hp => ?_)]
    · rw [Finset.sum_Ico_eq_sum_range, show jx + 1 - (kk - a) = n + 1 by omega, coeff_mul,
        ← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l i => coeff i (L b) *
          coeff l (respSeries h r ((B₀ b : ℤ) - d')))]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      simp only [hf, respSeries, coeff_mk]
      rw [ite_eq_left (by omega), show jx - (kk - a + l) = n - l by omega]
      congr 2
      push_cast [show kk - a + l = (kk - a) + l from rfl, Nat.cast_sub hak]
      ring
    · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
      simp only [hf]
      rcases hp with hp | hp
      · split_ifs
        · rw [hneg _ ?_, mul_zero]
          have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
            have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
            nlinarith
          have := hB b
          push_cast
          nlinarith
        · rw [zero_mul]
      · rw [ite_eq_right (by omega), zero_mul]

/-- **The mixed one-wave crossing of a numerator pulse.**  At a base point where the neutral
numerator vanishes on the rows the baseline raises into, the first variation of the mixed entry
`∑_p X_p π_p` at the coarse block `jj` and the coarse column `ky k₀` under the numerator pulse
`z^{(M - a) r + i}` is `[a ≤ k] F_{jj - k + a, i}`. -/
theorem mixed_numer_one' [DecidableEq m] [Fintype m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G H : Kc⟦X⟧) (hGH : G * H = P) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (k₀ : m) (yc : m → ℕ)
    (yf : FixIdx M v B₀ → ℕ) (hinj : Function.Injective (colVal yc yf))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0) (jj : ℕ) :
    ev (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p *
        rawRaised H G (ky k₀ * r) yc yf k₀ (Q + (p.1.1.val * r + B₀ p.1.2))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFPc (alphabet H) r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ i)) else 0 := by
  classical
  rw [mixed_pulse_one_gen' ev d P G H hGH ((M - a) * r + i) 0 1 0 hP
    (fun n => by rw [hG n]; simp) yc yf hinj (ky k₀ * r) k₀ hcoarse hY
    (mixedRowX (alphabet H) r M v B₀ C₀ σ jj) (fun p => p.1.1.val * r + B₀ p.1.2) Q hneutral]
  rw [← mixed_numer_meets ev (alphabet H) M r v B₀ C₀ σ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2
    hwrap k₀ jj]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_zero, zero_mul, ite_self, sub_zero, map_one]



/-- **The mixed one-wave crossing of a denominator pulse.**  A denominator pulse
`z^{(M - a) r + j}` at an available outside column `j > v` whose phase is a native column varies the
mixed entry at the coarse block `jj` and the coarse column `ky k₀` by `[a ≤ k] F_{jj - k + a, G_j}`,
`F_{G_j} = -Θ_{j - δ}` (`mixedFGc`). -/
theorem mixed_den_one' [Fintype m] [DecidableEq m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G H : Kc⟦X⟧) (hGH : G * H = P) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ)
    (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + jp then 1 else 0) (k₀ : m)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) :
    ev (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p *
        rawRaised H G (ky k₀ * r) (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) k₀
          (Q + (p.1.1.val * r + B₀ p.1.2))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFGc (alphabet H) r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ jp)) else 0 := by
  classical
  rw [mixed_pulse_one_gen' ev d P G H hGH 0 ((M - a) * r + jp) 0 1
    (fun n => by rw [hP n]; simp) hG _ _ hinj (ky k₀ * r) k₀ hcoarse hY
    (mixedRowX (alphabet H) r M v B₀ C₀ σ jj) (fun p => p.1.1.val * r + B₀ p.1.2) Q hneutral]
  by_cases hk : a ≤ ky k₀
  · rw [ite_eq_left hk]
    have hnm := den_col_not_mem M r v t B₀ C₀ hC ht hlo ky hky k₀ a jp haM hjv hk
    have hres := mixed_omitted_residual H M r v B₀ C₀ σ hB hC hσ hvr hlo hDu hD jj (ky k₀) hjj Q δ
      hQ a jp haM hk hj0
    simp only [hnm, ite_false, map_one, one_mul, map_zero, zero_sub]
    unfold mixedFGc
    rw [coeffZ_neg, map_neg, ← hres, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, mul_neg, ite_self]
    ring
  · rw [ite_eq_right hk]
    have hm := den_col_mem M r v t B₀ C₀ hlo ky k₀ a jp haM hk hjc
    simp only [hm, ite_true, sub_zero, ite_self, mul_zero, Finset.sum_const_zero, map_zero]



/-- **The variation of the baseline row under a high wave.** -/
theorem der_mixedRowX_wave (dd dd₀ : Derivation ℚ Kc Kc) (h g : ℤ → Kc) (r M v : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (c i' : ℕ) (hB : ∀ b, B₀ b < r)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, dd (h m) = g (m - ((c : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (h m) = g (m - i'))
    (hDu : IsUnit (fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (jj : ℕ) (p : FixIdx M v B₀) :
    dd (mixedRowX h r M v B₀ C₀ σ jj p)
      = if p.1.1.val + c ≤ jj then dd₀ (coeff (jj - p.1.1.val - c)
          (mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2)) else 0 := by
  unfold mixedRowX
  by_cases h1 : p.1.1.val ≤ jj
  · rw [ite_eq_left h1, coeff_serDer_mixedEll_wave dd dd₀ h g r c i' hg hd hd₀ _ _
      (fun b c' => by have := hB b; omega) hDu σ _]
    by_cases h2 : c ≤ jj - p.1.1.val
    · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_sub]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega), map_zero]


/-- **The numerator side.**  A numerator pulse of cutoff `a` at the input `i` meets its baseline
row; read against the variation of the row under a high wave of cutoff `a'` at the input `i'`,
which moves the alphabet by the shifted series `g`, it gives the fine variation of
`F_{n, P_i}`. -/
theorem mixed_numer_piece (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (H : Kc⟦X⟧) (g : ℤ → Kc)
    (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r)
    (hBinj : Function.Injective B₀) (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (haM' : a' ≤ M)
    (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r) (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (alphabet H m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (alphabet H m) = g (m - i'))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (jj : ℕ) (k₀ : m) :
    ∑ p : FixIdx M v B₀, ev (dd (mixedRowX (alphabet H) r M v B₀ C₀ σ jj p))
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then ev 1 else 0)
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a + a' - M - ky k₀) (serDer dd₀ (mixedFPc (alphabet H) r
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i))) else 0 := by
  classical
  have hr : (0 : ℤ) < r := by omega
  have hmul : ∀ (x : Kc) (c : Prop) [Decidable c], ev x * (if c then ev 1 else 0)
      = if c then ev x else 0 := fun x c _ => by split_ifs <;> simp
  simp only [hmul, mixedRowX]
  rw [met_row_sum (K := K) M r v B₀ hB hBinj ky hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀
    (fun n b => ev (dd (if n ≤ jj then coeff (jj - n)
      (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) else 0)))]
  by_cases hak : a ≤ ky k₀
  swap
  · rw [ite_eq_right hak, ite_eq_right hak]
  rw [ite_eq_left hak, ite_eq_left hak]
  set z : ℤ := (i : ℤ) - δ with hzdef
  have hwv : ∀ (n0 : ℕ) (b : Fin k'), dd (if n0 ≤ jj then coeff (jj - n0)
      (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) else 0)
      = if n0 + (M - a') ≤ jj then dd₀ (coeff (jj - n0 - (M - a'))
          (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b)) else 0 := by
    intro n0 b
    by_cases h1 : n0 ≤ jj
    · rw [ite_eq_left h1, coeff_serDer_mixedEll_wave dd dd₀ (alphabet H) g r (M - a') i' hg hd hd₀
        _ _ (fun b c' => by have := hB b; omega) hDu σ b _]
      by_cases h2 : M - a' ≤ jj - n0
      · rw [ite_eq_left h2, ite_eq_left (by omega), Nat.sub_sub]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega), map_zero]
  by_cases hzr : z < r
  · have hq : z / r = 0 := Int.ediv_eq_zero_of_lt hi0 hzr
    have hβ : z % r = z := Int.emod_eq_of_lt hi0 hzr
    rw [hq, hβ]
    unfold mixedFPc
    by_cases hex : ∃ b, (B₀ b : ℤ) = i - δ
    · obtain ⟨b₀, hb₀⟩ := hex
      have hch : (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose = b₀ :=
        hBinj (by have := (⟨b₀, hb₀⟩ : ∃ b, (B₀ b : ℤ) = i - δ).choose_spec; omega)
      have hb₀' : (B₀ b₀ : ℤ) = z := hb₀
      rw [dite_eq_left ⟨b₀, hb₀⟩, hch, Finset.sum_eq_single b₀]
      · rw [ite_eq_left hb₀', hwv]
        unfold coeffZ
        by_cases hn : (jj : ℤ) + a + a' - M - ky k₀ < 0
        · rw [ite_eq_left hn, map_zero, ite_eq_right (by omega), map_zero]
        · rw [ite_eq_right hn, ite_eq_left (by omega), coeff_serDer]
          have e : jj - (0 + (ky k₀ : ℤ) - a).toNat - (M - a')
              = ((jj : ℤ) + a + a' - M - ky k₀).toNat := by omega
          rw [e]
      · intro b _ hb
        exact ite_eq_right fun h' => absurd (hBinj (by omega)) hb
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [dite_eq_right hex, serDer_zero_series, coeffZ_zero_series, map_zero]
      refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
      exact absurd ⟨b, hb⟩ hex
  · have hq : z / r = 1 := by
      have : 1 ≤ z / r := by
        apply (Int.le_ediv_iff_mul_le hr).mpr; omega
      have : z / r < 2 := by
        apply (Int.ediv_lt_iff_lt_mul hr).mpr; omega
      omega
    have hβ : z % r = z - r := by
      have h : z % r = z - r * (z / r) := Int.emod_def z r
      rw [hq] at h
      linarith
    rw [hq, hβ]
    unfold mixedFPc
    have hex : ¬ ∃ b, (B₀ b : ℤ) = i - δ := by
      rintro ⟨b, hb⟩; have := hB b; omega
    rw [dite_eq_right hex, serDer_zero_series, coeffZ_zero_series, map_zero]
    refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => ?_
    exact absurd (by omega) (hwrap b)


/-- **The denominator side.**  A denominator pulse of cutoff `a` at the input `jp` lies beyond the
source exactly for `a ≤ k`; its omitted column read against the variation of the baseline row
under a high wave of cutoff `a'` at the input `i'` gives the fine variation of
`F_{n, G_{jp}} = -[u^n] Θ_{jp - δ}`. -/
theorem mixed_den_piece [Fintype m] (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (H : Kc⟦X⟧) (g : ℤ → Kc)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r)
    (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a jp a' i' : ℕ)
    (haM : a ≤ M) (haM' : a' ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v)) (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (alphabet H m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (alphabet H m) = g (m - i'))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) (k₀ : m) :
    (if ky k₀ * r + ((M - a) * r + jp) ∈ srcCols (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) then 0 else
      ev (dd (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p
        * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + jp)))))
      = if a ≤ ky k₀ then
          -ev (coeffZ ((jj : ℤ) + a + a' - M - ky k₀) (serDer dd₀ (mixedFGc (alphabet H) r
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ jp))) else 0 := by
  classical
  by_cases hk : a ≤ ky k₀
  · rw [ite_eq_right_iff.mpr (fun h => absurd h
      (den_col_not_mem M r v t B₀ C₀ hC ht hlo ky hky k₀ a jp haM hjv hk)), ite_eq_left hk]
    rw [mixed_omitted_residual (H) M r v B₀ C₀ σ hB hC hσ hvr hlo hDu hD jj (ky k₀)
      hjj Q δ hQ a jp haM hk hj0]
    rw [der_coeffZ, serDer_mixedTheta_wave dd dd₀ (alphabet H) g r (M - a') (i' : ℤ) hg hd hd₀
      (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (fun b c' => by have := hB b; omega) hDu σ
      ((jp : ℤ) - δ) (fun b => by have := hB b; omega), coeffZ_X_pow_mul_nat]
    unfold mixedFGc
    rw [map_neg, coeffZ_neg, map_neg, neg_neg]
    have e : (jj : ℤ) + a - ky k₀ - ((M - a' : ℕ) : ℤ) = (jj : ℤ) + a + a' - M - ky k₀ := by
      push_cast [show ((M - a' : ℕ) : ℤ) = M - a' by omega]; ring
    rw [e]
  · rw [ite_eq_left (den_col_mem M r v t B₀ C₀ hlo ky k₀ a jp haM hk hjc), ite_eq_right hk]


/-- The sum rearrangement of the two-wave crossing: each pulse contributes its numerator part
against the varied row and the variation of the omitted residual. -/
theorem mixed_two_split {n : Type*} [Fintype n] (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc)
    (X h h' dh dh' : n → Kc) (c1 c2 : n → Prop) [∀ p, Decidable (c1 p)] [∀ p, Decidable (c2 p)]
    (ρ γ ρ' γ' : K) (o o' : Prop) [Decidable o] [Decidable o'] :
    ∑ p, (ev (d' (X p)) * ((if c1 p then ρ else 0) - (if o then 0 else γ * ev (h p)))
          + ev (d (X p)) * ((if c2 p then ρ' else 0) - (if o' then 0 else γ' * ev (h' p)))
          + ev (X p) * (-((if o then 0 else γ * ev (dh p)) + (if o' then 0 else γ' * ev (dh' p)))))
      = (∑ p, ev (d' (X p)) * (if c1 p then ρ else 0)
          - (if o then 0 else γ * ∑ p, (ev (d' (X p)) * ev (h p) + ev (X p) * ev (dh p))))
        + (∑ p, ev (d (X p)) * (if c2 p then ρ' else 0)
          - (if o' then 0 else γ' * ∑ p, (ev (d (X p)) * ev (h' p) + ev (X p) * ev (dh' p)))) := by
  have key : ∀ p, (ev (d' (X p)) * ((if c1 p then ρ else 0) - (if o then 0 else γ * ev (h p)))
          + ev (d (X p)) * ((if c2 p then ρ' else 0) - (if o' then 0 else γ' * ev (h' p)))
          + ev (X p) * (-((if o then 0 else γ * ev (dh p)) + (if o' then 0 else γ' * ev (dh' p)))))
      = (ev (d' (X p)) * (if c1 p then ρ else 0)
          - (if o then 0 else γ * (ev (d' (X p)) * ev (h p) + ev (X p) * ev (dh p))))
        + (ev (d (X p)) * (if c2 p then ρ' else 0)
          - (if o' then 0 else γ' * (ev (d (X p)) * ev (h' p) + ev (X p) * ev (dh' p)))) := by
    intro p
    by_cases ho : o <;> by_cases ho' : o' <;> simp only [ho, ho', ite_true, ite_false] <;> ring
  rw [Finset.sum_congr rfl fun p _ => key p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have e1 : ∀ (b : Prop) [Decidable b] (f : n → K), ∑ p, (if b then 0 else f p)
      = if b then 0 else ∑ p, f p := fun b _ f => by split_ifs <;> simp
  rw [e1 o, e1 o']
  by_cases ho : o <;> by_cases ho' : o' <;> simp only [ho, ho', ite_true, ite_false, Finset.mul_sum]


/-- **One pulse against one wave, for either kind.** -/
theorem mixed_side_kind [Fintype m] (ev : Kc →+* K) (dd dd₀ : Derivation ℚ Kc Kc) (κ : Bool)
    (H : Kc⟦X⟧) (g : ℤ → Kc) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r)
    (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ)
    (ha : 1 ≤ a) (haM : a ≤ M) (haM' : a' ≤ M) (hin : KindInput κ M r v B₀ C₀ δ i)
    (hg : ∀ m, m < 0 → g m = 0)
    (hd : ∀ m, dd (alphabet H m) = g (m - (((M - a' : ℕ) : ℤ) * r + i')))
    (hd₀ : ∀ m, dd₀ (alphabet H m) = g (m - i'))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) (k₀ : m) :
    (∑ p : FixIdx M v B₀, ev (dd (mixedRowX (alphabet H) r M v B₀ C₀ σ jj p))
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i)
          then ev (if κ then 1 else 0) else 0))
      - (if ky k₀ * r + ((M - a) * r + i) ∈ srcCols (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) then 0
        else ev (if κ then 0 else 1) * ev (dd (∑ p : FixIdx M v B₀,
          mixedRowX (alphabet H) r M v B₀ C₀ σ jj p
            * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + i)))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a + a' - M - ky k₀) (serDer dd₀ (mixedKindFc κ (alphabet H) r
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i))) else 0 := by
  classical
  obtain ⟨hi0, hin⟩ := hin
  cases κ
  · simp only [Bool.false_eq_true, ite_false, map_zero, ite_self, mul_zero, Finset.sum_const_zero,
      zero_sub, mixedKindFc] at hin ⊢
    have h := mixed_den_piece ev dd dd₀ H g M r v t B₀ C₀ σ hB hC hσ hvr ht hlo ky hky Q δ hQ a i
      a' i' haM haM' hi0 hin.1 hin.2 hg hd hd₀ hDu hD jj hjj k₀
    rw [map_one, one_mul]
    by_cases hk : a ≤ ky k₀
    · rw [ite_eq_left hk] at h ⊢
      by_cases hmem : ky k₀ * r + ((M - a) * r + i) ∈ srcCols (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)
      · exact absurd hmem (den_col_not_mem M r v t B₀ C₀ hC ht hlo ky hky k₀ a i haM hin.1 hk)
      · rw [ite_eq_right hmem] at h ⊢
        rw [h, neg_neg]
    · rw [ite_eq_right hk] at h ⊢
      rw [ite_eq_left (den_col_mem M r v t B₀ C₀ hlo ky k₀ a i haM hk hin.2)]
      exact neg_zero
  · simp only [ite_true, map_zero, zero_mul, mixedKindFc, ite_self, sub_zero] at hin ⊢
    exact mixed_numer_piece ev dd dd₀ H g M r v B₀ C₀ σ hB hBinj ky hky Q δ hQ a i a' i' ha haM
      haM' hi0 hin.1 hin.2 hg hd hd₀ hDu jj k₀

/-- **The two-wave live crossing for any two pulse kinds on the mixed baseline.**  At the base
point `ev`, a pulse `∂` of kind `κ` and cutoff `a` at the input `i` and a pulse `∂'` of kind `κ'`
and cutoff `a'` at the input `i'` vary the mixed entry at the coarse block `jj` and the coarse
column `ky k₀` by `[a ≤ k] ∂₀' F_{n, i} + [a' ≤ k] ∂₀ F_{n, i'}`, `n = jj - k + a + a' - M`, where
`∂₀`, `∂₀'` are the fine derivations at the inputs `i`, `i'` of the same kinds and
`F = mixedKindFc`. -/
theorem mixed_pulse_crossing_two_kind' [Fintype m] [DecidableEq m] (ev : Kc →+* K)
    (d d' d₀ d₀' : Derivation ℚ Kc Kc) (κ κ' : Bool) (P G Ginv : Kc⟦X⟧)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r)
    (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i a' i' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a')
    (haM' : a' ≤ M) (hin : KindInput κ M r v B₀ C₀ δ i) (hin' : KindInput κ' M r v B₀ C₀ δ i')
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then (if κ then 1 else 0) else 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + i then (if κ then 0 else 1) else 0)
    (hP' : ∀ n, d' (coeff n P) = if n = (M - a') * r + i' then (if κ' then 1 else 0) else 0)
    (hG' : ∀ n, d' (coeff n G) = if n = (M - a') * r + i' then (if κ' then 0 else 1) else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then (if κ then 1 else 0) else 0)
    (hG₀ : ∀ n, d₀ (coeff n G) = if n = i then (if κ then 0 else 1) else 0)
    (hP₀' : ∀ n, d₀' (coeff n P) = if n = i' then (if κ' then 1 else 0) else 0)
    (hG₀' : ∀ n, d₀' (coeff n G) = if n = i' then (if κ' then 0 else 1) else 0)
    (hGinv : Ginv * G = 1) (k₀ : m)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) :
    ev (d' (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet (P * Ginv)) r M v B₀ C₀ σ jj p *
        rawRaised (P * Ginv) G (ky k₀ * r) (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) k₀
          (Q + (p.1.1.val * r + B₀ p.1.2)))))
      = (if a ≤ ky k₀ then
            ev (coeffZ ((jj : ℤ) + a + a' - M - ky k₀) (serDer d₀' (mixedKindFc κ
              (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i)))
          else 0)
        + (if a' ≤ ky k₀ then
            ev (coeffZ ((jj : ℤ) + a + a' - M - ky k₀) (serDer d₀ (mixedKindFc κ'
              (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i')))
          else 0) := by
  classical
  set H := P * Ginv with hH
  have hGH : G * H = P := by rw [hH, mul_left_comm, mul_comm G, hGinv, mul_one]
  have hconst : ∀ (D : Derivation ℚ Kc Kc) (x : Bool) (y z : Kc), D y = 0 → D z = 0 →
      D (if x then y else z) = 0 := fun D x y z hy hz => by cases x <;> simpa
  rw [mixed_pulse_two_gen' ev d d' P G H hGH ((M - a) * r + i) ((M - a) * r + i)
    ((M - a') * r + i') ((M - a') * r + i') (if κ then 1 else 0) (if κ then 0 else 1)
    (if κ' then 1 else 0) (if κ' then 0 else 1) hP hG hP' hG'
    (hconst d' κ 1 0 (Derivation.map_one_eq_zero _) (map_zero _))
    (hconst d' κ 0 1 (map_zero _) (Derivation.map_one_eq_zero _)) _ _ hinj (ky k₀ * r) k₀ hcoarse
    hY (mixedRowX (alphabet H) r M v B₀ C₀ σ jj) (fun p => p.1.1.val * r + B₀ p.1.2) Q hneutral]
  rw [mixed_two_split ev d d' (mixedRowX (alphabet H) r M v B₀ C₀ σ jj)
    (fun p => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + i)))
    (fun p => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a') * r + i')))
    (fun p => d' (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a) * r + i))))
    (fun p => d (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k₀ * r + ((M - a') * r + i'))))]
  have hsum : ∀ (dd : Derivation ℚ Kc Kc) (y : ℕ),
      ∑ p : FixIdx M v B₀, (ev (dd (mixedRowX (alphabet H) r M v B₀ C₀ σ jj p))
          * ev (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) y)
        + ev (mixedRowX (alphabet H) r M v B₀ C₀ σ jj p)
          * ev (dd (hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) y)))
      = ev (dd (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p
          * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) y)) := by
    intro dd y
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hsum d' (ky k₀ * r + ((M - a) * r + i)), hsum d (ky k₀ * r + ((M - a') * r + i'))]
  have hsD := serDer_kind d κ P G Ginv _ hGinv hP hG
  have hsD' := serDer_kind d' κ' P G Ginv _ hGinv hP' hG'
  have hsD₀ := serDer_kind d₀ κ P G Ginv _ hGinv hP₀ hG₀
  have hsD₀' := serDer_kind d₀' κ' P G Ginv _ hGinv hP₀' hG₀'
  have hcast : ∀ a'' i'' : ℕ, (((M - a'') * r + i'' : ℕ) : ℤ) = ((M - a'' : ℕ) : ℤ) * r + i'' :=
    fun _ _ => by push_cast; ring
  have hal : ∀ (D : Derivation ℚ Kc Kc) (κ'' : Bool) (a'' i'' : ℕ),
      serDer D H = X ^ ((M - a'') * r + i'') * kindS κ'' P Ginv →
      ∀ m', D (alphabet H m')
        = alphabet (kindS κ'' P Ginv) (m' - (((M - a'' : ℕ) : ℤ) * r + i'')) :=
    fun D κ'' a'' i'' h m' => by rw [der_alphabet_of_serDer D H _ _ h, hcast]
  have hal₀ : ∀ (D : Derivation ℚ Kc Kc) (κ'' : Bool) (i'' : ℕ),
      serDer D H = X ^ i'' * kindS κ'' P Ginv →
      ∀ m', D (alphabet H m') = alphabet (kindS κ'' P Ginv) (m' - i'') :=
    fun D κ'' i'' h m' => der_alphabet_of_serDer D H _ _ h m'
  have hg : ∀ κ'' : Bool, ∀ m', m' < 0 → alphabet (kindS κ'' P Ginv) m' = 0 :=
    fun _ _ hm => alphabet_neg _ hm
  have s1 := mixed_side_kind ev d' d₀' κ H _ M r v t B₀ C₀ σ hB hC hσ hvr ht hlo hBinj ky hky Q δ hQ
    a i a' i' ha haM haM' hin (hg κ') (hal d' κ' a' i' hsD') (hal₀ d₀' κ' i' hsD₀') hDu hD jj hjj k₀
  have s2 := mixed_side_kind ev d d₀ κ' H _ M r v t B₀ C₀ σ hB hC hσ hvr ht hlo hBinj ky hky Q δ hQ
    a' i' a i ha' haM' haM hin' (hg κ) (hal d κ a i hsD) (hal₀ d₀ κ i hsD₀) hDu hD jj hjj k₀
  rw [s1, s2]
  rw [show (jj : ℤ) + a' + a - M - ky k₀ = (jj : ℤ) + a + a' - M - ky k₀ by ring]


/-- **The one-wave live crossing for either pulse kind on the mixed baseline.**  A pulse of kind
`κ` and cutoff `a` at the input `i` varies the mixed entry at the coarse block `jj` and the coarse
column `ky k₀` by `[a ≤ k] F_{jj - k + a, i}`, `F = mixedKindFc`. -/
theorem mixed_pulse_crossing_one_kind' [Fintype m] [DecidableEq m] (ev : Kc →+* K)
    (d : Derivation ℚ Kc Kc) (κ : Bool) (P G Ginv : Kc⟦X⟧)
    (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r)
    (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a) (haM : a ≤ M)
    (hin : KindInput κ M r v B₀ C₀ δ i)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then (if κ then 1 else 0) else 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + i then (if κ then 0 else 1) else 0)
    (hGinv : Ginv * G = 1) (k₀ : m)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) :
    ev (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet (P * Ginv)) r M v B₀ C₀ σ jj p *
        rawRaised (P * Ginv) G (ky k₀ * r) (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) k₀
          (Q + (p.1.1.val * r + B₀ p.1.2))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedKindFc κ (alphabet (P * Ginv)) r
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ δ i)) else 0 := by
  classical
  have hGH : G * (P * Ginv) = P := by rw [mul_left_comm, mul_comm G, hGinv, mul_one]
  obtain ⟨hi0, hin⟩ := hin
  cases κ
  · simp only [Bool.false_eq_true, ite_false, mixedKindFc] at hP hG hin ⊢
    exact mixed_den_one' ev d P G (P * Ginv) hGH M r v t B₀ C₀ σ hB hC hσ hvr ht hlo hBinj ky hky Q
      δ hQ a i haM hi0 hin.1 hin.2 (fun n => by rw [hP n]; simp) hG k₀ hinj hcoarse hY hneutral hDu hD
      jj hjj
  · simp only [ite_true, mixedKindFc] at hP hG hin ⊢
    exact mixed_numer_one' ev d P G (P * Ginv) hGH M r v B₀ C₀ σ hB hBinj ky hky Q δ hQ a i ha haM
      hi0 hin.1 hin.2 hP (fun n => by rw [hG n]; simp) k₀ _ _ hinj hcoarse hY hneutral jj



end Crossings

end SkewRibbonRecognition.Comparison.Gen
