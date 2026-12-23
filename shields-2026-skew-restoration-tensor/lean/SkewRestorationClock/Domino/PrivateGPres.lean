/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateGPres.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.PrivateClosing
import SkewRestorationClock.Domino.EulerSum
import SkewRestorationClock.Domino.PrivateWeight
import SkewRestorationClock.Compensation.Comp2CostFinal

/-!
# `prop:private-period`: the preservation of the indices of `G`

Formalizes "Any nonzero coefficient of `log G` at `0 < n ≤ b_*` has weight `n` by scaling the
letters ... Some positive log-heat derivative detects it by the Euler identity and triangularity
of those directions ... By `eq:positioned` and the lemma, `n` preserves every private `p_t` with
`t ≥ 1 - v_*` and `n - t ≤ v_*`. So does the index of any nonzero `G_n` in this range: each positive
index in a contributing product of the exponential is at most `n` and preserves that same list."

* `logderiv_coeff`: `[z^n](∂_f G / G) = (P - Q)(n, f)` for every `n < J p` (`eq:positioned`, second
  line).
* `levelPer_add`: the shifts preserving a level, with the first a multiple of `g`, add.
* `GWeight`: the weight statement for the normalized `G`: `E G_n = n G_n` and `G_n` lies in the field
  of the first `p - 1` letters (`n ≥ 1`).  It is a hypothesis.
* `gpres_of_weight`: `GWeight`, the preservation by the nonzero `Λ(k, j)` (`lem:two-input`) and the
  vanishing of the private `Λ(k, j)` give `GPres`, by strong induction on `n`: the Euler derivation is
  a combination of the log-heat derivations `D_i` (`euler_eq_combD_of_mem`), `D_i G̃_n =
  ∑_{b ≥ 1} Λ(b, i) G̃_{n-b}`.

Sorry-free; `GWeight` and the rise data are hypotheses.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

section LogDeriv

variable {K : Type*} [Field K]

/-- **`eq:positioned`, second line**: `[z^n] (∂_f G / G) = (P - Q)(n, f)` for `û' = G û`, `n < J p`. -/
theorem logderiv_coeff (hp : 0 < p) (J : ℕ) (D : Derivation ℤ K K)
    {L L' : Matrix (Fin p) (Fin p) K⟦X⟧} {H û û' f G : K⟦X⟧}
    (hsig : IsCycSignal L H û) (hsig' : IsCycSignal L' H û')
    (hvar : ∀ n, n < J * p → coeff n (serD D H) = coeff n (H * f))
    (hû : constantCoeff û ≠ 0) (hG0 : constantCoeff G ≠ 0) (hG : û' = G * û)
    (n : ℕ) (hnJ : n < J * p) :
    coeff n (serD D G * G⁻¹) =
      coeff n (cycApply (cycProj L H û) f) - coeff n (cycApply (cycProj L' H û') f) := by
  obtain ⟨ρ, hρ, h1⟩ := cyc_partial_log_mod D J hvar hsig
  obtain ⟨ρ', hρ', h2⟩ := cyc_partial_log_mod D J hvar hsig'
  have hûinv : û * û⁻¹ = 1 := PowerSeries.mul_inv_cancel û hû
  have hGinv : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hG0
  have hid : serD D û' * û'⁻¹ = serD D G * G⁻¹ + serD D û * û⁻¹ := by
    rw [hG, serD_mul, PowerSeries.mul_inv_rev]
    linear_combination (serD D G * G⁻¹) * hûinv + (serD D û * û⁻¹) * hGinv
  have h3 : phaseVec p (serD D G * G⁻¹) =
      phaseVec p (serD D û' * û'⁻¹) - phaseVec p (serD D û * û⁻¹) := by
    rw [hid, phaseVec_add]; abel
  set k : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩ with hk
  have hm : n / p < J := by
    rw [Nat.div_lt_iff_lt_mul hp]; exact hnJ
  have e0 := congrFun h3 k
  have e1 := congrFun h1 k
  have e2 := congrFun h2 k
  rw [Pi.sub_apply, e2, e1] at e0
  have hcoef : ∀ F : K⟦X⟧, coeff n F = coeff (n / p) (phase p F (n % p)) := fun F => by
    rw [coeff_phase, Nat.div_add_mod' n p]
  have hr : ∀ r : Fin p → K⟦X⟧, (∀ i, (X : K⟦X⟧) ^ J ∣ r i) → coeff (n / p) (r k) = 0 := by
    intro r hr'
    exact (PowerSeries.X_pow_dvd_iff.mp (hr' k)) _ hm
  have key := congrArg (coeff (n / p)) e0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, map_sub, map_add, map_neg,
    hr ρ hρ, hr ρ' hρ', add_zero] at key
  have hL : coeff (n / p) (phaseVec p (serD D G * G⁻¹) k) = coeff n (serD D G * G⁻¹) :=
    (hcoef _).symm
  have ePf : coeff n (cycApply (cycProj L H û) f) =
      coeff (n / p) ((cycProj L H û *ᵥ phaseVec p f) k) := by
    rw [hcoef, ← congrFun (phaseVec_cycApply (cycProj L H û) f) k]
    rfl
  have eQf : coeff n (cycApply (cycProj L' H û') f) =
      coeff (n / p) ((cycProj L' H û' *ᵥ phaseVec p f) k) := by
    rw [hcoef, ← congrFun (phaseVec_cycApply (cycProj L' H û') f) k]
    rfl
  rw [ePf, eQf]
  have : coeff (n / p) (phaseVec p (serD D G * G⁻¹) k) =
      -coeff (n / p) ((cycProj L' H û' *ᵥ phaseVec p f) k) +
        coeff (n / p) ((cycProj L H û *ᵥ phaseVec p f) k) := by
    rw [e0]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, map_sub, map_add, map_neg,
      hr ρ hρ, hr ρ' hρ', add_zero]
    ring
  rw [hL] at this
  linear_combination this

end LogDeriv

theorem levelPer_add {g : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {v : ℤ} {k₁ k₂ : ℕ}
    (hg : g ∣ k₁) (h1 : LevelPer g M v k₁) (h2 : LevelPer g M v k₂) :
    LevelPer g M v (k₁ + k₂) := by
  intro i hi
  have hi' : ¬ (g : ℤ) ∣ (((i + k₁ : ℕ) : ℤ) + v) := by
    intro h
    apply hi
    have e : (((i + k₁ : ℕ) : ℤ) + v) = ((i : ℤ) + v) + k₁ := by push_cast; ring
    rw [e] at h
    exact (dvd_add_left (Int.natCast_dvd_natCast.2 hg)).1 h
  rw [show i + (k₁ + k₂) = (i + k₁) + k₂ by ring, h2 _ hi', h1 i hi]

section DerHelpers

variable {F : Type*} [Field F] (D : SkewRestorationClock.Ribbon.DerOn F)

theorem der_mul_gen (a b : F) : D (a * b) = a * D b + b * D a := by
  have := Derivation.leibniz D a b
  simpa [smul_eq_mul] using this

theorem der_inv_gen (c : F) : D c⁻¹ = -(c⁻¹) ^ 2 * D c := by
  have := Derivation.leibniz_inv D c
  simpa [smul_eq_mul] using this

end DerHelpers

/-- **The weight of the normalized `G`** (hypothesis, proved by `gweight_of`): `E G̃_n = n G̃_n` for
`G̃ = G / G_0` and `1 ≤ n ≤ d - 2`. -/
def GWeight (p d : ℕ) (G : LambdaField⟦X⟧) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ d - 2 →
    eulerF ((constantCoeff G)⁻¹ * coeff n G) = n * ((constantCoeff G)⁻¹ * coeff n G)

/-- **The indices of the nonzero `G_n` preserve the lists** (`GPres` of `no_second_rise_three`). -/
theorem gpres_of_weight (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d T vs : ℕ}
    (hdp : d ∣ p) (hd : 0 < d) {L' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C' I' : Finset (Fin p)} (hL' : IsPaddedInverse (phaseMat p jtSeries) L' C' I')
    (f : LambdaField⟦X⟧) (hf : f = cycSig L' jtSeries ⟨0, hp⟩) (hc1 : constantCoeff f = 1)
    (hLam0 : ∀ k j : ℕ, ¬ g ∣ k → k ≤ d - 2 →
      lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries f) k j = 0)
    (hLamP : ∀ j k : ℕ, 0 < j → g ∣ k → k ≤ d - 2 →
      lamEnt (cycProj S.L jtSeries S.û) (cycProj L' jtSeries f) k j ≠ 0 →
      ∀ v : ℤ, v ≤ T → (k : ℤ) + v ≤ vs → LevelPer g (cycProj S.L jtSeries S.û) v k)
    (GW : GWeight p d (f * S.û⁻¹)) :
    ∀ n : ℕ, 0 < n → n ≤ d - 2 → coeff n (f * S.û⁻¹) ≠ 0 → ∀ v : ℤ, v ≤ T →
      (n : ℤ) + v ≤ vs → LevelPer g (cycProj S.L jtSeries S.û) v n := by
  set P := cycProj S.L jtSeries S.û with hP
  have hû0 := S.û_const_ne hp
  set G := f * S.û⁻¹ with hGdef
  have hG0 : constantCoeff G ≠ 0 := by
    rw [hGdef, map_mul, hc1, one_mul, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hû0
  have hdp' : d ≤ p := Nat.le_of_dvd hp hdp
  have hfG : f = G * S.û := by
    rw [hGdef, mul_assoc, PowerSeries.inv_mul_cancel _ hû0, mul_one]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn0 hnd hnz v hv hnv
    set c := constantCoeff G with hc
    have hc0 : c ≠ 0 := hG0
    have hE := GW n hn0 hnd
    set x := c⁻¹ * coeff n G with hx
    have hx0 : x ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hnz
    obtain ⟨P0, hP0⟩ := exists_letterField x
    have hmem : x ∈ letterField (max P0 p) := letterField_mono (le_max_left _ _) hP0
    have hcomb : combD (max P0 p) x ≠ 0 := by
      rw [← euler_eq_combD_of_mem hmem, hE]
      exact mul_ne_zero (by exact_mod_cast hn0.ne') hx0
    obtain ⟨i, hiI, hiz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcomb
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hiI).1
    have hDx : Dv (max P0 p) i x ≠ 0 := fun h => hiz (by rw [h, mul_zero])
    set D := Dv (max P0 p) i with hD
    -- the expansion of `D x`
    have hvar := Dv_isVariation (p := max P0 p) i hi1
    have hℓ : ∀ b, coeff b (serD D G) = ∑ q ∈ Finset.range (b + 1),
        coeff q (serD D G * G⁻¹) * coeff (b - q) G := by
      intro b
      have : serD D G = (serD D G * G⁻¹) * G := by
        rw [mul_assoc, PowerSeries.inv_mul_cancel _ hG0, mul_one]
      conv_lhs => rw [this]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hℓ0 : coeff 0 (serD D G * G⁻¹) = D c * c⁻¹ := by
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
        ← coeff_zero_eq_constantCoeff_apply, coeff_serD, coeff_zero_eq_constantCoeff_apply]
    have hDx' : D x = D (c⁻¹) * coeff n G + c⁻¹ * D (coeff n G) := by
      rw [hx, der_mul_gen]
      ring
    have hDG : D (coeff n G) = ∑ q ∈ Finset.range (n + 1),
        coeff q (serD D G * G⁻¹) * coeff (n - q) G := by
      rw [← coeff_serD, hℓ]
    have hinv : D (c⁻¹) = -(c⁻¹) ^ 2 * D c := by
      exact der_inv_gen D c
    rw [hDG, Finset.sum_range_succ', hℓ0] at hDx'
    have hsum : D x = c⁻¹ * ∑ q ∈ Finset.range n,
        coeff (q + 1) (serD D G * G⁻¹) * coeff (n - (q + 1)) G := by
      rw [hDx', hinv]
      simp only [Nat.sub_zero]
      field_simp
      ring
    rw [hsum] at hDx
    obtain ⟨q, hq, hqz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (fun h => hDx (by rw [h, mul_zero]))
    have hq' := Finset.mem_range.1 hq
    set b := q + 1 with hb
    have hbn : b ≤ n := by omega
    have hℓb : coeff b (serD D G * G⁻¹) ≠ 0 := left_ne_zero_of_mul hqz
    have hGa : coeff (n - b) G ≠ 0 := right_ne_zero_of_mul hqz
    -- `Λ(b, i) = [z^b] ∂_i G / G`
    have hlog := logderiv_coeff hp 2 D (L := S.L) (L' := L') (H := jtSeries) (û := S.û) (û' := f)
      (f := (X : LambdaField⟦X⟧) ^ i) (G := G) S.isCycSignal
      (by rw [hf]; exact cycSig_isCycSignal hL' _)
      (fun n hn => hvar n (by have := le_max_right P0 p; omega)) hû0 hG0 hfG b (by omega)
    have hlam : lamEnt P (cycProj L' jtSeries f) b i ≠ 0 := by
      unfold lamEnt
      rw [map_sub, ← hlog]
      exact hℓb
    have hgb : g ∣ b := by
      by_contra hng
      exact hlam (hLam0 b i hng (by omega))
    have hpb := hLamP i b (by omega) hgb (by omega) hlam v hv (by omega)
    by_cases hba : n - b = 0
    · have : n = b := by omega
      rw [this]; exact hpb
    · have hpa := ih (n - b) (by omega) (by omega) (by omega) hGa v hv (by omega)
      have : n = b + (n - b) := by omega
      rw [this]
      exact levelPer_add hgb hpb hpa

/-- **The branch `d ≥ 3m` of the closing proof, from the weight of `G`.**  For `P = cycProj S.L S.û`
and `Q_r = cycProj L' (cycSig L' 0)` with `Positioned` and `BracketData` at `b_* = d - 2`, the rise data
of `f = cycSig L' 0` (the solution `z^r f` with its masks), `m = e(v_* - 1)`, `e(v_*) = d`,
`v_* + 1 < m`, `m ∣ d`, `3m ≤ d`, and `GWeight`: a second rise `0 < r < d` is impossible. -/
theorem no_second_rise_three_final (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r) (hr0 : 0 < r)
    (hrd : r < d)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    {L' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C' I' : Finset (Fin p)}
    (hL' : IsPaddedInverse (phaseMat p jtSeries) L' C' I')
    (f : LambdaField⟦X⟧) (hf : f = cycSig L' jtSeries ⟨0, hp⟩) (hc1 : constantCoeff f = 1)
    (hpos : Positioned (cycProj S.L jtSeries S.û) (cycProj L' jtSeries f) g (d - 2))
    (hbr : BracketData (cycProj S.L jtSeries S.û) (cycProj L' jtSeries f) g (d - 2))
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {T vs m : ℕ} (hT : T + 1 = vs) (hvm : vs + 1 < m)
    (hmd : m ∣ d) (h3 : 3 * m ≤ d)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = m)
    (hV : eLev g (cycProj S.L jtSeries S.û) (vs : ℤ) = d)
    (GW : GWeight p d (f * S.û⁻¹)) : False := by
  set P := cycProj S.L jtSeries S.û with hP
  have hTd : (T : ℤ) ≤ (d : ℤ) - 2 := by omega
  have hne : ∃ c, IsJoint g P (T : ℤ) c := ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hL := leastJoint_of_eLev hne
  rw [hM] at hL
  have hstep := Compensation.costStep_fourier (P := P) (Q := cycProj L' jtSeries f) (g := g)
    (m := m) (T := T) (b := d - 2) hp hL
  have hb : 2 * m - 2 + T ≤ d - 2 := by omega
  have hIH := cost_induction hp hL hpos hbr hb hstep
  have hLamP : ∀ j k : ℕ, 0 < j → g ∣ k → k ≤ d - 2 →
      lamEnt P (cycProj L' jtSeries f) k j ≠ 0 →
      ∀ v : ℤ, v ≤ T → (k : ℤ) + v ≤ vs → LevelPer g P v k := by
    intro j k hj0 hgk hkb hne' v hv hkv
    exact lam_preserves_all hp hL hpos hbr (by omega) (by omega) hIH hj0 hgk hkb hne' hv (by omega)
  have hLam0 : ∀ k j : ℕ, ¬ g ∣ k → k ≤ d - 2 →
      lamEnt P (cycProj L' jtSeries f) k j = 0 := by
    intro k j hgk hkb
    rw [lamEnt, map_sub, hpos j k hgk hkb, sub_self]
  have GPres := gpres_of_weight hp S hdp hd hL' f hf hc1 hLam0 hLamP GW
  exact no_second_rise_three hp S hd hgd hdp hrp hgr hr0 hrd hJ f hXA hHB hGpf hG0 hT hvm hmd h3
    hM hV GPres

end SkewRestorationClock.Domino
