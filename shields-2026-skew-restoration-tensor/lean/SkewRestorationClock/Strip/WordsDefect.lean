/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsDefect.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsShift

/-!
# The defect of the translation law at a cap slot

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
private squares repeat on the strip with the same exterior gauges."

Let `L` be a padded inverse of `M_H` on `(C, I)`, `u` a strip signal (`u` supported on `C ∪ {0}`,
`H u` vanishing on `I`), `T = M_{z^s}`, and `w` a vector with `w_0 = 0`.  If the selections are
closed under the shift except at one position `t₀`, then `L T w - T L w` is a multiple of the
shifted
signal `T u`:

* `shift_defect_col`: the column `t₀ ∈ C` has `t₀ + s ∉ C` (the rows are closed);
* `shift_defect_row`: the row `t₀ + s ∈ I` has `t₀ ∉ I` (the columns are closed).

`projOpOf_entry_shift_defect_col`, `projOpOf_entry_shift_defect_row`: hence `P(i, j + s) = P(i -
s, j)`
for `j > 0` and every row `i ≠ s` (the row `s` carries the multiple of `M_{1/u} T u = e_s`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section Defect

variable {K : Type*} [Field K] {m : ℕ} {H u : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- The index `c - s`. -/
def dn (c : Fin (m + 1)) (s : ℕ) : Fin (m + 1) := ⟨(c : ℕ) - s, lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩

theorem dn_val (c : Fin (m + 1)) (s : ℕ) : ((dn c s : Fin (m + 1)) : ℕ) = (c : ℕ) - s := rfl

theorem dn_eq_zero_iff (c : Fin (m + 1)) (s : ℕ) : dn c s = 0 ↔ (c : ℕ) - s = 0 := by
  rw [Fin.ext_iff, dn_val]; simp

theorem shift_apply' (s : ℕ) (v : Fin (m + 1) → K) (k : Fin (m + 1)) :
    (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ v) k = if s ≤ (k : ℕ) then v (dn k s) else 0 := by
  rw [shiftMat_mulVec]
  split_ifs <;> rfl

/-- A vector supported on `C` is determined by the values of its image on `I`. -/
theorem eq_of_supp_of_image (hL : IsPaddedInverse (mulMat m H) L C I) {z v : Fin (m + 1) → K}
    (hz : ∀ c ∉ C, z c = 0) (h : ∀ k ∈ I, (mulMat m H *ᵥ z) k = v k) : L *ᵥ v = z := by
  have h1 : L *ᵥ (mulMat m H *ᵥ z) = z := mulVec_eq_of_supp hL hz
  have h2 : L *ᵥ (v - mulMat m H *ᵥ z) = 0 :=
    mulVec_eq_zero_of_vanish hL.col_eq_zero (fun k hk => by simp [Pi.sub_apply, h k hk])
  rw [Matrix.mulVec_sub, sub_eq_zero] at h2
  rw [h2, h1]

theorem hd1 (s : ℕ) (k : Fin (m + 1)) (hk : s ≤ (k : ℕ)) :
    (k : ℕ) = ((dn k s : Fin (m + 1)) : ℕ) + s := by
  rw [dn_val]; omega

variable (hL : IsPaddedInverse (mulMat m H) L C I) (hs : IsStripSignal m C I H u)
  (hH0 : constantCoeff H ≠ 0)

include hL hs hH0

omit hL in
/-- `V = H u` at `0`. -/
theorem coeff_zero_Hu : coeff 0 (H * u) ≠ 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul]
  exact mul_ne_zero hH0 hs.const_ne

omit hH0 in
theorem shift_defect_col (s : ℕ) (hs0 : 0 < s) (hsm : s ≤ m) (t0 : Fin (m + 1))
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C ∨ c = t0)
    (hsC : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∈ C ∨ (t0 : ℕ) = 0)
    (hsI : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∉ I)
    (w : Fin (m + 1) → K) (hw0 : w 0 = 0) :
    ∃ κ : K, L *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (L *ᵥ w) +
        κ • (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u) := by
  set x := L *ᵥ w with hx
  set uv := coeffVec m u with huv
  have hxs : ∀ c ∉ C, x c = 0 := fun c hc => by
    simp only [hx, Matrix.mulVec, dotProduct, hL.row_eq_zero c hc, zero_mul, Finset.sum_const_zero]
  have hx0 : x 0 = 0 := hxs 0 hs.zero_notMem
  have hMu : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ uv) k = coeff (k : ℕ) (H * u) := by
    intro k; rw [huv, mulMat_mulVec, coeffVec_apply]
  have hTu : ∀ k : Fin (m + 1), ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv) k =
      if s ≤ (k : ℕ) then coeff ((k : ℕ) - s) u else 0 := by
    intro k; rw [shift_apply']
    by_cases h : s ≤ (k : ℕ)
    · simp only [h, if_true, huv, coeffVec_apply, dn_val]
    · simp only [h, if_false]
  have hMTu : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) k =
      if s ≤ (k : ℕ) then coeff ((k : ℕ) - s) (H * u) else 0 := by
    intro k
    rw [mulMat_shift_comm, shift_apply']
    simp only [hMu, dn_val]
  have hMTx : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x)) k =
      if s ≤ (k : ℕ) then ((mulMat m H) *ᵥ x) (dn k s) else 0 := by
    intro k
    rw [mulMat_shift_comm, shift_apply']
  have hTx : ∀ k : Fin (m + 1), ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x) k = if s ≤ (k : ℕ) then x (dn k s) else 0 := by
    intro k; rw [shift_apply']
  have hMx : ∀ k ∈ I, ((mulMat m H) *ᵥ x) k = w k := fun k hk => mulMat_mulVec_solve_of_mem hL hk w
  have hMTu_I : ∀ k ∈ I, ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) k = 0 := by
    intro k hk
    rw [hMTu k]
    by_cases h : s ≤ (k : ℕ)
    · rw [if_pos h]
      have hk' : dn k s ≠ 0 := by
        intro e
        rw [dn_eq_zero_iff] at e
        exact hsI k (by omega) hk
      have hkI := hI k hk (dn k s) (hd1 s k h).symm hk'
      have := hs.vanish (dn k s) hkI
      simpa [dn_val] using this
    · rw [if_neg h]
  have hut : coeff (t0 : ℕ) u ≠ 0 := by
    by_cases ht : (t0 : ℕ) = 0
    · rw [ht]
      have := hs.const_ne
      rwa [← coeff_zero_eq_constantCoeff_apply] at this
    · intro hz
      have hsuppC : ∀ c ∉ C, ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv) c = 0 := by
        intro c hc
        rw [hTu c]
        by_cases h : s ≤ (c : ℕ)
        · rw [if_pos h]
          by_cases hmem : dn c s ∈ C
          · rcases hC _ hmem c (hd1 s c h) with h1 | h1
            · exact absurd h1 hc
            · have : (c : ℕ) - s = (t0 : ℕ) := by rw [← dn_val, h1]
              rw [this]; exact hz
          · by_cases h0 : (c : ℕ) - s = 0
            · rcases hsC c (by omega) with h1 | h1
              · exact absurd h1 hc
              · exact absurd h1 ht
            · exact hs.supp _ (by rw [Ne, dn_eq_zero_iff]; exact h0) hmem
        · rw [if_neg h]
      have hz0 : L *ᵥ (0 : Fin (m + 1) → K) = (mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv :=
        eq_of_supp_of_image hL hsuppC (fun k hk => by rw [hMTu_I k hk]; rfl)
      rw [Matrix.mulVec_zero] at hz0
      have h1 := congrFun hz0 ⟨s, by omega⟩
      rw [hTu] at h1
      simp only [le_refl, if_true, Nat.sub_self, Pi.zero_apply] at h1
      exact hs.const_ne (by rw [← coeff_zero_eq_constantCoeff_apply]; exact h1.symm)
  refine ⟨-(x t0) / coeff (t0 : ℕ) u, ?_⟩
  set κ := -(x t0) / coeff (t0 : ℕ) u with hκ
  have hz1 : ∀ c ∉ C, ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x + κ • ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) c = 0 := by
    intro c hc
    rw [Pi.add_apply, Pi.smul_apply, hTx c, hTu c]
    by_cases h : s ≤ (c : ℕ)
    · rw [if_pos h, if_pos h]
      by_cases hmem : dn c s ∈ C
      · rcases hC _ hmem c (hd1 s c h) with h1 | h1
        · exact absurd h1 hc
        · have e1 : (c : ℕ) - s = (t0 : ℕ) := by rw [← dn_val, h1]
          rw [h1, e1, smul_eq_mul, hκ]
          field_simp
          ring
      · rw [hxs _ hmem, zero_add, smul_eq_mul]
        by_cases h0 : (c : ℕ) - s = 0
        · rcases hsC c (by omega) with h1 | h1
          · exact absurd h1 hc
          · have : t0 = 0 := Fin.ext (by simpa using h1)
            rw [hκ, this, hx0]; simp
        · have e := hs.supp (dn c s) (by rw [Ne, dn_eq_zero_iff]; exact h0) hmem
          rw [dn_val] at e
          rw [e, mul_zero]
    · rw [if_neg h, if_neg h]; simp
  have hz2 : ∀ k ∈ I, ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x + κ • ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv))) k = ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ w) k := by
    intro k hk
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hMTx k, hMTu k,
      shift_apply']
    by_cases h : s ≤ (k : ℕ)
    · rw [if_pos h, if_pos h, if_pos h]
      have hk' : dn k s ≠ 0 := by
        intro e
        rw [dn_eq_zero_iff] at e
        exact hsI k (by omega) hk
      have hkI := hI k hk _ (hd1 s k h).symm hk'
      have e := hs.vanish (dn k s) hkI
      rw [dn_val] at e
      rw [hMx _ hkI, e]; simp
    · rw [if_neg h, if_neg h, if_neg h]; simp
  exact (eq_of_supp_of_image hL hz1 hz2)

theorem shift_defect_row (s : ℕ) (hs0 : 0 < s) (hsm : s ≤ m) (t0 : Fin (m + 1))
    (hI : ∀ k ∈ I, ∀ k' : Fin (m + 1), (k' : ℕ) + s = k → k' ≠ 0 → k' ∈ I ∨ k' = t0)
    (hC : ∀ c ∈ C, ∀ k : Fin (m + 1), (k : ℕ) = c + s → k ∈ C)
    (hsC : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∈ C ∨ (t0 : ℕ) = 0)
    (hsI : ∀ k : Fin (m + 1), (k : ℕ) = s → k ∈ I → (t0 : ℕ) = 0)
    (w : Fin (m + 1) → K) (hw0 : w 0 = 0) :
    ∃ κ : K, L *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (L *ᵥ w) +
        κ • (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u) := by
  set x := L *ᵥ w with hx
  set uv := coeffVec m u with huv
  have hxs : ∀ c ∉ C, x c = 0 := fun c hc => by
    simp only [hx, Matrix.mulVec, dotProduct, hL.row_eq_zero c hc, zero_mul, Finset.sum_const_zero]
  have hx0 : x 0 = 0 := hxs 0 hs.zero_notMem
  have hMx0 : ((mulMat m H) *ᵥ x) 0 = 0 :=
    mulMat_mulVec_low H 1 x (fun c hc => by
      have : c = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this]; exact hx0) 0 (by simp)
  have hMu : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ uv) k = coeff (k : ℕ) (H * u) := by
    intro k; rw [huv, mulMat_mulVec, coeffVec_apply]
  have hTu : ∀ k : Fin (m + 1), ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv) k =
      if s ≤ (k : ℕ) then coeff ((k : ℕ) - s) u else 0 := by
    intro k; rw [shift_apply']
    by_cases h : s ≤ (k : ℕ)
    · simp only [h, if_true, huv, coeffVec_apply, dn_val]
    · simp only [h, if_false]
  have hMTu : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) k =
      if s ≤ (k : ℕ) then coeff ((k : ℕ) - s) (H * u) else 0 := by
    intro k
    rw [mulMat_shift_comm, shift_apply']
    simp only [hMu, dn_val]
  have hMTx : ∀ k : Fin (m + 1), ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x)) k =
      if s ≤ (k : ℕ) then ((mulMat m H) *ᵥ x) (dn k s) else 0 := by
    intro k
    rw [mulMat_shift_comm, shift_apply']
  have hTx : ∀ k : Fin (m + 1), ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x) k =
      if s ≤ (k : ℕ) then x (dn k s) else 0 := by
    intro k; rw [shift_apply']
  have hMx : ∀ k ∈ I, ((mulMat m H) *ᵥ x) k = w k := fun k hk => mulMat_mulVec_solve_of_mem hL hk w
  have hVt : coeff (t0 : ℕ) (H * u) ≠ 0 := by
    by_cases ht : (t0 : ℕ) = 0
    · rw [ht]; exact coeff_zero_Hu hs hH0
    · intro hz
      have hsuppC : ∀ c ∉ C, ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv) c = 0 := by
        intro c hc
        rw [hTu c]
        by_cases h : s ≤ (c : ℕ)
        · rw [if_pos h]
          by_cases hmem : dn c s ∈ C
          · exact absurd (hC _ hmem c (hd1 s c h)) hc
          · by_cases h0 : (c : ℕ) - s = 0
            · rcases hsC c (by omega) with h1 | h1
              · exact absurd h1 hc
              · exact absurd h1 ht
            · have e := hs.supp (dn c s) (by rw [Ne, dn_eq_zero_iff]; exact h0) hmem
              rw [dn_val] at e
              exact e
        · rw [if_neg h]
      have hMTu_I : ∀ k ∈ I, ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) k = 0 := by
        intro k hk
        rw [hMTu k]
        by_cases h : s ≤ (k : ℕ)
        · rw [if_pos h]
          by_cases hk' : dn k s = 0
          · rw [dn_eq_zero_iff] at hk'
            exact absurd (hsI k (by omega) hk) ht
          · rcases hI k hk (dn k s) (hd1 s k h).symm hk' with hkI | hkt
            · have e := hs.vanish (dn k s) hkI
              rw [dn_val] at e
              exact e
            · have : (k : ℕ) - s = (t0 : ℕ) := by rw [← dn_val, hkt]
              rw [this]; exact hz
        · rw [if_neg h]
      have hz0 : L *ᵥ (0 : Fin (m + 1) → K) = (mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv :=
        eq_of_supp_of_image hL hsuppC (fun k hk => by rw [hMTu_I k hk]; rfl)
      rw [Matrix.mulVec_zero] at hz0
      have h1 := congrFun hz0 ⟨s, by omega⟩
      rw [hTu] at h1
      simp only [le_refl, if_true, Nat.sub_self, Pi.zero_apply] at h1
      exact hs.const_ne (by rw [← coeff_zero_eq_constantCoeff_apply]; exact h1.symm)
  refine ⟨(w t0 - ((mulMat m H) *ᵥ x) t0) / coeff (t0 : ℕ) (H * u), ?_⟩
  set κ := (w t0 - ((mulMat m H) *ᵥ x) t0) / coeff (t0 : ℕ) (H * u) with hκ
  have hκ0 : (t0 : ℕ) = 0 → κ = 0 := by
    intro h
    have : t0 = 0 := Fin.ext (by simpa using h)
    rw [hκ, this, hw0, hMx0]; simp
  have hz1 : ∀ c ∉ C,
      ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x + κ • ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv)) c = 0 := by
    intro c hc
    rw [Pi.add_apply, Pi.smul_apply, hTx c, hTu c]
    by_cases h : s ≤ (c : ℕ)
    · rw [if_pos h, if_pos h]
      have hmem : dn c s ∉ C := fun hm' => hc (hC _ hm' c (hd1 s c h))
      rw [hxs _ hmem, zero_add, smul_eq_mul]
      by_cases h0 : (c : ℕ) - s = 0
      · rcases hsC c (by omega) with h1 | h1
        · exact absurd h1 hc
        · rw [hκ0 h1, zero_mul]
      · have e := hs.supp (dn c s) (by rw [Ne, dn_eq_zero_iff]; exact h0) hmem
        rw [dn_val] at e
        rw [e, mul_zero]
    · rw [if_neg h, if_neg h]; simp
  have hz2 : ∀ k ∈ I, ((mulMat m H) *ᵥ ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ x +
      κ • ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ uv))) k = ((mulMat m ((X : K⟦X⟧) ^ s)) *ᵥ w) k := by
    intro k hk
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hMTx k, hMTu k,
      shift_apply']
    by_cases h : s ≤ (k : ℕ)
    · rw [if_pos h, if_pos h, if_pos h]
      by_cases hkt : dn k s = t0
      · have e : (k : ℕ) - s = (t0 : ℕ) := by rw [← dn_val, hkt]
        rw [hkt, e, smul_eq_mul, hκ]
        field_simp
        ring
      · have hk' : dn k s ≠ 0 := by
          intro e
          rw [dn_eq_zero_iff] at e
          have := hsI k (by omega) hk
          exact hkt (Fin.ext (by rw [dn_val]; omega))
        rcases hI k hk (dn k s) (hd1 s k h).symm hk' with hkI | hkt'
        · have e := hs.vanish (dn k s) hkI
          rw [dn_val] at e
          rw [hMx _ hkI, e]; simp
        · exact absurd hkt' hkt
    · rw [if_neg h, if_neg h, if_neg h]; simp
  exact (eq_of_supp_of_image hL hz1 hz2)

omit hL hH0 in
/-- **The entries across a shift from the defect law.**  If `L T w = T L w + κ_w T u` for every `w`
with `w_0 = 0`, then `P(i, j + s) = P(i - s, j)` for `j > 0` and every row `i ≠ s`. -/
theorem projOpOf_entry_shift_of_defect (s : ℕ)
    (hdef : ∀ w : Fin (m + 1) → K, w 0 = 0 → ∃ κ : K,
      L *ᵥ (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ w) = mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (L *ᵥ w) +
        κ • (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ coeffVec m u))
    (j k : Fin (m + 1)) (hj : 1 ≤ (j : ℕ)) (hk : (k : ℕ) = j + s) (i : Fin (m + 1))
    (hi : (i : ℕ) ≠ s) :
    projOpOf L H u i k = if s ≤ (i : ℕ) then projOpOf L H u (dn i s) j else 0 := by
  set w := mulMat m (H * u) *ᵥ (Pi.single j 1 : Fin (m + 1) → K) with hw
  have hw0 : w 0 = 0 :=
    mulMat_mulVec_low (H * u) (j : ℕ) (Pi.single j 1) (fun c hc => by
      have : c ≠ j := fun e => by rw [e] at hc; omega
      simp [Pi.single_apply, this]) 0 (by rw [Fin.val_zero]; omega)
  obtain ⟨κ, hκ⟩ := hdef w hw0
  have hinv : mulMat m u⁻¹ *ᵥ coeffVec m u = Pi.single 0 1 := by
    rw [mulMat_mulVec, PowerSeries.inv_mul_cancel _ hs.const_ne]
    funext r
    simp only [coeffVec_apply, coeff_one, Pi.single_apply]
    by_cases h : r = 0
    · simp [h]
    · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext (by simpa using h'))
      simp [h, this]
  have key : projOpOf L H u *ᵥ (Pi.single k 1 : Fin (m + 1) → K) =
      mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (projOpOf L H u *ᵥ (Pi.single j 1 : Fin (m + 1) → K)) +
        κ • (mulMat m ((X : K⟦X⟧) ^ s) *ᵥ (Pi.single 0 1 : Fin (m + 1) → K)) := by
    rw [← shiftMat_single s j k hk, ← hinv]
    simp only [projOpOf, ← Matrix.mulVec_mulVec]
    rw [mulMat_shift_comm (H * u) s, ← hw, hκ, Matrix.mulVec_add, Matrix.mulVec_smul,
      mulMat_shift_comm u⁻¹ s, mulMat_shift_comm u⁻¹ s]
  have := congrFun key i
  rw [mulVec_single_apply', Pi.add_apply, Pi.smul_apply, shift_apply', shift_apply'] at this
  rw [this]
  by_cases h : s ≤ (i : ℕ)
  · rw [if_pos h, if_pos h, if_pos h, mulVec_single_apply']
    have : (Pi.single 0 1 : Fin (m + 1) → K) (dn i s) = 0 := by
      have : dn i s ≠ 0 := by
        rw [Ne, dn_eq_zero_iff]; omega
      simp [Pi.single_apply, this]
    rw [this]; simp
  · rw [if_neg h, if_neg h, if_neg h]; simp

end Defect


end SkewRestorationClock.Strip
