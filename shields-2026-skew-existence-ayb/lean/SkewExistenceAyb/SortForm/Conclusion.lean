/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.SortedConst
import SkewExistenceAyb.SortForm.Unsort

/-!
# A same-horizon sort leaves a gridded ratio

The end of `subsec:reverse-sort`: "Consequently the old quotient itself is gridded at `e p`."
For a same-horizon sort in the layout of the paper with `N % f < r₁`, whose sorted pair is on a
common template of pitch `f` with a primitive outer arrow, the ratio of the unsorted pair is on the
`f`-grid.  The lists of the class on the selected slot, if any, are a hypothesis.

Conditional on three statements of the companion paper and on `OrientedBelow N'`.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-- **The unsorted pair is gridded at the pitch of the sorted chart.** -/
theorem sorted_pair_gridded (hPitch : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N' : ℕ} (hN' : OrientedBelow N')
    {A B D E F G : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (co : cellSchur A = cellSchur B)
    {N p r₁ r₂ f w M : ℕ} (sA : span A = N) (sD : span D = N) (sE : span E = N)
    (r₁p : r₁ < p) (r₂p : r₂ < p) (ne : r₁ ≠ r₂) (r₁0 : 0 < r₁) (r₂0 : 0 < r₂)
    (end₁ : N % p ≠ r₁) (end₂ : N % p ≠ r₂)
    (same : ∀ t, p * t + r₁ < N ↔ p * t + r₂ < N)
    (grid : ∀ j ≤ N, ¬p ∣ j → coeff j (ratio hA hB) = 0)
    (DX : ∀ k ≤ N, bit D .X k = bit A .X k) (EX : ∀ k ≤ N, bit E .X k = bit B .X k)
    (DY : ∀ k ≤ N, bit D .Y k =
      if k < N ∧ k % p = r₁ then min (bit A .Y k) (bit A .Y (k / p * p + r₂))
      else if k < N ∧ k % p = r₂ then max (bit A .Y (k / p * p + r₁)) (bit A .Y k)
      else bit A .Y k)
    (EY : ∀ k ≤ N, bit E .Y k =
      if k < N ∧ k % p = r₁ then min (bit B .Y k) (bit B .Y (k / p * p + r₂))
      else if k < N ∧ k % p = r₂ then max (bit B .Y (k / p * p + r₁)) (bit B .Y k)
      else bit B .Y k)
    (evenp : Even p) (odd₁ : Odd r₁) (even₂ : Even r₂) (pf : p ∣ f) (hf : f ≠ 0) (hw : w < f)
    (hN : N = M * f + w) (M0 : 0 < M) (sF : span F = M) (sG : span G = M)
    (hco : cellSchur F = cellSchur G) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (labY : pY.1 = .Y) (labX : pX.1 = .Y) (hne : pY ≠ pX) (evenY : Even pY.2)
    (evenX : Even pX.2) (evenw : Even w) (wr : w < r₁)
    (unselX : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ 0 c) ≠ pX)
    (portD : ∀ j ≤ M, bit D pY.1 (j * f + pY.2) = bit F .Y j ∧
      bit D pX.1 (j * f + pX.2) = bit F .X j)
    (portE : ∀ j ≤ M, bit E pY.1 (j * f + pY.2) = bit G .Y j ∧
      bit E pX.1 (j * f + pX.2) = bit G .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit D l k = c ∧ bit E l k = c)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate E) k ∧ wordY P' k = wordY (rotate E) k)
    (hne' : ¬IsTranslate F G) (prim : gridDivisor hF hG = 1) (hsp : 2 * M ≤ N')
    (first : ∀ c ∈ classes p f r₁,
      classList A N f p r₁ r₂ 0 c 0 = classList B N f p r₁ r₂ 0 c 0)
    (selected : ∀ c ∈ classes p f r₁, (Label.Y, donorRes f p r₂ 0 c) = pY → ∀ j < M,
      classList A N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0 ∧
        classList B N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0) :
    ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hA hB) = 0 := by
  classical
  have p0 : 0 < p := by omega
  have f0 : 0 < f := Nat.pos_of_ne_zero hf
  have cDE := (sort_coequal_shift hA hB hD hE co (e := 0) sA sD sE r₁p r₂p ne r₁0 r₂0 end₁ end₂
    (by simpa using same) grid DX EX (by simpa using DY) (by simpa using EY)).1
  have sD' : span D = M * f + w := sD.trans hN
  have sE' : span E = M * f + w := sE.trans hN
  have cls : ∀ c ∈ classes p f r₁, c < f ∧ c % p = r₁ := fun c hc => by
    rwa [classes, mem_filter, mem_range] at hc
  have ages : ∀ c ∈ classes p f r₁, lastAge N f p r₂ 0 c < M := fun c hc =>
    hN ▸ lastAge_lt M0 r₂p pf wr hc
  -- the lists of every class are one constant list
  have const : ∀ c ∈ classes p f r₁, ∀ j < M,
      classList A N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0 ∧
        classList B N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0 := by
    intro c hc
    by_cases sel : (Label.Y, donorRes f p r₂ 0 c) = pY
    · exact selected c hc sel
    exact sorted_lists_const hPitch hfix hfaith hN' hA hB hD hE hF hG co (e := 0) sA sD sE r₁p r₂p
      ne r₁0 r₂0 end₁ end₂ (by simpa using same) grid DX EX (by simpa using DY)
      (by simpa using EY) evenp odd₁ even₂ pf hf hw hN M0 sF sG hco hpY hpX labY labX hne evenY
      evenX evenw unselX portD portE off hP sP pre ages hne' prim hsp hc sel (first c hc)
  -- the sorted pair is gridded at `f`
  obtain ⟨S, -, rel, -⟩ := exists_selected_data hD hE hF hG cDE hf hw sD' sE' sF sG hco hpY hpX
    hne portD portE off
  have gridDE : ∀ j ≤ N, ¬f ∣ j → coeff j (ratio hD hE) = 0 := by
    intro j hj nd
    have d : (X : HField⟦X⟧) ^ (N + 1) ∣ (ratio hD hE - expand f hf S) * mk (uA hD) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [sub_mul, map_sub, ratio_mul, coeff_mk, rel m (by omega), sub_self]
    have u : mk (uA hD) * (mk (uA hD))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)
    have d' := d.mul_right (mk (uA hD))⁻¹
    rw [mul_assoc, u, mul_one, X_pow_dvd_iff] at d'
    have := d' j (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [this, coeff_expand_of_not_dvd f hf S nd]
  -- the moved classes
  set Cm := (classes p f r₁).filter fun c => classList A N f p r₁ r₂ 0 c 0 = 1 with hCm
  have tau : ∀ c ∈ classes p f r₁, partner p r₂ 0 c / f = 0 := by
    intro c hc
    obtain ⟨cf, cp⟩ := cls c hc
    obtain ⟨m, hm⟩ := pf
    have h1 : c / p < m := (Nat.div_lt_iff_lt_mul p0).2 (by rw [mul_comm]; omega)
    have h2 : (c / p + 1) * p ≤ m * p := Nat.mul_le_mul_right p h1
    rw [add_mul, one_mul, mul_comm m] at h2
    refine Nat.div_eq_of_lt ?_
    rw [partner, Nat.add_zero]
    omega
  have moves : ∀ (C : Diagram), (∀ c ∈ classes p f r₁, ∀ j < M,
      classList C N f p r₁ r₂ 0 c j = classList A N f p r₁ r₂ 0 c 0) →
      ∀ k < N, k % p = r₁ → (moved C p r₁ r₂ 0 k ↔ k % f ∈ Cm) := by
    intro C hC k kN kp
    have kc : k % f ∈ classes p f r₁ :=
      mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ f0), (Nat.mod_mod_of_dvd k pf).trans kp⟩
    have kdec : k / f * f + k % f = k := Nat.div_add_mod' k f
    have wc : w < k % f := by
      have h1 : r₁ ≤ k % f := by
        rw [← kp, ← Nat.mod_mod_of_dvd k pf]
        exact Nat.mod_le _ _
      omega
    have aM : k / f < M := by
      by_contra c
      have := Nat.mul_le_mul_right f (show M ≤ k / f by omega)
      omega
    have val : classList C N f p r₁ r₂ 0 (k % f) (k / f)
        = if moved C p r₁ r₂ 0 k then 1 else 0 := by
      rw [classList, tau _ kc, Nat.sub_zero, kdec]
      simp only [Nat.zero_le, kN, true_and]
    have h1 := hC _ kc _ aM
    rw [val] at h1
    rw [hCm, mem_filter, ← h1]
    refine ⟨fun m => ⟨kc, by rw [ite_eq_left m]⟩, fun h => ?_⟩
    by_contra c
    rw [ite_eq_right c] at h
    exact zero_ne_one h.2
  exact unsort_grid hA hB hD hE co cDE sA sD r₁p r₂p ne r₁0 r₂0 end₁ end₂ same pf DX EX DY EY
    gridDE Cm (fun c hc => cls c (mem_filter.1 hc).1)
    (moves A fun c hc j hj => (const c hc j hj).1)
    (moves B fun c hc j hj => (const c hc j hj).2)

end SkewExistenceAyb.PhaseCoords.SortForm
