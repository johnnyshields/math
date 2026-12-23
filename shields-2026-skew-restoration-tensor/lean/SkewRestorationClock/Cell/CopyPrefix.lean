/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyPrefix.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyHeads

/-!
# A cut makes the prefix block of `P` the projection of the prefix board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`): the border board `Z` of top `t` is a prefix board of the mate, and
the blocks of its projection on the first heads are those of the mate.

Let `L` be the padded inverse of a selection of `toep n H` with the cut `L x z = 0` for `x ≤ t < z`.

* `prefix_inv`: the principal block `prefL L` on `[0, t]` is the padded inverse of the selection
  within `[0, t]` of `toep (t+1) H`;
* `uSer_prefix`: `U` of the mate and of the prefix board agree through degree `t`;
* `bigP_prefix`: `P` of the mate and of the prefix board agree on `[0, t]²`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n t : ℕ}

/-- The principal block of `L` on `[0, t]`. -/
def prefL (L : Matrix (Fin n) (Fin n) K) (ht : t < n) : Matrix (Fin (t + 1)) (Fin (t + 1)) K :=
  L.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))

/-- The selection within `[0, t]`. -/
def prefC (C : Finset (Fin n)) (ht : t < n) : Finset (Fin (t + 1)) :=
  Finset.univ.filter fun c => Fin.castLE (by omega : t + 1 ≤ n) c ∈ C

theorem mem_prefC {C : Finset (Fin n)} (ht : t < n) {c : Fin (t + 1)} :
    c ∈ prefC C ht ↔ Fin.castLE (by omega : t + 1 ≤ n) c ∈ C := by
  simp [prefC]

theorem sum_fin_cast (ht : t < n) (G : Fin n → K) (hG : ∀ x : Fin n, t < (x : ℕ) → G x = 0) :
    ∑ x, G x = ∑ i : Fin (t + 1), G (Fin.castLE (by omega) i) := by
  have h := Finset.sum_map Finset.univ (Fin.castLEEmb (by omega : t + 1 ≤ n)) G
  calc ∑ x, G x = ∑ x ∈ Finset.univ.map (Fin.castLEEmb (by omega : t + 1 ≤ n)), G x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hG x ?_).symm
        by_contra hc
        apply hx
        rw [Finset.mem_map]
        exact ⟨⟨x, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = _ := h

theorem sum_sel_cast (ht : t < n) (S : Finset (Fin n)) (F : Fin n → K)
    (hF : ∀ x : Fin n, t < (x : ℕ) → F x = 0) :
    ∑ x ∈ S, F x = ∑ i ∈ prefC S ht, F (Fin.castLE (by omega) i) := by
  classical
  have h1 : ∑ x ∈ S, F x = ∑ x : Fin n, if x ∈ S then F x else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext x; simp
  rw [h1, sum_fin_cast ht _ (fun x hx => by simp [hF x hx]), prefC, Finset.sum_filter]

theorem toep_pref (H : K⟦X⟧) (ht : t < n) (i c : Fin (t + 1)) :
    toep (t + 1) H i c = toep n H (Fin.castLE (by omega) i) (Fin.castLE (by omega) c) := by
  rw [toep_apply, toep_apply]
  simp only [Fin.coe_castLE]

/-- **The principal block of a cut padded inverse is the padded inverse of the prefix board.** -/
theorem prefix_inv {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (hL : IsPaddedInverse (toep n H) L C I) (ht : t < n)
    (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0) :
    IsPaddedInverse (toep (t + 1) H) (prefL L ht) (prefC C ht) (prefC I ht) := by
  have hcast : ∀ a b : Fin (t + 1), (Fin.castLE (by omega : t + 1 ≤ n) a =
      Fin.castLE (by omega : t + 1 ≤ n) b) ↔ a = b := fun a b => Fin.castLE_inj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc i
    exact hL.row_eq_zero _ (fun h => hc ((mem_prefC ht).2 h)) _
  · intro c i hi
    exact hL.col_eq_zero _ _ (fun h => hi ((mem_prefC ht).2 h))
  · intro c hc c' hc'
    have h := hL.left _ ((mem_prefC ht).1 hc) _ ((mem_prefC ht).1 hc')
    rw [sum_sel_cast ht I _ (fun x hx => by
      rw [hcut _ _ (by simp only [Fin.coe_castLE]; have := c.2; omega) hx, zero_mul])] at h
    simp only [prefL, Matrix.submatrix_apply, toep_pref H ht, hcast] at h ⊢
    exact h
  · intro i hi i' hi'
    have h := hL.right _ ((mem_prefC ht).1 hi) _ ((mem_prefC ht).1 hi')
    rw [sum_sel_cast ht C _ (fun x hx => by
      rw [toep_apply, if_neg (by simp only [Fin.coe_castLE]; have := i.2; omega), zero_mul])] at h
    simp only [prefL, Matrix.submatrix_apply, toep_pref H ht, hcast] at h ⊢
    exact h

/-- **`U` of the mate and of the prefix board agree through degree `t`.** -/
theorem uSer_prefix [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} (ht : t < n)
    (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0) {c : ℕ} (hc : c ≤ t) :
    coeff c (uSer H L) = coeff c (uSer H (prefL L ht)) := by
  have hcn : c < n := by omega
  have hct : c < t + 1 := by omega
  rw [uSer, uSer, coeff_mk, coeff_mk, dif_pos hcn, dif_pos hct]
  simp only [borderU, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have e0 : (⟨c, hcn⟩ : Fin n) = Fin.castLE (by omega : t + 1 ≤ n) ⟨c, hct⟩ := Fin.ext rfl
  have e1 : (Pi.single (0 : Fin n) (1 : K) : Fin n → K) ⟨c, hcn⟩ =
      (Pi.single (0 : Fin (t + 1)) (1 : K) : Fin (t + 1) → K) ⟨c, hct⟩ := by
    by_cases h : c = 0
    · subst h; simp [Pi.single_apply]
    · have h1 : (⟨c, hcn⟩ : Fin n) ≠ 0 := fun e => h (by simpa using congrArg Fin.val e)
      have h2 : (⟨c, hct⟩ : Fin (t + 1)) ≠ 0 := fun e => h (by simpa using congrArg Fin.val e)
      simp [Pi.single_apply, h1, h2]
  rw [e1]
  congr 1
  rw [sum_fin_cast ht (fun i => L ⟨c, hcn⟩ i * toep n H i 0) (fun x hx => by
    rw [hcut _ _ (by simp only; omega) hx, zero_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [prefL, Matrix.submatrix_apply, toep_pref H ht, e0]
  rfl

theorem inv_agree {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) {k : ℕ}
    (h : ∀ j, j ≤ k → coeff j a = coeff j b) : coeff k a⁻¹ = coeff k b⁻¹ := by
  have hdiv : (X : K⟦X⟧) ^ (k + 1) ∣ a - b := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, h n (by omega), sub_self]
  obtain ⟨e, he⟩ := hdiv
  have e1 : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel a ha
  have e2 : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel b hb
  have : a⁻¹ = b⁻¹ + X ^ (k + 1) * (-(a⁻¹ * b⁻¹ * e)) := by
    linear_combination (b⁻¹) * e1 - (a⁻¹) * e2 - (a⁻¹ * b⁻¹) * he
  rw [this, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem toep_pref_agree {g g' : K⟦X⟧} (ht : t < n) (h : ∀ j, j ≤ t → coeff j g = coeff j g')
    (a b : Fin (t + 1)) :
    toep n g (Fin.castLE (by omega) a) (Fin.castLE (by omega) b) = toep (t + 1) g' a b := by
  rw [toep_apply, toep_apply]
  simp only [Fin.coe_castLE]
  split_ifs with hb
  · exact h _ (by have := a.2; omega)
  · rfl

/-- **`P` of the mate and of the prefix board agree on `[0, t]²`.** -/
theorem bigP_prefix [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (hL : IsPaddedInverse (toep n H) L C I) (h0 : (0 : Fin n) ∉ C) (ht : t < n)
    (hcut : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0) (x z : Fin (t + 1)) :
    bigP H L (Fin.castLE (by omega) x) (Fin.castLE (by omega) z) =
      bigP H (prefL L ht) x z := by
  have hU1 : constantCoeff (uSer H L) = 1 := constantCoeff_uSer hL h0
  have hU1' : constantCoeff (uSer H (prefL L ht)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← uSer_prefix ht hcut (Nat.zero_le _),
      coeff_zero_eq_constantCoeff_apply, hU1]
  have hagU : ∀ j, j ≤ t → coeff j (uSer H L) = coeff j (uSer H (prefL L ht)) :=
    fun j hj => uSer_prefix ht hcut hj
  have hagUi : ∀ j, j ≤ t → coeff j (uSer H L)⁻¹ = coeff j (uSer H (prefL L ht))⁻¹ :=
    fun j hj => inv_agree (by rw [hU1]; exact one_ne_zero) (by rw [hU1']; exact one_ne_zero)
      (fun i hi => hagU i (by omega))
  have hagV : ∀ j, j ≤ t → coeff j (H * uSer H L) = coeff j (H * uSer H (prefL L ht)) :=
    fun j hj => coeff_mul_congr_right H _ _ (m := j) (fun b hb => hagU b (by omega))
  unfold bigP
  rw [mul3_apply, mul3_apply]
  rw [sum_fin_cast ht _ (fun x' hx' => Finset.sum_eq_zero fun z' _ => by
    rw [toep_apply, if_neg (by simp only [Fin.coe_castLE]; have := x.2; omega), zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_cast ht _ (fun z' hz' => by
    rw [hcut _ _ (by simp only [Fin.coe_castLE]; have := i.2; omega) hz', mul_zero, zero_mul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toep_pref_agree ht hagUi, toep_pref_agree ht hagV]
  rfl

end SkewRestorationClock.Cell
