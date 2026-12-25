/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Derivation
import SkewExistenceAyb.Boundary.Kernel
import SkewExistenceAyb.Algebra.VisibleRank

/-!
# The last nonzero response: the post rows and two steps of `lem:whole-force`

The post rows and forces of `eq:post-row`, and the two steps of the proofs of `eq:all-forces` and
`lem:whole-force` that use no property of the diagrams.

* `force_separation`: a row over the lower letters whose value on the force uses no letter from
  `b` on vanishes in the columns reaching `b`.
* `level_step`: the descent step of `eq:force-functional`; the top row of the functional
  vanishes.
* `mem_span_of_visible_minimal`: the last step of `lem:whole-force`; a difference of minimal rank
  on its visible entries cannot have the post row outside the line of row zero.

`lem:whole-force` itself is not proved: these steps take as hypotheses what the paper obtains from
the actual gaps, their whole pieces and their stops.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### Letters -/

/-- The elements of `K` using no letter `h_ℓ` with `b ≤ ℓ`. -/
noncomputable def lettersBefore (b : ℕ) : Subfield HField where
  carrier := {x | ∀ ℓ : ℕ+, b ≤ (ℓ : ℕ) → dh ℓ x = 0}
  zero_mem' ℓ _ := dh_zero ℓ
  one_mem' ℓ _ := dh_one ℓ
  add_mem' hx hy ℓ h := by rw [dh_add, hx ℓ h, hy ℓ h, add_zero]
  mul_mem' hx hy ℓ h := by rw [dh_mul, hx ℓ h, hy ℓ h, zero_mul, mul_zero, add_zero]
  neg_mem' hx ℓ h := by rw [dh_neg, hx ℓ h, neg_zero]
  inv_mem' x hx ℓ h := by
    rcases eq_or_ne x 0 with rfl | h0
    · rw [_root_.inv_zero, dh_zero]
    have e := dh_mul ℓ x x⁻¹
    rw [mul_inv_cancel₀ h0, dh_one, hx ℓ h, zero_mul, zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left h0

theorem mem_lettersBefore {b : ℕ} {x : HField} :
    x ∈ lettersBefore b ↔ ∀ ℓ : ℕ+, b ≤ (ℓ : ℕ) → dh ℓ x = 0 := Iff.rfl

theorem hK_mem_lettersBefore {m b : ℕ} (h : m < b) : hK m ∈ lettersBefore b := fun ℓ hℓ => by
  rw [dh_hK, ite_eq_right (by omega)]

theorem lettersBefore_mono {a b : ℕ} (h : a ≤ b) : lettersBefore a ≤ lettersBefore b :=
  fun _ hx ℓ hℓ => hx ℓ (h.trans hℓ)

/-! ### The post rows and forces -/

/-- The post row `(e_w^T M_{1/u} - η e_0^T) L` of `eq:post-row`, for a stop of length `n + 1`. -/
noncomputable def postRow {n : ℕ} (u : PowerSeries HField)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (w : Fin (n + 1)) (η : HField)
    (l : Fin (n + 1)) : HField :=
  (toep n u⁻¹ * L) w l - η * L 0 l

/-- The force `f(l) = [z^{a+l}] H u_{<a}` of `eq:post-row`. -/
noncomputable def postForce (u : PowerSeries HField) (a l : ℕ) : HField :=
  ∑ k ∈ range a, hK (a + l - k) * coeff k u

theorem postForce_eq_coeff (u : PowerSeries HField) (a l : ℕ) :
    postForce u a l = coeff (a + l) (hS * (PowerSeries.trunc a u : PowerSeries HField)) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    postForce]
  symm
  rw [← sum_subset (range_subset_range.2 (by omega : a ≤ a + l + 1))]
  · refine sum_congr rfl fun k hk => ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (mem_range.1 hk), hS,
      PowerSeries.coeff_mk, mul_comm]
  · intro k _ hk
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_right (by simpa using hk),
      zero_mul]

theorem postForce_mem {u : PowerSeries HField} {a l b : ℕ} (hb : a + l < b)
    (hu : ∀ k < a, coeff k u ∈ lettersBefore b) : postForce u a l ∈ lettersBefore b :=
  sum_mem fun k hk => mul_mem (hK_mem_lettersBefore (by omega)) (hu k (mem_range.1 hk))

/-! ### Unit triangularity -/

/-- **The force is unit triangular** in the letters `h_a, h_{a+1}, …`.  A row over the letters
below `a` whose value on the force uses no letter from `b` on vanishes in every column `l` with
`b ≤ a + l`. -/
theorem force_separation {a b n : ℕ} (ha : 0 < a) (hab : a ≤ b) (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (hu : ∀ k < a, coeff k u ∈ lettersBefore a) (R : Fin n → HField)
    (hR : ∀ l, R l ∈ lettersBefore a)
    (h : ∑ l, R l * postForce u a l ∈ lettersBefore b) :
    ∀ l : Fin n, b ≤ a + l.val → R l = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨l0, hl0, hR0⟩ := hne
  obtain ⟨m, hm, max⟩ := (univ.filter fun l : Fin n => b ≤ a + l.val ∧ R l ≠ 0).exists_max_image
    (fun l => l.val) ⟨l0, mem_filter.2 ⟨mem_univ _, hl0, hR0⟩⟩
  obtain ⟨-, hbm, hRm⟩ := mem_filter.1 hm
  set ℓ : ℕ+ := ⟨a + m.val, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = a + m.val := rfl
  have Rd : ∀ l, dh ℓ (R l) = 0 := fun l => hR l ℓ (by omega)
  have fd : ∀ l : Fin n, dh ℓ (R l * postForce u a l) = if l = m then R m else 0 := by
    intro l
    have d : dh ℓ (postForce u a l) = ∑ k ∈ range a,
        (if a + l.val - k = a + m.val then coeff k u else 0) := by
      rw [postForce, dh_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [dh_mul, dh_hK, hu k (mem_range.1 hk) ℓ (by omega), mul_zero, add_zero, hℓv,
        ite_mul, one_mul, zero_mul]
    rw [dh_mul, Rd, zero_mul, zero_add, d]
    split_ifs with hl
    · rw [hl, sum_eq_single 0]
      · rw [ite_eq_left (by omega), u0, mul_one]
      · exact fun k hk hk0 => ite_eq_right (by have := mem_range.1 hk; omega)
      · exact fun h => absurd (mem_range.2 ha) h
    · have hlm : l.val ≠ m.val := fun e => hl (Fin.ext e)
      by_cases hlt : l.val < m.val
      · rw [sum_eq_zero fun k _ => ite_eq_right (by omega), mul_zero]
      · have hz : R l = 0 := by
          by_contra hz
          have hmem : l ∈ univ.filter fun l : Fin n => b ≤ a + l.val ∧ R l ≠ 0 :=
            mem_filter.2 ⟨mem_univ _, by omega, hz⟩
          have h2 : l.val ≤ m.val := max l hmem
          omega
        rw [hz, zero_mul]
  have e := h ℓ (by omega)
  rw [dh_sum, sum_congr rfl fun l _ => fd l, sum_ite_eq' univ m, ite_eq_left (mem_univ _)] at e
  exact hRm e

/-- **The descent step of `eq:all-forces`.**  In the functional `∑_h γ_h R_h f_h = 0` whose
levels below `i` use only letters below `a_i`, the row of level `i` vanishes. -/
theorem level_step {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s) {n : ℕ}
    (a : ι → ℕ) (ha : 0 < a i) (u : ι → PowerSeries HField) (γ : ι → HField)
    (R : ι → Fin n → HField) (u0 : coeff 0 (u i) = 1)
    (hu : ∀ h ∈ s, ∀ k < a h, coeff k (u h) ∈ lettersBefore (a i))
    (hγ : ∀ h ∈ s, γ h ∈ lettersBefore (a i)) (γi : γ i ≠ 0)
    (hR : ∀ h ∈ s, ∀ l, R h l ∈ lettersBefore (a i))
    (gap : ∀ h ∈ s, h ≠ i → a h + n ≤ a i)
    (eq : ∑ h ∈ s, γ h * ∑ l, R h l * postForce (u h) (a h) l = 0) :
    R i = 0 := by
  rw [← add_sum_erase s _ hi] at eq
  have low : ∑ h ∈ s.erase i, γ h * ∑ l, R h l * postForce (u h) (a h) l
      ∈ lettersBefore (a i) := by
    refine sum_mem fun h hh => ?_
    obtain ⟨hne, hs⟩ := mem_erase.1 hh
    refine mul_mem (hγ h hs) (sum_mem fun l _ => mul_mem (hR h hs l) ?_)
    refine postForce_mem ?_ (hu h hs)
    have := gap h hs hne
    omega
  have top : ∑ l, R i l * postForce (u i) (a i) l ∈ lettersBefore (a i) := by
    have e : ∑ l, R i l * postForce (u i) (a i) l = (γ i)⁻¹
        * -∑ h ∈ s.erase i, γ h * ∑ l, R h l * postForce (u h) (a h) l := by
      rw [← eq_neg_of_add_eq_zero_left eq, inv_mul_cancel_left₀ γi]
    rw [e]
    exact mul_mem (inv_mem (hγ i hi)) (neg_mem low)
  funext l
  exact force_separation ha le_rfl (u i) u0 (hu i hi) (R i) (hR i hi) top l (by omega)

/-! ### The last step of `lem:whole-force` -/

/-- **The post row lies on the line of row zero.**  Let `Z` have minimal rank among the matrices
with the same visible entries (`lem:visible`), let its rows `1, …, δ - 1` vanish, and let the post
row `B = Z_w - η Z_0` be supported strictly below `δ`, where a visible entry of a row `≥ δ` lies
in a column `≥ δ`.  Then `B` is a multiple of `Z_0`. -/
theorem mem_span_of_visible_minimal {K : Type*} [Field K] {N : ℕ} [NeZero N]
    (Z : Matrix (Fin N) (Fin N) K) (V : Fin N → Fin N → Prop)
    (minimal : ∀ W : Matrix (Fin N) (Fin N) K, (∀ i j, V i j → W i j = Z i j) → Z.rank ≤ W.rank)
    (δ : ℕ) (rows : ∀ i : Fin N, i ≠ 0 → i.val < δ → Z i = 0)
    (vis : ∀ i j : Fin N, δ ≤ i.val → V i j → δ ≤ j.val) (w : Fin N) (η : K)
    (supp : ∀ j : Fin N, δ ≤ j.val → Z w j - η * Z 0 j = 0) :
    ∃ c : K, (fun j => Z w j - η * Z 0 j) = c • Z 0 := by
  set B : Fin N → K := fun j => Z w j - η * Z 0 j with hB
  by_contra hne
  push Not at hne
  -- a column killed by row zero with `B y = 1`
  obtain ⟨y, hy0, hy1⟩ : ∃ y : Fin N → K, Z 0 ⬝ᵥ y = 0 ∧ B ⬝ᵥ y = 1 := by
    have hB' : B ∉ Submodule.span K {Z 0} := fun h => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact hne c hc.symm
    obtain ⟨φ, hφB, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hB' inferInstance
    set y : Fin N → K := fun j => φ (Pi.single j 1) with hy
    have rep : ∀ v : Fin N → K, φ v = v ⬝ᵥ y := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have h0 : φ (Z 0) = 0 := by
      have : φ (Z 0) ∈ Submodule.map φ (Submodule.span K {Z 0}) :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
      rwa [hφ, Submodule.mem_bot] at this
    refine ⟨(φ B)⁻¹ • y, ?_, ?_⟩
    · rw [dotProduct_smul, ← rep, h0, smul_zero]
    · rw [dotProduct_smul, ← rep, smul_eq_mul, inv_mul_cancel₀ hφB]
  set P : Matrix (Fin N) (Fin N) K := 1 - vecMulVec y B with hP
  set W := Z * P with hW
  have Wij : ∀ i j, W i j = Z i j - (Z i ⬝ᵥ y) * B j := by
    intro i j
    rw [hW, hP, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_vecMulVec,
      vecMulVec_apply]
    rfl
  have agree : ∀ i j, V i j → W i j = Z i j := by
    intro i j hv
    rw [Wij]
    by_cases hi : i.val < δ
    · have : Z i ⬝ᵥ y = 0 := by
        by_cases h0 : i = 0
        · rw [h0, hy0]
        · rw [rows i h0 hi, zero_dotProduct]
      rw [this, zero_mul, sub_zero]
    · rw [show B j = 0 from supp j (vis i j (by omega) hv), mul_zero, sub_zero]
  have Zwy : Z w ⬝ᵥ y = 1 := by
    have e : B = Z w - η • Z 0 := rfl
    rw [e, sub_dotProduct, smul_dotProduct, hy0, smul_zero, sub_zero] at hy1
    exact hy1
  -- the rank drops
  have lt : W.rank < Z.rank := by
    have le : LinearMap.range W.mulVecLin ≤ LinearMap.range Z.mulVecLin := by
      rw [hW, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le fun e => ?_)
    have By : ∀ v, B ⬝ᵥ (P *ᵥ v) = 0 := by
      intro v
      rw [hP, sub_mulVec, one_mulVec, dotProduct_sub, vecMulVec_mulVec]
      have : (MulOpposite.op (B ⬝ᵥ v) • y) = (B ⬝ᵥ v) • y := by
        funext j
        simp [mul_comm]
      rw [this, dotProduct_smul, hy1, smul_eq_mul, mul_one, sub_self]
    have Wrow : ∀ u ∈ LinearMap.range W.mulVecLin, u w - η * u 0 = 0 := by
      rintro u ⟨v, rfl⟩
      have h := By v
      have e2 : ∀ i, (W *ᵥ v) i = Z i ⬝ᵥ (P *ᵥ v) := by
        intro i
        rw [hW, ← mulVec_mulVec]
        rfl
      rw [mulVecLin_apply, e2, e2]
      have eB : B = Z w - η • Z 0 := rfl
      rw [eB, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
      exact h
    have mem : Z *ᵥ y ∈ LinearMap.range W.mulVecLin := e ▸ ⟨y, rfl⟩
    have h := Wrow _ mem
    change Z w ⬝ᵥ y - η * (Z 0 ⬝ᵥ y) = 0 at h
    rw [Zwy, hy0, mul_zero, sub_zero] at h
    exact one_ne_zero h
  exact absurd (minimal W agree) (not_le.2 lt)

end SkewExistenceAyb
