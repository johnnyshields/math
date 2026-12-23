import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Interlaced half-band coefficient extraction

Once the two complete oriented expansions have been earned, the retained fine band
sees two independent coefficients of each coarse block. The common coefficient
at position zero pays the sum of the orientations. Their first discrepancy pays
the difference before the next block can contribute.
-/

namespace SkewAreaInduction

open scoped BigOperators

section Interlacing

variable {K : Type*} [Field K]

/-- Coefficient at `n` of a sum of streams shifted by the displayed block spacing.
The finite stream index ranges over the whole expansion, not just its observed half. -/
def shiftedBandCoefficient (m q : ℕ) (f : ℕ → ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range m, if i * q ≤ n then f i (n - i * q) else 0

private theorem shiftedBandCoefficient_at {m q k r : ℕ} (hk : k < m) (hr : r < q)
    (f : ℕ → ℕ → K) (hprev : ∀ i < k, ∀ s, f i s = 0) :
    shiftedBandCoefficient m q f (k * q + r) = f k r := by
  unfold shiftedBandCoefficient
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · simp [hprev i h]
    · have hi := Nat.mul_le_mul_right q (show k + 1 ≤ i by omega)
      rw [Nat.add_mul, Nat.one_mul] at hi
      have hlt : k * q + r < i * q := by omega
      exact ite_eq_right (not_le.mpr hlt)

/-- Only the initial block contributes at the literal constant term. -/
theorem shiftedBandCoefficient_zero {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (f : ℕ → ℕ → K) : shiftedBandCoefficient m q f 0 = f 0 0 := by
  simpa only [Nat.zero_mul, Nat.zero_add] using
    shiftedBandCoefficient_at (k := 0) hm hq f (fun i hi => (Nat.not_lt_zero i hi).elim)

/-- The two orientation weights at every fully visible block vanish. The equal constant
and the nonzero first discrepancy are supplied separately, with no assumption on later
coefficients of either stream. -/
theorem interlaced_half_band_weights_eq_zero {m q ε H : ℕ} (hε : ε < q)
    (a b : ℕ → ℕ → K) (x y : ℕ → K)
    (hconstant : ∀ k < m, a k 0 = b k 0 ∧ a k 0 ≠ 0)
    (hfirst : ∀ k < m, a k ε ≠ b k ε)
    (hzero : ∀ s < H,
      shiftedBandCoefficient m q (fun k r => x k * a k r + y k * b k r) s = 0) :
    ∀ k < m, k * q + ε < H → x k = 0 ∧ y k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hwindow
    have prev : ∀ i < k, ∀ r, x i * a i r + y i * b i r = 0 := by
      intro i hi r
      have hs : (i + 1) * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hs
      obtain ⟨hx, hy⟩ := ih i hi (hi.trans hk) (by omega)
      simp [hx, hy]
    have h0 := hzero (k * q + 0) (by omega)
    rw [shiftedBandCoefficient_at hk (by omega : 0 < q) _ prev] at h0
    have hε' := hzero (k * q + ε) hwindow
    rw [shiftedBandCoefficient_at hk hε _ prev] at hε'
    have hsum : x k + y k = 0 := by
      rw [← (hconstant k hk).1, ← add_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hconstant k hk).2
    have hy : y k = -x k := calc
      _ = (x k + y k) - x k := by rw [add_comm, add_sub_cancel_right]
      _ = _ := by rw [hsum, zero_sub]
    have hx : x k = 0 := by
      rw [hy, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hε'
      exact (mul_eq_zero.mp hε').resolve_right (sub_ne_zero.mpr (hfirst k hk))
    exact ⟨hx, by simp [hy, hx]⟩

/-- For coincident orientation streams, the constant term reads the combined weight.
Only those blocks whose first position lies in the observed band are needed. -/
theorem single_stream_half_band_weights_eq_zero {m q H : ℕ} (hq : 0 < q)
    (a : ℕ → ℕ → K) (x : ℕ → K) (hconstant : ∀ k < m, a k 0 ≠ 0)
    (hzero : ∀ s < H, shiftedBandCoefficient m q (fun k r => x k * a k r) s = 0) :
    ∀ k < m, k * q < H → x k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hwindow
    have prev : ∀ i < k, ∀ r, x i * a i r = 0 := by
      intro i hi r
      rw [ih i hi (hi.trans hk) ((Nat.mul_le_mul_right q hi.le).trans_lt hwindow), zero_mul]
    have h0 := hzero (k * q + 0) (by omega)
    rw [shiftedBandCoefficient_at hk hq _ prev] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hconstant k hk)

private theorem shiftedBandCoefficient_add (m q : ℕ) (f g : ℕ → ℕ → K) (s : ℕ) :
    shiftedBandCoefficient m q (fun k r => f k r + g k r) s =
      shiftedBandCoefficient m q f s + shiftedBandCoefficient m q g s := by
  unfold shiftedBandCoefficient
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem sum_shiftedBandCoefficient {ι : Type*} [Fintype ι]
    (m q : ℕ) (a : ℕ → ℕ → K) (u : ι → ℕ → K) (c : ι → K) (s : ℕ) :
    (∑ i, c i * shiftedBandCoefficient m q (fun k r => u i k * a k r) s) =
      shiftedBandCoefficient m q (fun k r => (∑ i, c i * u i k) * a k r) s := by
  unfold shiftedBandCoefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k * q ≤ s
  · simp only [ite_eq_left hk, Finset.sum_mul, mul_assoc]
  · simp only [ite_eq_right hk, mul_zero, Finset.sum_const_zero]

/-- Two distinctly oriented paid expansions transfer full coarse half-band rank to the
fine band. The scalar for each member is retained; neither its value nor its constancy
within an orientation is required. -/
theorem linearIndependent_of_interlaced_half_bands {I J : Type*} [Fintype I] [Fintype J]
    {m q ε H L : ℕ} (hε : ε < q) (window : ∀ k : Fin L, k.val < m ∧ k.val * q + ε < H)
    (a b : ℕ → ℕ → K) (hconstant : ∀ k < m, a k 0 = b k 0 ∧ a k 0 ≠ 0)
    (hfirst : ∀ k < m, a k ε ≠ b k ε)
    (u : I → ℕ → K) (v : J → ℕ → K) (c : I → K) (d : J → K)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hu : LinearIndependent K (fun i (k : Fin L) => u i k))
    (hv : LinearIndependent K (fun i (k : Fin L) => v i k))
    (w : I ⊕ J → Fin H → K)
    (hw₀ : ∀ i s, w (.inl i) s =
      c i * shiftedBandCoefficient m q (fun k r => u i k * a k r) s)
    (hw₁ : ∀ i s, w (.inr i) s =
      d i * shiftedBandCoefficient m q (fun k r => v i k * b k r) s) :
    LinearIndependent K w := by
  apply Fintype.linearIndependent_iff.mpr
  intro p hp i
  let p₀ : I → K := fun j => p (.inl j) * c j
  let p₁ : J → K := fun j => p (.inr j) * d j
  let x : ℕ → K := fun k => ∑ j, p₀ j * u j k
  let y : ℕ → K := fun k => ∑ j, p₁ j * v j k
  have zero : ∀ s < H,
      shiftedBandCoefficient m q (fun k r => x k * a k r + y k * b k r) s = 0 := by
    intro s hs
    have e := congrFun hp ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sum_type, hw₀, hw₁, ← mul_assoc] at e
    change (∑ j, p₀ j * shiftedBandCoefficient m q (fun k r => u j k * a k r) s) +
      (∑ j, p₁ j * shiftedBandCoefficient m q (fun k r => v j k * b k r) s) = 0 at e
    rw [shiftedBandCoefficient_add, ← sum_shiftedBandCoefficient, ← sum_shiftedBandCoefficient]
    exact e
  have hz (k : Fin L) : x k = 0 ∧ y k = 0 :=
    interlaced_half_band_weights_eq_zero hε a b x y hconstant hfirst zero k
      (window k).1 (window k).2
  cases i with
  | inl i =>
    have he : ∑ j, p₀ j • (fun k : Fin L => u j k) = 0 := by
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x] using (hz k).1
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hu) p₀ he i)).resolve_right (hc i)
  | inr i =>
    have he : ∑ j, p₁ j • (fun k : Fin L => v j k) = 0 := by
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, y] using (hz k).2
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) p₁ he i)).resolve_right (hd i)

/-- The coincident-stream branch uses one literal coarse family, including any already
reflected outers. It does not treat distinct fine members as distinct coarse ones. -/
theorem linearIndependent_of_single_half_band {I : Type*} [Fintype I]
    {m q H L : ℕ} (hq : 0 < q) (window : ∀ k : Fin L, k.val < m ∧ k.val * q < H)
    (a : ℕ → ℕ → K) (hconstant : ∀ k < m, a k 0 ≠ 0)
    (u : I → ℕ → K) (c : I → K) (hc : ∀ i, c i ≠ 0)
    (hu : LinearIndependent K (fun i (k : Fin L) => u i k))
    (w : I → Fin H → K)
    (hw : ∀ i s, w i s = c i * shiftedBandCoefficient m q (fun k r => u i k * a k r) s) :
    LinearIndependent K w := by
  apply Fintype.linearIndependent_iff.mpr
  intro p hp i
  let p₀ : I → K := fun j => p j * c j
  let x : ℕ → K := fun k => ∑ j, p₀ j * u j k
  have zero : ∀ s < H, shiftedBandCoefficient m q (fun k r => x k * a k r) s = 0 := by
    intro s hs
    have e := congrFun hp ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hw, ← mul_assoc] at e
    change ∑ j, p₀ j * shiftedBandCoefficient m q (fun k r => u j k * a k r) s = 0 at e
    rw [← sum_shiftedBandCoefficient]
    exact e
  have he : ∑ j, p₀ j • (fun k : Fin L => u j k) = 0 := by
    funext k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x] using
      single_stream_half_band_weights_eq_zero hq a x hconstant zero k (window k).1 (window k).2
  exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hu) p₀ he i)).resolve_right (hc i)

/-- The polynomial with the complete finite shifted stream expansion. -/
noncomputable def shiftedBandPolynomial (m q : ℕ) (P : ℕ → Polynomial K) : Polynomial K :=
  ∑ k ∈ Finset.range m, Polynomial.X ^ (k * q) * P k

theorem coeff_shiftedBandPolynomial (m q : ℕ) (P : ℕ → Polynomial K) (n : ℕ) :
    (shiftedBandPolynomial m q P).coeff n =
      shiftedBandCoefficient m q (fun k r => (P k).coeff r) n := by
  simp only [shiftedBandPolynomial, shiftedBandCoefficient, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow_mul']

theorem series_coeff_shiftedBandPolynomial (m q : ℕ) (P : ℕ → Polynomial K)
    (H : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (H * (shiftedBandPolynomial m q P : PowerSeries K)) =
      shiftedBandCoefficient m q (fun k r => PowerSeries.coeff r (H * (P k : PowerSeries K))) n := by
  unfold shiftedBandPolynomial shiftedBandCoefficient
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, mul_left_comm, PowerSeries.coeff_X_pow_mul']

end Interlacing

end SkewAreaInduction
