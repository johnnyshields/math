/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/EnterObserved.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.EnterPaired
import SkewRestorationClock.Operators.HeadsPolar

/-!
# The observed common values of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:enter`): "Its sum, and the sum of `f_σ(ux)`, are separately observed", and the
polarized form of `eq:energy`.

The algebraic part: the edge expression `edgeAlg B A u = B T (1 - A) + Z A - B Z` (`T = M_u`,
`Z = M_{B u}`) is linear in `u` and depends on `u` modulo `z^{w+1}` (`edgeAlg_add`, `edgeAlg_smul`,
`edgeAlg_congr`); its first entry on the vector `x` is `f(ux) - f(u A x) - f(x B u)` for `f` the first
row of `B` and `A` with zero first row (`edgeAlg_first_row`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

section Alg

variable {K : Type*} [Field K] {w : ℕ}

/-- The edge expression `B T (1 - A) + Z A - B Z`, `T = M_u`, `Z = M_{B u}`. -/
noncomputable def edgeAlg (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  B * mulMat w u * (1 - A) + mulMat w (act B u) * A - B * mulMat w (act B u)

theorem edgeAlg_add (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u v : K⟦X⟧) :
    edgeAlg B A (u + v) = edgeAlg B A u + edgeAlg B A v := by
  unfold edgeAlg
  rw [act_add_right, mulMat_add, mulMat_add]
  noncomm_ring

theorem edgeAlg_smul (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K) (u : K⟦X⟧) :
    edgeAlg B A (c • u) = c • edgeAlg B A u := by
  unfold edgeAlg
  rw [act_smul_right, mulMat_smul, mulMat_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

theorem edgeAlg_congr (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {u v : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n u = coeff n v) : edgeAlg B A u = edgeAlg B A v := by
  have h1 : mulMat w u = mulMat w v := mulMat_congr h
  have h2 : coeffVec w u = coeffVec w v := by ext i; simp [coeffVec_apply, h i (by omega)]
  unfold edgeAlg act
  rw [h1, h2]

theorem edgeAlg_first_row (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hA : ∀ j, A 0 j = 0)
    (u x : K⟦X⟧) :
    (edgeAlg B A u *ᵥ coeffVec w x) 0 =
      fapp (B 0) (u * x) - fapp (B 0) (u * act A x) - fapp (B 0) (x * act B u) := by
  have hBv : ∀ v, (B *ᵥ v) 0 = B 0 ⬝ᵥ v := fun v => by simp [Matrix.mulVec, dotProduct]
  have hAv : ∀ v, (A *ᵥ v) 0 = 0 := fun v => by simp [Matrix.mulVec, dotProduct, hA]
  have t1 : ((B * mulMat w u * (1 - A)) *ᵥ coeffVec w x) 0 =
      fapp (B 0) (u * x) - fapp (B 0) (u * act A x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← coeffVec_act A x, Matrix.mulVec_sub, mulMat_mulVec, mulMat_mulVec, hBv]
    simp only [fapp, dotProduct_sub]
  have t2 : ((mulMat w (act B u) * A) *ᵥ coeffVec w x) 0 = 0 := by
    rw [← Matrix.mulVec_mulVec, mulMat_mulVec_zero, hAv, mul_zero]
  have t3 : ((B * mulMat w (act B u)) *ᵥ coeffVec w x) 0 = fapp (B 0) (x * act B u) := by
    rw [← Matrix.mulVec_mulVec, hBv, mulMat_mulVec, mul_comm]
    rfl
  unfold edgeAlg
  rw [Matrix.sub_mulVec, Matrix.add_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, t1, t2, t3]
  ring

end Alg

section Polar

variable {K : Type*} [Field K] {w : ℕ}

/-- The self traces of `eq:energy` at the input `u`:
`tr(T A T (1 - A)) + tr(T B T (1 - B))`, `T = M_u`. -/
noncomputable def Fq (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) : K :=
  Matrix.trace (mulMat w u * (A * mulMat w u * (1 - A))) +
    Matrix.trace (mulMat w u * (B * mulMat w u * (1 - B)))

/-- The mixed self traces at the inputs `u`, `x`. -/
noncomputable def Fp (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧) : K :=
  Matrix.trace (mulMat w u * (A * mulMat w x * (1 - A))) +
    Matrix.trace (mulMat w x * (A * mulMat w u * (1 - A))) +
    Matrix.trace (mulMat w u * (B * mulMat w x * (1 - B))) +
    Matrix.trace (mulMat w x * (B * mulMat w u * (1 - B)))

theorem Fq_add (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧) :
    Fq B A (u + x) = Fq B A u + Fq B A x + Fp B A u x := by
  unfold Fq Fp
  simp only [mulMat_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

/-- `eq:energy` at one reading in the form of `energy_identity`. -/
theorem q_eq (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : K⟦X⟧) :
    2 * Matrix.trace (mulMat w u * edgeAlg B A u) - Fq B A u =
      Matrix.trace (mulMat w u * mulMat w u * (B - A)) +
        Matrix.trace ((mulMat w u * (B - A)) * (mulMat w u * (B - A))) -
        2 * Matrix.trace (mulMat w u * mulMat w (act B u) * (B - A)) := by
  have := energy_identity (mulMat w u) (mulMat w (act B u)) A B (mulMat_comm _ _)
  unfold Fq edgeAlg
  linear_combination this

/-- **Polarization of `eq:energy`.** -/
theorem polar_alg (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧) :
    2 * polarEnergy B (B - A) u x =
      2 * Matrix.trace (mulMat w u * edgeAlg B A x) + 2 * Matrix.trace (mulMat w x * edgeAlg B A u) -
        Fp B A u x - 2 * Matrix.trace (mulMat w u * mulMat w x * (B - A)) := by
  have h1 := q_eq B A (u + x)
  have h2 := q_eq B A u
  have h3 := q_eq B A x
  rw [edgeAlg_add, Fq_add, act_add_right] at h1
  have c1 : Matrix.trace (mulMat w x * mulMat w u * (B - A)) =
      Matrix.trace (mulMat w u * mulMat w x * (B - A)) := by rw [mulMat_comm]
  have c2 : Matrix.trace ((mulMat w x * (B - A)) * (mulMat w u * (B - A))) =
      Matrix.trace ((mulMat w u * (B - A)) * (mulMat w x * (B - A))) := Matrix.trace_mul_comm _ _
  unfold polarEnergy
  simp only [mulMat_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at h1
  simp only [Matrix.mul_assoc] at h1 h2 h3 c1 c2 ⊢
  linear_combination -h1 + h2 + h3 - c1 - c2

end Polar

section Mono

variable {K : Type*} [Field K] {w : ℕ}

/-- **Reduction to monomials.**  A map that is additive and `K`-homogeneous on series and depends only
on the coefficients of degree at most `w` vanishes when it vanishes on `z^k`, `k ≤ w`. -/
theorem vanish_of_monomials {V : Type*} [AddCommGroup V] [Module K V] (Q : K⟦X⟧ → V)
    (hadd : ∀ a b, Q (a + b) = Q a + Q b) (hsmul : ∀ (c : K) a, Q (c • a) = c • Q a)
    (hcong : ∀ u v : K⟦X⟧, (∀ n ≤ w, coeff n u = coeff n v) → Q u = Q v)
    (hmono : ∀ k, k ≤ w → Q ((X : K⟦X⟧) ^ k) = 0) (u : K⟦X⟧) : Q u = 0 := by
  have h0 : Q 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  have hsum : ∀ S : Finset ℕ, (∀ k ∈ S, k ≤ w) →
      Q (∑ k ∈ S, (coeff k u) • (X : K⟦X⟧) ^ k) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a S ha ih =>
      intro hS
      rw [Finset.sum_insert ha, hadd, hsmul, hmono a (hS a (Finset.mem_insert_self _ _)),
        ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))]
      simp
  have hcoef : ∀ n ≤ w, coeff n u =
      coeff n (∑ k ∈ Finset.range (w + 1), (coeff k u) • (X : K⟦X⟧) ^ k) := by
    intro n hn
    rw [map_sum]
    simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, hn, Nat.lt_succ_of_le hn]
  rw [hcong u _ hcoef]
  exact hsum _ (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end Mono

section FpLin

variable {K : Type*} [Field K] {w : ℕ}

theorem Fp_comm (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u x : K⟦X⟧) :
    Fp B A u x = Fp B A x u := by
  unfold Fp; ring

theorem Fp_add_left (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u v x : K⟦X⟧) :
    Fp B A (u + v) x = Fp B A u x + Fp B A v x := by
  unfold Fp
  simp only [mulMat_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem Fp_smul_left (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (c : K) (u x : K⟦X⟧) :
    Fp B A (c • u) x = c * Fp B A u x := by
  unfold Fp
  simp only [mulMat_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem Fp_congr_left (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {u v : K⟦X⟧} (x : K⟦X⟧)
    (h : ∀ n ≤ w, coeff n u = coeff n v) : Fp B A u x = Fp B A v x := by
  unfold Fp
  rw [mulMat_congr h]

theorem trace_idem_mul (A M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hA : A * A = A) :
    Matrix.trace (A * M * (1 - A)) = 0 := by
  have : Matrix.trace (A * M * A) = Matrix.trace (A * M) := by
    rw [Matrix.trace_mul_comm (A * M) A, ← Matrix.mul_assoc, hA]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, this, sub_self]

theorem trace_mul_idem (A M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hA : A * A = A) :
    Matrix.trace (M * (A * (1 - A))) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hA, sub_self, Matrix.mul_zero, Matrix.trace_zero]

/-- The mixed self traces vanish against the constant input when the blocks are idempotent. -/
theorem Fp_one_left (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hB : B * B = B) (hA : A * A = A)
    (x : K⟦X⟧) : Fp B A 1 x = 0 := by
  unfold Fp
  simp only [mulMat_one, Matrix.one_mul, Matrix.mul_one, trace_idem_mul _ _ hA,
    trace_idem_mul _ _ hB, trace_mul_idem _ _ hA, trace_mul_idem _ _ hB]
  ring

/-- **The mixed self traces: reduction to the monomials of positive degree.**  If the paired sum
of the mixed self traces of four idempotent pairs agrees on the monomials `z^j`, `z^k`, `1 ≤ j, k ≤ w`,
it agrees on all inputs. -/
theorem Fp_sum_eq (B1 A1 B2 A2 B3 A3 B4 A4 : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hB1 : B1 * B1 = B1) (hA1 : A1 * A1 = A1) (hB2 : B2 * B2 = B2) (hA2 : A2 * A2 = A2)
    (hB3 : B3 * B3 = B3) (hA3 : A3 * A3 = A3) (hB4 : B4 * B4 = B4) (hA4 : A4 * A4 = A4)
    (hmono : ∀ j k, 1 ≤ j → j ≤ w → 1 ≤ k → k ≤ w →
      Fp B1 A1 ((X : K⟦X⟧) ^ j) ((X : K⟦X⟧) ^ k) + Fp B2 A2 ((X : K⟦X⟧) ^ j) ((X : K⟦X⟧) ^ k) =
        Fp B3 A3 ((X : K⟦X⟧) ^ j) ((X : K⟦X⟧) ^ k) + Fp B4 A4 ((X : K⟦X⟧) ^ j) ((X : K⟦X⟧) ^ k))
    (u x : K⟦X⟧) :
    Fp B1 A1 u x + Fp B2 A2 u x = Fp B3 A3 u x + Fp B4 A4 u x := by
  set G : K⟦X⟧ → K⟦X⟧ → K := fun u x =>
    (Fp B1 A1 u x + Fp B2 A2 u x) - (Fp B3 A3 u x + Fp B4 A4 u x) with hG
  have Gadd : ∀ a b x, G (a + b) x = G a x + G b x := fun a b x => by
    simp only [hG, Fp_add_left]; ring
  have Gsmul : ∀ (c : K) a x, G (c • a) x = c * G a x := fun c a x => by
    simp only [hG, Fp_smul_left]; ring
  have Gcong : ∀ a b x, (∀ n ≤ w, coeff n a = coeff n b) → G a x = G b x := fun a b x h => by
    simp only [hG, Fp_congr_left _ _ x h]
  have Gcomm : ∀ a x, G a x = G x a := fun a x => by simp only [hG, Fp_comm _ _ a x]
  have G1 : ∀ x, G 1 x = 0 := fun x => by
    simp only [hG, Fp_one_left _ _ hB1 hA1, Fp_one_left _ _ hB2 hA2, Fp_one_left _ _ hB3 hA3,
      Fp_one_left _ _ hB4 hA4]; ring
  have inner : ∀ k, 1 ≤ k → k ≤ w → ∀ x, G ((X : K⟦X⟧) ^ k) x = 0 := fun k hk1 hkw x =>
    vanish_of_monomials (w := w) (fun x => G ((X : K⟦X⟧) ^ k) x)
      (fun a b => by
        simp only [hG, Fp_comm _ _ ((X : K⟦X⟧) ^ k), Fp_add_left]; ring)
      (fun c a => by
        simp only [hG, Fp_comm _ _ ((X : K⟦X⟧) ^ k), Fp_smul_left]; simp only [smul_eq_mul]; ring)
      (fun a b h => by
        simp only [hG, Fp_comm _ _ ((X : K⟦X⟧) ^ k), Fp_congr_left _ _ _ h])
      (fun l hl => by
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · rw [pow_zero, Gcomm]; exact G1 _
        · simp only [hG]; rw [hmono k l hk1 hkw hl0 hl]; ring) x
  have h := vanish_of_monomials (w := w) (fun u => G u x) (fun a b => Gadd a b x)
    (fun c a => by simp only [smul_eq_mul]; exact Gsmul c a x)
    (fun a b h => Gcong a b x h)
    (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [pow_zero]; exact G1 x
      · exact inner k hk0 hk x) u
  have h2 : (Fp B1 A1 u x + Fp B2 A2 u x) - (Fp B3 A3 u x + Fp B4 A4 u x) = 0 := h
  exact sub_eq_zero.mp h2

end FpLin

section Core

variable {m w s : ℕ}

/-- The three cut hypotheses of `eq:edge` for the windows `0` and `s` of the plus reading of a board
with the cuts at `s`, `s + (w + 1)` and `w + 1`. -/
theorem edgeCuts_three {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (u : LambdaField⟦X⟧)
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1))) (c0 : IsCut L (w + 1)) :
    EdgeCuts (projOp m L jtSeries) u s (w + 1) 0 ∧ EdgeCuts (projOp m L jtSeries) u 0 (w + 1) 0 ∧
      EdgeCuts (projOp m L jtSeries) u 0 (w + 1) (0 + s) := by
  have z : CutAt (projOp m L jtSeries) 0 := fun a b ha hb => absurd ha (Nat.not_lt_zero _)
  have d1 := cutAt_projOp_of_isCut L jtSeries c1
  have d2 := cutAt_projOp_of_isCut L jtSeries c2
  have d0 := cutAt_projOp_of_isCut L jtSeries c0
  exact ⟨edgeCuts_of_cutAt _ u s (w + 1) 0 d1 z (by simpa using d2),
    edgeCuts_of_cutAt _ u 0 (w + 1) 0 z z (by simpa using d0),
    edgeCuts_of_cutAt _ u 0 (w + 1) (0 + s) z (by simpa using d1) (by simpa using d2)⟩

/-- **The edge block of the motion is the edge expression** (`eq:edge`). -/
theorem edge_block_alg {K' : Type*} [Field K'] (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hws : s + (w + 1) ≤ m + 1) (hc : EdgeCuts P u s (w + 1) 0) :
    blk (motionExpr P u s) s 0 (w + 1) = edgeAlg (blk P s s (w + 1)) (blk P 0 0 (w + 1)) u := by
  have e1 := edge_block P u hc (by omega : 0 + s + (w + 1) ≤ m + 1)
  simp only [zero_add] at e1
  have hZs := zmat_eq_act_blk (w := w) P u (s := s) hws (fun i k h1 h2 h3 =>
    hc.row i k (by omega) (by omega) (by omega))
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  unfold motionExpr
  rw [e1, hZs, hT]
  rfl

/-- **The paired sum of the edge expressions is common to mate and source** (`eq:edge` summed over the
two readings), for an input `u` whose shifted series `z^s u` has a variation. -/
theorem edge_sum_common {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    {D1 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u)) :
    edgeAlg (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u =
      edgeAlg (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain ⟨a1, -, -⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cF1 cF2 cF0
  obtain ⟨b1, -, -⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cG1 cG2 cG0
  obtain ⟨c1, -, -⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cH1 cH2 cH0
  obtain ⟨d1, -, -⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cK1 cK2 cK0
  have mF : matD D1 (projOp m LF jtSeries) = motionExpr (projOp m LF jtSeries) u s :=
    motion_of_board hF h0F hlastF hD1
  have mG : matD D1 (projOp m (antiT LF) jtSeries) = motionExpr (projOp m (antiT LF) jtSeries) u s :=
    motion_of_board hF' h0F' hlF' hD1
  have mH : matD D1 (projOp m LH jtSeries) = motionExpr (projOp m LH jtSeries) u s :=
    motion_of_board hH h0H hlastH hD1
  have mK : matD D1 (projOp m (antiT LH) jtSeries) = motionExpr (projOp m (antiT LH) jtSeries) u s :=
    motion_of_board hH' h0H' hlH' hD1
  have key : blk (motionExpr (projOp m LH jtSeries) u s) s 0 (w + 1) +
        blk (motionExpr (projOp m (antiT LH) jtSeries) u s) s 0 (w + 1) =
      blk (motionExpr (projOp m LF jtSeries) u s) s 0 (w + 1) +
        blk (motionExpr (projOp m (antiT LF) jtSeries) u s) s 0 (w + 1) := by
    rw [← mH, ← mK, ← mF, ← mG, ← blk_add, ← blk_add, ← matD_add, ← matD_add, hsum]
  rwa [edge_block_alg _ u hws c1, edge_block_alg _ u hws d1, edge_block_alg _ u hws a1,
    edge_block_alg _ u hws b1] at key

/-- **The paired sum of the edge expressions is common to mate and source for every input.** -/
theorem edge_sum_all {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u : LambdaField⟦X⟧) :
    edgeAlg (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u =
      edgeAlg (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u := by
  set Q : LambdaField⟦X⟧ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun u =>
    (edgeAlg (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u) -
      (edgeAlg (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) u +
        edgeAlg (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u) with hQ
  have h := vanish_of_monomials (w := w) Q
    (fun a b => by simp only [hQ, edgeAlg_add]; abel)
    (fun c a => by simp only [hQ, edgeAlg_smul, smul_add, smul_sub])
    (fun a b hab => by simp only [hQ, edgeAlg_congr _ _ hab])
    (fun k hk => by
      obtain ⟨D1, hD1⟩ := hvar (s + k) (by omega) (by omega)
      have := edge_sum_common hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
        cH1 cH2 cH0 cK1 cK2 cK0 (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1)
        (by rw [← pow_add]; exact hD1)
      simp only [hQ, this, sub_self]) u
  exact sub_eq_zero.mp h

/-- **`hf` and `hF` of `lem:enter` on the mate.**  With the first rows `f = B_0` of the principal
blocks `B^±` (the mate heads at `s`) and `A^±` the initial blocks (zero first row), the sums over the two
readings of `f(ux)` and of the first entry `f(ux) - f(uAx) - f(xBu)` of the edge expression equal the
source values. -/
theorem enter_observed_first {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    (∀ u x : LambdaField⟦X⟧,
      fapp (blk (projOp m LH jtSeries) s s (w + 1) 0) (u * x) +
          fapp (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) (u * x) =
        fapp (blk (projOp m LF jtSeries) s s (w + 1) 0) (u * x) +
          fapp (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0) (u * x)) ∧
    ∀ u x : LambdaField⟦X⟧,
      (fapp (blk (projOp m LH jtSeries) s s (w + 1) 0) (u * x) -
          fapp (blk (projOp m LH jtSeries) s s (w + 1) 0)
            (u * act (blk (projOp m LH jtSeries) 0 0 (w + 1)) x) -
          fapp (blk (projOp m LH jtSeries) s s (w + 1) 0)
            (x * act (blk (projOp m LH jtSeries) s s (w + 1)) u)) +
        (fapp (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) (u * x) -
          fapp (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0)
            (u * act (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) x) -
          fapp (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0)
            (x * act (blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u)) =
      (fapp (blk (projOp m LF jtSeries) s s (w + 1) 0) (u * x) -
          fapp (blk (projOp m LF jtSeries) s s (w + 1) 0)
            (u * act (blk (projOp m LF jtSeries) 0 0 (w + 1)) x) -
          fapp (blk (projOp m LF jtSeries) s s (w + 1) 0)
            (x * act (blk (projOp m LF jtSeries) s s (w + 1)) u)) +
        (fapp (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0) (u * x) -
          fapp (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0)
            (u * act (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) x) -
          fapp (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0)
            (x * act (blk (projOp m (antiT LF) jtSeries) s s (w + 1)) u)) := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have zF := proj_blk_first_row_zero (w := w) hF h0F hwm cF0
  have zG := proj_blk_first_row_zero (w := w) hF' h0F' hwm cG0
  have zH := proj_blk_first_row_zero (w := w) hH h0H hwm cH0
  have zK := proj_blk_first_row_zero (w := w) hH' h0H' hwm cK0
  constructor
  · intro u x
    have hb : blk (projOp m LH jtSeries) s s (w + 1) + blk (projOp m (antiT LH) jtSeries) s s (w + 1) =
        blk (projOp m LF jtSeries) s s (w + 1) + blk (projOp m (antiT LF) jtSeries) s s (w + 1) := by
      rw [← blk_add, ← blk_add, hsum]
    have h' : ∀ j, blk (projOp m LH jtSeries) s s (w + 1) 0 j +
        blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0 j =
        blk (projOp m LF jtSeries) s s (w + 1) 0 j +
          blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0 j := fun j => by
      have := congrFun (congrFun hb 0) j
      simpa only [Matrix.add_apply] using this
    have hv : blk (projOp m LH jtSeries) s s (w + 1) 0 + blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0 =
        blk (projOp m LF jtSeries) s s (w + 1) 0 + blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0 :=
      funext h'
    unfold fapp
    rw [← add_dotProduct, ← add_dotProduct, hv]
  · intro u x
    have h := congrArg (fun M => (M *ᵥ coeffVec w x) 0)
      (edge_sum_all hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2
        cK0 hs1 hvar u)
    simp only [Matrix.add_mulVec, Pi.add_apply, edgeAlg_first_row _ _ zH, edgeAlg_first_row _ _ zK,
      edgeAlg_first_row _ _ zF, edgeAlg_first_row _ _ zG] at h
    exact h

/-- The energy expression of `eq:energy` in terms of the edge expression and the self traces. -/
theorem energyExpr_alg {K' : Type*} [Field K']
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K')
    (u : K'⟦X⟧) (hws : s + (w + 1) ≤ m + 1) (hc : EdgeCuts P u s (w + 1) 0) :
    energyExpr (Tmat u (w + 1)) (blk P 0 0 (w + 1)) (blk P (0 + s) (0 + s) (w + 1))
        (Zmat P u s (w + 1)) =
      2 * Matrix.trace (mulMat w u * edgeAlg (blk P s s (w + 1)) (blk P 0 0 (w + 1)) u) -
        Fq (blk P s s (w + 1)) (blk P 0 0 (w + 1)) u := by
  have hZs := zmat_eq_act_blk (w := w) P u (s := s) hws (fun i k h1 h2 h3 =>
    hc.row i k (by omega) (by omega) (by omega))
  have hT : Tmat u (w + 1) = mulMat w u := tmat_eq_mulMat u w
  rw [hZs, hT]
  simp only [zero_add]
  unfold energyExpr edgeAlg Fq
  ring

/-- **The paired sum of `eq:energy` is common to mate and source**, for an input `u` with
variations `D1` of `z^s u` and `D0` of `u`. -/
theorem energy_sum_pair {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    {D1 D0 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * u))
    (hD0 : IsVariation D0 m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * u)) :
    (2 * Matrix.trace (mulMat w u * edgeAlg (blk (projOp m LH jtSeries) s s (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1)) u) -
        Fq (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) u) +
      (2 * Matrix.trace (mulMat w u * edgeAlg (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u) -
        Fq (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u) =
    (2 * Matrix.trace (mulMat w u * edgeAlg (blk (projOp m LF jtSeries) s s (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1)) u) -
        Fq (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) u) +
      (2 * Matrix.trace (mulMat w u * edgeAlg (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u) -
        Fq (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  obtain ⟨a1, a2, a3⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cF1 cF2 cF0
  obtain ⟨b1, b2, b3⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cG1 cG2 cG0
  obtain ⟨c1, c2, c3⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cH1 cH2 cH0
  obtain ⟨d1, d2, d3⟩ := edgeCuts_three (m := m) (w := w) (s := s) u cK1 cK2 cK0
  have rF := edgeReading_plus hF h0F hlastF hD1 hD0 a1 a2 a3
  have rG := edgeReading_minus hF h0F hlastF hD1 hD0 b1 b2 b3
  have rH := edgeReading_plus hH h0H hlastH hD1 hD0 c1 c2 c3
  have rK := edgeReading_minus hH h0H hlastH hD1 hD0 d1 d2 d3
  have := energy_sum_common (by omega : 0 + s + (w + 1) ≤ m + 1) rH rK rF rG (by rw [hsum])
  rwa [energyExpr_alg _ u hws c1, energyExpr_alg _ u hws d1, energyExpr_alg _ u hws a1,
    energyExpr_alg _ u hws b1] at this

theorem variation_add {D1 D2 : DerL} {f g : LambdaField⟦X⟧}
    (h1 : IsVariation D1 m jtSeries f) (h2 : IsVariation D2 m jtSeries g) :
    IsVariation (D1 + D2) m jtSeries (f + g) := by
  intro n hn
  have e : serD (D1 + D2) jtSeries = serD D1 jtSeries + serD D2 jtSeries := by
    ext k; simp
  rw [e, map_add, h1 n hn, h2 n hn, mul_add, map_add]

/-- The principal and the initial blocks of a board with the cuts of `eq:edge` are idempotent. -/
theorem blk_idem_board {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hws : s + (w + 1) ≤ m + 1)
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1))) (c0 : IsCut L (w + 1)) :
    blk (projOp m L jtSeries) s s (w + 1) * blk (projOp m L jtSeries) s s (w + 1) =
        blk (projOp m L jtSeries) s s (w + 1) ∧
      blk (projOp m L jtSeries) 0 0 (w + 1) * blk (projOp m L jtSeries) 0 0 (w + 1) =
        blk (projOp m L jtSeries) 0 0 (w + 1) := by
  obtain ⟨-, e0, e1⟩ := edgeCuts_three (m := m) (w := w) (s := s) (1 : LambdaField⟦X⟧) c1 c2 c0
  have hP := projOp_idem hL h0
  refine ⟨?_, blk_idem _ 1 (w + 1) 0 hP e0 (by omega)⟩
  simpa using blk_idem _ 1 (w + 1) (0 + s) hP e1 (by omega)

/-- **The paired mixed self traces are common to mate and source for every pair of inputs.** -/
theorem Fp_sum_boards
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u x : LambdaField⟦X⟧) :
    Fp (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) u x +
        Fp (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u x =
      Fp (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) u x +
        Fp (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u x := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨iF1, iF0⟩ := blk_idem_board hF h0F hws cF1 cF2 cF0
  obtain ⟨iG1, iG0⟩ := blk_idem_board hF' h0F' hws cG1 cG2 cG0
  obtain ⟨iH1, iH0⟩ := blk_idem_board hH h0H hws cH1 cH2 cH0
  obtain ⟨iK1, iK0⟩ := blk_idem_board hH' h0H' hws cK1 cK2 cK0
  have hFq : ∀ (v : LambdaField⟦X⟧) (D1 D0 : DerL),
      IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ s * v) →
      IsVariation D0 m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * v) →
      Fq (blk (projOp m LH jtSeries) s s (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1)) v +
          Fq (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
            (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) v =
        Fq (blk (projOp m LF jtSeries) s s (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1)) v +
          Fq (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
            (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) v := by
    intro v D1 D0 hD1 hD0
    have h := energy_sum_pair hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
      cH1 cH2 cH0 cK1 cK2 cK0 hD1 hD0
    have e := congrArg (fun M => Matrix.trace (mulMat w v * M))
      (edge_sum_all hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2
        cK0 hs1 hvar v)
    simp only [Matrix.mul_add, Matrix.trace_add] at e
    linear_combination 2 * e - h
  refine Fp_sum_eq _ _ _ _ _ _ _ _ iH1 iH0 iK1 iK0 iF1 iF0 iG1 iG0 ?_ u x
  intro j k hj1 hjw hk1 hkw
  obtain ⟨Dj, hDj⟩ := hvar j hj1 (by omega)
  obtain ⟨Dk, hDk⟩ := hvar k hk1 (by omega)
  obtain ⟨Dsj, hDsj⟩ := hvar (s + j) (by omega) (by omega)
  obtain ⟨Dsk, hDsk⟩ := hvar (s + k) (by omega) (by omega)
  have v1 := hFq ((X : LambdaField⟦X⟧) ^ j) Dsj Dj (by rw [← pow_add]; exact hDsj)
    (by rw [pow_zero, one_mul]; exact hDj)
  have v2 := hFq ((X : LambdaField⟦X⟧) ^ k) Dsk Dk (by rw [← pow_add]; exact hDsk)
    (by rw [pow_zero, one_mul]; exact hDk)
  have v3 := hFq ((X : LambdaField⟦X⟧) ^ j + (X : LambdaField⟦X⟧) ^ k) (Dsj + Dsk) (Dj + Dk)
    (by rw [mul_add, ← pow_add, ← pow_add]; exact variation_add hDsj hDsk)
    (by rw [pow_zero, one_mul]; exact variation_add hDj hDk)
  simp only [Fq_add] at v3
  linear_combination v3 - v1 - v2

/-- **The polarized energy of `eq:energy` is common to mate and source** (`hE` of `lem:enter`):
for the principal blocks `B^±` and the initial blocks `A^±` of the plus and minus readings, the sum over
the two readings of `polarEnergy B (B - A) u x` equals the source value, for every pair of inputs. -/
theorem enter_observed_energy
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (u x : LambdaField⟦X⟧) :
    polarEnergy (blk (projOp m LH jtSeries) s s (w + 1))
          (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) u x +
        polarEnergy (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
            blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u x =
      polarEnergy (blk (projOp m LF jtSeries) s s (w + 1))
          (blk (projOp m LF jtSeries) s s (w + 1) - blk (projOp m LF jtSeries) 0 0 (w + 1)) u x +
        polarEnergy (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LF) jtSeries) s s (w + 1) -
            blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u x := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hblk : ∀ c : ℕ, blk (projOp m LH jtSeries) c c (w + 1) +
      blk (projOp m (antiT LH) jtSeries) c c (w + 1) =
      blk (projOp m LF jtSeries) c c (w + 1) + blk (projOp m (antiT LF) jtSeries) c c (w + 1) := by
    intro c
    rw [← blk_add, ← blk_add, hsum]
  have eu := congrArg (fun M => Matrix.trace (mulMat w u * M))
    (edge_sum_all hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2
      cK0 hs1 hvar x)
  have ex := congrArg (fun M => Matrix.trace (mulMat w x * M))
    (edge_sum_all hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2
      cK0 hs1 hvar u)
  have eN := congrArg (fun M => Matrix.trace (mulMat w u * mulMat w x * M))
    (show (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) +
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) =
      (blk (projOp m LF jtSeries) s s (w + 1) - blk (projOp m LF jtSeries) 0 0 (w + 1)) +
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) by
      have h1 := hblk s
      have h0 := hblk 0
      rw [sub_add_sub_comm, sub_add_sub_comm, h1, h0])
  have fp := Fp_sum_boards hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0
    cK1 cK2 cK0 hs1 hvar u x
  simp only [Matrix.mul_add, Matrix.trace_add] at eu ex eN
  have p1 := polar_alg (blk (projOp m LH jtSeries) s s (w + 1))
    (blk (projOp m LH jtSeries) 0 0 (w + 1)) u x
  have p2 := polar_alg (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
    (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u x
  have p3 := polar_alg (blk (projOp m LF jtSeries) s s (w + 1))
    (blk (projOp m LF jtSeries) 0 0 (w + 1)) u x
  have p4 := polar_alg (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
    (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) u x
  have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination p1 + p2 - p3 - p4 + 2 * eu + 2 * ex - fp - 2 * eN

/-- **`A 1 = 0`**: the initial block of a plus reading kills the constant input. -/
theorem act_init_one {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hwm : 0 + (w + 1) ≤ m + 1) :
    act (blk (projOp m L jtSeries) 0 0 (w + 1)) (1 : LambdaField⟦X⟧) = 0 := by
  have hcol : ∀ i : Fin (m + 1), projOp m L jtSeries i 0 = 0 := fun i => by
    have := congrFun (projOp_mulVec_one hL) i
    simpa [Matrix.mulVec, dotProduct, coeffVec_apply, coeff_one,
      Finset.sum_eq_single (0 : Fin (m + 1))] using this
  ext n
  by_cases hn : n < w + 1
  · simp only [act, coeff_ofVec_of_lt _ hn, map_zero]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply, coeff_one]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      rw [blk_apply_win _ hwm]
      simp [winEmb, hcol]
    · simp [hj]
  · simp [act, coeff_ofVec_of_not_lt _ hn]

/-- For the constant input the entering derivative is the edge expression. -/
theorem entering_one_eq_edge (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : B * B = B) (hA : act A (1 : LambdaField⟦X⟧) = 0) :
    entering B (B - A) 1 = edgeAlg B A 1 := by
  rw [entering_eq_edge_sub_self]
  have h0 : mulMat w (0 : LambdaField⟦X⟧) = 0 := by ext i j; simp [mulMat_apply]
  rw [hA, h0, mulMat_one]
  have : B * 1 * (1 - B) = 0 := by
    rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, hB, sub_self]
  unfold edgeAlg
  rw [mulMat_one] at *
  simp only [this, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero]

/-- A matrix `B - A = e f` has zero entering derivative. -/
theorem entering_source_zero (B A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (f : Fin (w + 1) → LambdaField)
    (h : B - A = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f + (1 : LambdaField) • 0)
    (u : LambdaField⟦X⟧) : entering B (B - A) u = 0 := by
  rw [h, entering_split, entering_zero_right, smul_zero]

/-- **The source difference is `e f`.** -/
theorem src_diff {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I' : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I') (h0 : 0 ∉ C) (h0' : 0 ∉ C')
    (hws : s + (w + 1) ≤ m + 1)
    (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1))) (c0 : IsCut L (w + 1))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ I)
    (hC : (Finset.univ.filter fun j => winEmb s w hws j ∈ C) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) :
    blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) s s (w + 1) 0) + (1 : LambdaField) • 0 := by
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have hr := proj_blk_row_eq hL hL' h0 h0' hws c1 c2 c0 hI hC
  have hz := proj_blk_first_row_zero (w := w) hL h0 hwm c0
  have hd := eq_vecMulVec_of_rows (blk (projOp m L jtSeries) s s (w + 1) -
    blk (projOp m L jtSeries) 0 0 (w + 1)) (fun i hi j => by
      rw [Matrix.sub_apply, hr i hi j, sub_self])
  have h0row : (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) 0 =
      blk (projOp m L jtSeries) s s (w + 1) 0 := by
    funext j
    rw [Matrix.sub_apply, hz j, sub_zero]
  rw [h0row] at hd
  rw [smul_zero, add_zero]
  exact hd

/-- **The constant input of `hpair`.**  The paired entering derivative of the mate heads vanishes on
`u = 1`: with `B^2 = B` and `A 1 = 0` it is the edge expression, whose paired sum is that of the
source, where it is zero. -/
theorem paired_entering_one
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    entering (blk (projOp m LH jtSeries) s s (w + 1))
        (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) 1 +
      entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
        (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) 1 = 0 := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  obtain ⟨iF1, -⟩ := blk_idem_board hF h0F hws cF1 cF2 cF0
  obtain ⟨iG1, -⟩ := blk_idem_board hF' h0F' hws cG1 cG2 cG0
  obtain ⟨iH1, -⟩ := blk_idem_board hH h0H hws cH1 cH2 cH0
  obtain ⟨iK1, -⟩ := blk_idem_board hH' h0H' hws cK1 cK2 cK0
  rw [entering_one_eq_edge _ _ iH1 (act_init_one hH hwm),
    entering_one_eq_edge _ _ iK1 (act_init_one hH' hwm),
    edge_sum_all hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2
      cK0 hs1 hvar 1,
    ← entering_one_eq_edge _ _ iF1 (act_init_one hF hwm),
    ← entering_one_eq_edge _ _ iG1 (act_init_one hF' hwm)]
  have sp := src_diff hF hF' h0F h0F' hws cF1 cF2 cF0 hIp hCp
  have sm := src_diff (L := antiT LF) (C' := CF) (I' := IF) hF'
    (by rw [antiT_antiT]; exact hF) h0F' h0F hws cG1 cG2 cG0 hIm hCm
  rw [entering_source_zero _ _ _ sp, entering_source_zero _ _ _ sm, add_zero]

/-- **`lem:enter` on the mate heads.**  For the principal blocks `B^±` of the mate at the window `s`
and the initial blocks `A^±`, with the source inclusions of `lem:include` at the window, the conclusion
of `lem:enter` holds (`B^± - A^± = e f_± ± X`, `e_0^T X = 0`, `eq:comm`, `eq:polar`). -/
theorem lem_enter_mate
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k)) :
    ∃ Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, (∀ j, Y 0 j = 0) ∧
      blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m LH jtSeries) s s (w + 1) 0) + (1 : LambdaField) • Y ∧
      blk (projOp m (antiT LH) jtSeries) s s (w + 1) - blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • Y ∧
      (∀ u x : LambdaField⟦X⟧,
        ((blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m (antiT LH) jtSeries) s s (w + 1)) *
              mulMat w (act Y x) -
            mulMat w (act Y x) * (blk (projOp m LH jtSeries) s s (w + 1) -
              blk (projOp m (antiT LH) jtSeries) s s (w + 1))) *ᵥ coeffVec w u =
          ((blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m (antiT LH) jtSeries) s s (w + 1)) *
              mulMat w (act Y u) -
            mulMat w (act Y u) * (blk (projOp m LH jtSeries) s s (w + 1) -
              blk (projOp m (antiT LH) jtSeries) s s (w + 1))) *ᵥ coeffVec w x) ∧
      ∀ u x : LambdaField⟦X⟧, 2 * Matrix.trace (mulMat w u * Y * mulMat w x * Y) =
        Matrix.trace ((mulMat w x * mulMat w (act (blk (projOp m LH jtSeries) s s (w + 1) -
              blk (projOp m (antiT LH) jtSeries) s s (w + 1)) u) +
            mulMat w u * mulMat w (act (blk (projOp m LH jtSeries) s s (w + 1) -
              blk (projOp m (antiT LH) jtSeries) s s (w + 1)) x)) * Y) -
          fapp (blk (projOp m LH jtSeries) s s (w + 1) 0 -
            blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) (x * act Y u) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨hAp0, hAm0, hopp⟩ := enter_hopp hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
    cH0 cK0 hIp hCp hIm hCm
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  -- the source differences
  have srcDiff : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I C' I'},
      IsPaddedInverse (mulMat m jtSeries) L C I →
      IsPaddedInverse (mulMat m jtSeries) (antiT L) C' I' → 0 ∉ C → 0 ∉ C' →
      IsCut L s → IsCut L (s + (w + 1)) → IsCut L (w + 1) →
      ((Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ I) ⊆
        Finset.univ.filter fun j => winEmb s w hws j ∈ I) →
      ((Finset.univ.filter fun j => winEmb s w hws j ∈ C) ⊆
        insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ C)) →
      blk (projOp m L jtSeries) 0 0 (w + 1) =
        blk (projOp m L jtSeries) s s (w + 1) -
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m L jtSeries) s s (w + 1) 0) + (1 : LambdaField) • 0) ∧
      blk (projOp m L jtSeries) 0 0 (w + 1) =
        blk (projOp m L jtSeries) s s (w + 1) -
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m L jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • 0) := by
    intro L C I C' I' hL hL' h0 h0' c1 c2 c0 hI hC
    have hr := proj_blk_row_eq hL hL' h0 h0' hws c1 c2 c0 hI hC
    have hz := proj_blk_first_row_zero (w := w) hL h0 hwm c0
    have hd := eq_vecMulVec_of_rows (blk (projOp m L jtSeries) s s (w + 1) -
      blk (projOp m L jtSeries) 0 0 (w + 1)) (fun i hi j => by
        rw [Matrix.sub_apply, hr i hi j, sub_self])
    have h0row : (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) 0 =
        blk (projOp m L jtSeries) s s (w + 1) 0 := by
      funext j
      rw [Matrix.sub_apply, hz j, sub_zero]
    rw [h0row] at hd
    refine ⟨?_, ?_⟩ <;> (simp only [smul_zero, add_zero, neg_smul, one_smul, neg_zero]; rw [← hd]; abel)
  obtain ⟨hAsp, -⟩ := srcDiff hF hF' h0F h0F' cF1 cF2 cF0 hIp hCp
  obtain ⟨-, hAsm'⟩ := srcDiff (L := antiT LF) (C' := CF) (I' := IF) hF'
    (by rw [antiT_antiT]; exact hF) h0F' h0F cG1 cG2 cG0 hIm hCm
  obtain ⟨hf, hF2⟩ := enter_observed_first hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
    cH1 cH2 cH0 cK1 cK2 cK0 hs1 hvar
  have hpair1 := paired_entering_one hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0
    cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  -- hpair for every input
  have hpair : ∀ u : LambdaField⟦X⟧,
      entering (blk (projOp m LH jtSeries) s s (w + 1))
          (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) u +
        entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
            blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) u = 0 := by
    intro u
    have hu' : constantCoeff (u - (constantCoeff u) • (1 : LambdaField⟦X⟧)) = 0 := by
      simp
    have h2 := paired_entering_of_order_one hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2
      cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar _ hu'
    have hu : u = (constantCoeff u) • (1 : LambdaField⟦X⟧) +
        (u - (constantCoeff u) • (1 : LambdaField⟦X⟧)) := by abel
    conv_lhs => rw [hu]
    rw [entering_add_right, entering_add_right, entering_smul_right, entering_smul_right]
    have : (constantCoeff u) • entering (blk (projOp m LH jtSeries) s s (w + 1))
          (blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) 1 +
        (constantCoeff u) • entering (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
            blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) 1 = 0 := by
      rw [← smul_add, hpair1, smul_zero]
    rw [add_add_add_comm, this, zero_add]
    exact h2
  have hE : ∀ (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (u x : LambdaField⟦X⟧),
      blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp m LH jtSeries) s s (w + 1) 0) + (1 : LambdaField) • Y →
      blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • Y →
      polarEnergy (blk (projOp m LH jtSeries) s s (w + 1))
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m LH jtSeries) s s (w + 1) 0) + (1 : LambdaField) • Y) u x +
        polarEnergy (blk (projOp m (antiT LH) jtSeries) s s (w + 1))
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • Y) u x =
      polarEnergy (blk (projOp m LF jtSeries) s s (w + 1))
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m LF jtSeries) s s (w + 1) 0) + (1 : LambdaField) • 0) u x +
        polarEnergy (blk (projOp m (antiT LF) jtSeries) s s (w + 1))
          (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • 0) u x := by
    intro Y u x hp hm
    have e1 : Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m LF jtSeries) s s (w + 1) 0) + (1 : LambdaField) • (0 : Matrix _ _ _) =
        blk (projOp m LF jtSeries) s s (w + 1) - blk (projOp m LF jtSeries) 0 0 (w + 1) := by
      rw [hAsp]; abel
    have e2 : Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m (antiT LF) jtSeries) s s (w + 1) 0) + (-1 : LambdaField) • (0 : Matrix _ _ _) =
        blk (projOp m (antiT LF) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) := by
      rw [hAsm']; abel
    rw [← hp, ← hm, e1, e2]
    exact enter_observed_energy hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1 cG2 cG0 cH1 cH2
      cH0 cK1 cK2 cK0 hs1 hvar u x
  exact lem_enter _ _ _ _ _ _ _ _ _ _ hAp0 hAm0 hopp hpair hAsp hAsm' hE hF2 hf

end Core

end SkewRestorationClock.Operators
