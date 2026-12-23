/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedMod.lean (neutral strip)
import SkewRestorationClock.Domino.CyclicProjMotion
import SkewRestorationClock.Domino.MixedTransport
import SkewRestorationClock.Domino.Mixed

/-!
# The mixed identity modulo `t²` for four cyclic operators

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:mixed`): the abstract mixed identity (`mixed_identity`) in the quotient
`𝒜 / t² 𝒜 = K⟦z⟧ / (z^{2p})`.

Four matrices `P₁, P₂, P₃, P₄` over `K⟦t⟧` with the common sum `P₁ + P₂ ≡ P₃ + P₄` modulo `t²` and
the common motion sum `Σ ± [M_{P_k f}, P_k] + P_k M_f (1 - P_k) ≡ 0` modulo `t²` for every `f`
(`eq:period-sum` and its derivative) satisfy the mixed identity for `D = P₁ - P₃`, `B = P₁ - P₄`
through degree `2p - 1` (`mixed_mod`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem phaseVec_ofPhases (v : Fin p → K⟦X⟧) : phaseVec p (ofPhases p v) = v := by
  funext i; exact phase_ofPhases v i

theorem cycApply_arg_add (P : Matrix (Fin p) (Fin p) K⟦X⟧) (a b : K⟦X⟧) :
    cycApply P (a + b) = cycApply P a + cycApply P b := by
  unfold cycApply
  rw [phaseVec_add, Matrix.mulVec_add, ofPhases_add]

theorem cycApply_arg_sub (P : Matrix (Fin p) (Fin p) K⟦X⟧) (a b : K⟦X⟧) :
    cycApply P (a - b) = cycApply P a - cycApply P b := by
  have := cycApply_arg_add P (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem cycApply_mulMat (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (y : K⟦X⟧) :
    cycApply (A * B) y = cycApply A (cycApply B y) := by
  unfold cycApply
  rw [phaseVec_ofPhases, Matrix.mulVec_mulVec]

theorem cycApply_phaseMat (hp : 0 < p) (g y : K⟦X⟧) : cycApply (phaseMat p g) y = g * y := by
  unfold cycApply
  rw [← phaseVec_mul, ofPhases_phaseVec hp]

theorem cycApply_one_mat (hp : 0 < p) (y : K⟦X⟧) :
    cycApply (1 : Matrix (Fin p) (Fin p) K⟦X⟧) y = y := by
  unfold cycApply
  rw [Matrix.one_mulVec, ofPhases_phaseVec hp]

/-- **A matrix with entries divisible by `t²` acts trivially modulo `t²`.** -/
theorem coeff_cycApply_of_dvd2 (hp : 0 < p) {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M)
    (y : K⟦X⟧) {n : ℕ} (hn : n < 2 * p) : coeff n (cycApply M y) = 0 := by
  have h : ∀ i : Fin p, (X : K⟦X⟧) ^ 2 ∣ (M *ᵥ phaseVec p y) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (hM i l) _
  have hmod : n % p < p := Nat.mod_lt _ hp
  have h1 := (PowerSeries.X_pow_dvd_iff.mp (h ⟨n % p, hmod⟩)) (n / p)
    (by rw [Nat.div_lt_iff_lt_mul hp]; omega)
  have e := congrFun (phaseVec_cycApply M y) ⟨n % p, hmod⟩
  simp only [phaseVec] at e
  have h3 : n / p * p + n % p = n := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have := congrArg (coeff (n / p)) e
  rw [coeff_phase, h3] at this
  rw [this]
  exact h1

/-- The action of the motion matrix. -/
theorem cycApply_motMat (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f y : K⟦X⟧) :
    cycApply (motMat P f) y =
      cycApply P f * cycApply P y - cycApply P (cycApply P f * y) +
        cycApply P (f * (y - cycApply P y)) := by
  unfold motMat
  have h1 : cycApply (1 - P) y = y - cycApply P y := by
    rw [cycApply_sub, cycApply_one_mat hp]
  rw [cycApply_add, cycApply_sub, cycApply_mulMat, cycApply_mulMat, cycApply_mulMat,
    cycApply_phaseMat hp, cycApply_phaseMat hp, h1, cycApply_mulMat, cycApply_phaseMat hp]

section Quotient

variable (K p)

/-- The ideal `(z^{2p}) = t² 𝒜`. -/
noncomputable def I2 : Ideal K⟦X⟧ := Ideal.span {(X : K⟦X⟧) ^ (2 * p)}

variable {K p}

theorem mem_I2 {x : K⟦X⟧} : x ∈ I2 K p ↔ ∀ n, n < 2 * p → coeff n x = 0 := by
  rw [I2, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

/-- The additive endomorphism `y ↦ P y` of `𝒜`. -/
noncomputable def cycHom (P : Matrix (Fin p) (Fin p) K⟦X⟧) : K⟦X⟧ →+ K⟦X⟧ where
  toFun := cycApply P
  map_zero' := by
    have := cycApply_arg_add P 0 0
    rw [add_zero] at this
    simpa using this
  map_add' := cycApply_arg_add P

theorem cycHom_apply (P : Matrix (Fin p) (Fin p) K⟦X⟧) (y : K⟦X⟧) : cycHom P y = cycApply P y :=
  rfl

theorem cycHom_mem_I2 (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) {x : K⟦X⟧} (hx : x ∈ I2 K p) :
    cycHom P x ∈ I2 K p := by
  rw [I2, Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨g, rfl⟩ := hx
  rw [cycHom_apply, show (X : K⟦X⟧) ^ (2 * p) * g = X ^ p * (X ^ p * g) by ring,
    cycApply_X_pow_mul hp, cycApply_X_pow_mul hp, ← mul_assoc, ← pow_add, two_mul]
  exact dvd_mul_right _ _

/-- The descent of a function preserving the ideal to the quotient. -/
noncomputable def dfun (f : K⟦X⟧ → K⟦X⟧) (r : K⟦X⟧ ⧸ I2 K p) : K⟦X⟧ ⧸ I2 K p :=
  Ideal.Quotient.mk _ (f (Function.surjInv Ideal.Quotient.mk_surjective r))

theorem dfun_mk (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ I2 K p, f x ∈ I2 K p) (x : K⟦X⟧) :
    dfun (p := p) f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := by
  unfold dfun
  set y := Function.surjInv Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (I2 K p) x) with hy
  have h : Ideal.Quotient.mk (I2 K p) y = Ideal.Quotient.mk (I2 K p) x :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have h2 : y - x ∈ I2 K p := Ideal.Quotient.eq.mp h
  have h3 := hf _ h2
  rw [map_sub] at h3
  exact Ideal.Quotient.eq.mpr (by simpa using h3)

/-- The descent of an additive endomorphism preserving the ideal to the quotient. -/
noncomputable def descend (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ I2 K p, f x ∈ I2 K p) :
    (K⟦X⟧ ⧸ I2 K p) →+ (K⟦X⟧ ⧸ I2 K p) where
  toFun := dfun (p := p) f
  map_zero' := by
    have := dfun_mk (p := p) f hf 0
    rw [map_zero, map_zero, map_zero] at this
    exact this
  map_add' := fun r s => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_add, dfun_mk f hf, dfun_mk f hf, dfun_mk f hf, map_add, map_add]

theorem descend_mk (f : K⟦X⟧ →+ K⟦X⟧) (hf : ∀ x ∈ I2 K p, f x ∈ I2 K p) (x : K⟦X⟧) :
    descend f hf (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) := dfun_mk f hf x

/-- The operator `P` on the quotient `𝒜 / t² 𝒜`. -/
noncomputable def qop (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) :
    (K⟦X⟧ ⧸ I2 K p) →+ (K⟦X⟧ ⧸ I2 K p) :=
  descend (cycHom P) (fun _ hx => cycHom_mem_I2 hp P hx)

theorem qop_mk (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (x : K⟦X⟧) :
    qop hp P (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (cycApply P x) :=
  descend_mk _ _ x

/-- **The mixed identity through degree `2p - 1`.**  Four matrices with the common sum and the
common motion sum modulo `t²` satisfy the mixed identity for `D = P₁ - P₃`, `B = P₁ - P₄`. -/
theorem mixed_mod (hp : 0 < p) (P1 P2 P3 P4 : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hsum : Dvd2 ((P1 + P2) - (P3 + P4)))
    (hmot : ∀ f, Dvd2 ((motMat P1 f + motMat P2 f) - (motMat P3 f + motMat P4 f)))
    (x y : K⟦X⟧) {n : ℕ} (hn : n < 2 * p) :
    coeff n (mixErrA (P1 - P3) (P1 - P4) x y) = 0 := by
  have hO : ∀ (P : Matrix (Fin p) (Fin p) K⟦X⟧) z,
      qop hp P (Ideal.Quotient.mk (I2 K p) z) = Ideal.Quotient.mk (I2 K p) (cycApply P z) :=
    fun P z => qop_mk hp P z
  have hs : ∀ z : K⟦X⟧ ⧸ I2 K p, qop hp P1 z + qop hp P2 z = qop hp P3 z + qop hp P4 z := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [hO]
    rw [← map_add, ← map_add, Ideal.Quotient.eq, ← cycApply_add, ← cycApply_add, ← cycApply_sub,
      mem_I2]
    intro m hm
    exact coeff_cycApply_of_dvd2 hp hsum x hm
  have hm : ∀ f y : K⟦X⟧ ⧸ I2 K p, motion (qop hp P1) f y + motion (qop hp P2) f y =
      motion (qop hp P3) f y + motion (qop hp P4) f y := by
    intro f y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmk : ∀ P : Matrix (Fin p) (Fin p) K⟦X⟧,
        motion (qop hp P) (Ideal.Quotient.mk (I2 K p) f) (Ideal.Quotient.mk (I2 K p) y) =
        Ideal.Quotient.mk (I2 K p) (cycApply P f * cycApply P y - cycApply P (cycApply P f * y) +
          cycApply P (f * (y - cycApply P y))) := by
      intro P
      rw [motion_apply]
      simp only [hO, map_add, ← map_mul, ← map_sub]
    rw [hmk, hmk, hmk, hmk, ← map_add, ← map_add, Ideal.Quotient.eq, mem_I2]
    intro m hm
    have := coeff_cycApply_of_dvd2 hp (hmot f) y hm
    rw [cycApply_sub, cycApply_add, cycApply_add, cycApply_motMat hp, cycApply_motMat hp,
      cycApply_motMat hp, cycApply_motMat hp] at this
    exact this
  have h := mixed_identity (qop hp P1) (qop hp P3) (qop hp P4) (qop hp P2) hs hm
    (Ideal.Quotient.mk (I2 K p) x) (Ideal.Quotient.mk (I2 K p) y)
  simp only [AddMonoidHom.sub_apply, hO, ← map_mul, ← map_sub, ← map_add] at h
  have h2 := Ideal.Quotient.eq.mp h
  rw [mem_I2] at h2
  have h3 := h2 n hn
  unfold mixErrA
  simp only [cycApply_sub, map_sub, map_add] at h3 ⊢
  exact h3

end Quotient

end SkewRestorationClock.Domino
