-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinPhiOut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinPhiOut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinPhiOut.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinPhiEval

/-!
# The outside sums of the antitranspose under `φ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: a reflection lemma for the
coefficientwise identity `P†(z) = (-1)^s G(-z) / R_0`.  If a sum over a finite index type
carries coefficients `(-1)^{pos - s} x_{f a} / R_0` at the nonnegative position `pos a`, and `f` is a
bijection onto an index type whose positions agree, the sum is `(-1)^s / R_0` times the
reflected polynomial `Q(-X)`.

* `phiSum_reflect`, `phiGen_outP_sum`, `phiGen_outG_sum`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {L : LandingData}

theorem phiSum_reflect {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (pos : α → ℤ) (hpos : ∀ a, 0 ≤ pos a) (posb : β → ℤ)
    (hp : ∀ a, posb (f a) = pos a) (x : β → F) (s : ℕ) (R0 : F) :
    (∑ a, C ((-1 : F) ^ ((pos a - s).natAbs) * x (f a) / R0) * (X : F[X]) ^ (pos a).toNat)
      = C ((-1) ^ s / R0) * ((∑ b, C (x b) * (X : F[X]) ^ (posb b).toNat).comp (-X)) := by
  classical
  have hsq : ∀ n : ℕ, (-1 : F) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  have hε : ∀ k : ℕ, (-1 : F) ^ (((k : ℤ) - s).natAbs) = (-1) ^ s * (-1) ^ k := fun k => by
    rcases le_total s k with h | h
    · have e1 : (((k : ℤ) - s).natAbs) = k - s := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, hsq, one_mul]
    · have e1 : (((k : ℤ) - s).natAbs) = s - k := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, mul_right_comm, hsq, one_mul]
  have hc : ∀ n : ℕ, ((-X : F[X]) ^ n) = C ((-1 : F) ^ n) * X ^ n := fun n => by
    rw [show (-X : F[X]) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine Fintype.sum_bijective f hf _ _ fun a => ?_
  have hn : ((pos a).toNat : ℤ) = pos a := Int.toNat_of_nonneg (hpos a)
  have hε' := hε (pos a).toNat
  rw [hn] at hε'
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, hc, hp a, hε', ← mul_assoc,
    ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  field_simp

theorem phiSum_reflect_ite {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Bijective f) (q : α → Prop) [DecidablePred q] (qb : β → Prop)
    [DecidablePred qb] (hq : ∀ a, qb (f a) ↔ q a) (n : α → ℕ) (nb : β → ℕ)
    (hn : ∀ a, nb (f a) = n a) (pos : α → ℤ) (hpos : ∀ a, pos a = n a) (x : β → F) (s : ℕ)
    (R0 : F) :
    (∑ a, if q a then C ((-1 : F) ^ ((pos a - s).natAbs) * x (f a) / R0) * (X : F[X]) ^ n a
        else 0)
      = C ((-1) ^ s / R0) * ((∑ b, if qb b then C (x b) * (X : F[X]) ^ nb b else 0).comp (-X)) := by
  classical
  have hsq : ∀ n : ℕ, (-1 : F) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  have hε : ∀ k : ℕ, (-1 : F) ^ (((k : ℤ) - s).natAbs) = (-1) ^ s * (-1) ^ k := fun k => by
    rcases le_total s k with h | h
    · have e1 : (((k : ℤ) - s).natAbs) = k - s := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, hsq, one_mul]
    · have e1 : (((k : ℤ) - s).natAbs) = s - k := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, mul_right_comm, hsq, one_mul]
  have hc : ∀ n : ℕ, ((-X : F[X]) ^ n) = C ((-1 : F) ^ n) * X ^ n := fun n => by
    rw [show (-X : F[X]) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine Fintype.sum_bijective f hf _ _ fun a => ?_
  by_cases ha : q a
  · have hb : qb (f a) := (hq a).2 ha
    simp only [ha, hb, if_true]
    have hε' := hε (n a)
    rw [← hpos a] at hε'
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, hc, hn a, hε',
      ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    field_simp
  · have hb : ¬ qb (f a) := fun h => ha ((hq a).1 h)
    simp [ha, hb]

theorem outsideP_nonneg (hW : L.μ.W.Nonempty)     (p : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width) : 0 ≤ (p.val : ℤ) := by
  have h := p.property
  simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at h
  omega

theorem outsideG_nonneg (hW : L.μ.W.Nonempty)     (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) : 0 ≤ (g.val : ℤ) := by
  have h := g.property
  simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at h
  omega

/-- **The outside numerator part of `P†` under `φ` is the outside denominator part of `G`,
reflected.** -/
theorem phiGen_outP_sum (hW : L.μ.W.Nonempty) (s t : ℕ) :
    (∑ p : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width,
        C (phiGen hW s t (landingPC (L.anti hW) p)) *
          (X : (CoordField (LandingCoords L))[X]) ^ (p.val : ℤ).toNat)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ g : OutsideG L.μ.E L.μ.width,
            C (landingX L (landingGC L g)) * X ^ (g.val : ℤ).toNat).comp (-X)) :=
  phiSum_reflect (antiPtoG hW) ⟨antiPtoG_injective hW, antiPtoG_surjective hW⟩
    (fun p => (p.val : ℤ)) (outsideP_nonneg hW) (fun g => (g.val : ℤ))
    (fun p => antiPtoG_val hW p) (fun g => landingX L (landingGC L g)) s _

/-- **The outside denominator part of `G†` under `φ` is the outside numerator part of `P`,
reflected.** -/
theorem phiGen_outG_sum (hW : L.μ.W.Nonempty) (s t : ℕ) :
    (∑ g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
        C (phiGen hW s t (landingGC (L.anti hW) g)) *
          (X : (CoordField (LandingCoords L))[X]) ^ (g.val : ℤ).toNat)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ p : OutsideP L.μ.E L.μ.width,
            C (landingX L (landingPC L p)) * X ^ (p.val : ℤ).toNat).comp (-X)) :=
  phiSum_reflect (antiGtoP hW) ⟨antiGtoP_injective hW, antiGtoP_surjective hW⟩
    (fun g => (g.val : ℤ)) (outsideG_nonneg hW) (fun p => (p.val : ℤ))
    (fun g => antiGtoP_val hW g) (fun p => landingX L (landingPC L p)) s _

open SkewGluing in
/-- **The depth waves of `P†` under `φ` are the depth waves of `G`, reflected.** -/
theorem phiGen_waveP_sum (hW : L.μ.W.Nonempty) (s t : ℕ) :
    (∑ a : Fin (L.anti hW).M, ∑ o : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width,
        if 1 ≤ a.val then
          C (phiGen hW s t (.inr (.inl (a, Sum.inl o)))) *
            (X : (CoordField (LandingCoords L))[X]) ^
              (((L.anti hW).M - a.val) * (L.anti hW).μ.period.toNat +
                (outsidePosP (L.anti hW).μ.E (L.anti hW).μ.width o).toNat)
        else 0)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ a : Fin L.M, ∑ o : OutsideG L.μ.E L.μ.width,
            if 1 ≤ a.val then
              C (landingX L (.inr (.inl (a, Sum.inr o)))) *
                X ^ ((L.M - a.val) * L.μ.period.toNat +
                  (outsidePosG L.μ.E L.μ.width o).toNat)
            else 0).comp (-X)) := by
  classical
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  simp only [hper]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine phiSum_reflect_ite (fun x : Fin L.M × OutsideP (L.anti hW).μ.E (L.anti hW).μ.width =>
      (x.1, antiPtoG hW x.2)) ?_ (fun x => 1 ≤ x.1.val) (fun x => 1 ≤ x.1.val) (fun _ => Iff.rfl)
    (fun x => (L.M - x.1.val) * L.μ.period.toNat + (x.2.val : ℤ).toNat)
    (fun x => (L.M - x.1.val) * L.μ.period.toNat + (x.2.val : ℤ).toNat) (fun _ => rfl)
    (fun x => ((L.M : ℤ) - x.1.val) * L.μ.period.toNat + x.2.val) ?_
    (fun x => landingX L (.inr (.inl (x.1, Sum.inr x.2)))) s _
  · exact ⟨fun x y h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (antiPtoG_injective hW h2),
      fun y => by obtain ⟨o, ho⟩ := antiPtoG_surjective hW y.2; exact ⟨(y.1, o), Prod.ext rfl ho⟩⟩
  · intro x
    have h1 : (((L.M - x.1.val : ℕ) : ℤ)) = (L.M : ℤ) - x.1.val := Nat.cast_sub x.1.isLt.le
    have h2 : (((x.2.val : ℤ).toNat : ℕ) : ℤ) = x.2.val := Int.toNat_of_nonneg (outsideP_nonneg hW x.2)
    push_cast
    rw [h1, h2]

open SkewGluing in
/-- **The depth waves of `G†` under `φ` are the depth waves of `P`, reflected.** -/
theorem phiGen_waveG_sum (hW : L.μ.W.Nonempty) (s t : ℕ) :
    (∑ a : Fin (L.anti hW).M, ∑ o : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width,
        if 1 ≤ a.val then
          C (phiGen hW s t (.inr (.inl (a, Sum.inr o)))) *
            (X : (CoordField (LandingCoords L))[X]) ^
              (((L.anti hW).M - a.val) * (L.anti hW).μ.period.toNat +
                (outsidePosG (L.anti hW).μ.E (L.anti hW).μ.width o).toNat)
        else 0)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ a : Fin L.M, ∑ o : OutsideP L.μ.E L.μ.width,
            if 1 ≤ a.val then
              C (landingX L (.inr (.inl (a, Sum.inl o)))) *
                X ^ ((L.M - a.val) * L.μ.period.toNat +
                  (outsidePosP L.μ.E L.μ.width o).toNat)
            else 0).comp (-X)) := by
  classical
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  simp only [hper]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine phiSum_reflect_ite (fun x : Fin L.M × OutsideG (L.anti hW).μ.E (L.anti hW).μ.width =>
      (x.1, antiGtoP hW x.2)) ?_ (fun x => 1 ≤ x.1.val) (fun x => 1 ≤ x.1.val) (fun _ => Iff.rfl)
    (fun x => (L.M - x.1.val) * L.μ.period.toNat + (x.2.val : ℤ).toNat)
    (fun x => (L.M - x.1.val) * L.μ.period.toNat + (x.2.val : ℤ).toNat) (fun _ => rfl)
    (fun x => ((L.M : ℤ) - x.1.val) * L.μ.period.toNat + x.2.val) ?_
    (fun x => landingX L (.inr (.inl (x.1, Sum.inl x.2)))) s _
  · exact ⟨fun x y h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (antiGtoP_injective hW h2),
      fun y => by obtain ⟨o, ho⟩ := antiGtoP_surjective hW y.2; exact ⟨(y.1, o), Prod.ext rfl ho⟩⟩
  · intro x
    have h1 : (((L.M - x.1.val : ℕ) : ℤ)) = (L.M : ℤ) - x.1.val := Nat.cast_sub x.1.isLt.le
    have h2 : (((x.2.val : ℤ).toNat : ℕ) : ℤ) = x.2.val := Int.toNat_of_nonneg (outsideG_nonneg hW x.2)
    push_cast
    rw [h1, h2]


section lowShift

variable {F : Type*} [Field F]

private theorem eps_eq (s k : ℕ) : (-1 : F) ^ (((k : ℤ) - s).natAbs) = (-1) ^ s * (-1) ^ k := by
  have hsq : ∀ n : ℕ, (-1 : F) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  rcases le_total s k with h | h
  · have e1 : (((k : ℤ) - s).natAbs) = k - s := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [e1, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, hsq, one_mul]
  · have e1 : (((k : ℤ) - s).natAbs) = s - k := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [e1, Nat.add_sub_cancel_left, pow_add, mul_right_comm, hsq, one_mul]

private theorem neg_pow_poly (n : ℕ) : ((-X : F[X]) ^ n) = C ((-1 : F) ^ n) * X ^ n := by
  rw [show (-X : F[X]) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow]

end lowShift

open SkewGluing in
/-- **The denominator of `G†` below the span under `φ` is the low numerator of `P`, reflected.** -/
theorem phiGen_lowG_sum (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hs : s ∈ lowPPositions L)
    (hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0) :
    ((X : (CoordField (LandingCoords L))[X]) ^ s +
        ∑ k ∈ lowGPositions (L.anti hW) s,
          C (phiGen hW s t (.inr (.inr (.inl (.inr k))))) * X ^ k)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ k ∈ lowPPositions L,
            C (landingX L (.inr (.inr (.inl (.inl k))))) * X ^ k).comp (-X)) := by
  classical
  rw [lowGPositions_anti hW hca hph]
  conv_rhs => rw [← Finset.insert_erase hs, Finset.sum_insert (Finset.notMem_erase s _),
    Polynomial.add_comp, mul_add]
  congr 1
  · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, neg_pow_poly,
      ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    rw [show (-1 : CoordField (LandingCoords L)) ^ s / landingX L (.inr (.inr (.inl (.inl s)))) *
      landingX L (.inr (.inr (.inl (.inl s)))) * (-1) ^ s = 1 by
        field_simp; rw [← pow_mul, mul_comm, pow_mul]; simp]
    simp
  · rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hks : k ≠ s := (Finset.mem_erase.1 hk).1
    simp only [phiGen, if_neg hks]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, neg_pow_poly, eps_eq,
      ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    field_simp

open SkewGluing in
/-- **The returned shift of `L.anti` under `φ` is the returned shift of `L`, reflected.** -/
theorem phiGen_shift_sum (hW : L.μ.W.Nonempty) (s t : ℕ)
    (hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0) :
    (∑ j ∈ Finset.Icc 1 (L.anti hW).M,
        C (phiGen hW s t (.inr (.inr (.inr j)))) *
          (X : (CoordField (LandingCoords L))[X]) ^ (s + j * (L.anti hW).μ.period.toNat))
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((∑ j ∈ Finset.Icc 1 L.M,
            C (landingX L (.inr (.inr (.inr j)))) * X ^ (s + j * L.μ.period.toNat)).comp (-X)) := by
  classical
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  rw [hper, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
  simp only [phiGen, hj0, if_false]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, neg_pow_poly]
  have key : (-1 : CoordField (LandingCoords L)) ^ (j * L.μ.period.toNat) *
      landingX L (.inr (.inr (.inr j))) / landingX L (.inr (.inr (.inl (.inl s)))) =
      (-1) ^ s / landingX L (.inr (.inr (.inl (.inl s)))) * landingX L (.inr (.inr (.inr j))) *
        (-1) ^ (s + j * L.μ.period.toNat) := by
    have h2 : (-1 : CoordField (LandingCoords L)) ^ (j * L.μ.period.toNat) =
        (-1) ^ s * (-1) ^ (s + j * L.μ.period.toNat) := by
      rw [pow_add, ← mul_assoc, ← mul_pow]; simp
    rw [h2]; field_simp
  rw [key]
  simp only [map_mul]
  ring


open SkewGluing in
/-- **Evaluation of `P†`.**  Under `φ`, the numerator of `L.anti` is
`(-1)^s / R_0` times the reflected denominator of `L`, plus the reflected returned shift. -/
theorem phiGen_chartP (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hnm : ¬ L.μ.case.IsMixed)
    (hnma : ¬ (L.anti hW).μ.case.IsMixed) :
    chartP (L.anti hW) (phiGen hW s t) s
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((chartG L (landingX L) s t).comp (-X)) +
        C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((returnedShift L.M L.μ.period.toNat s
            (fun m => landingX L (.inr (.inr (.inr m))))).comp (-X)) := by
  classical
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
  have hA := phiGen_lowP_sum hW hca hph
  have hB := phiGen_outP_sum hW s t
  have hC := phiGen_shift_sum hW s t hR0
  have hD := phiGen_waveP_sum hW s t
  unfold chartP chartG returnedShift
  rw [if_neg hnma, if_neg hnm, sub_zero]
  simp only [hper, Polynomial.add_comp, mul_add] at hA hB hC hD ⊢
  linear_combination hA + hB + hC + hD


open SkewGluing in
/-- **Evaluation of `G†`.**  Under `φ`, the denominator of `L.anti` is `(-1)^s / R_0` times the
reflected numerator of `L`, without its returned shift. -/
theorem phiGen_chartG (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hs : s ∈ lowPPositions L) (hnm : ¬ L.μ.case.IsMixed)
    (hnma : ¬ (L.anti hW).μ.case.IsMixed) :
    chartG (L.anti hW) (phiGen hW s t) s s
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((chartP L (landingX L) s).comp (-X)) -
        C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((returnedShift L.M L.μ.period.toNat s
            (fun m => landingX L (.inr (.inr (.inr m))))).comp (-X)) := by
  classical
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
  have hA := phiGen_lowG_sum hW hca hph hs hR0
  have hB := phiGen_outG_sum hW s t
  have hD := phiGen_waveG_sum hW s t
  unfold chartP chartG
  rw [if_neg hnma, if_neg hnm]
  simp only [hper, Polynomial.add_comp, mul_add] at hA hB hD ⊢
  linear_combination hA + hB + hD

end SkewRibbonRecognition.Comparison
