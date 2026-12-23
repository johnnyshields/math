/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateTemplate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateCyclic
import SkewRestorationClock.Domino.PrefixCyc1
import SkewRestorationClock.Compensation.Comp2CycOffGrid

/-!
# The template of a strip and the period off the grid

Formalizes `shields-2026-skew-restoration-clock.tex`, `prop:private-period`: "The two neutral support
masks are the selected input phases `C` and the allowed output phases `I^c` ... Adjoin the restored
seat to its own mask only.  For `g ∣ d ∣ d_*` reduce each mask separately modulo `d` ... Call the
resulting pair a template if the two cardinalities sum to `d + 1`", and its consequence (3) ⇒ (2):
a template at `d` gives period `d` of every signed level on the rows off the `d`-grid.

* `StripTmpl S d`: the template count of a strip, for either seat kind: an input seat `s` is added
  to the input mask, an output seat `r` to the output mask (`I^c`).
* `offGrid_of_stripTmpl`: `StripTmpl S d` and `d ∣ p` give `OffGridPeriodic N d (cycProj S.L jtSeries S.û)`
  for every `N` (the folded system of lane-comp2's `sLevel_period_of_template`, instantiated).
* `cyclicOffGrid_of_stripTmpl`: the first half of `CyclicCriterion` for `Tmpl = StripTmpl S`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix
open SkewRestorationClock.Compensation

section Aux

variable {p : ℕ}

/-- On a row `i ∈ I` the padded inverse is a right inverse of `M_H` on every vector. -/
theorem ML_mulVec {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (w : Fin p → LambdaField⟦X⟧) {i : Fin p}
    (hi : i ∈ I) : (phaseMat p jtSeries *ᵥ (L *ᵥ w)) i = w i := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [ML_entry hL hi hi, if_pos rfl, one_mul]
  · intro j _ hj
    by_cases hjI : j ∈ I
    · rw [ML_entry hL hi hjI, if_neg (Ne.symm hj), zero_mul]
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro c _
      rw [hL.col_eq_zero c j hjI, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem coeff_eq_phaseVec (hp : 0 < p) (g : LambdaField⟦X⟧) (n : ℕ) :
    coeff n g = coeff (n / p) (phaseVec p g ⟨n % p, Nat.mod_lt _ hp⟩) := by
  unfold phaseVec
  exact coeff_eq_phase p g n

theorem coeff_ofPhases_eq (hp : 0 < p) (v : Fin p → LambdaField⟦X⟧) (n : ℕ) :
    coeff n (ofPhases p v) = coeff (n / p) (v ⟨n % p, Nat.mod_lt _ hp⟩) := by
  simp [ofPhases, hp]

end Aux

section Fold

variable {N d : ℕ}

theorem mod_mod_grid (hd : 0 < d) (n : ℕ) : (n % (N * d)) % d = n % d :=
  Nat.mod_mod_of_dvd n (Dvd.intro_left N rfl)

/-- The input-seat strip as a `CycFold`: `A = C mod d ∪ {s mod d}`, `B = I^c mod d`. -/
theorem cycFold_inp (hd : 0 < d) {L : Matrix (Fin (N * d)) (Fin (N * d)) LambdaField⟦X⟧}
    {C I : Finset (Fin (N * d))} (hL : IsPaddedInverse (phaseMat (N * d) jtSeries) L C I)
    (s : Fin (N * d)) (hû0 : constantCoeff (cycSig L jtSeries s) ≠ 0) :
    CycFold N d ((C.image fun k : Fin (N * d) => (k : ℕ) % d) ∪ {(s : ℕ) % d})
      ((Finset.univ.filter fun k : Fin (N * d) => k ∉ I).image fun k : Fin (N * d) => (k : ℕ) % d)
      jtSeries (cycSig L jtSeries s) L C I := by
  have hp : 0 < N * d := by
    have := s.2; omega
  refine ⟨hd, ?_, ?_, hL, hû0, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h; exact Nat.mod_lt _ hd
    · rw [Finset.mem_singleton.mp h]; exact Nat.mod_lt _ hd
  · intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr; exact Nat.mod_lt _ hd
  · intro k hk
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · intro k hk
    by_contra hkI
    exact hk (Finset.mem_image.mpr ⟨k, by simp [hkI], rfl⟩)
  · intro n hn
    by_contra hA
    apply hn
    have hns : n ≠ s := fun h => hA (Finset.mem_union_right _ (by simp [h]))
    have hnC : (⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)) ∉ C := by
      intro hC
      apply hA
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hC, ?_⟩)
      exact mod_mod_grid hd n
    unfold cycSig
    rw [map_sub, coeff_X_pow, if_neg hns, coeff_ofPhases_eq hp]
    have : (L *ᵥ phaseVec (N * d) (jtSeries * (X : LambdaField⟦X⟧) ^ (s : ℕ)))
        ⟨n % (N * d), Nat.mod_lt _ hp⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hL.row_eq_zero _ hnC j, zero_mul]
    rw [this]
    simp
  · intro n hn
    by_contra hv
    have hnI : (⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)) ∈ I := by
      by_contra hnI
      apply hn
      refine Finset.mem_image.mpr ⟨(⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)), by simp [hnI], ?_⟩
      exact mod_mod_grid hd n
    apply hv
    rw [coeff_eq_phaseVec hp, phaseVec_mul]
    have h1 := phaseVec_cycSig L jtSeries s
    rw [h1, Matrix.mulVec_sub]
    simp only [Pi.sub_apply, ML_mulVec hL _ hnI, sub_self]
    simp

/-- The output-seat strip as a `CycFold`: `A = C mod d`, `B = I^c mod d ∪ {r mod d}`. -/
theorem cycFold_out (hd : 0 < d) {L : Matrix (Fin (N * d)) (Fin (N * d)) LambdaField⟦X⟧}
    {C I : Finset (Fin (N * d))} (hL : IsPaddedInverse (phaseMat (N * d) jtSeries) L C I)
    (r : Fin (N * d)) (hû0 : constantCoeff (cycSigOut L r) ≠ 0) :
    CycFold N d (C.image fun k : Fin (N * d) => (k : ℕ) % d)
      (((Finset.univ.filter fun k : Fin (N * d) => k ∉ I).image fun k : Fin (N * d) => (k : ℕ) % d)
        ∪ {(r : ℕ) % d})
      jtSeries (cycSigOut L r) L C I := by
  have hp : 0 < N * d := by
    have := r.2; omega
  refine ⟨hd, ?_, ?_, hL, hû0, ?_, ?_, ?_, ?_⟩
  · intro r' hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr; exact Nat.mod_lt _ hd
  · intro r' hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h; exact Nat.mod_lt _ hd
    · rw [Finset.mem_singleton.mp h]; exact Nat.mod_lt _ hd
  · intro k hk
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · intro k hk
    by_contra hkI
    exact hk (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, by simp [hkI], rfl⟩))
  · intro n hn
    by_contra hA
    apply hn
    have hnC : (⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)) ∉ C := by
      intro hC
      apply hA
      exact Finset.mem_image.mpr ⟨_, hC, mod_mod_grid hd n⟩
    unfold cycSigOut
    rw [coeff_ofPhases_eq hp]
    have : (L *ᵥ (Pi.single r (1 : LambdaField⟦X⟧) : Fin (N * d) → LambdaField⟦X⟧))
        ⟨n % (N * d), Nat.mod_lt _ hp⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hL.row_eq_zero _ hnC j, zero_mul]
    rw [this]
    simp
  · intro n hn
    by_contra hv
    have hnB : (⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)) ∈ I ∧
        (n % (N * d)) % d ≠ (r : ℕ) % d := by
      constructor
      · by_contra hnI
        apply hn
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨n % (N * d), Nat.mod_lt _ hp⟩ : Fin (N * d)), by simp [hnI], ?_⟩)
        exact mod_mod_grid hd n
      · intro h
        apply hn
        refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
        rw [← h]; exact (mod_mod_grid hd n).symm
    apply hv
    rw [coeff_eq_phaseVec hp, phaseVec_mul]
    have h1 : phaseVec (N * d) (cycSigOut L r) = L *ᵥ Pi.single r 1 := by
      funext j; exact phase_ofPhases _ j
    rw [h1, ML_mulVec hL _ hnB.1, Pi.single_eq_of_ne]
    · simp
    · intro h
      apply hnB.2
      have := congrArg Fin.val h
      simp only at this
      rw [this]

end Fold

section Strip

variable {p : ℕ}

/-- **The template count of a strip** at `d`: `|A| + |B| = d + 1` with `A = C mod d` and
`B = I^c mod d`, the input seat added to `A` (input kind) or the output seat added to `B` (output
kind). -/
def StripTmpl : AnyStrip LambdaField p jtSeries → ℕ → Prop
  | .inp S, d =>
    ((S.C.image fun k : Fin p => (k : ℕ) % d) ∪ {(S.s : ℕ) % d}).card +
      ((Finset.univ.filter fun k : Fin p => k ∉ S.I).image fun k : Fin p => (k : ℕ) % d).card
        = d + 1
  | .out S, d =>
    (S.C.image fun k : Fin p => (k : ℕ) % d).card +
      (((Finset.univ.filter fun k : Fin p => k ∉ S.I).image fun k : Fin p => (k : ℕ) % d)
        ∪ {(S.r : ℕ) % d}).card = d + 1

/-- **(3) ⇒ (2) for a strip**: a template at `d ∣ p` gives period `d` of every signed level of
`cycProj S.L jtSeries S.û` on the rows off the `d`-grid. -/
theorem offGrid_of_stripTmpl (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ}
    (hdp : d ∣ p) (hT : StripTmpl S d) (N' : ℤ) :
    OffGridPeriodic N' d (cycProj S.L jtSeries S.û) := by
  obtain ⟨N, hN⟩ := hdp
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hp' : p = N * d := by rw [hN, mul_comm]
  subst hp'
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h => by subst h; omega
  cases S with
  | inp S' =>
    intro v i _ hi
    exact sLevel_period_of_template (cycFold_inp hd S'.hL S'.s (S'.û_const_ne hp)) hT hN1 v i hi
  | out S' =>
    intro v i _ hi
    exact sLevel_period_of_template (cycFold_out hd S'.hL S'.r (S'.û_const_ne hp)) hT hN1 v i hi

/-- The first half of `CyclicCriterion` for `Tmpl = StripTmpl S`. -/
theorem cyclicOffGrid_of_stripTmpl (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    ∀ d : ℕ, d ∣ p → StripTmpl S d → ∀ N : ℤ, OffGridPeriodic N d (cycProj S.L jtSeries S.û) :=
  fun _ hdp hT N => offGrid_of_stripTmpl hp S hdp hT N

/-- **(1) ⇒ (3) with the least clause, for a strip**: the one statement left of `prop:private-period`
(`lem:two-input`, permanent rises).  A period `D` of the levels `v ≤ D - 2` off the `g`-grid gives a
template `d` (`g ∣ d ∣ D`) that is at most every joint period at that depth. -/
def StripLeast (S : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ g D : ℕ, 2 ≤ g → g ∣ D → D ∣ p →
    PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) →
      ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧
        ∀ c : ℕ, 0 < c → g ∣ c →
          PrivJoint g c (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) → d ≤ c

end Strip

/-- **`LemPrivatePeriod` from `StripLeast`** for the four strips of every `SubgroupContext`: with
(3) ⇒ (2) proved (`offGrid_of_stripTmpl`), `StripLeast` is the only input. -/
theorem lemPrivatePeriod_of_stripLeast
    (h : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
        ∀ S ∈ [S₁, S₂, S₃, S₄], StripLeast S) : LemPrivatePeriod :=
  lemPrivatePeriod_of_cyclic fun p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS =>
    ⟨StripTmpl S, cyclicOffGrid_of_stripTmpl (by have := ctx.setting.shift.hp; omega) S,
      h p r w q h' b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx S hS⟩

end SkewRestorationClock.Domino
