/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.TransferSpectrum
import EdreiRecon.PrimitivePerron
import EdreiRecon.RankTotNonneg

/-!
# What the oscillation criterion does and does not give

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §2.3 (`thm:transfer`), the spectral
half.  `TransferSpectrum` carries it against a hypothesis it calls compound positivity: every
surviving compound `∧^r K̂` entrywise positive.  This file settles whether that hypothesis
follows from the Gantmacher--Krein criterion, and it does not.

`oscWitness` is `L Lᵀ` with `L` the bidiagonal root factor at `x = 1` in size three, so

  `M = !![1, 1, 0; 1, 2, 1; 0, 1, 2]`.

Total nonnegativity is free -- `L` and `Lᵀ` are totally nonnegative and Cauchy--Binet
propagates it across the product -- `det M = 1`, and both off-diagonals are positive, so `M`
satisfies the criterion.  But `M 0 2 = 0`, and the entries of `∧^1 M` are the entries of `M`, so
compound positivity fails **at order one**: `not_forall_compoundPos_of_oscillatoryCriterion`.
The criterion constrains only the three central diagonals, and an oscillatory matrix is allowed
zeros away from them -- a Jacobi matrix has them.

Three things keep this from being a statement about a degenerate matrix:

* `M` is honestly oscillatory: `M ^ 2` is entrywise positive, and in fact totally positive.
* `M`'s own spectrum is real, positive and simple, so the *conclusion* of `thm:transfer` holds
  for it.  What fails is the hypothesis, which is too strong.
* Order three is minimal: for a `2 × 2` matrix the criterion forces every entry to be positive
  (`entry_pos_of_oscillatoryCriterion_two`), so compound positivity holds there.

What the criterion does deliver is oscillation itself, and that is
`isOscillatory_of_oscillatoryCriterion`: the criterion forces every quasi-principal minor to be
positive (`quasiPrincipalPos_of_oscillatoryCriterion`), and positivity of the quasi-principal
minors supplies a chain of positive minors joining any two selections, hence a totally positive
power.

The correct chain is the classical one, and `CompoundPower` below starts it: total positivity
gives compound positivity outright (`compoundPos_of_minorsPos`), so a totally positive matrix
has a fully real spectrum (`exists_charpoly_eq_prod_of_minorsPos`); and `compound_pow` makes
`∧^r (A ^ p) = (∧^r A) ^ p`, so when some power of `A` is totally positive every compound of `A`
is primitive.  The step from primitivity to the spectrum of `A` itself is
`PrimitiveSpectrum`.

Sorry-free.
-/

set_option linter.style.longFile 1700

open Matrix

namespace EdreiRecon

/-! ## The witness -/

section Witness

/-- The bidiagonal root factor at `x = 1` in size three: ones on the diagonal and the first
subdiagonal. -/
noncomputable def oscL : Matrix (Fin 3) (Fin 3) ℝ := Shields.rootFactor 1 3

/-- **The witness.**  `L Lᵀ`, a `3 × 3` Jacobi matrix satisfying the Gantmacher--Krein
criterion. -/
noncomputable def oscWitness : Matrix (Fin 3) (Fin 3) ℝ := oscL * oscL.transpose

/-- Nonnegative minors pass to the transpose: a minor of `Aᵀ` is a minor of `A` with the two
selections exchanged. -/
theorem minorsNonneg_transpose {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : MinorsNonneg k A) : MinorsNonneg k A.transpose := by
  intro f g hf hg
  have hsub : (A.transpose.submatrix f g) = (A.submatrix g f).transpose := rfl
  rw [hsub, Matrix.det_transpose]
  exact hA g f hg hf

theorem oscL_apply (i j : Fin 3) :
    oscL i j = if (i : ℕ) = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

theorem oscWitness_eq : oscWitness = !![1, 1, 0; 1, 2, 1; 0, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oscWitness, Matrix.mul_apply, Fin.sum_univ_three, oscL_apply] <;> norm_num

theorem minorsNonneg_oscWitness (r : ℕ) : MinorsNonneg r oscWitness :=
  (Shields.minorsNonneg_rootFactor zero_le_one r 3).mul
    (minorsNonneg_transpose (Shields.minorsNonneg_rootFactor zero_le_one r 3))

theorem det_oscWitness : oscWitness.det = 1 := by
  rw [oscWitness_eq]
  simp [Matrix.det_fin_three]
  norm_num

theorem oscWitness_zero_two : oscWitness 0 2 = 0 := by
  rw [oscWitness_eq]; simp

/-- The witness satisfies all three hypotheses of the criterion. -/
theorem oscillatoryCriterion_oscWitness : OscillatoryCriterion oscWitness where
  minorsNonneg := minorsNonneg_oscWitness
  nonsingular := by rw [det_oscWitness]; norm_num
  offDiag_pos := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [oscWitness_eq]

end Witness

/-! ## Compound positivity fails at order one -/

section Refutation

/-- The constant selection of a single index is strictly monotone: `Fin 1` has no pair to
compare. -/
private theorem strictMono_const_one {n : ℕ} (i : Fin n) : StrictMono (fun _ : Fin 1 => i) := by
  intro a b hab
  exact absurd (Subsingleton.elim a b) (ne_of_lt hab)

private noncomputable def sel1 (i : Fin 3) : Shields.increasingSelections 1 3 :=
  ⟨fun _ => i, Shields.mem_increasingSelections.mpr (strictMono_const_one i)⟩

private theorem compound_one_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Shields.compound 1 A (sel1 i) (sel1 j) = A i j := by
  rw [Shields.compound_apply, Matrix.det_fin_one]
  rfl

/-- **The criterion does not give compound positivity, and the failure is at order one.**
`∧^1 M` is the matrix of entries of `M`; the criterion leaves the entries off the three central
diagonals unconstrained, and the witness has a zero among them. -/
theorem not_compoundPos_oscWitness :
    ¬ ∀ r, r ≤ 3 → Shields.compound r oscWitness ≠ 0 →
        ∀ f g : Shields.increasingSelections r 3, 0 < Shields.compound r oscWitness f g := by
  intro h
  have hne : Shields.compound 1 oscWitness ≠ 0 := by
    intro hc
    have h00 : Shields.compound 1 oscWitness (sel1 0) (sel1 0) = 0 := by rw [hc]; rfl
    rw [compound_one_apply, oscWitness_eq] at h00
    norm_num at h00
  have hpos := h 1 (by norm_num) hne (sel1 0) (sel1 2)
  rw [compound_one_apply, oscWitness_zero_two] at hpos
  exact absurd hpos (lt_irrefl 0)

/-- **The implication `criterion ⟹ compound positivity` is false.**  This is the hypothesis
`TransferSpectrum.exists_charpoly_eq_prod_of_criterion` carries, and it cannot be discharged
from the criterion: `oscWitness` satisfies the criterion and refutes the conclusion. -/
theorem not_forall_compoundPos_of_oscillatoryCriterion :
    ¬ ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ), OscillatoryCriterion M →
        ∀ r, r ≤ m → Shields.compound r M ≠ 0 →
          ∀ f g : Shields.increasingSelections r m, 0 < Shields.compound r M f g :=
  fun h => not_compoundPos_oscWitness (h 3 oscWitness oscillatoryCriterion_oscWitness)

end Refutation

/-! ## Order three is minimal -/

section TwoByTwo

/-- **At size two the criterion does give compound positivity**, because it already forces
every entry to be positive.  Total nonnegativity at order one puts all four entries at
`0 ≤`, the criterion's third hypothesis puts both off-diagonal entries at `0 <`, and
nonsingularity upgrades `0 ≤ det M` to `0 < det M`, so
`M 0 0 * M 1 1 > M 0 1 * M 1 0 > 0` and neither diagonal entry can vanish.  This is what
makes `oscWitness` minimal: the criterion leaves an entry unconstrained only once there is a
position off the three central diagonals, and size three is the first size that has one. -/
theorem entry_pos_of_oscillatoryCriterion_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : OscillatoryCriterion M) (i j : Fin 2) : 0 < M i j := by
  have hentry : ∀ a b : Fin 2, 0 ≤ M a b := by
    intro a b
    have h := hM.minorsNonneg 1 (fun _ => a) (fun _ => b)
      (Shields.mem_increasingSelections.mpr (strictMono_const_one a))
      (Shields.mem_increasingSelections.mpr (strictMono_const_one b))
    simpa [Matrix.det_fin_one] using h
  have hdet : 0 < M.det := by
    have h := hM.minorsNonneg 2 id id
      (Shields.mem_increasingSelections.mpr strictMono_id)
      (Shields.mem_increasingSelections.mpr strictMono_id)
    rw [Matrix.submatrix_id_id] at h
    exact lt_of_le_of_ne h (Ne.symm hM.nonsingular)
  have h01 : 0 < M 0 1 := hM.offDiag_pos 0 1 (Or.inr (by decide))
  have h10 : 0 < M 1 0 := hM.offDiag_pos 1 0 (Or.inl (by decide))
  have hprod : 0 < M 0 0 * M 1 1 := by
    rw [Matrix.det_fin_two] at hdet
    linarith [mul_pos h01 h10]
  have h00 : 0 < M 0 0 := by
    rcases (hentry 0 0).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod
      exact absurd hprod (lt_irrefl 0)
  have h11 : 0 < M 1 1 := by
    rcases (hentry 1 1).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      exact absurd hprod (lt_irrefl 0)
  fin_cases i <;> fin_cases j <;> assumption

end TwoByTwo

/-! ## Total positivity, compounds, and powers -/

section CompoundPower

variable {n : ℕ}

/-- **Total positivity gives compound positivity**, and gives it unconditionally: the entries of
`∧^r A` are the minors of `A`. -/
theorem compoundPos_of_minorsPos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ r, Shields.MinorsPos r A) (r : ℕ) (f g : Shields.increasingSelections r n) :
    0 < Shields.compound r A f g := by
  rw [Shields.compound_apply]
  exact hA r f.1 g.1 f.2 g.2

/-- **A totally positive matrix has a fully real spectrum.**  This is the unconditional half of
the Gantmacher--Krein route, and it is what `thm:transfer`'s spectral claim rests on once
oscillation is available. -/
theorem exists_charpoly_eq_prod_of_minorsPos (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ r, Shields.MinorsPos r A) :
    ∃ ν : Fin n → ℝ, A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  Shields.exists_charpoly_eq_prod_of_compound_pos A
    fun r _ _ => compoundPos_of_minorsPos hA r

/-- `∧^r` of a power is the power of `∧^r`, which is Cauchy--Binet read on the compounds. -/
theorem compound_pow (r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    Shields.compound r (A ^ p) = (Shields.compound r A) ^ p := by
  induction p with
  | zero => simp
  | succ q ih => rw [pow_succ, Shields.compound_mul, ih, pow_succ]

/-- **An oscillatory matrix**: some positive power is totally positive.  This is what the
Gantmacher--Krein criterion is a criterion *for*, and — unlike compound positivity — it is a
property the criterion can deliver. -/
def IsOscillatory (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∀ r, Shields.MinorsPos r (A ^ p)

/-- **Every compound of an oscillatory matrix is primitive**: a power of it is entrywise
positive.  Primitivity, not positivity, is what the compound of an oscillatory matrix has, and
it is the hypothesis the descent to the spectrum of `A` itself needs. -/
theorem exists_pow_compound_pos_of_isOscillatory {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOscillatory A) (r : ℕ) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ f g : Shields.increasingSelections r n,
      0 < ((Shields.compound r A) ^ p) f g := by
  obtain ⟨p, hp, hTP⟩ := hA
  refine ⟨p, hp, fun f g => ?_⟩
  rw [← compound_pow]
  exact compoundPos_of_minorsPos hTP r f g

/-- The spectrum of the power is real, for an oscillatory matrix. -/
theorem exists_charpoly_pow_eq_prod_of_isOscillatory {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOscillatory A) :
    ∃ (p : ℕ) (ν : Fin n → ℝ), 1 ≤ p ∧
      (A ^ p).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) := by
  obtain ⟨p, hp, hTP⟩ := hA
  obtain ⟨ν, hν⟩ := exists_charpoly_eq_prod_of_minorsPos (A ^ p) hTP
  exact ⟨p, ν, hp, hν⟩

end CompoundPower

/-! ## The witness is honestly oscillatory -/

section WitnessOscillatory

private theorem strictMono_card {r : ℕ} {f : Fin r → Fin 3} (hf : StrictMono f) : r ≤ 3 := by
  have := Fintype.card_le_of_injective f hf.injective
  simpa using this

private theorem sel_one {f : Fin 1 → Fin 3} : ∃ a : Fin 3, f 0 = a := ⟨f 0, rfl⟩

private theorem sel_two {f : Fin 2 → Fin 3} (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have h : (f 0 : ℕ) < (f 1 : ℕ) := hf (by decide)
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have e : ((f 0 : ℕ) = 0 ∧ (f 1 : ℕ) = 1) ∨ ((f 0 : ℕ) = 0 ∧ (f 1 : ℕ) = 2)
      ∨ ((f 0 : ℕ) = 1 ∧ (f 1 : ℕ) = 2) := by omega
  rcases e with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨Fin.val_inj.mp a, Fin.val_inj.mp b⟩
  · exact Or.inr (Or.inl ⟨Fin.val_inj.mp a, Fin.val_inj.mp b⟩)
  · exact Or.inr (Or.inr ⟨Fin.val_inj.mp a, Fin.val_inj.mp b⟩)

private theorem sel_three {f : Fin 3 → Fin 3} (hf : StrictMono f) :
    f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 := by
  have h1 : (f 0 : ℕ) < (f 1 : ℕ) := hf (by decide)
  have h2 : (f 1 : ℕ) < (f 2 : ℕ) := hf (by decide)
  have h3 := (f 2).isLt
  refine ⟨Fin.val_inj.mp (by omega), Fin.val_inj.mp (by omega), Fin.val_inj.mp (by omega)⟩

theorem oscWitness_sq : oscWitness ^ 2 = !![2, 3, 1; 3, 6, 4; 1, 4, 5] := by
  rw [pow_two, oscWitness_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- **The witness is oscillatory**: its square is totally positive.  So the refutation above is
not about a degenerate matrix — it is about the very class `thm:transfer` speaks of. -/
theorem minorsPos_oscWitness_sq (r : ℕ) : Shields.MinorsPos r (oscWitness ^ 2) := by
  intro f g hf hg
  rw [Shields.mem_increasingSelections] at hf hg
  have hr : r ≤ 3 := strictMono_card hf
  rw [oscWitness_sq]
  interval_cases r
  · rw [Matrix.det_fin_zero]; norm_num
  · obtain ⟨a, ha⟩ := sel_one (f := f)
    obtain ⟨b, hb⟩ := sel_one (f := g)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> simp
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    rcases sel_two hf with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases sel_two hg with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      rw [ha0, ha1, hb0, hb1] <;> simp [Matrix.cons_val_two, Matrix.tail_cons] <;> norm_num
  · obtain ⟨ha0, ha1, ha2⟩ := sel_three hf
    obtain ⟨hb0, hb1, hb2⟩ := sel_three hg
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    simp [Matrix.cons_val_two, Matrix.tail_cons]
    norm_num

theorem isOscillatory_oscWitness : IsOscillatory oscWitness :=
  ⟨2, by norm_num, minorsPos_oscWitness_sq⟩

/-- The witness's own spectrum is therefore real: what fails at the witness is the hypothesis of
`TransferSpectrum.exists_charpoly_eq_prod_of_criterion`, not its conclusion. -/
theorem exists_charpoly_sq_oscWitness :
    ∃ ν : Fin 3 → ℝ, (oscWitness ^ 2).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_of_minorsPos _ minorsPos_oscWitness_sq

end WitnessOscillatory

/-! ## The spectrum of an oscillatory matrix

The Gantmacher--Krein argument of `Shields.exists_charpoly_eq_prod_of_compound_pos` uses
positivity of each compound in four places: the Perron root is positive, it is one of the
`r`-fold products of eigenvalues, it dominates every eigenvalue in modulus, and it is the only
eigenvalue of its modulus.  For an oscillatory matrix each compound is *primitive* rather than
positive, and `PrimitivePerron` supplies all four statements in that generality.  What follows is
that argument run against them, so the conclusion holds under oscillation.
-/

section OscillatorySpectrum

variable {n : ℕ}

/-- `ρ` is one of the `r`-fold products of eigenvalues, read off the compound's characteristic
polynomial.  This is `Shields.perronRoot_compound_eq_prod` with the Perron root replaced by the
eigenvalue of an arbitrary strictly positive eigenvector, which is what the primitive case
supplies. -/
private theorem exists_prod_eq_of_pos_eigenvector {r : ℕ}
    [Nonempty (Shields.increasingSelections r n)] {A : Matrix (Fin n) (Fin n) ℝ} {rho : ℝ}
    {v : Shields.increasingSelections r n → ℝ} (hv : ∀ f, 0 < v f)
    (hveig : Shields.compound r A *ᵥ v = rho • v) {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : (Shields.compound r (A.map (algebraMap ℝ ℂ))).charpoly
      = ∏ f : Shields.increasingSelections r n,
          (Polynomial.X - Polynomial.C (∏ a, T (f.1 a) (f.1 a)))) :
    ∃ f : Shields.increasingSelections r n, ((rho : ℝ) : ℂ) = ∏ a, T (f.1 a) (f.1 a) := by
  classical
  have hroot : (Shields.compound r A).charpoly.eval rho = 0 := by
    refine Shields.charpoly_eval_eq_zero_of_mulVec (x := v) ?_ hveig
    intro h0
    exact absurd (congrFun h0 (Classical.arbitrary _)) (hv _).ne'
  have hmap : (Shields.compound r (A.map (algebraMap ℝ ℂ))).charpoly
      = ((Shields.compound r A).charpoly).map (algebraMap ℝ ℂ) := by
    rw [Shields.compound_map, Matrix.charpoly_map]
  have hz : ((Shields.compound r A).charpoly.map (algebraMap ℝ ℂ)).eval ((rho : ℝ) : ℂ) = 0 := by
    rw [Polynomial.eval_map, show ((rho : ℝ) : ℂ) = algebraMap ℝ ℂ rho from rfl,
      Polynomial.eval₂_hom, hroot, map_zero]
  rw [← hmap, hT, Polynomial.eval_prod] at hz
  obtain ⟨f, -, hf⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨f, ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf
  exact hf

/-- **The spectrum of an oscillatory matrix is real.**  This is the spectral half of
`thm:transfer` under the hypothesis the Gantmacher--Krein criterion actually delivers.  Total
nonnegativity makes every compound nonnegative, oscillation makes a power of every compound
entrywise positive, and `PrimitivePerron` carries the Perron theory across that gap. -/
theorem exists_charpoly_eq_prod_of_isOscillatory (B : Matrix (Fin n) (Fin n) ℝ)
    (hTN : ∀ r, MinorsNonneg r B) (hosc : IsOscillatory B) :
    ∃ ν : Fin n → ℝ, B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) := by
  classical
  obtain ⟨p, hp1, hTP⟩ := hosc
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp1
  obtain ⟨T, hTtri, hTcp, hTcomp⟩ := Shields.charpoly_compound_complex (B.map (algebraMap ℝ ℂ))
  set lam : Fin n → ℂ := fun i => T i i with hlamdef
  have hsplitC : (B.map (algebraMap ℝ ℂ)).charpoly
      = ∏ i, (Polynomial.X - Polynomial.C (lam i)) := by
    rw [hTcp, Shields.charpoly_eq_prod_diag_of_upperTriangular hTtri]
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -‖lam i‖) with hσdef
  set a : Fin n → ℝ := fun c => ‖lam (σ c)‖ with hadef
  have hann : ∀ c, 0 ≤ a c := fun c => norm_nonneg _
  have hanti : ∀ c d : Fin n, c ≤ d → a d ≤ a c := by
    intro c d hcd
    have hm := Tuple.monotone_sort (fun i => -‖lam i‖) hcd
    simp only [Function.comp_apply] at hm
    simp only [hadef]
    linarith
  set L : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun c : Fin n => (c : ℕ) < r)
    with hLdef
  set P : ℕ → ℂ := fun r => ∏ c ∈ L r, lam (σ c) with hPdef
  have hPtop : ∀ (r : ℕ) (hrn : r ≤ n), P r = ∏ x : Fin r, lam (σ (Shields.topSel hrn x)) :=
    fun r hrn => Shields.prod_filter_val_lt hrn (fun c => lam (σ c))
  have hPnorm : ∀ (r : ℕ) (hrn : r ≤ n),
      ‖P r‖ = ∏ x : Fin r, a (Shields.topSel hrn x) := by
    intro r hrn
    rw [hPtop r hrn, norm_prod]
  have hinjtop : ∀ (r : ℕ) (hrn : r ≤ n),
      Function.Injective (fun x : Fin r => σ (Shields.topSel hrn x)) :=
    fun r hrn => σ.injective.comp (Shields.strictMono_topSel hrn).injective
  have hrootsel : ∀ (r : ℕ) (f : Fin r → Fin n), StrictMono f →
      (Shields.compound r (B.map (algebraMap ℝ ℂ))).charpoly.eval (∏ x, lam (f x)) = 0 := by
    intro r f hf
    rw [hTcomp r, Polynomial.eval_prod]
    refine Finset.prod_eq_zero
      (Finset.mem_univ
        (⟨f, Shields.mem_increasingSelections.mpr hf⟩ : Shields.increasingSelections r n)) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    rfl
  have hProot : ∀ (r : ℕ) (hrn : r ≤ n),
      (Shields.compound r (B.map (algebraMap ℝ ℂ))).charpoly.eval (P r) = 0 := by
    intro r hrn
    obtain ⟨g, hg, hgeq⟩ := Shields.exists_strictMono_prod_eq (hinjtop r hrn) lam
    rw [hPtop r hrn, hgeq]
    exact hrootsel r g hg
  have hnormle : ∀ (r : ℕ) (hrn : r ≤ n) (f : Fin r → Fin n), StrictMono f →
      ‖∏ x, lam (f x)‖ ≤ ‖P r‖ := by
    intro r hrn f hf
    rw [norm_prod, hPnorm r hrn]
    have hconv : ∀ x : Fin r, ‖lam (f x)‖ = a (σ.symm (f x)) := by
      intro x
      simp [hadef]
    rw [Finset.prod_congr rfl fun x _ => hconv x]
    obtain ⟨g, hg, hgeq⟩ := Shields.exists_strictMono_prod_eq
      (u := fun x : Fin r => σ.symm (f x)) (σ.symm.injective.comp hf.injective) a
    rw [hgeq]
    exact Shields.prod_le_prod_topSel hrn hann hanti hg
  have hmapfun : ∀ r : ℕ, (Shields.compound r (B.map (algebraMap ℝ ℂ)))
      = (Shields.compound r B).map (fun x : ℝ => (x : ℂ)) := by
    intro r
    rw [Shields.compound_map]
    rfl
  -- each `r`-fold product of the largest eigenvalues is a nonnegative real
  have hPreal : ∀ (r : ℕ), r ≤ n → ∃ w : ℝ, 0 ≤ w ∧ P r = (w : ℂ) := by
    intro r hrn
    haveI : Nonempty (Shields.increasingSelections r n) :=
      Shields.increasingSelections_nonempty hrn
    have hCnn : ∀ f g : Shields.increasingSelections r n, 0 ≤ Shields.compound r B f g :=
      fun f g => hTN r f.1 g.1 f.2 g.2
    have hCpow : ∀ f g : Shields.increasingSelections r n,
        0 < ((Shields.compound r B) ^ p) f g := by
      intro f g
      rw [← compound_pow]
      exact compoundPos_of_minorsPos hTP r f g
    obtain ⟨rho, v, hrhopos, hvpos, hveig, -⟩ :=
      exists_pos_eigenvector_of_pow_pos hCnn hp0 hCpow
    obtain ⟨f₀, hf₀⟩ := exists_prod_eq_of_pos_eigenvector hvpos hveig (hTcomp r)
    have hle1 : rho ≤ ‖P r‖ := by
      have hb := hnormle r hrn f₀.1 (Shields.mem_increasingSelections.mp f₀.2)
      have hlam : ∏ x, lam (f₀.1 x) = ((rho : ℝ) : ℂ) := hf₀.symm
      rw [hlam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrhopos] at hb
      exact hb
    obtain ⟨z, hzne, heig⟩ := Shields.exists_eigenvector_of_charpoly_root (hProot r hrn)
    rw [hmapfun r] at heig
    have hle2 : ‖P r‖ ≤ rho :=
      norm_le_of_pow_pos hp0 hCpow hrhopos hvpos hveig hzne heig
    exact ⟨rho, hrhopos.le,
      eq_of_norm_eq_of_pow_pos hCnn hCpow hvpos hveig hzne heig (le_antisymm hle2 hle1)⟩
  -- the sorted eigenvalues are the successive ratios, hence real
  have hlamsorted : ∀ c : Fin n, ∃ w : ℝ, lam (σ c) = (w : ℂ) := by
    intro c
    obtain ⟨v1, -, hv1⟩ := hPreal ((c : ℕ) + 1) c.2
    obtain ⟨v0, -, hv0⟩ := hPreal (c : ℕ) (le_of_lt c.2)
    have hstep : P ((c : ℕ) + 1) = P (c : ℕ) * lam (σ c) := by
      have hins : L ((c : ℕ) + 1) = insert c (L (c : ℕ)) := by
        ext i
        simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h)
          · omega
          · omega
      have hnotmem : c ∉ L (c : ℕ) := by simp [hLdef]
      simp only [hPdef]
      rw [hins, Finset.prod_insert hnotmem, mul_comm]
    by_cases hv0z : v0 = 0
    · refine ⟨0, ?_⟩
      have hP0 : P (c : ℕ) = 0 := by rw [hv0, hv0z, Complex.ofReal_zero]
      obtain ⟨i, hi, hlz⟩ := Finset.prod_eq_zero_iff.mp hP0
      have hile : i ≤ c := by
        simp only [hLdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact le_of_lt (by exact_mod_cast hi)
      have hai : ‖lam (σ i)‖ = 0 := by rw [hlz, norm_zero]
      have h1 : a c ≤ a i := hanti i c hile
      simp only [hadef] at h1
      rw [hai] at h1
      have hac : ‖lam (σ c)‖ = 0 := le_antisymm h1 (norm_nonneg _)
      simpa using norm_eq_zero.mp hac
    · refine ⟨v1 / v0, ?_⟩
      have hv0C : ((v0 : ℝ) : ℂ) ≠ 0 := by simpa using hv0z
      have heq : ((v1 : ℝ) : ℂ) = ((v0 : ℝ) : ℂ) * lam (σ c) := by rw [← hv1, ← hv0, hstep]
      rw [Complex.ofReal_div, eq_div_iff hv0C]
      linear_combination -heq
  have hall : ∀ i : Fin n, ∃ w : ℝ, lam i = (w : ℂ) := by
    intro i
    obtain ⟨w, hw⟩ := hlamsorted (σ.symm i)
    exact ⟨w, by simpa using hw⟩
  choose ν hν using hall
  refine ⟨ν, ?_⟩
  refine Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective ?_
  rw [← Matrix.charpoly_map, hsplitC, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hν i]
  rfl

/-- **`thm:transfer`, the spectral half.**  On a strict stratum the transfer block is totally
nonnegative, so once it is oscillatory its characteristic polynomial splits over `ℝ`.  Together
with `Transfer.charpoly_roots_pos` — every real root positive, from total nonnegativity and
nonsingularity alone — this is the paper's conclusion: the spectrum is real with multiplicity, and
positive.

Oscillation is the one input, and it is the one the Gantmacher--Krein criterion is a criterion
for.  Compound positivity, which `TransferSpectrum` carries instead, does not follow from that
criterion at all (`not_forall_compoundPos_of_oscillatoryCriterion`). -/
theorem exists_charpoly_eq_prod_transferBlock_of_isOscillatory {k m nn : ℕ}
    (hn : k + m = nn) (hm : m + k = nn) {W : Matrix (Fin nn) (Fin nn) ℝ}
    (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hosc : IsOscillatory (transferBlock hn hm W)) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm W).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_of_isOscillatory _ (minorsNonneg_transferBlock hn hm hW hdet) hosc

/-- The witness is oscillatory, so the hypothesis of the theorem above is not empty — and it is
satisfied exactly where compound positivity fails. -/
theorem exists_charpoly_eq_prod_oscWitness :
    ∃ ν : Fin 3 → ℝ, oscWitness.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_of_isOscillatory _ minorsNonneg_oscWitness isOscillatory_oscWitness

end OscillatorySpectrum

/-! ## Oscillation from a criterion on near-diagonal minors

`IsOscillatory` asks for a totally positive power, which is what the Gantmacher--Krein criterion
is a criterion for.  The results below give oscillation from a statement about single minors of
`A`: **every minor whose row and column selections differ by at most one in each position is
positive** (`NearDiagPos`).

The reduction is a chain: each index of `I` walks one place toward its target in `J`, the walk
takes at most `n` steps because two indices of `Fin n` differ by less than `n`, the intermediate
selections stay strictly increasing, and Cauchy--Binet across `A ^ t = A · A ^ {t-1}` picks out the
term along that chain.  Every other term is nonnegative because a power of a totally nonnegative
matrix is totally nonnegative, so one positive term suffices.  `ChainPos` is what the argument
actually consumes -- any chain of positive minors joining the two selections -- and `NearDiagPos`
is one way to supply it.

`NearDiagPos` is **sufficient, not necessary**, and it is not implied by the criterion:
`chainWitness` satisfies the criterion, is oscillatory, and has a vanishing near-diagonal minor
(`not_forall_nearDiagPos_of_oscillatoryCriterion`).  So this is an independent route to
oscillation rather than a reduction of the classical implication `criterion ⟹ oscillatory`, which
the quasi-principal section below proves outright.

`ChainPos` is the object to aim at rather than `NearDiagPos`: `chainPos_iff_minorsPos_pow` proves
it *equivalent* to total positivity of `A ^ p`, so it restates oscillation in the positivity
pattern of the minors of `A`.  And the near-diagonal instance is not the route for the paper's own
object -- `scripts/check_oscillation_spectrum.py` §(xi) measures `K̂` on two strict strata with
`k < R`, where it is totally nonnegative, not totally positive, **fails** the near-diagonal
criterion, and is nevertheless oscillatory with a small minimal power.  A proof for `K̂` therefore
needs chains adapted to its own zero pattern, not the one-place walk.
-/

section Chain

variable {n : ℕ}

/-- **The near-diagonal positivity criterion.**  A minor whose selections differ by at most one in
each position is positive. -/
def NearDiagPos (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r → Fin n), StrictMono I → StrictMono J →
    (∀ a, (I a : ℕ) ≤ (J a : ℕ) + 1 ∧ (J a : ℕ) ≤ (I a : ℕ) + 1) →
    0 < (A.submatrix I J).det

/-- Total nonnegativity passes to powers. -/
theorem minorsNonneg_pow {A : Matrix (Fin n) (Fin n) ℝ} (hTN : ∀ r, MinorsNonneg r A) (t r : ℕ) :
    MinorsNonneg r (A ^ t) := by
  induction t with
  | zero => simpa using Shields.minorsNonneg_one r n
  | succ q ih => rw [pow_succ]; exact ih.mul (hTN r)

/-- One step of the chain from `I` toward `J`: every index moves one place toward its target, or
stays where it is. -/
def chainStep {r : ℕ} (I J : Fin r → Fin n) (a : Fin r) : Fin n :=
  if h : (I a : ℕ) < (J a : ℕ) then ⟨(I a : ℕ) + 1, by have := (J a).isLt; omega⟩
  else if h' : (J a : ℕ) < (I a : ℕ) then ⟨(I a : ℕ) - 1, by have := (I a).isLt; omega⟩
  else I a

theorem chainStep_val {r : ℕ} (I J : Fin r → Fin n) (a : Fin r) :
    ((chainStep I J a : ℕ)) =
      if (I a : ℕ) < (J a : ℕ) then (I a : ℕ) + 1
      else if (J a : ℕ) < (I a : ℕ) then (I a : ℕ) - 1 else (I a : ℕ) := by
  unfold chainStep
  split_ifs <;> rfl

theorem strictMono_chainStep {r : ℕ} {I J : Fin r → Fin n} (hI : StrictMono I)
    (hJ : StrictMono J) : StrictMono (chainStep I J) := by
  intro a b hab
  have h1 : (I a : ℕ) < (I b : ℕ) := hI hab
  have h2 : (J a : ℕ) < (J b : ℕ) := hJ hab
  simp only [Fin.lt_def, chainStep_val]
  split_ifs <;> omega

theorem chainStep_near {r : ℕ} (I J : Fin r → Fin n) (a : Fin r) :
    (I a : ℕ) ≤ (chainStep I J a : ℕ) + 1 ∧ (chainStep I J a : ℕ) ≤ (I a : ℕ) + 1 := by
  simp only [chainStep_val]
  split_ifs <;> omega

theorem chainStep_dist {r t : ℕ} (I J : Fin r → Fin n) (a : Fin r)
    (h : (I a : ℕ) ≤ (J a : ℕ) + (t + 1) ∧ (J a : ℕ) ≤ (I a : ℕ) + (t + 1)) :
    (chainStep I J a : ℕ) ≤ (J a : ℕ) + t ∧ (J a : ℕ) ≤ (chainStep I J a : ℕ) + t := by
  simp only [chainStep_val]
  split_ifs <;> omega

/-- **A chain of positive minors**: any two selections of the same size are joined in `p` steps,
each step a pair of selections whose minor is positive.  This is what the Cauchy--Binet argument
below actually consumes, and `NearDiagPos` is one way to supply it. -/
def ChainPos (A : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r → Fin n), StrictMono I → StrictMono J →
    ∃ K : ℕ → Fin r → Fin n, K 0 = I ∧ K p = J ∧ (∀ t, StrictMono (K t)) ∧
      ∀ t, t < p → 0 < (A.submatrix (K t) (K (t + 1))).det

/-- **The chain argument.**  A chain of positive minors from `I` to `J` makes the minor of `A ^ p`
on `I` and `J` positive: Cauchy--Binet across `A ^ p = A · A ^ {p-1}` picks out the term along the
chain, and every other term is nonnegative because a power of a totally nonnegative matrix is
totally nonnegative. -/
theorem det_submatrix_pow_pos_of_chain {A : Matrix (Fin n) (Fin n) ℝ}
    (hTN : ∀ r, MinorsNonneg r A) :
    ∀ (p r : ℕ) (K : ℕ → Fin r → Fin n), (∀ t, StrictMono (K t)) →
      (∀ t, t < p → 0 < (A.submatrix (K t) (K (t + 1))).det) →
      0 < ((A ^ p).submatrix (K 0) (K p)).det := by
  intro p
  induction p with
  | zero =>
      intro r K hmono _
      rw [pow_zero, Matrix.submatrix_one (K 0) (hmono 0).injective, Matrix.det_one]
      norm_num
  | succ q ih =>
      intro r K hmono hstep
      have hsub : ((A ^ (q + 1)).submatrix (K 0) (K (q + 1)))
          = (A.submatrix (K 0) id) * ((A ^ q).submatrix id (K (q + 1))) := by
        rw [pow_succ']
        ext a b
        simp [Matrix.mul_apply, Matrix.submatrix_apply]
      rw [hsub, Shields.det_mul_eq_sum_increasing]
      have hterm : ∀ h ∈ Shields.increasingSelections r n,
          0 ≤ ((A.submatrix (K 0) id).submatrix id h).det
            * (((A ^ q).submatrix id (K (q + 1))).submatrix h id).det := by
        intro h hh
        refine mul_nonneg ?_ ?_
        · have he : (A.submatrix (K 0) id).submatrix id h = A.submatrix (K 0) h := rfl
          rw [he]
          exact hTN r (K 0) h (Shields.mem_increasingSelections.mpr (hmono 0)) hh
        · have he : ((A ^ q).submatrix id (K (q + 1))).submatrix h id
              = (A ^ q).submatrix h (K (q + 1)) := rfl
          rw [he]
          exact minorsNonneg_pow hTN q r h (K (q + 1)) hh
            (Shields.mem_increasingSelections.mpr (hmono (q + 1)))
      have hmem : K 1 ∈ Shields.increasingSelections r n :=
        Shields.mem_increasingSelections.mpr (hmono 1)
      have hpos : 0 < ((A.submatrix (K 0) id).submatrix id (K 1)).det
          * (((A ^ q).submatrix id (K (q + 1))).submatrix (K 1) id).det := by
        have he1 : (A.submatrix (K 0) id).submatrix id (K 1) = A.submatrix (K 0) (K 1) := rfl
        have he2 : ((A ^ q).submatrix id (K (q + 1))).submatrix (K 1) id
            = (A ^ q).submatrix (K 1) (K (q + 1)) := rfl
        rw [he1, he2]
        refine mul_pos (hstep 0 (Nat.succ_pos q)) ?_
        have := ih r (fun t => K (t + 1)) (fun t => hmono (t + 1))
          (fun t ht => hstep (t + 1) (by omega))
        simpa using this
      exact lt_of_lt_of_le hpos (Finset.single_le_sum hterm hmem)

/-- **A totally nonnegative matrix with a chain of positive minors is oscillatory.** -/
theorem isOscillatory_of_chainPos {A : Matrix (Fin n) (Fin n) ℝ} {p : ℕ} (hp : p ≠ 0)
    (hTN : ∀ r, MinorsNonneg r A) (hC : ChainPos A p) : IsOscillatory A := by
  refine ⟨p, Nat.one_le_iff_ne_zero.mpr hp, fun r I J hI hJ => ?_⟩
  rw [Shields.mem_increasingSelections] at hI hJ
  obtain ⟨K, hK0, hKp, hmono, hstep⟩ := hC r I J hI hJ
  have := det_submatrix_pow_pos_of_chain hTN p r K hmono hstep
  rwa [hK0, hKp] at this

/-- The walk toward `J`, iterated. -/
private def chainIter {r : ℕ} (I J : Fin r → Fin n) (t : ℕ) : Fin r → Fin n :=
  (fun K => chainStep K J)^[t] I

private theorem chainIter_zero {r : ℕ} (I J : Fin r → Fin n) : chainIter I J 0 = I := rfl

private theorem chainIter_succ {r : ℕ} (I J : Fin r → Fin n) (t : ℕ) :
    chainIter I J (t + 1) = chainStep (chainIter I J t) J := by
  simp only [chainIter, Function.iterate_succ_apply']

private theorem strictMono_chainIter {r : ℕ} {I J : Fin r → Fin n} (hI : StrictMono I)
    (hJ : StrictMono J) (t : ℕ) : StrictMono (chainIter I J t) := by
  induction t with
  | zero => rw [chainIter_zero]; exact hI
  | succ q ih => rw [chainIter_succ]; exact strictMono_chainStep ih hJ

private theorem dist_chainIter {r : ℕ} (I J : Fin r → Fin n) (t : ℕ) (a : Fin r) :
    (chainIter I J t a : ℕ) ≤ (J a : ℕ) + (n + 1 - t) ∧
      (J a : ℕ) ≤ (chainIter I J t a : ℕ) + (n + 1 - t) := by
  induction t with
  | zero =>
      have h1 := (I a).isLt
      have h2 := (J a).isLt
      rw [chainIter_zero]
      omega
  | succ q ih =>
      have h := ih
      rw [chainIter_succ]
      simp only [chainStep_val]
      by_cases hq : n + 1 ≤ q
      · have hq1 : n + 1 - q = 0 := by omega
        have hq2 : n + 1 - (q + 1) = 0 := by omega
        rw [hq1] at h
        rw [hq2]
        split_ifs <;> omega
      · have hq2 : n + 1 - (q + 1) + 1 = n + 1 - q := by omega
        split_ifs <;> omega

private theorem chainIter_eq {r : ℕ} (I J : Fin r → Fin n) : chainIter I J (n + 1) = J := by
  funext a
  refine Fin.val_inj.mp ?_
  have h := dist_chainIter I J (n + 1) a
  simp only [Nat.sub_self] at h
  omega

/-- **The near-diagonal criterion supplies a chain**: each index walks one place toward its
target, which takes at most `n` steps because two indices of `Fin n` differ by less than `n`. -/
theorem chainPos_of_nearDiagPos {A : Matrix (Fin n) (Fin n) ℝ} (hP : NearDiagPos A) :
    ChainPos A (n + 1) := by
  intro r I J hI hJ
  refine ⟨chainIter I J, chainIter_zero I J, chainIter_eq I J,
    fun t => strictMono_chainIter hI hJ t, fun t _ => ?_⟩
  rw [chainIter_succ]
  exact hP r _ _ (strictMono_chainIter hI hJ t)
    (strictMono_chainStep (strictMono_chainIter hI hJ t) hJ) fun a =>
    ⟨(chainStep_near _ J a).1, (chainStep_near _ J a).2⟩

/-- **A totally nonnegative matrix satisfying the near-diagonal criterion is oscillatory.** -/
theorem isOscillatory_of_nearDiagPos {A : Matrix (Fin n) (Fin n) ℝ}
    (hTN : ∀ r, MinorsNonneg r A) (hP : NearDiagPos A) : IsOscillatory A :=
  isOscillatory_of_chainPos (Nat.succ_ne_zero n) hTN (chainPos_of_nearDiagPos hP)

/-- **`thm:transfer`'s spectral claim from the near-diagonal criterion.** -/
theorem exists_charpoly_eq_prod_of_nearDiagPos (A : Matrix (Fin n) (Fin n) ℝ)
    (hTN : ∀ r, MinorsNonneg r A) (hP : NearDiagPos A) :
    ∃ ν : Fin n → ℝ, A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_of_isOscillatory A hTN (isOscillatory_of_nearDiagPos hTN hP)

/-- **The witness satisfies the near-diagonal criterion**, so the reduction is not vacuous: its
seven near-diagonal entries, its nine `2 × 2` minors and its determinant are all positive.  The
two zero entries `M 0 2` and `M 2 0` are exactly the pairs the criterion does not ask about. -/
theorem nearDiagPos_oscWitness : NearDiagPos oscWitness := by
  intro r I J hI hJ hd
  have hr : r ≤ 3 := strictMono_card hI
  rw [oscWitness_eq]
  interval_cases r
  · rw [Matrix.det_fin_zero]; norm_num
  · obtain ⟨a, ha⟩ := sel_one (f := I)
    obtain ⟨b, hb⟩ := sel_one (f := J)
    have hnd := hd 0
    rw [ha, hb] at hnd
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> simp_all
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    rcases sel_two hI with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases sel_two hJ with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      rw [ha0, ha1, hb0, hb1] <;>
      norm_num [Matrix.cons_val_two, Matrix.tail_cons]
  · obtain ⟨ha0, ha1, ha2⟩ := sel_three hI
    obtain ⟨hb0, hb1, hb2⟩ := sel_three hJ
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    simp [Matrix.cons_val_two, Matrix.tail_cons]
    norm_num

/-- Two routes to the same conclusion: the witness is oscillatory through the near-diagonal
criterion as well as through its explicitly totally positive square. -/
theorem isOscillatory_oscWitness' : IsOscillatory oscWitness :=
  isOscillatory_of_nearDiagPos minorsNonneg_oscWitness nearDiagPos_oscWitness

end Chain

/-! ## The near-diagonal criterion is strictly stronger than oscillation

`chainWitness` satisfies the Gantmacher--Krein criterion and is oscillatory -- its square is
totally positive -- yet its minor on rows `{0,1}` against columns `{1,2}` is `0`, both rows being
`(1,1)` there.  So `NearDiagPos` is a *sufficient* route to oscillation and not a reduction of the
classical criterion: the criterion does not imply it.  The same witness refutes the reading of the
classical positivity criterion under which a minor of a nonsingular totally nonnegative matrix is
positive as soon as its own diagonal entries are, since `a_{01}` and `a_{12}` are both positive
there.
-/

section StrongerWitness

/-- A second witness: totally nonnegative, nonsingular, positive on both off-diagonals, and
oscillatory -- with a vanishing near-diagonal minor. -/
noncomputable def chainWitness : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 1; 1, 1, 1; 0, 1, 2]

theorem minorsNonneg_chainWitness (r : ℕ) : MinorsNonneg r chainWitness := by
  intro f g hf hg
  rw [Shields.mem_increasingSelections] at hf hg
  have hr : r ≤ 3 := strictMono_card hf
  rw [chainWitness]
  interval_cases r
  · rw [Matrix.det_fin_zero]; norm_num
  · obtain ⟨a, ha⟩ := sel_one (f := f)
    obtain ⟨b, hb⟩ := sel_one (f := g)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> simp
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    rcases sel_two hf with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases sel_two hg with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      rw [ha0, ha1, hb0, hb1] <;>
      norm_num [Matrix.cons_val_two, Matrix.tail_cons]
  · obtain ⟨ha0, ha1, ha2⟩ := sel_three hf
    obtain ⟨hb0, hb1, hb2⟩ := sel_three hg
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons]

theorem det_chainWitness : chainWitness.det = 1 := by
  rw [chainWitness]
  simp [Matrix.det_fin_three]
  norm_num

theorem oscillatoryCriterion_chainWitness : OscillatoryCriterion chainWitness where
  minorsNonneg := minorsNonneg_chainWitness
  nonsingular := by rw [det_chainWitness]; norm_num
  offDiag_pos := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [chainWitness]

theorem chainWitness_sq : chainWitness ^ 2 = !![5, 4, 5; 3, 3, 4; 1, 3, 5] := by
  rw [pow_two, chainWitness]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem minorsPos_chainWitness_sq (r : ℕ) : Shields.MinorsPos r (chainWitness ^ 2) := by
  intro f g hf hg
  rw [Shields.mem_increasingSelections] at hf hg
  have hr : r ≤ 3 := strictMono_card hf
  rw [chainWitness_sq]
  interval_cases r
  · rw [Matrix.det_fin_zero]; norm_num
  · obtain ⟨a, ha⟩ := sel_one (f := f)
    obtain ⟨b, hb⟩ := sel_one (f := g)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> simp
  · rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    rcases sel_two hf with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases sel_two hg with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      rw [ha0, ha1, hb0, hb1] <;>
      norm_num [Matrix.cons_val_two, Matrix.tail_cons]
  · obtain ⟨ha0, ha1, ha2⟩ := sel_three hf
    obtain ⟨hb0, hb1, hb2⟩ := sel_three hg
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons]

theorem isOscillatory_chainWitness : IsOscillatory chainWitness :=
  ⟨2, by norm_num, minorsPos_chainWitness_sq⟩

/-- **The near-diagonal criterion does not follow from the criterion, nor from oscillation.**  The
minor of `chainWitness` on rows `{0,1}` against columns `{1,2}` vanishes, and that index pair is
near-diagonal. -/
theorem not_nearDiagPos_chainWitness : ¬ NearDiagPos chainWitness := by
  intro h
  have hI : StrictMono (![0, 1] : Fin 2 → Fin 3) := by decide
  have hJ : StrictMono (![1, 2] : Fin 2 → Fin 3) := by decide
  have hnd : ∀ a : Fin 2,
      (((![0, 1] : Fin 2 → Fin 3) a : ℕ) ≤ ((![1, 2] : Fin 2 → Fin 3) a : ℕ) + 1)
      ∧ (((![1, 2] : Fin 2 → Fin 3) a : ℕ) ≤ ((![0, 1] : Fin 2 → Fin 3) a : ℕ) + 1) := by decide
  have hpos := h 2 _ _ hI hJ hnd
  have hzero : (chainWitness.submatrix (![0, 1] : Fin 2 → Fin 3)
      (![1, 2] : Fin 2 → Fin 3)).det = 0 := by
    rw [Matrix.det_fin_two, chainWitness]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons]
  rw [hzero] at hpos
  exact absurd hpos (lt_irrefl 0)

/-- So the two witnesses separate the three conditions: `oscWitness` satisfies the criterion, is
oscillatory and satisfies the near-diagonal criterion, while failing compound positivity;
`chainWitness` satisfies the criterion and is oscillatory while failing the near-diagonal
criterion. -/
theorem not_forall_nearDiagPos_of_oscillatoryCriterion :
    ¬ ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ), OscillatoryCriterion M → NearDiagPos M :=
  fun h => not_nearDiagPos_chainWitness (h 3 chainWitness oscillatoryCriterion_chainWitness)

end StrongerWitness

/-! ## The chain criterion is exactly oscillation

A positive minor of `A ^ p` is a positive *sum* of products along chains, so one product is
positive, so one chain has every factor positive.  Together with `det_submatrix_pow_pos_of_chain`
that makes `ChainPos A p` equivalent to total positivity of `A ^ p` for a totally nonnegative `A`:
the chain criterion is not a strengthening of oscillation but a restatement of it, in the
positivity pattern of the minors of `A` rather than in a power.
-/

section ChainConverse

variable {n : ℕ}

/-- One step of the converse: a positive minor of `A ^ (p+1)` has a first step. -/
theorem exists_step_of_det_pow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hTN : ∀ r, MinorsNonneg r A)
    {p r : ℕ} {I J : Fin r → Fin n} (hI : StrictMono I) (hJ : StrictMono J)
    (h : 0 < ((A ^ (p + 1)).submatrix I J).det) :
    ∃ K : Fin r → Fin n, StrictMono K ∧ 0 < (A.submatrix I K).det ∧
      0 < ((A ^ p).submatrix K J).det := by
  have hsub : ((A ^ (p + 1)).submatrix I J)
      = (A.submatrix I id) * ((A ^ p).submatrix id J) := by
    rw [pow_succ']
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hsub, Shields.det_mul_eq_sum_increasing] at h
  have hbody : ∀ K ∈ Shields.increasingSelections r n,
      ((A.submatrix I id).submatrix id K).det * (((A ^ p).submatrix id J).submatrix K id).det
        = (A.submatrix I K).det * ((A ^ p).submatrix K J).det := fun K _ => rfl
  rw [Finset.sum_congr rfl hbody] at h
  have h0 : (∑ _K ∈ Shields.increasingSelections r n, (0 : ℝ))
      < ∑ K ∈ Shields.increasingSelections r n,
          (A.submatrix I K).det * ((A ^ p).submatrix K J).det := by
    rw [Finset.sum_const_zero]
    exact h
  obtain ⟨K, hKmem, hKpos⟩ := Finset.exists_lt_of_sum_lt h0
  refine ⟨K, Shields.mem_increasingSelections.mp hKmem, ?_, ?_⟩
  · rcases eq_or_lt_of_le (hTN r I K (Shields.mem_increasingSelections.mpr hI) hKmem) with he | he
    · rw [← he, zero_mul] at hKpos
      exact absurd hKpos (lt_irrefl 0)
    · exact he
  · rcases eq_or_lt_of_le (minorsNonneg_pow hTN p r K J hKmem
      (Shields.mem_increasingSelections.mpr hJ)) with he | he
    · rw [← he, mul_zero] at hKpos
      exact absurd hKpos (lt_irrefl 0)
    · exact he

/-- **Total positivity of a power gives the chain.** -/
theorem exists_chain_of_det_pow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hTN : ∀ r, MinorsNonneg r A) :
    ∀ (p r : ℕ) (I J : Fin r → Fin n), StrictMono I → StrictMono J →
      0 < ((A ^ p).submatrix I J).det →
      ∃ K : ℕ → Fin r → Fin n, K 0 = I ∧ K p = J ∧ (∀ t, StrictMono (K t)) ∧
        ∀ t, t < p → 0 < (A.submatrix (K t) (K (t + 1))).det := by
  intro p
  induction p with
  | zero =>
      intro r I J hI hJ h
      rw [pow_zero, Shields.det_submatrix_one hI hJ] at h
      by_cases hIJ : I = J
      · exact ⟨fun _ => I, rfl, hIJ.symm ▸ rfl, fun _ => hI, fun t ht => absurd ht (by omega)⟩
      · rw [ite_eq_right hIJ] at h
        exact absurd h (lt_irrefl 0)
  | succ q ih =>
      intro r I J hI hJ h
      obtain ⟨K1, hK1mono, hstep, hrest⟩ := exists_step_of_det_pow_pos hTN hI hJ h
      obtain ⟨K, hK0, hKq, hKmono, hKstep⟩ := ih r K1 J hK1mono hJ hrest
      refine ⟨fun t => if t = 0 then I else K (t - 1), rfl, ?_, ?_, ?_⟩
      · simp only [ite_eq_right (Nat.succ_ne_zero q)]
        simpa using hKq
      · intro t
        by_cases ht : t = 0
        · simpa [ht] using hI
        · simp only [ite_eq_right ht]
          exact hKmono (t - 1)
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          simpa [hK0] using hstep
        · have h1 : t - 1 < q := by omega
          have h2 : t + 1 ≠ 0 := by omega
          simp only [ite_eq_right ht0, ite_eq_right h2]
          have : t + 1 - 1 = (t - 1) + 1 := by omega
          rw [this]
          exact hKstep (t - 1) h1

/-- **The chain criterion is exactly oscillation at that power.** -/
theorem chainPos_iff_minorsPos_pow {A : Matrix (Fin n) (Fin n) ℝ} (hTN : ∀ r, MinorsNonneg r A)
    (p : ℕ) : ChainPos A p ↔ ∀ r, Shields.MinorsPos r (A ^ p) := by
  constructor
  · intro hC r I J hI hJ
    obtain ⟨K, hK0, hKp, hmono, hstep⟩ := hC r I J (Shields.mem_increasingSelections.mp hI)
      (Shields.mem_increasingSelections.mp hJ)
    have := det_submatrix_pow_pos_of_chain hTN p r K hmono hstep
    rwa [hK0, hKp] at this
  · intro hp r I J hI hJ
    exact exists_chain_of_det_pow_pos hTN p r I J hI hJ
      (hp r I J (Shields.mem_increasingSelections.mpr hI)
        (Shields.mem_increasingSelections.mpr hJ))

end ChainConverse

/-! ## Oscillation from positivity of the quasi-principal minors

`NearDiagPos` asks a minor to be positive whenever the two selections differ by at most one in
each position, and `not_forall_nearDiagPos_of_oscillatoryCriterion` shows that is too much:
`chainWitness` is oscillatory and its minor on rows `{0,1}` against columns `{1,2}` vanishes.
The classical condition is narrower.  A minor is **quasi-principal** when, on top of
`|Iᵥ - Jᵥ| ≤ 1`, consecutive positions separate: `max (Iᵥ, Jᵥ) < min (Iᵥ₊₁, Jᵥ₊₁)`.  The
vanishing minor of `chainWitness` fails exactly there, `max (0,1) = 1` and `min (1,2) = 1`, so
`QuasiPrincipalPos` is a strictly weaker demand than `NearDiagPos`
(`quasiPrincipalPos_of_nearDiagPos`, `quasiPrincipalPos_chainWitness`).

`chainPos_of_quasiPrincipalPos` supplies a chain from `QuasiPrincipalPos`, so
`isOscillatory_of_quasiPrincipalPos` gives oscillation from a condition on single minors of `A`
that oscillatory matrices do satisfy.  The walk is one index per run: the positions split into
maximal runs on which the current selection sits below, above, or at its target, and only the
last position of a run below and the first position of a run above move.  Moving a whole run at
once is what breaks the separation -- that is the `chainWitness` failure again -- while moving
one position per run keeps it and still closes the distance by at least one at every step.

The criterion implies `QuasiPrincipalPos` (`quasiPrincipalPos_of_oscillatoryCriterion`), so
`isOscillatory_of_oscillatoryCriterion` closes the classical implication.  That step runs, as in
Gantmacher--Krein, through the rank of a totally nonnegative rectangular block
(`RankTotNonneg.det_eq_zero_of_corner`) and the determinantal inequality
`det A ≤ det A[1..p] * det A[p+1..n]` (`FischerInequality.det_le_loBlock_mul_hiBlock`), which
makes every contiguous principal minor of a nonsingular totally nonnegative matrix positive.
-/

section QuasiPrincipal

variable {n : ℕ}

/-- **The quasi-principal positivity criterion.**  A minor is quasi-principal when the two
selections differ by at most one in each position and consecutive positions separate;
`QuasiPrincipalPos` asks every quasi-principal minor to be positive. -/
def QuasiPrincipalPos (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r → Fin n), StrictMono I → StrictMono J →
    (∀ a, (I a : ℕ) ≤ (J a : ℕ) + 1 ∧ (J a : ℕ) ≤ (I a : ℕ) + 1) →
    (∀ a b : Fin r, (a : ℕ) + 1 = (b : ℕ) → (I a : ℕ) < (J b : ℕ) ∧ (J a : ℕ) < (I b : ℕ)) →
    0 < (A.submatrix I J).det

/-- The near-diagonal criterion asks for more: it drops the separation condition. -/
theorem quasiPrincipalPos_of_nearDiagPos {A : Matrix (Fin n) (Fin n) ℝ} (hP : NearDiagPos A) :
    QuasiPrincipalPos A := fun r I J hI hJ hd _ => hP r I J hI hJ hd

/-- One step of the quasi-principal walk from `K` toward `J`: a position moves up when it sits
below its target and is the last such position of its run, and moves down when it sits above its
target and is the first such position of its run.  Every other position stays. -/
def qpStep {r : ℕ} (K J : Fin r → Fin n) (a : Fin r) : Fin n :=
  if h : (K a : ℕ) < (J a : ℕ) ∧
      ∀ b : Fin r, (a : ℕ) + 1 = (b : ℕ) → ¬ ((K b : ℕ) < (J b : ℕ)) then
    ⟨(K a : ℕ) + 1, by have := (J a).isLt; have := h.1; omega⟩
  else if h' : (J a : ℕ) < (K a : ℕ) ∧
      ∀ b : Fin r, (b : ℕ) + 1 = (a : ℕ) → ¬ ((J b : ℕ) < (K b : ℕ)) then
    ⟨(K a : ℕ) - 1, by have := (K a).isLt; omega⟩
  else K a

private theorem qpStep_full {r : ℕ} (K J : Fin r → Fin n) (a : Fin r) :
    ((K a : ℕ) < (J a : ℕ) ∧ (qpStep K J a : ℕ) = (K a : ℕ) + 1)
      ∨ ((J a : ℕ) < (K a : ℕ) ∧ (qpStep K J a : ℕ) = (K a : ℕ) - 1)
      ∨ (qpStep K J a : ℕ) = (K a : ℕ) := by
  unfold qpStep
  split_ifs with h1 h2
  · exact Or.inl ⟨h1.1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2.1, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- A step moves each position by at most one. -/
theorem qpStep_near {r : ℕ} (K J : Fin r → Fin n) (a : Fin r) :
    (K a : ℕ) ≤ (qpStep K J a : ℕ) + 1 ∧ (qpStep K J a : ℕ) ≤ (K a : ℕ) + 1 := by
  rcases qpStep_full K J a with ⟨-, h⟩ | ⟨-, h⟩ | h <;> omega

private theorem qpStep_left {r : ℕ} (K J : Fin r → Fin n) {a b : Fin r}
    (hab : (a : ℕ) + 1 = (b : ℕ)) :
    ((K a : ℕ) < (J a : ℕ) ∧ (qpStep K J a : ℕ) = (K a : ℕ) + 1 ∧ (J b : ℕ) ≤ (K b : ℕ))
      ∨ ((J a : ℕ) < (K a : ℕ) ∧ (qpStep K J a : ℕ) = (K a : ℕ) - 1)
      ∨ (qpStep K J a : ℕ) = (K a : ℕ) := by
  unfold qpStep
  split_ifs with h1 h2
  · exact Or.inl ⟨h1.1, rfl, not_lt.mp (h1.2 b hab)⟩
  · exact Or.inr (Or.inl ⟨h2.1, rfl⟩)
  · exact Or.inr (Or.inr rfl)

private theorem qpStep_right {r : ℕ} (K J : Fin r → Fin n) {a b : Fin r}
    (hab : (a : ℕ) + 1 = (b : ℕ)) :
    ((K b : ℕ) < (J b : ℕ) ∧ (qpStep K J b : ℕ) = (K b : ℕ) + 1)
      ∨ ((J b : ℕ) < (K b : ℕ) ∧ (qpStep K J b : ℕ) = (K b : ℕ) - 1 ∧ (K a : ℕ) ≤ (J a : ℕ))
      ∨ (qpStep K J b : ℕ) = (K b : ℕ) := by
  unfold qpStep
  split_ifs with h1 h2
  · exact Or.inl ⟨h1.1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2.1, rfl, not_lt.mp (h2.2 a hab)⟩)
  · exact Or.inr (Or.inr rfl)

/-- **The step separates.**  For consecutive positions the run rule is what forces the strict
inequalities: a position that moves up is the last of its run, so the next one does not move up,
and a position that moves down is the first of its run, so the previous one does not move down.
For positions two or more apart the selections are already that far apart. -/
private theorem qpStep_sep {r : ℕ} {K J : Fin r → Fin n} (hK : StrictMono K) (hJ : StrictMono J)
    {a b : Fin r} (hab : a < b) :
    (K a : ℕ) < (qpStep K J b : ℕ) ∧ (qpStep K J a : ℕ) < (K b : ℕ) ∧
      (qpStep K J a : ℕ) < (qpStep K J b : ℕ) := by
  have hKab : (K a : ℕ) < (K b : ℕ) := hK hab
  have hJab : (J a : ℕ) < (J b : ℕ) := hJ hab
  have hab' : (a : ℕ) < (b : ℕ) := hab
  rcases Nat.lt_or_ge ((a : ℕ) + 1) (b : ℕ) with hgap | hle
  · have hlt : (a : ℕ) + 1 < r := lt_trans hgap b.isLt
    have h1 : a < (⟨(a : ℕ) + 1, hlt⟩ : Fin r) := by simp [Fin.lt_def]
    have h2 : (⟨(a : ℕ) + 1, hlt⟩ : Fin r) < b := by simpa [Fin.lt_def] using hgap
    have hm1 := hK h1
    have hm2 := hK h2
    simp only [Fin.lt_def] at hm1 hm2
    rcases qpStep_full K J a with ⟨hua, hea⟩ | ⟨hda, hea⟩ | hea <;>
      rcases qpStep_full K J b with ⟨hub, heb⟩ | ⟨hdb, heb⟩ | heb <;> omega
  · have hadj : (a : ℕ) + 1 = (b : ℕ) := by omega
    rcases qpStep_left K J hadj with ⟨hua, hea, hba⟩ | ⟨hda, hea⟩ | hea <;>
      rcases qpStep_right K J hadj with ⟨hub, heb⟩ | ⟨hdb, heb, hab2⟩ | heb <;> omega

/-- A step of the walk is strictly increasing. -/
theorem strictMono_qpStep {r : ℕ} {K J : Fin r → Fin n} (hK : StrictMono K) (hJ : StrictMono J) :
    StrictMono (qpStep K J) := fun _ _ hab =>
  Fin.lt_def.mpr (qpStep_sep hK hJ hab).2.2

private theorem qpStep_up {r : ℕ} (K J : Fin r → Fin n) (a : Fin r)
    (h1 : (K a : ℕ) < (J a : ℕ))
    (h2 : ∀ b : Fin r, (a : ℕ) + 1 = (b : ℕ) → ¬ ((K b : ℕ) < (J b : ℕ))) :
    (qpStep K J a : ℕ) = (K a : ℕ) + 1 := by
  unfold qpStep
  split_ifs with h h'
  · rfl
  · exact absurd ⟨h1, h2⟩ h
  · exact absurd ⟨h1, h2⟩ h

private theorem qpStep_down {r : ℕ} (K J : Fin r → Fin n) (a : Fin r)
    (h1 : (J a : ℕ) < (K a : ℕ))
    (h2 : ∀ b : Fin r, (b : ℕ) + 1 = (a : ℕ) → ¬ ((J b : ℕ) < (K b : ℕ))) :
    (qpStep K J a : ℕ) = (K a : ℕ) - 1 := by
  unfold qpStep
  split_ifs with h h'
  · exact absurd h.1 (by omega)
  · rfl
  · exact absurd ⟨h1, h2⟩ h'

/-- A selection already at its target does not move. -/
private theorem qpStep_self {r : ℕ} (J : Fin r → Fin n) : qpStep J J = J := by
  funext a
  unfold qpStep
  split_ifs with h h'
  · exact absurd h.1 (lt_irrefl _)
  · exact absurd h'.1 (lt_irrefl _)
  · rfl

/-- The total distance from `K` to its target, summed over positions. -/
private def qpDist {r : ℕ} (K J : Fin r → Fin n) : ℕ :=
  ∑ a : Fin r, (((K a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (K a : ℕ)))

private theorem qpDist_term_le {r : ℕ} (K J : Fin r → Fin n) (a : Fin r) :
    ((qpStep K J a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (qpStep K J a : ℕ))
      ≤ ((K a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (K a : ℕ)) := by
  rcases qpStep_full K J a with ⟨h, he⟩ | ⟨h, he⟩ | he <;> omega

/-- **Some position always moves.**  A run of positions below their targets has a last position,
and a run above has a first, so as soon as `K ≠ J` the rule moves something. -/
private theorem exists_qpStep_lt {r : ℕ} {K J : Fin r → Fin n} (h : K ≠ J) :
    ∃ a : Fin r, ((qpStep K J a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (qpStep K J a : ℕ))
      < ((K a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (K a : ℕ)) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin r, K c ≠ J c := Function.ne_iff.mp h
  have hc' : (K c : ℕ) ≠ (J c : ℕ) := fun hv => hc (Fin.val_inj.mp hv)
  rcases Nat.lt_or_ge (K c : ℕ) (J c : ℕ) with hlt | hge
  · -- a run below the target: take its last position
    have hS : (Finset.univ.filter fun a : Fin r => (K a : ℕ) < (J a : ℕ)).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩⟩
    set a := (Finset.univ.filter fun a : Fin r => (K a : ℕ) < (J a : ℕ)).max' hS with ha
    have hmem := Finset.max'_mem _ hS
    rw [← ha] at hmem
    have h1 : (K a : ℕ) < (J a : ℕ) := (Finset.mem_filter.mp hmem).2
    have h2 : ∀ b : Fin r, (a : ℕ) + 1 = (b : ℕ) → ¬ ((K b : ℕ) < (J b : ℕ)) := by
      intro b hb hlt'
      have : b ≤ a := ha ▸ Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt'⟩)
      have : (b : ℕ) ≤ (a : ℕ) := this
      omega
    exact ⟨a, by rw [qpStep_up K J a h1 h2]; omega⟩
  · -- a run above the target: take its first position
    have hlt : (J c : ℕ) < (K c : ℕ) := lt_of_le_of_ne hge (Ne.symm hc')
    have hS : (Finset.univ.filter fun a : Fin r => (J a : ℕ) < (K a : ℕ)).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩⟩
    set a := (Finset.univ.filter fun a : Fin r => (J a : ℕ) < (K a : ℕ)).min' hS with ha
    have hmem := Finset.min'_mem _ hS
    rw [← ha] at hmem
    have h1 : (J a : ℕ) < (K a : ℕ) := (Finset.mem_filter.mp hmem).2
    have h2 : ∀ b : Fin r, (b : ℕ) + 1 = (a : ℕ) → ¬ ((J b : ℕ) < (K b : ℕ)) := by
      intro b hb hlt'
      have : a ≤ b := ha ▸ Finset.min'_le _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt'⟩)
      have : (a : ℕ) ≤ (b : ℕ) := this
      omega
    exact ⟨a, by rw [qpStep_down K J a h1 h2]; omega⟩

private theorem qpDist_step_lt {r : ℕ} {K J : Fin r → Fin n} (h : K ≠ J) :
    qpDist (qpStep K J) J < qpDist K J :=
  Finset.sum_lt_sum (fun a _ => qpDist_term_le K J a)
    (by obtain ⟨a, ha⟩ := exists_qpStep_lt h; exact ⟨a, Finset.mem_univ a, ha⟩)

/-- The walk toward `J`, iterated. -/
private def qpIter {r : ℕ} (K J : Fin r → Fin n) (t : ℕ) : Fin r → Fin n :=
  (fun K' => qpStep K' J)^[t] K

private theorem qpIter_zero {r : ℕ} (K J : Fin r → Fin n) : qpIter K J 0 = K := rfl

private theorem qpIter_succ {r : ℕ} (K J : Fin r → Fin n) (t : ℕ) :
    qpIter K J (t + 1) = qpStep (qpIter K J t) J := by
  simp only [qpIter, Function.iterate_succ_apply']

private theorem strictMono_qpIter {r : ℕ} {K J : Fin r → Fin n} (hK : StrictMono K)
    (hJ : StrictMono J) (t : ℕ) : StrictMono (qpIter K J t) := by
  induction t with
  | zero => rw [qpIter_zero]; exact hK
  | succ q ih => rw [qpIter_succ]; exact strictMono_qpStep ih hJ

private theorem qpIter_reaches {r : ℕ} (K J : Fin r → Fin n) (t : ℕ) :
    qpIter K J t = J ∨ qpDist (qpIter K J t) J + t ≤ qpDist K J := by
  induction t with
  | zero => exact Or.inr (by simp [qpIter_zero])
  | succ q ih =>
      rcases ih with h | h
      · exact Or.inl (by rw [qpIter_succ, h, qpStep_self])
      · by_cases hEq : qpIter K J q = J
        · exact Or.inl (by rw [qpIter_succ, hEq, qpStep_self])
        · refine Or.inr ?_
          have hlt := qpDist_step_lt (K := qpIter K J q) (J := J) hEq
          rw [qpIter_succ]
          omega

private theorem qpDist_le {r : ℕ} (K J : Fin r → Fin n) (hr : r ≤ n) : qpDist K J ≤ n * n := by
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin r)),
      ((K a : ℕ) - (J a : ℕ)) + ((J a : ℕ) - (K a : ℕ)) ≤ n := by
    intro a _
    have h1 := (K a).isLt
    have h2 := (J a).isLt
    omega
  calc qpDist K J ≤ (Finset.univ : Finset (Fin r)).card • n :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = r * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n hr

/-- **The walk arrives.**  Each step closes the distance by at least one, and the distance is at
most `n * n` because a strictly increasing selection into `Fin n` has at most `n` positions. -/
private theorem qpIter_eq {r : ℕ} {K J : Fin r → Fin n} (hK : StrictMono K) :
    qpIter K J (n * n + 1) = J := by
  have hr : r ≤ n := by simpa using Fintype.card_le_of_injective K hK.injective
  rcases qpIter_reaches K J (n * n + 1) with h | h
  · exact h
  · have := qpDist_le K J hr
    omega

/-- **Positivity of the quasi-principal minors supplies a chain.**  Every intermediate pair of
the walk is quasi-principal, so every step of the chain is one of the minors the hypothesis
asks about. -/
theorem chainPos_of_quasiPrincipalPos {A : Matrix (Fin n) (Fin n) ℝ} (hP : QuasiPrincipalPos A) :
    ChainPos A (n * n + 1) := by
  intro r I J hI hJ
  refine ⟨qpIter I J, qpIter_zero I J, qpIter_eq hI, fun t => strictMono_qpIter hI hJ t,
    fun t _ => ?_⟩
  rw [qpIter_succ]
  refine hP r _ _ (strictMono_qpIter hI hJ t)
    (strictMono_qpStep (strictMono_qpIter hI hJ t) hJ) (fun a => qpStep_near _ J a)
    (fun a b hab => ?_)
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have h := qpStep_sep (strictMono_qpIter hI hJ t) hJ hlt
  exact ⟨h.1, h.2.1⟩

/-- **A totally nonnegative matrix with positive quasi-principal minors is oscillatory.**  This
is the second half of the Gantmacher--Krein criterion: the classical exponent is `n - 1` and the
bound here is `n * n + 1`, which is all `IsOscillatory` asks for. -/
theorem isOscillatory_of_quasiPrincipalPos {A : Matrix (Fin n) (Fin n) ℝ}
    (hTN : ∀ r, MinorsNonneg r A) (hP : QuasiPrincipalPos A) : IsOscillatory A :=
  isOscillatory_of_chainPos (Nat.succ_ne_zero _) hTN (chainPos_of_quasiPrincipalPos hP)

/-- **`thm:transfer`'s spectral claim from positivity of the quasi-principal minors.** -/
theorem exists_charpoly_eq_prod_of_quasiPrincipalPos (A : Matrix (Fin n) (Fin n) ℝ)
    (hTN : ∀ r, MinorsNonneg r A) (hP : QuasiPrincipalPos A) :
    ∃ ν : Fin n → ℝ, A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_of_isOscillatory A hTN (isOscillatory_of_quasiPrincipalPos hTN hP)

/-! ### The order-one case of the classical step, and a witness that separates the two criteria -/

private theorem strictMono_pair {m : ℕ} {i j : Fin m} (h : i < j) : StrictMono ![i, j] := by
  intro a b hab
  have hcase : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  obtain ⟨rfl, rfl⟩ := hcase a b hab
  simpa using h

private theorem det_pair {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (M.submatrix ![i, j] ![i, j]).det = M i i * M j j - M i j * M j i := by
  rw [Matrix.det_fin_two]
  simp

private theorem entry_nonneg_of_minorsNonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ r, MinorsNonneg r M) (i j : Fin m) : 0 ≤ M i j := by
  have hz := h 1 (fun _ => i) (fun _ => j)
    (Shields.mem_increasingSelections.mpr (strictMono_const_one i))
    (Shields.mem_increasingSelections.mpr (strictMono_const_one j))
  rwa [Matrix.det_fin_one, Matrix.submatrix_apply] at hz

private theorem diag_pos_pair {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : OscillatoryCriterion M) {i j : Fin m} (hadj : (j : ℕ) = (i : ℕ) + 1) :
    0 < M i i ∧ 0 < M j j := by
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hmono := strictMono_pair hij
  have hnn : 0 ≤ (M.submatrix ![i, j] ![i, j]).det :=
    h.minorsNonneg 2 _ _ (Shields.mem_increasingSelections.mpr hmono)
      (Shields.mem_increasingSelections.mpr hmono)
  rw [det_pair] at hnn
  have h1 : 0 < M i j := h.offDiag_pos i j (Or.inr hadj)
  have h2 : 0 < M j i := h.offDiag_pos j i (Or.inl hadj)
  have hii : 0 ≤ M i i := entry_nonneg_of_minorsNonneg h.minorsNonneg i i
  have hjj : 0 ≤ M j j := entry_nonneg_of_minorsNonneg h.minorsNonneg j j
  have hprod : 0 < M i i * M j j := by nlinarith
  exact ⟨lt_of_le_of_ne hii fun heq => by rw [← heq] at hprod; simp at hprod,
    lt_of_le_of_ne hjj fun heq => by rw [← heq] at hprod; simp at hprod⟩

/-- **The criterion forces a positive diagonal.**  A vanishing `M i i` would make the `2 × 2`
principal minor on an adjacent pair equal `- M i j * M j i`, which is negative because the
criterion makes both factors positive, and a totally nonnegative matrix has no negative minor.
At size one the diagonal entry is the determinant, so nonsingularity does it. -/
theorem diag_pos_of_oscillatoryCriterion {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : OscillatoryCriterion M) (i : Fin m) : 0 < M i i := by
  rcases Nat.lt_or_ge ((i : ℕ) + 1) m with hlt | hge
  · exact (diag_pos_pair h (i := i) (j := ⟨(i : ℕ) + 1, hlt⟩) rfl).1
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · have hone : m = 1 := by have := i.isLt; omega
      subst hone
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hd : M.det ≠ 0 := h.nonsingular
      rw [Matrix.det_fin_one] at hd
      exact lt_of_le_of_ne (entry_nonneg_of_minorsNonneg h.minorsNonneg 0 0) (Ne.symm hd)
    · have hlt' : (i : ℕ) - 1 < m := by have := i.isLt; omega
      exact (diag_pos_pair h (i := (⟨(i : ℕ) - 1, hlt'⟩ : Fin m)) (j := i) (by simp; omega)).2

/-- **The order-one case of the classical step.**  Every quasi-principal minor of order one is
positive under the criterion: the sub- and super-diagonal entries by hypothesis, the diagonal by
`diag_pos_of_oscillatoryCriterion`.  What the classical proof adds on top of this is an induction
on the order, carried out in `quasiPrincipalPos_of_oscillatoryCriterion`. -/
theorem quasiPrincipalPos_one_of_oscillatoryCriterion {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : OscillatoryCriterion M) (u v : Fin m)
    (huv : (u : ℕ) ≤ (v : ℕ) + 1 ∧ (v : ℕ) ≤ (u : ℕ) + 1) : 0 < M u v := by
  rcases eq_or_ne (u : ℕ) (v : ℕ) with heq | hne
  · have huv' : u = v := Fin.val_inj.mp heq
    subst huv'
    exact diag_pos_of_oscillatoryCriterion h u
  · exact h.offDiag_pos u v (by omega)

/-- **The classical step of the Gantmacher--Krein criterion.**  Total nonnegativity,
nonsingularity and positivity of the two off-diagonals force every quasi-principal minor to be
positive.

The induction is on the order.  Order one is
`quasiPrincipalPos_one_of_oscillatoryCriterion`, and it is the only place the off-diagonal
hypothesis enters: the identity matrix has a vanishing quasi-principal minor on rows `{0,2}`
against columns `{1,3}`, so the induction has to bottom out at the entries.  At order `q + 2`
the two bordering minors are quasi-principal of order `q + 1`, hence positive by the induction
hypothesis, so a vanishing minor would put `det_eq_zero_of_corner` in force: every minor of that
order with rows between the first and the last selected row and columns between the first and
the last selected column would vanish.  The separation condition pushes the last selected index
of each family at least `q + 1` past `max (I 0, J 0)`, so the contiguous principal minor based
there is one of them -- and `det_contig_pos` says it is positive. -/
theorem quasiPrincipalPos_of_oscillatoryCriterion {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : OscillatoryCriterion M) : QuasiPrincipalPos M := by
  have hTN : TotNonneg M := TotNonneg.of_minorsNonneg h.minorsNonneg
  intro r
  induction r with
  | zero =>
    intro I J _ _ _ _
    rw [Matrix.det_fin_zero]
    norm_num
  | succ p ih =>
    cases p with
    | zero =>
      intro I J _ _ hd _
      rw [Matrix.det_fin_one, Matrix.submatrix_apply]
      exact quasiPrincipalPos_one_of_oscillatoryCriterion h (I 0) (J 0) (hd 0)
    | succ q =>
      intro I J hI hJ hd hs
      have hIm : StrictMono (fun x : Fin (q + 1) => I x.castSucc) := fun a b hab =>
        hI (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hJm : StrictMono (fun x : Fin (q + 1) => J x.castSucc) := fun a b hab =>
        hJ (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hIp : StrictMono (fun x : Fin (q + 1) => I x.succ) := fun a b hab =>
        hI (Fin.succ_lt_succ_iff.mpr hab)
      have hJp : StrictMono (fun x : Fin (q + 1) => J x.succ) := fun a b hab =>
        hJ (Fin.succ_lt_succ_iff.mpr hab)
      have hminus : 0 < (M.submatrix (fun x : Fin (q + 1) => I x.castSucc)
          (fun x : Fin (q + 1) => J x.castSucc)).det :=
        ih _ _ hIm hJm (fun a => hd a.castSucc)
          (fun a b hab => hs a.castSucc b.castSucc (by simpa [Fin.val_castSucc] using hab))
      have hplus : 0 < (M.submatrix (fun x : Fin (q + 1) => I x.succ)
          (fun x : Fin (q + 1) => J x.succ)).det :=
        ih _ _ hIp hJp (fun a => hd a.succ)
          (fun a b hab => hs a.succ b.succ (by simpa [Fin.val_succ] using hab))
      rcases lt_or_eq_of_le (hTN _ I J hI hJ) with hpos | hzero
      · exact hpos
      -- a vanishing minor is impossible: it would empty the contiguous principal minor based
      -- at `max (I 0, J 0)`
      exfalso
      obtain ⟨α, hα⟩ : ∃ a : ℕ, a = max (I 0 : ℕ) (J 0 : ℕ) := ⟨_, rfl⟩
      have hgrow : ∀ t : ℕ, ∀ ht : t < q + 2, 1 ≤ t →
          α + t ≤ (I ⟨t, ht⟩ : ℕ) ∧ α + t ≤ (J ⟨t, ht⟩ : ℕ) := by
        intro t
        induction t with
        | zero => intro _ h1; omega
        | succ s ihs =>
          intro ht _
          rcases Nat.eq_zero_or_pos s with hs0 | hspos
          · subst hs0
            have h01 := hs 0 ⟨0 + 1, ht⟩ (by simp)
            have hIlt : (I 0 : ℕ) < (I ⟨0 + 1, ht⟩ : ℕ) :=
              Fin.lt_def.mp (hI (by rw [Fin.lt_def]; simp))
            have hJlt : (J 0 : ℕ) < (J ⟨0 + 1, ht⟩ : ℕ) :=
              Fin.lt_def.mp (hJ (by rw [Fin.lt_def]; simp))
            obtain ⟨h01a, h01b⟩ := h01
            omega
          · have hsl : s < q + 2 := by omega
            have hprev := ihs hsl hspos
            have hIlt : (I ⟨s, hsl⟩ : ℕ) < (I ⟨s + 1, ht⟩ : ℕ) :=
              Fin.lt_def.mp (hI (by rw [Fin.lt_def]; simp))
            have hJlt : (J ⟨s, hsl⟩ : ℕ) < (J ⟨s + 1, ht⟩ : ℕ) :=
              Fin.lt_def.mp (hJ (by rw [Fin.lt_def]; simp))
            omega
      have hlast : (⟨q + 1, by omega⟩ : Fin (q + 2)) = Fin.last (q + 1) := rfl
      obtain ⟨hIlast, hJlast⟩ := hgrow (q + 1) (by omega) (by omega)
      rw [hlast] at hIlast hJlast
      have hle : α + (q + 2) ≤ m := by
        have := (I (Fin.last (q + 1))).isLt
        omega
      have hrow0 : ∀ a, I 0 ≤ contigEmb α (q + 2) hle a := by
        intro a
        rw [Fin.le_def, contigEmb_val]
        omega
      have hrow1 : ∀ a, contigEmb α (q + 2) hle a ≤ I (Fin.last (q + 1)) := by
        intro a
        rw [Fin.le_def, contigEmb_val]
        have := a.isLt
        omega
      have hcol0 : ∀ a, J 0 ≤ contigEmb α (q + 2) hle a := by
        intro a
        rw [Fin.le_def, contigEmb_val]
        omega
      have hcol1 : ∀ a, contigEmb α (q + 2) hle a ≤ J (Fin.last (q + 1)) := by
        intro a
        rw [Fin.le_def, contigEmb_val]
        have := a.isLt
        omega
      have hcontig := det_contig_pos hTN h.nonsingular α (q + 2) hle
      rw [det_eq_zero_of_corner hTN.rect hI hJ hzero.symm hminus hplus hrow0 hrow1 hcol0 hcol1]
        at hcontig
      exact lt_irrefl 0 hcontig

/-- **Oscillation from the Gantmacher--Krein criterion.**  A totally nonnegative nonsingular
matrix positive on the first sub- and super-diagonals has a totally positive power. -/
theorem isOscillatory_of_oscillatoryCriterion {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : OscillatoryCriterion M) : IsOscillatory M :=
  isOscillatory_of_quasiPrincipalPos h.minorsNonneg (quasiPrincipalPos_of_oscillatoryCriterion h)

/-- **`chainWitness` has positive quasi-principal minors** although it fails the near-diagonal
criterion.  Its vanishing minor sits at rows `{0,1}` against columns `{1,2}`, where
`max (0,1) = 1` is not below `min (1,2) = 1`, so the separation condition excludes exactly the
pair that `NearDiagPos` asks about and does not get.  `QuasiPrincipalPos` is therefore strictly
weaker, and this is a third route to oscillation of this witness. -/
theorem quasiPrincipalPos_chainWitness : QuasiPrincipalPos chainWitness := by
  intro r I J hI hJ hd hs
  have hr : r ≤ 3 := strictMono_card hI
  interval_cases r
  · rw [Matrix.det_fin_zero]; norm_num
  · obtain ⟨a, ha⟩ := sel_one (f := I)
    obtain ⟨b, hb⟩ := sel_one (f := J)
    have hnd := hd 0
    rw [ha, hb] at hnd
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ha, hb]
    fin_cases a <;> fin_cases b <;> simp_all [chainWitness]
  · have hs01 := hs 0 1 (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    rcases sel_two hI with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
      rcases sel_two hJ with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
      rw [ha0, ha1, hb0, hb1] at hs01 ⊢ <;>
      norm_num [chainWitness, Matrix.cons_val_two, Matrix.tail_cons]
    all_goals exact absurd hs01.2 (by simp)
  · obtain ⟨ha0, ha1, ha2⟩ := sel_three hI
    obtain ⟨hb0, hb1, hb2⟩ := sel_three hJ
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    norm_num [chainWitness, Matrix.cons_val_two, Matrix.tail_cons]

/-- **`thm:transfer`'s spectral claim from the criterion alone.**  On a strict stratum the
transfer block is totally nonnegative and nonsingular, so positivity of its first sub- and
super-diagonals is the whole remaining input: the criterion makes it oscillatory, and an
oscillatory totally nonnegative matrix has a fully real spectrum. -/
theorem exists_charpoly_eq_prod_transferBlock_of_offDiag_pos {k m nn : ℕ}
    (hn : k + m = nn) (hm : m + k = nn) {W : Matrix (Fin nn) (Fin nn) ℝ}
    (hW : ∀ r, MinorsNonneg r W) (hdet : 0 < W.det)
    (hc : (W.submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hoff : ∀ u v : Fin m, ((u : ℕ) = (v : ℕ) + 1 ∨ (v : ℕ) = (u : ℕ) + 1) →
      0 < transferBlock hn hm W u v) :
    ∃ ν : Fin m → ℝ,
      (transferBlock hn hm W).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  exists_charpoly_eq_prod_transferBlock_of_isOscillatory hn hm hW hdet
    (isOscillatory_of_oscillatoryCriterion
      (oscillatoryCriterion_transferBlock hn hm hW hdet hc hoff))

/-- A third route to oscillation of `chainWitness`, through the quasi-principal criterion. -/
theorem isOscillatory_chainWitness' : IsOscillatory chainWitness :=
  isOscillatory_of_quasiPrincipalPos minorsNonneg_chainWitness quasiPrincipalPos_chainWitness

end QuasiPrincipal

end EdreiRecon
