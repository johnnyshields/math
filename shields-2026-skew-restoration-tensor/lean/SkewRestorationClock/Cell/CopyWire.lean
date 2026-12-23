/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyWire.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyFreeFirst
import SkewRestorationClock.Grid.BorderTurned
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Grid.FieldCondition

/-!
# `eq:free-first`: the congruence from the full-child border identification, and the lift

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`).

* `product_small_first`: for a profile with occurrences of a prime `f` of span `s` and `s < a₁`,
  the first border board `Z₁` and the child board `Y` of `Grid.first_border_G_agree_profile` give,
  for every board `L₁` whose `G` is congruent to `G(Z₁)` modulo `f` in the degrees `d < e₀`,
  `s < e₀ - d` (the matched source border), that `U_P · U_{Y^*} - G(L₁)` is small at `f` through
  degree `s`.  The identification of the border `G` is the full-child one (prefix `s + 1`).
* `LetterFree` is stable under sums, products, `mulVec`; `freeFirst_of_small_letterFree`: a vector
  identity modulo `f` between letter-free vectors is exact
  (the lift `hlift`: a small letter-free element vanishes, e.g. `Grid.eq_zero_of_letterFree_of_fSmall` for `f = h_S + γ`), and gives `B_1^σ u = T_σ u` for letter-free `u ∈ R_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries MvPolynomial Matrix

/-- **The congruence of `eq:free-first` from the full-child border identification.** -/
theorem product_small_first {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hsa : s < O.a 1) :
    ∃ (LZ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField)
      (CZ IZ : Finset (Fin (O.mate.e 0 + 1)))
      (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsPaddedInverse (mulMat (O.mate.e 0) jtSeries) LZ CZ IZ ∧
      IsPaddedInverse (mulMat s jtSeries) LY CY IY ∧
      ∀ L₁ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField,
        (∀ d, d < O.mate.e 0 → s < O.mate.e 0 - d →
          FSmall f (coeff d (gOf (O.mate.e 0) jtSeries L₁) -
            coeff d (gOf (O.mate.e 0) jtSeries LZ))) →
        SmallTo f s (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries *
          unitU s (antiT LY) jtSeries - gOf (O.mate.e 0) jtSeries L₁) := by
  obtain ⟨LZ, CZ, IZ, LY, CY, IY, hZ, hY, hag⟩ := first_border_G_agree_profile O hs hd
  refine ⟨LZ, CZ, IZ, LY, CY, IY, hZ, hY, fun L₁ hG => ?_⟩
  have he : O.mate.e 0 = O.a 1 + s := O.e_eq 0 O.r_pos
  exact product_small hf hag (by omega) (by omega) hG

section LetterFree

variable {S : ℕ+}

theorem LetterFree.sub {x y : LambdaField} (hx : LetterFree S x) (hy : LetterFree S y) :
    LetterFree S (x - y) := by
  rw [sub_eq_add_neg]; exact LetterFree.add hx (LetterFree.neg hy)

theorem LetterFree.sum {ι : Type*} (s : Finset ι) (g : ι → LambdaField)
    (h : ∀ i ∈ s, LetterFree S (g i)) : LetterFree S (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LetterFree.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact LetterFree.add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LetterFree.mulVec {w : ℕ} {M : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {x : Fin (w + 1) → LambdaField} (hM : ∀ i j, LetterFree S (M i j))
    (hx : ∀ i, LetterFree S (x i)) (i : Fin (w + 1)) : LetterFree S ((M *ᵥ x) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact LetterFree.sum _ _ fun j _ => LetterFree.mul (hM i j) (hx j)

/-- **`eq:free-first` for letter-free vectors, from the congruence modulo `f = h_S + γ`.**  The
head matrices and `u ∈ R_0` have entries free of `h_S` (letters `≤ w < S`).  If the vector
`B_1^σ u + T_{-σ} u - (T_+ + T_-) u` is small at `f`, it vanishes, so `B_1^σ u = T_σ u`. -/
theorem freeFirst_of_small_letterFree {w : ℕ} {W : LambdaField⟦X⟧} {f : Lambda}
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (E : EndHeads LambdaField w W)
    (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ σ i j, LetterFree S (B1 σ i j)) (hT : ∀ σ i j, LetterFree S (E.T σ i j))
    (σ : ℤˣ) {x : Fin (w + 1) → LambdaField} (hx : ∀ i, LetterFree S (x i))
    (hsmall : ∀ i, FSmall f ((B1 σ *ᵥ x + E.T (-σ) *ᵥ x - (E.T 1 + E.T (-1)) *ᵥ x) i)) :
    B1 σ *ᵥ x = E.T σ *ᵥ x := by
  have hTs : ∀ i j, LetterFree S ((E.T 1 + E.T (-1)) i j) := fun i j => by
    rw [Matrix.add_apply]; exact LetterFree.add (hT 1 i j) (hT (-1) i j)
  have h0 : B1 σ *ᵥ x + E.T (-σ) *ᵥ x - (E.T 1 + E.T (-1)) *ᵥ x = 0 := by
    funext i
    have hfree : LetterFree S ((B1 σ *ᵥ x + E.T (-σ) *ᵥ x - (E.T 1 + E.T (-1)) *ᵥ x) i) := by
      simp only [Pi.sub_apply, Pi.add_apply]
      exact LetterFree.sub (LetterFree.add (LetterFree.mulVec (hB σ) hx i)
        (LetterFree.mulVec (hT (-σ)) hx i)) (LetterFree.mulVec hTs hx i)
    exact hlift _ hfree (hsmall i)
  rw [sub_eq_zero] at h0
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [Matrix.add_mulVec] at h0
    exact add_right_cancel (b := E.T (-1) *ᵥ x) h0
  · rw [Matrix.add_mulVec] at h0
    simp only [neg_neg] at h0
    exact add_right_cancel (b := E.T 1 *ᵥ x) (h0.trans (add_comm _ _))

/-- The basis `b_j = e_j - (ρ_j / ρ_w) e_w` of `R_0` (`b_w = 0`). -/
noncomputable def r0Basis {K : Type*} [Field K] (w : ℕ) (W : K⟦X⟧) (j : Fin (w + 1)) :
    Fin (w + 1) → K :=
  Pi.single j 1 - (rhoRow w W j / rhoRow w W (Fin.last w)) • Pi.single (Fin.last w) 1

/-- Every `x ∈ R_0` is the combination `∑ x_j b_j`. -/
theorem eq_sum_r0Basis {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    {x : Fin (w + 1) → K} (hx : rhoRow w W ⬝ᵥ x = 0) :
    x = ∑ j, x j • r0Basis w W j := by
  have hρ : rhoRow w W (Fin.last w) ≠ 0 := by
    simpa [rhoRow] using hW
  simp only [r0Basis, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul]
  have e1 : ∑ j, x j • (Pi.single j 1 : Fin (w + 1) → K) = x := by
    have := Finset.univ_sum_single x
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [← Pi.single_smul]; simp
  have e2 : ∑ j, x j * (rhoRow w W j / rhoRow w W (Fin.last w)) = 0 := by
    have : ∑ j, x j * (rhoRow w W j / rhoRow w W (Fin.last w)) =
        (rhoRow w W ⬝ᵥ x) / rhoRow w W (Fin.last w) := by
      rw [dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hx, zero_div]
  rw [e1, e2, zero_smul, sub_zero]

/-- **`eq:free-first` from the basis of `R_0`.**  If `B_1^σ b = T_σ b` on the basis `b_j`, then
`eq:free-first` holds on `R_0`. -/
theorem freeFirstEq_of_basis {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads K w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ σ j, B1 σ *ᵥ r0Basis w W j = E.T σ *ᵥ r0Basis w W j) : FreeFirstEq E B1 := by
  intro σ x hx
  rw [eq_sum_r0Basis hW hx]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [h σ j]

/-- **`eq:free-first`, lifted.**  With head matrices and `ρ_j / ρ_w` free of `h_S` (letters
`≤ w < S`), the congruence modulo `f = h_S + γ` of the vector identity
`B_1^σ b + T_{-σ} b = (T_+ + T_-) b` on the basis `b_j` of `R_0` gives `eq:free-first` exactly. -/
theorem freeFirstEq_of_small {w : ℕ} {W : LambdaField⟦X⟧} {f : Lambda}
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0) (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ σ i j, LetterFree S (B1 σ i j)) (hT : ∀ σ i j, LetterFree S (E.T σ i j))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hsmall : ∀ σ j i, FSmall f ((B1 σ *ᵥ r0Basis w W j + E.T (-σ) *ᵥ r0Basis w W j -
      (E.T 1 + E.T (-1)) *ᵥ r0Basis w W j) i)) : FreeFirstEq E B1 := by
  refine freeFirstEq_of_basis hW E B1 fun σ j => freeFirst_of_small_letterFree hlift E B1 hB hT
    σ (fun i => ?_) (hsmall σ j)
  simp only [r0Basis, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  refine LetterFree.sub ?_ (LetterFree.mul (hρ j) ?_) <;> split_ifs
  · exact LetterFree.one
  · exact LetterFree.zero
  · exact LetterFree.one
  · exact LetterFree.zero

/-- **`eq:free-first`, lifted, for the prime `f = c h_S + r` of a maximum whole** (`c ≠ 0`, `c` and
`r` free of `h_S`). -/
theorem freeFirstEq_of_small_gen {w : ℕ} {W : LambdaField⟦X⟧} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ σ i j, LetterFree S (B1 σ i j)) (hT : ∀ σ i j, LetterFree S (E.T σ i j))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hsmall : ∀ σ j i, FSmall f ((B1 σ *ᵥ r0Basis w W j + E.T (-σ) *ᵥ r0Basis w W j -
      (E.T 1 + E.T (-1)) *ᵥ r0Basis w W j) i)) : FreeFirstEq E B1 :=
  freeFirstEq_of_small
    (fun _ hx hs => Compensation.eq_zero_of_letterFree_of_fSmall_gen hf hfe hc hcS hr hx hs)
    hW E B1 hB hT hρ hsmall

/-- The monic case `f = h_S + γ` (`c = 1`). -/
theorem freeFirstEq_of_small_monic {w : ℕ} {W : LambdaField⟦X⟧} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars)
    (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ σ i j, LetterFree S (B1 σ i j)) (hT : ∀ σ i j, LetterFree S (E.T σ i j))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hsmall : ∀ σ j i, FSmall f ((B1 σ *ᵥ r0Basis w W j + E.T (-σ) *ᵥ r0Basis w W j -
      (E.T 1 + E.T (-1)) *ᵥ r0Basis w W j) i)) : FreeFirstEq E B1 :=
  freeFirstEq_of_small
    (fun _ hx hs => eq_zero_of_letterFree_of_fSmall hf hfγ hγ hx hs) hW E B1 hB hT hρ hsmall

end LetterFree

end SkewRestorationClock.Cell
