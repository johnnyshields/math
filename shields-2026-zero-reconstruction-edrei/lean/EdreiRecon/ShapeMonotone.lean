/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SkewHook

/-!
# Shape monotonicity of the straight tests

`SkewHook` reduces `thm:transfer`'s oscillation claim to positivity of the `k + 2` staircases
`((k+1)^j, k^{s-j})` with `j ≤ k + 1`, and names shape monotonicity as the input that would
collapse that family onto a single member.  This file **proves** shape monotonicity, and with it
the oscillation claim outright on the stratum where rank `k + 1` survives.

## The mechanism

Pieri for multiplication by `d_1`: for a shape with an empty last row,

  `𝒮_λ · d_1 = Σ_a 𝒮_{λ + □_a}`,

the sum over the rows a box can be added to (`jacobiTrudi_mul_coeff_one`).  Every term is
nonnegative for a totally nonnegative symbol, so one positive term makes the product positive, and
`𝒮_λ ≥ 0` upgrades that to `𝒮_λ > 0` -- with no hypothesis on `d_1` at all.  Iterating along a
chain of one-box steps gives `jacobiTrudi_pos_of_le`, and `shapeMonotone_of_isTN` is
`SkewHook.ShapeMonotone` discharged.

The identity is the single-column Pieri identity of `SkewHook` in disguise.  The skew test of
`λ + (1^q)` against a column of height `q` expands by that identity into exactly the one-box
additions; and its own last row is `(0, …, 0, d_1)`, so its determinant is `d_1` times the test of
`λ`.  The empty last row is load-bearing: without it the box added below the last nonempty row
escapes the matrix and the identity fails, on 129 of 209 shapes measured in
`scripts/check_skew_hook.py`.

## What this closes

`oscillatoryCriterion_transferBlock_of_toeplitzMinor`: on a strict rank-`k` stratum whose window
at shift `k + 1` and size `s` is nonsingular, the transfer block satisfies the Gantmacher--Krein
criterion -- no hook law, no supersymmetric Jacobi--Trudi, nothing quoted.

`Δ_{s,k+1} > 0` is the determinantal form of the paper's `k < R` on the branch where the numerator
carries the rank: for a rational symbol with `a` numerator and `b` denominator factors it says
`k + 1 ≤ a` or `s ≤ b`.  What it leaves out is the single stratum `k = a < b` at sizes `s > b`,
where `R = b` and the surviving-rank hypothesis `k ≤ a` is exactly saturated.  The estimate is
still true there -- measured -- but reachable only through the hook law, so that stratum is a gap
in this route rather than in the theorem.

Sorry-free.
-/

open Finset

namespace EdreiRecon

variable {R : Type*} [CommRing R]

/-! ## Padding a shape with an empty row -/

section Padding

/-- A determinant whose last row is `(0, …, 0, c)` is `c` times the determinant that deletes
that row and the last column. -/
theorem det_of_last_row {q : ℕ} (M : Matrix (Fin (q + 1)) (Fin (q + 1)) R) (c : R)
    (hrow : ∀ b : Fin (q + 1), M (Fin.last q) b = if b = Fin.last q then c else 0) :
    M.det = c * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last q)]
  rw [Finset.sum_eq_single (Fin.last q) (fun b _ hb => by rw [hrow b, ite_eq_right hb]; ring)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [hrow (Fin.last q), ite_eq_left rfl, Fin.succAbove_last]
  have hsign : ((-1 : R) ^ ((Fin.last q : ℕ) + (Fin.last q : ℕ))) = 1 := by
    rw [show (Fin.last q : ℕ) + (Fin.last q : ℕ) = 2 * q by simp [Fin.val_last]; ring,
      pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- **Padding a shape with an empty row leaves its straight test alone.**  The new last row of
the Jacobi--Trudi matrix is `(0, …, 0, 1)`, by the padding convention below the diagonal and the
normalization `d_0 = 1`. -/
theorem jacobiTrudi_castSucc {d : ℤ → R} (hd : IsCoeffSeq d) {q : ℕ}
    (lam : Fin (q + 1) → ℤ) (hlast : lam (Fin.last q) = 0) :
    jacobiTrudi d lam = jacobiTrudi d (fun i : Fin q => lam i.castSucc) := by
  have hrow : ∀ b : Fin (q + 1),
      (Matrix.of fun i j : Fin (q + 1) => d (lam i - (i : ℕ) + (j : ℕ))) (Fin.last q) b
        = if b = Fin.last q then (1 : R) else 0 := by
    intro b
    rw [Matrix.of_apply, hlast, Fin.val_last]
    by_cases hb : b = Fin.last q
    · rw [ite_eq_left hb, hb, Fin.val_last]
      simpa using hd.zero
    · rw [ite_eq_right hb]
      refine hd.neg _ ?_
      have hL : ((Fin.last q : Fin (q + 1)) : ℕ) = q := Fin.val_last q
      have hb1 := b.isLt
      have hlt : (b : ℕ) < q := by
        rcases Nat.lt_or_ge (b : ℕ) q with h | h
        · exact h
        · exact absurd (Fin.ext (by omega)) hb
      omega
  rw [jacobiTrudi, det_of_last_row _ 1 hrow, one_mul]
  rfl

end Padding

/-! ## Adding one box -/

section BoxAdd

/-- The shape with one box added to row `a`. -/
def boxAdd {q : ℕ} (nu : Fin q → ℤ) (a : Fin q) : Fin q → ℤ :=
  fun i => nu i + if i = a then 1 else 0

/-- The sets of size `q` in `Fin (q+1)` are exactly the singleton complements. -/
private theorem powersetCard_self_univ (q : ℕ) :
    Finset.powersetCard q (Finset.univ : Finset (Fin (q + 1)))
      = Finset.univ.image (fun a : Fin (q + 1) => ({a} : Finset (Fin (q + 1)))ᶜ) := by
  classical
  refine Finset.ext fun T => ?_
  simp only [Finset.mem_powersetCard_univ, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hT
    have hc : Tᶜ.card = 1 := by
      have := Finset.card_add_card_compl T
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    exact ⟨a, by rw [← ha, compl_compl]⟩
  · rintro ⟨a, rfl⟩
    have := Finset.card_add_card_compl ({a} : Finset (Fin (q + 1)))
    simp only [Fintype.card_fin, Finset.card_singleton] at this
    omega

/-- **Pieri for multiplication by `d_1`, at the level of determinants.**  For a shape with an
empty last row, the straight test times `d_1` is the sum of the straight tests of the shapes
obtained by adding one box, in any row.

The empty row is what keeps every shape inside `Fin (q+1)`: without it the box added below the
last nonempty row escapes the matrix, and the identity fails.  The proof is the single-column
Pieri identity of `SkewHook` at a column of height `q`, whose skew test has last row
`(0, …, 0, d_1)`. -/
theorem jacobiTrudi_mul_coeff_one {d : ℤ → R} (hd : IsCoeffSeq d) {q : ℕ}
    (lam : Fin (q + 1) → ℤ) (hlast : lam (Fin.last q) = 0) :
    jacobiTrudi d lam * d 1 = ∑ a : Fin (q + 1), jacobiTrudi d (boxAdd lam a) := by
  classical
  have hL : ((Fin.last q : Fin (q + 1)) : ℕ) = q := Fin.val_last q
  have hrow : ∀ b : Fin (q + 1),
      (Matrix.of fun i j : Fin (q + 1) =>
          d ((lam i + 1) - colShape (q + 1) q j - (i : ℕ) + (j : ℕ))) (Fin.last q) b
        = if b = Fin.last q then d 1 else 0 := by
    intro b
    have hb1 := b.isLt
    simp only [Matrix.of_apply, hlast, colShape]
    by_cases hb : b = Fin.last q
    · have hbv : (b : ℕ) = q := by rw [hb]; exact hL
      rw [ite_eq_left hb, hbv, hL, ite_eq_right (by omega : ¬ (q < q))]
      congr 1
      push_cast
      ring
    · have hlt : (b : ℕ) < q := by
        rcases Nat.lt_or_ge (b : ℕ) q with h | h
        · exact h
        · exact absurd (Fin.ext (by omega)) hb
      rw [ite_eq_right hb, ite_eq_left hlt, hL]
      refine hd.neg _ ?_
      push_cast
      omega
  have hskew : skewJacobiTrudi d (fun i => lam i + 1) (colShape (q + 1) q)
      = d 1 * jacobiTrudi d lam := by
    rw [skewJacobiTrudi, det_of_last_row _ (d 1) hrow]
    congr 1
    rw [jacobiTrudi_castSucc hd lam hlast, jacobiTrudi]
    congr 1
    ext i j
    have hj : (j : ℕ) < q := j.isLt
    simp only [Matrix.submatrix_apply, Matrix.of_apply, colShape, Fin.val_castSucc, ite_eq_left hj]
    congr 1
    ring
  rw [mul_comm, ← hskew, skewJacobiTrudi_colShape_eq_sum (Nat.le_succ q) d _,
    powersetCard_self_univ q,
    Finset.sum_image (fun a _ b _ h => by
      have hcc := congrArg (fun s : Finset (Fin (q + 1)) => sᶜ) h
      simpa using hcc)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext i
  by_cases hi : i = a
  · rw [rowDrop, boxAdd, ite_eq_left hi,
      ite_eq_right (by simp [hi] : ¬ i ∈ ({a} : Finset (Fin (q + 1)))ᶜ)]
    ring
  · rw [rowDrop, boxAdd, ite_eq_right hi,
      ite_eq_left (by simp [hi] : i ∈ ({a} : Finset (Fin (q + 1)))ᶜ)]
    ring

end BoxAdd

/-! ## Monotonicity in the shape -/

section Monotone

variable {d : ℕ → ℝ}

/-- A shape padded with an empty row. -/
def padZero {p : ℕ} (lam : Fin p → ℕ) : Fin (p + 1) → ℕ :=
  fun i => if h : (i : ℕ) < p then lam ⟨i, h⟩ else 0

@[simp] theorem padZero_castSucc {p : ℕ} (lam : Fin p → ℕ) (i : Fin p) :
    padZero lam i.castSucc = lam i := by
  rw [padZero, dite_eq_left (show ((i.castSucc : Fin (p + 1)) : ℕ) < p by simp)]
  congr 1

@[simp] theorem padZero_last {p : ℕ} (lam : Fin p → ℕ) :
    padZero lam (Fin.last p) = 0 := by
  rw [padZero, dite_eq_right (by simp [Fin.val_last])]

theorem antitone_padZero {p : ℕ} {lam : Fin p → ℕ} (h : Antitone lam) :
    Antitone (padZero lam) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases hj : (j : ℕ) < p
  · have hi : (i : ℕ) < p := by omega
    rw [padZero, dite_eq_left hj, padZero, dite_eq_left hi]
    exact h (show (⟨i, hi⟩ : Fin p) ≤ ⟨j, hj⟩ from hij')
  · rw [padZero, dite_eq_right hj]
    exact Nat.zero_le _

theorem jacobiTrudi_padZero (hd0 : d 0 = 1) {p : ℕ} (lam : Fin p → ℕ) :
    jacobiTrudi (extendZ d) (fun i => ((padZero lam i : ℕ) : ℤ))
      = jacobiTrudi (extendZ d) (fun i => ((lam i : ℕ) : ℤ)) := by
  rw [jacobiTrudi_castSucc (isCoeffSeq_extendZ hd0) _ (by simp)]
  congr 1
  funext i
  rw [padZero_castSucc]

/-- Every one-box-added shape has a nonnegative straight test: either it is a partition, and the
test is a minor of a totally nonnegative Toeplitz array, or it is not and the test vanishes. -/
theorem jacobiTrudi_boxAdd_nonneg (hTN : IsTN (toeplitzMat (extendZ d))) {q : ℕ}
    (lam : Fin q → ℕ) (hanti : Antitone lam) (a : Fin q) :
    0 ≤ jacobiTrudi (extendZ d) (boxAdd (fun i => ((lam i : ℕ) : ℤ)) a) := by
  classical
  have hshape : boxAdd (fun i => ((lam i : ℕ) : ℤ)) a
      = rowDrop (fun i => (((lam i + 1 : ℕ)) : ℤ)) ({a}ᶜ) := by
    funext i
    by_cases hi : i = a
    · rw [boxAdd, rowDrop, ite_eq_left hi,
        ite_eq_right (by simp [hi] : ¬ i ∈ ({a} : Finset (Fin q))ᶜ)]
      push_cast
      ring
    · rw [boxAdd, rowDrop, ite_eq_right hi,
        ite_eq_left (by simp [hi] : i ∈ ({a} : Finset (Fin q))ᶜ)]
      push_cast
      ring
  rw [hshape]
  refine jacobiTrudi_rowDrop_nonneg hTN (fun i => lam i + 1) ?_ ?_ _
  · intro x y hxy
    change lam y + 1 ≤ lam x + 1
    exact Nat.add_le_add_right (hanti hxy) 1
  · intro i
    show 1 ≤ lam i + 1
    omega

/-- **One-box monotonicity.**  If some shape obtained from `lam` by adding one box has a positive
straight test, so does `lam` -- because `𝒮_lam · d_1` is the sum of those tests and every term is
nonnegative. -/
theorem jacobiTrudi_pos_of_boxAdd_pos (hTN : IsTN (toeplitzMat (extendZ d))) (hd0 : d 0 = 1)
    {q : ℕ} (lam : Fin (q + 1) → ℕ) (hanti : Antitone lam) (hlast : lam (Fin.last q) = 0)
    {a₀ : Fin (q + 1)}
    (hpos : 0 < jacobiTrudi (extendZ d) (boxAdd (fun i => ((lam i : ℕ) : ℤ)) a₀)) :
    0 < jacobiTrudi (extendZ d) (fun i => ((lam i : ℕ) : ℤ)) := by
  have hnn : 0 ≤ jacobiTrudi (extendZ d) (fun i => ((lam i : ℕ) : ℤ)) :=
    jacobiTrudi_nonneg_of_isTN hTN lam hanti
  have hmul : 0 < jacobiTrudi (extendZ d) (fun i => ((lam i : ℕ) : ℤ)) * extendZ d 1 := by
    rw [jacobiTrudi_mul_coeff_one (isCoeffSeq_extendZ hd0) _ (by simp [hlast])]
    exact Finset.sum_pos' (fun a _ => jacobiTrudi_boxAdd_nonneg hTN lam hanti a)
      ⟨a₀, Finset.mem_univ _, hpos⟩
  refine lt_of_le_of_ne hnn fun h => ?_
  rw [← h, zero_mul] at hmul
  exact absurd hmul (lt_irrefl 0)

/-- **Monotonicity in the shape.**  A straight test inherits strict positivity from any partition
that contains it, by a chain of one-box steps. -/
theorem jacobiTrudi_pos_of_le (hTN : IsTN (toeplitzMat (extendZ d))) (hd0 : d 0 = 1) {q : ℕ}
    (lam : Fin (q + 1) → ℕ) (hlamA : Antitone lam) (hlast : lam (Fin.last q) = 0)
    (hpos : 0 < jacobiTrudi (extendZ d) (fun i => ((lam i : ℕ) : ℤ))) :
    ∀ (mm : ℕ) (nu : Fin (q + 1) → ℕ), Antitone nu → (∀ i, nu i ≤ lam i) →
      (∑ i, (lam i - nu i)) = mm →
      0 < jacobiTrudi (extendZ d) (fun i => ((nu i : ℕ) : ℤ)) := by
  classical
  intro mm
  induction mm with
  | zero =>
      intro nu _ hle hsum
      have hEq : nu = lam := by
        funext i
        have := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        have := hle i
        omega
      rw [hEq]
      exact hpos
  | succ mm ih =>
      intro nu hnuA hle hsum
      have hne : ∃ i, nu i < lam i := by
        by_contra hcon
        push Not at hcon
        have : ∑ i, (lam i - nu i) = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hcon i; have := hle i; omega
        omega
      obtain ⟨a, haS, hmin⟩ : ∃ a : Fin (q + 1), nu a < lam a ∧ ∀ j, j < a → nu j = lam j := by
        set S : Finset (Fin (q + 1)) := Finset.univ.filter (fun i => nu i < lam i) with hS
        have hSne : S.Nonempty := by
          obtain ⟨i, hi⟩ := hne
          exact ⟨i, by simp [hS, hi]⟩
        refine ⟨S.min' hSne, by simpa [hS] using S.min'_mem hSne, fun j hj => ?_⟩
        by_contra hne'
        have hjS : j ∈ S := by
          have := hle j
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        exact absurd (S.min'_le j hjS) (not_le.mpr hj)
      obtain ⟨mu, hmuDef⟩ :
          ∃ mu : Fin (q + 1) → ℕ, ∀ i, mu i = nu i + if i = a then 1 else 0 :=
        ⟨_, fun _ => rfl⟩
      have hmule : ∀ i, mu i ≤ lam i := fun i => by
        rw [hmuDef]
        by_cases hi : i = a
        · rw [ite_eq_left hi, hi]; omega
        · rw [ite_eq_right hi, add_zero]; exact hle i
      have hmuA : Antitone mu := by
        rw [Fin.antitone_iff_succ_le]
        intro i
        by_cases hi : a = i.succ
        · have hne2 : i.castSucc ≠ a := by rw [hi]; exact Fin.castSucc_lt_succ.ne
          have hcs : mu i.castSucc = nu i.castSucc := by
            rw [hmuDef, ite_eq_right hne2, add_zero]
          have hsc : mu i.succ = nu i.succ + 1 := by
            rw [hmuDef, ite_eq_left hi.symm]
          have h1 : nu i.castSucc = lam i.castSucc :=
            hmin _ (by rw [hi]; exact Fin.castSucc_lt_succ)
          have h2 : lam i.succ ≤ lam i.castSucc := hlamA Fin.castSucc_lt_succ.le
          have h3 : nu i.succ < lam i.succ := by rw [hi] at haS; exact haS
          omega
        · have hsc : mu i.succ = nu i.succ := by
            rw [hmuDef, ite_eq_right (Ne.symm hi), add_zero]
          have h1 : nu i.succ ≤ nu i.castSucc := hnuA Fin.castSucc_lt_succ.le
          have h2 : nu i.castSucc ≤ mu i.castSucc := by
            rw [hmuDef]; exact Nat.le_add_right _ _
          omega
      have hmusum : (∑ i, (lam i - mu i)) = mm := by
        have hpt : ∀ i ∈ Finset.univ.erase a, lam i - mu i = lam i - nu i := fun i hi => by
          rw [hmuDef, ite_eq_right (Finset.mem_erase.mp hi).1, add_zero]
        have hma : mu a = nu a + 1 := by rw [hmuDef, ite_eq_left rfl]
        have hA : lam a - mu a + 1 = lam a - nu a := by rw [hma]; omega
        have h1 := Finset.sum_erase_add Finset.univ (fun i => lam i - mu i) (Finset.mem_univ a)
        have h2 := Finset.sum_erase_add Finset.univ (fun i => lam i - nu i) (Finset.mem_univ a)
        rw [Finset.sum_congr rfl hpt] at h1
        omega
      have hmupos := ih mu hmuA hmule hmusum
      refine jacobiTrudi_pos_of_boxAdd_pos hTN hd0 nu hnuA
        (by have := hle (Fin.last q); omega) (a₀ := a) ?_
      have hcast : boxAdd (fun i => ((nu i : ℕ) : ℤ)) a = fun i => ((mu i : ℕ) : ℤ) := by
        funext i
        by_cases hi : i = a <;> simp [boxAdd, hmuDef, hi]
      rwa [hcast]

/-- **`SkewHook.ShapeMonotone`, proved.**  Every totally nonnegative normalized coefficient
sequence has it. -/
theorem shapeMonotone_of_isTN (hTN : IsTN (toeplitzMat (extendZ d))) (hd0 : d 0 = 1) :
    ShapeMonotone (extendZ d) := by
  intro p lam nu hlamA hnuA hle hpos
  rw [← jacobiTrudi_padZero hd0 nu]
  refine jacobiTrudi_pos_of_le hTN hd0 (padZero lam) (antitone_padZero hlamA) (by simp)
    (by rw [jacobiTrudi_padZero hd0 lam]; exact hpos)
    (∑ i, (padZero lam i - padZero nu i)) (padZero nu) (antitone_padZero hnuA) (fun i => ?_) rfl
  by_cases hi : (i : ℕ) < p
  · rw [padZero, dite_eq_left hi, padZero, dite_eq_left hi]
    exact hle _
  · rw [padZero, dite_eq_right hi, padZero, dite_eq_right hi]

end Monotone

/-! ## `thm:transfer`'s oscillation where rank `k+1` survives -/

section Oscillation

variable {d : ℕ → ℝ}

/-- Every staircase between the two rectangles has a positive straight test as soon as the top
rectangle `((k+1)^s)` does: the staircase is contained in it, and positivity runs downward. -/
theorem windowShape_pos_of_toeplitzMinor (hTN : IsTN (toeplitzMat (extendZ d))) (hd0 : d 0 = 1)
    {k s : ℕ} (hrect : 0 < toeplitzMinor (extendZ d) s ((k : ℤ) + 1)) (j : ℕ) :
    0 < jacobiTrudi (extendZ d) (windowShape s k j) := by
  have htop : 0 < jacobiTrudi (extendZ d) (fun _ : Fin s => (((k + 1 : ℕ)) : ℤ)) := by
    rw [show (fun _ : Fin s => (((k + 1 : ℕ)) : ℤ)) = fun _ : Fin s => ((k : ℤ) + 1) from by
      funext i; push_cast; ring, jacobiTrudi_const]
    exact hrect
  have h := shapeMonotone_of_isTN hTN hd0 s (fun _ => k + 1) (natWindowShape s k j)
    (fun _ _ _ => le_refl _) (antitone_natWindowShape s k j)
    (fun i => by simp only [natWindowShape]; split <;> omega) htop
  rwa [← windowShape_eq_natWindowShape] at h

/-- **`thm:transfer`, the oscillation claim, unconditional on the stratum where rank `k+1`
survives.**  No hook law, no supersymmetric Jacobi--Trudi, nothing quoted: on a strict rank-`k`
stratum whose window at shift `k+1` and size `s` is also nonsingular, the exterior transfer block
satisfies the Gantmacher--Krein criterion.

`Δ_{s,k+1} > 0` is the determinantal form of the paper's `k < R` on the branch where the
numerator carries the rank.  For a rational symbol with `a` numerator and `b` denominator factors
it says `k + 1 ≤ a` or `s ≤ b`, so what it leaves out is the single stratum `k = a < b`, where
`R = b` and the surviving-rank hypothesis is exactly saturated. -/
theorem oscillatoryCriterion_transferBlock_of_toeplitzMinor {k m s : ℕ} (hn : k + m = s + 1)
    (hm : m + k = s + 1) (hk : 1 ≤ k) (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hrect : 0 < toeplitzMinor (extendZ d) s ((k : ℤ) + 1)) :
    OscillatoryCriterion (transferBlock hn hm (symbolWindow d k (s + 1))) :=
  oscillatoryCriterion_transferBlock_of_windowShapes hn hm hk hTN hW hdet hc
    fun j _ => windowShape_pos_of_toeplitzMinor hTN hd0 hrect j

end Oscillation

end EdreiRecon
