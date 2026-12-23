import EdreiRecon.Fekete
import EdreiRecon.FractionalCayley
import EdreiRecon.SchurBridge

/-!
# The hook hypothesis of `prop:app-no-finite`

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, Appendix A, step (i) of
`prop:app-no-finite`: at the integral point `a = M` the reconstructed germ is the
rational Schoenberg--Edrei product with `M` numerator and `M` denominator factors,
and every partition inside the `(M, M)` hook has `𝒮_λ(μ_M) > 0`.

`EdreiRecon.FractionalCayley.exists_noninteger_of_jacobiTrudi_pos` takes that
positivity as its hypothesis `hhook`, phrased on the Jacobi--Trudi determinant of
`cayleyHatOfZ`.  This module supplies it, reduced to a statement about rectangles
alone.

**The reduction.**  The paper's own route to step (i) is the supersymmetric
tableau criterion, which reaches the determinant only through Jacobi--Trudi.
`EdreiRecon.Fekete` gives a route that never leaves the determinants: positivity
of the rectangles forces positivity of every Jacobi--Trudi determinant.  That is
a choice of route rather than a necessity — `EdreiRecon.JacobiTrudiLGV.isJacobiTrudi`
discharges `EdreiRecon.SchurBridge.IsJacobiTrudi` outright — and it is the shorter
one, because the rectangles are what `EdreiRecon.CayleyEdrei` settles.  Its ungraded form is
unusable here, because a symbol
with `M` numerator and `M` denominator factors has `R_{r,k} = 0` once `r` and `k`
both exceed `M`.  `jacobiTrudi_pos_of_rectangles_upTo` is the graded form, and it
fits exactly: the rectangles with at most `M` rows are positive at *every*
offset, and those decide every partition of length at most `M`.

So `hhook` reduces to `RectanglesPosUpTo`, a two-parameter family of explicit
determinants in the sequence, with no symmetric functions anywhere.

**What is proved here and what is proved next door.**  `rectanglesPosUpTo_one`
discharges the hypothesis at `M = 1` from the recursion defining `cayleyHatOf`
alone, giving `hhook_one`.  Past one row the recursion says nothing about the sign
of a determinant, and `hhook_of_rectangles` takes the rectangles as an input;
`EdreiRecon.CayleyEdrei.rectanglesPosUpTo_cayleyHatOfZ` supplies them at every
`M ≥ 1`, by identifying the germ at `a = M` with a rational Schoenberg--Edrei
symbol and reading the hook law off it.
-/

namespace EdreiRecon

/-! ## Positivity of the reconstructed coefficients -/

/-- Every coefficient of the reparametrized Cayley germ is positive for `s ≥ 0`.
The recursion `(n+2) d̂_{n+2} = d̂_{n+1} + n s d̂_n` carries positivity forward: the
first term is positive by induction and the second is nonnegative. -/
theorem cayleyHatOf_pos {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 < cayleyHatOf s n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | (m + 2) =>
      have h1 : 0 < cayleyHatOf s (m + 1) := ih (m + 1) (by omega)
      have h0 : 0 < cayleyHatOf s m := ih m (by omega)
      have hrec := cayleyHatOf_rec s m
      have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hnum : 0 < cayleyHatOf s (m + 1) + (m : ℝ) * s * cayleyHatOf s m := by
        have : 0 ≤ (m : ℝ) * s * cayleyHatOf s m := by positivity
        linarith
      nlinarith [hrec]

theorem cayleyHatOfZ_pos {s : ℝ} (hs : 0 ≤ s) {j : ℤ} (hj : 0 ≤ j) :
    0 < cayleyHatOfZ s j := by
  rw [cayleyHatOfZ, ite_eq_left hj]
  exact cayleyHatOf_pos hs _

/-! ## The rectangle hypothesis -/

/-- The rectangles of `eq:app-Rrk` with at most `N` rows, positive at every
offset.  This is what step (i) of `prop:app-no-finite` reduces to.

It is sharp in `N`: the reconstructed sequence at `a = M` has `R_{r,k} = 0`
whenever `r` and `k` both exceed `M`, so `N = M` is the largest bound available,
and it is exactly the bound the hook needs. -/
def RectanglesPosUpTo (d : ℤ → ℝ) (N : ℕ) : Prop :=
  ∀ k i : ℕ, 1 ≤ k → k ≤ N → 1 ≤ i → 0 < toeplitzMinor d k (i : ℤ)

/-- **The rectangle hypothesis at one row, unconditionally.**  `R_{1,k} = d̂_k`,
and the reconstructed coefficients are positive for `s ≥ 0`. -/
theorem rectanglesPosUpTo_one {s : ℝ} (hs : 0 ≤ s) : RectanglesPosUpTo (cayleyHatOfZ s) 1 := by
  intro k i hk1 hkN hi
  have hk : k = 1 := by omega
  subst hk
  rw [toeplitzMinor_one]
  exact cayleyHatOfZ_pos hs (by positivity)

/-! ## The hypothesis `hhook` -/

/-- **Step (i) of `prop:app-no-finite`, reduced to the rectangles.**  With the
rectangles of at most `M` rows positive, every straight test of a partition of
length at most `M` is positive.  A partition inside the `(M, M)` hook whose
length is at most `M` is covered; the width plays no part. -/
theorem jacobiTrudi_cayleyHat_pos_of_rectangles {s : ℝ} {M : ℕ}
    (hrect : RectanglesPosUpTo (cayleyHatOfZ s) M)
    {n : ℕ} (hn : n ≤ M) (lam : Fin n → ℤ) (hlam : Antitone lam) (hpos : ∀ i, 0 ≤ lam i) :
    0 < jacobiTrudi (cayleyHatOfZ s) lam := by
  have hanti : Antitone fun i : Fin n => (lam i).toNat := by
    intro a b hab
    have h := hlam hab
    have ha := hpos a
    have hb := hpos b
    change (lam b).toNat ≤ (lam a).toNat
    omega
  have hmain := jacobiTrudi_pos_of_rectangles_upTo (isCoeffSeq_cayleyHatOfZ s) hrect hn
    (fun i => (lam i).toNat) hanti
  have hcast : (fun i : Fin n => (((lam i).toNat : ℕ) : ℤ)) = lam := by
    funext i
    exact Int.toNat_of_nonneg (hpos i)
  rwa [hcast] at hmain

/-- **`hhook` of `exists_noninteger_of_jacobiTrudi_pos`, from the rectangles.**
The family form: shapes indexed by `ι`, each a partition of length at most `M`,
each strictly positive at the integral point `a = M`. -/
theorem hhook_of_rectangles {ι : Type*} {r : ι → ℕ} (lam : ∀ i, Fin (r i) → ℤ) {M : ℕ}
    (hrect : RectanglesPosUpTo (cayleyHatOfZ (1 / (4 * (M : ℝ) ^ 2))) M)
    (hrows : ∀ i, r i ≤ M) (hanti : ∀ i, Antitone (lam i)) (hnonneg : ∀ i j, 0 ≤ lam i j) :
    ∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * (M : ℝ) ^ 2))) (lam i) :=
  fun i => jacobiTrudi_cayleyHat_pos_of_rectangles hrect (hrows i) (lam i) (hanti i) (hnonneg i)

/-- **`hhook` at `M = 1`, unconditionally.**  Every family of one-row shapes
satisfies the hypothesis of `exists_noninteger_of_jacobiTrudi_pos`, so the
proposition holds for it with no assumption left over. -/
theorem hhook_one {ι : Type*} {r : ι → ℕ} (lam : ∀ i, Fin (r i) → ℤ)
    (hrows : ∀ i, r i ≤ 1) (hanti : ∀ i, Antitone (lam i)) (hnonneg : ∀ i j, 0 ≤ lam i j) :
    ∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * ((1 : ℕ) : ℝ) ^ 2))) (lam i) :=
  hhook_of_rectangles lam (rectanglesPosUpTo_one (by norm_num)) hrows hanti hnonneg

/-- `prop:app-no-finite` in full at `M = 1`: a noninteger `a > 1` at which every
one-row test stays positive while the germ stops being rational. -/
theorem exists_noninteger_of_one_row {ι : Type*} [Finite ι] {r : ι → ℕ}
    (lam : ∀ i, Fin (r i) → ℤ) (hrows : ∀ i, r i ≤ 1) (hanti : ∀ i, Antitone (lam i))
    (hnonneg : ∀ i j, 0 ≤ lam i j) :
    ∃ a : ℝ, 1 < a ∧ (∀ n : ℤ, (n : ℝ) ≠ a) ∧
      (∀ i, 0 < jacobiTrudi (cayleyHatOfZ (1 / (4 * a ^ 2))) (lam i)) ∧
      ¬ IsRationalSeries (cayleySeries a) :=
  exists_noninteger_of_jacobiTrudi_pos lam (M := 1) le_rfl
    (hhook_one lam hrows hanti hnonneg)

end EdreiRecon
