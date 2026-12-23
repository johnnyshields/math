/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.ShapeMonotone
import EdreiRecon.SuperAlphabet
import Shields.Combinatorics.Young.LGVOddTableau

/-!
# The hook law on the rational class, and `thm:transfer`'s oscillation

`SkewHook` reduces the oscillation claim of `thm:transfer` to positivity of the `k + 2` straight
tests of the staircases `((k+1)^j, k^{s-j})`, `j ≤ k + 1`, and `ShapeMonotone` collapses that
family onto its largest member and closes the claim wherever the rectangle `((k+1)^s)` has a
positive test -- for a rational symbol, wherever `k + 1 ≤ a` or `s ≤ b`.  The stratum that leaves
out is `k = a < b` at sizes `s > b`, where the rectangle vanishes and only the hook law decides.

This module supplies the hook law and closes that stratum.  Nothing is quoted: the supersymmetric
skew Jacobi--Trudi identity is `Shields.skewJacobiTrudi`, proved in the shared library over the
Lindström--Gessel--Viennot chain, and `EdreiRecon.SuperAlphabet` identifies the rational symbol's
coefficients with the two-alphabet ones that identity is about.  What remains here is the shape
dictionary.

* **The shape.**  `shapeDiagram` is the Young diagram of an antitone `lam : Fin p → ℕ`, with
  `padShape` its row lengths read on all of `ℕ`.  `jacobiTrudi_eq_jacobiTrudiDet` matches the two
  encodings of a Jacobi--Trudi determinant entry for entry, exactly as `JacobiTrudiLGV` does on
  the even side: ours reads `d_{λ_i - i + j}` over `ℤ`, the shared one reads
  `jtCoeff d (λ_u + v) (μ_v + u)`, and at `μ = ⊥` the two truncations agree.
* **The hook law.**  `jacobiTrudi_pos_iff` is `𝒮_λ > 0 ⟺ λ_{b+1} ≤ a` for a rational symbol with
  `a` positive numerator and `b` positive denominator parameters -- the supersymmetric hook
  criterion `Shields.superSkewSchur_bot_pos_iff` read through that dictionary.
* **The staircases.**  `windowShape_pos` evaluates the criterion on `((k+1)^j, k^{s-j})`: row
  `b + 1` of that staircase is `k + 1` when `j > b` and `k` otherwise, so with `k ≤ a` the test is
  positive as soon as `j ≤ b`, or `k + 1 ≤ a`, or the staircase has at most `b` rows.
* **The appendix.**  The same dictionary settles two things `SchurBridge` had to assume.
  `skewJacobiTrudi_homog_eq_skewSchur` is `lem:app-skew-Schur`'s skew-Schur identification at
  **every** skew shape -- the appendix's alphabet `ρ_μ` is the two-alphabet one with no odd
  letters, where the branching sum collapses to the ordinary skew Schur polynomial -- and
  `jacobiTrudi_pos_of_colLen_le_of_super` is step (i) of `prop:app-no-finite` with the
  identification `SchurBridge` carries as `hJT` discharged.
* **The theorem.**  `oscillatoryCriterion_transferBlock_of_hook` is the oscillation criterion on
  every strict rank-`k` stratum with `k < R`, `R = max a b`.  That is the paper's own hypothesis,
  so the standing debt closes rather than moving: `k ≤ a` is what a surviving rank `k` means, and
  `k < R` is what `cor:atomic-compactification` and `prop:no-Markov` assume anyway.  The
  complementary case `s ≤ b` is covered too, so nothing in the scope is left out.

Sorry-free.
-/

namespace EdreiRecon

open Finset

/-! ## The Young diagram of a shape on `Fin p` -/

section Shape

variable {p : ℕ}

/-- The row lengths of a shape presented on `Fin p`, read on all of `ℕ`: zero past the last
row. -/
def padShape (lam : Fin p → ℕ) : ℕ → ℕ := fun i => if h : i < p then lam ⟨i, h⟩ else 0

theorem padShape_coe (lam : Fin p → ℕ) (i : Fin p) : padShape lam (i : ℕ) = lam i := by
  rw [padShape, dite_eq_left i.isLt]

theorem padShape_of_le {lam : Fin p → ℕ} {i : ℕ} (hi : p ≤ i) : padShape lam i = 0 := by
  rw [padShape, dite_eq_right (by omega)]

theorem antitone_padShape {lam : Fin p → ℕ} (h : Antitone lam) : Antitone (padShape lam) := by
  intro i j hij
  by_cases hj : j < p
  · rw [padShape, dite_eq_left hj, padShape, dite_eq_left (by omega)]
    exact h (show (⟨i, by omega⟩ : Fin p) ≤ ⟨j, hj⟩ from hij)
  · rw [padShape, dite_eq_right hj]
    exact Nat.zero_le _

/-- A row that carries a cell is one of the `p` rows. -/
theorem lt_of_lt_padShape {lam : Fin p → ℕ} {i j : ℕ} (h : j < padShape lam i) : i < p := by
  by_contra hp
  rw [padShape_of_le (lam := lam) (i := i) (by omega)] at h
  omega

theorem padShape_le_sup (lam : Fin p → ℕ) (i : ℕ) :
    padShape lam i ≤ (Finset.univ : Finset (Fin p)).sup lam := by
  rw [padShape]
  split
  · exact Finset.le_sup (Finset.mem_univ _)
  · exact Nat.zero_le _

/-- The Young diagram of an antitone shape on `Fin p`. -/
def shapeDiagram (lam : Fin p → ℕ) (h : Antitone lam) : YoungDiagram where
  cells := (Finset.range p ×ˢ Finset.range ((Finset.univ : Finset (Fin p)).sup lam)).filter
    fun c => c.2 < padShape lam c.1
  isLowerSet := by
    intro c c' hle hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_range] at hc ⊢
    obtain ⟨-, hlt⟩ := hc
    have h1 : c'.1 ≤ c.1 := hle.1
    have h2 : c'.2 ≤ c.2 := hle.2
    have hmono : padShape lam c.1 ≤ padShape lam c'.1 := antitone_padShape h h1
    have hcp : c.1 < p := lt_of_lt_padShape hlt
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    exact lt_of_lt_of_le (by omega) (padShape_le_sup lam c'.1)

theorem mem_shapeDiagram {lam : Fin p → ℕ} {h : Antitone lam} {c : ℕ × ℕ} :
    c ∈ shapeDiagram lam h ↔ c.2 < padShape lam c.1 := by
  rw [← YoungDiagram.mem_cells]
  simp only [shapeDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun hc => hc.2, fun hlt => ⟨⟨lt_of_lt_padShape hlt, ?_⟩, hlt⟩⟩
  exact lt_of_lt_of_le hlt (padShape_le_sup lam c.1)

theorem rowLen_shapeDiagram (lam : Fin p → ℕ) (h : Antitone lam) (i : ℕ) :
    (shapeDiagram lam h).rowLen i = padShape lam i := by
  have key : ∀ j, j < (shapeDiagram lam h).rowLen i ↔ j < padShape lam i := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    exact mem_shapeDiagram
  refine Nat.le_antisymm ?_ ?_
  · by_contra hlt
    exact absurd ((key (padShape lam i)).mp (by omega)) (lt_irrefl _)
  · by_contra hlt
    exact absurd ((key ((shapeDiagram lam h).rowLen i)).mpr (by omega)) (lt_irrefl _)

end Shape

/-! ## The two encodings of a Jacobi--Trudi entry -/

section Bridge

/-- The truncation `extendZ` performs on `ℤ` is the one `Shields.jtCoeff` performs on `ℕ`. -/
theorem extendZ_eq_jtCoeff {R : Type*} [CommRing R] (d : ℕ → R) (m u v : ℕ) :
    extendZ d ((m : ℤ) - (u : ℕ) + (v : ℕ)) = Shields.jtCoeff d (m + v) u := by
  rw [Shields.jtCoeff]
  by_cases hle : u ≤ m + v
  · rw [ite_eq_left hle, extendZ_of_nonneg _ (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hle, extendZ_of_neg _ (by omega)]

/-- The skew form of the same truncation. -/
theorem extendZ_eq_jtCoeff_skew {R : Type*} [CommRing R] (d : ℕ → R) (m n u v : ℕ) :
    extendZ d ((m : ℤ) - (n : ℕ) - (u : ℕ) + (v : ℕ)) = Shields.jtCoeff d (m + v) (n + u) := by
  rw [Shields.jtCoeff]
  by_cases hle : n + u ≤ m + v
  · rw [ite_eq_left hle, extendZ_of_nonneg _ (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hle, extendZ_of_neg _ (by omega)]

/-- Our straight test is the shared library's Jacobi--Trudi determinant at inner shape `⊥`. -/
theorem jacobiTrudi_eq_jacobiTrudiDet {R : Type*} [CommRing R] (d : ℕ → R) {p : ℕ}
    (lam : Fin p → ℕ) (h : Antitone lam) :
    jacobiTrudi (extendZ d) (fun i => (lam i : ℤ))
      = Shields.jacobiTrudiDet d (shapeDiagram lam h) ⊥ p := by
  rw [jacobiTrudi, Shields.jacobiTrudiDet]
  congr 1
  ext u v
  rw [Matrix.of_apply, Matrix.of_apply, Shields.rowLen_bot, zero_add, rowLen_shapeDiagram,
    padShape_coe, extendZ_eq_jtCoeff]

/-- One shape sits inside another when it does row by row. -/
theorem shapeDiagram_le {p : ℕ} {lam nu : Fin p → ℕ} (hlam : Antitone lam) (hnu : Antitone nu)
    (hle : ∀ i, nu i ≤ lam i) : shapeDiagram nu hnu ≤ shapeDiagram lam hlam := by
  refine Shields.le_iff_rowLen.mpr fun i => ?_
  rw [rowLen_shapeDiagram, rowLen_shapeDiagram]
  by_cases hi : i < p
  · rw [padShape, dite_eq_left hi, padShape, dite_eq_left hi]
    exact hle _
  · rw [padShape_of_le (lam := nu) (by omega)]
    exact Nat.zero_le _

/-- The skew test is the shared library's Jacobi--Trudi determinant at the inner shape. -/
theorem skewJacobiTrudi_eq_jacobiTrudiDet {R : Type*} [CommRing R] (d : ℕ → R) {p : ℕ}
    (lam nu : Fin p → ℕ) (hlam : Antitone lam) (hnu : Antitone nu) :
    skewJacobiTrudi (extendZ d) (fun i => (lam i : ℤ)) (fun j => (nu j : ℤ))
      = Shields.jacobiTrudiDet d (shapeDiagram lam hlam) (shapeDiagram nu hnu) p := by
  rw [skewJacobiTrudi, Shields.jacobiTrudiDet]
  congr 1
  ext u v
  rw [Matrix.of_apply, Matrix.of_apply, rowLen_shapeDiagram, rowLen_shapeDiagram, padShape_coe,
    padShape_coe, extendZ_eq_jtCoeff_skew]

end Bridge

/-! ## The two identifications -/

section Identify

variable {R : Type*} [CommRing R] {b a : ℕ} {β α d : ℕ → R}

/-- **The straight test of a rational Schoenberg--Edrei symbol is a supersymmetric Schur
function.**  `Shields.skewJacobiTrudi` proves the identity for the two-alphabet coefficients and
`EdreiRecon.SuperAlphabet` says those are the rational symbol's coefficients. -/
theorem jacobiTrudi_eq_superSkewSchur (hd : ∀ m, d m = Shields.superHom b a m β α) {p : ℕ}
    (lam : Fin p → ℕ) (h : Antitone lam) :
    jacobiTrudi (extendZ d) (fun i => (lam i : ℤ))
      = Shields.superSkewSchur (shapeDiagram lam h) ⊥ b a β α := by
  rw [jacobiTrudi_eq_jacobiTrudiDet]
  exact Shields.skewJacobiTrudi_of_eq hd (shapeDiagram lam h) ⊥ p bot_le
    fun i hi => by rw [rowLen_shapeDiagram, padShape_of_le hi]

/-- **`lem:app-skew-Schur`, the skew-Schur identification at a general skew shape**, for a
rational symbol.  The paper cites this to Macdonald; here it is `Shields.skewJacobiTrudi` read
through the shape dictionary. -/
theorem skewJacobiTrudi_eq_superSkewSchur (hd : ∀ m, d m = Shields.superHom b a m β α) {p : ℕ}
    (lam nu : Fin p → ℕ) (hlam : Antitone lam) (hnu : Antitone nu) (hle : ∀ i, nu i ≤ lam i) :
    skewJacobiTrudi (extendZ d) (fun i => (lam i : ℤ)) (fun j => (nu j : ℤ))
      = Shields.superSkewSchur (shapeDiagram lam hlam) (shapeDiagram nu hnu) b a β α := by
  rw [skewJacobiTrudi_eq_jacobiTrudiDet]
  exact Shields.skewJacobiTrudi_of_eq hd _ _ p (shapeDiagram_le hlam hnu hle)
    fun i hi => by rw [rowLen_shapeDiagram, padShape_of_le hi]

end Identify

/-! ## The hook law -/

section Hook

variable {b a : ℕ} {β α d : ℕ → ℝ}

/-- **The hook law on the rational class.**  For a symbol with `a` positive numerator and `b`
positive denominator parameters the straight test of a partition is positive exactly when the
partition fits inside the `(b, a)` hook: `λ_{b+1} ≤ a`, that is, all but the first `b` rows have
length at most `a`. -/
theorem jacobiTrudi_pos_iff (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hd : ∀ m, d m = Shields.superHom b a m β α) {p : ℕ} (lam : Fin p → ℕ) (h : Antitone lam) :
    0 < jacobiTrudi (extendZ d) (fun i => (lam i : ℤ)) ↔ padShape lam b ≤ a := by
  rw [jacobiTrudi_eq_superSkewSchur hd lam h, Shields.superSkewSchur_bot_pos_iff hβ hα,
    rowLen_shapeDiagram]

/-- The sufficient form: every row past the first `b` is short. -/
theorem jacobiTrudi_pos_of_hook (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hd : ∀ m, d m = Shields.superHom b a m β α) {p : ℕ} (lam : Fin p → ℕ) (h : Antitone lam)
    (hlam : ∀ i : Fin p, b ≤ (i : ℕ) → lam i ≤ a) :
    0 < jacobiTrudi (extendZ d) (fun i => (lam i : ℤ)) := by
  rw [jacobiTrudi_pos_iff hβ hα hd lam h, padShape]
  split
  · rename_i hb
    exact hlam ⟨b, hb⟩ (by simp)
  · exact Nat.zero_le _

end Hook

/-! ## The appendix's own alphabet -/

section Appendix

/-- The appendix's `d̂_n = h_n(ρ_μ)` is the coefficient sequence of the one-row Schur polynomial:
`homog` truncates on `ℤ` exactly as `extendZ` does. -/
theorem homog_eq_extendZ_completeHom {R : Type*} [CommRing R] (n : ℕ) (x : ℕ → R) :
    homog n x = extendZ (fun p => Shields.completeHom n p x) := by
  funext m
  rw [homog, extendZ]
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, ite_eq_right (by omega), Shields.completeHom, Shields.skewSchur_bot]
  · rw [ite_eq_right hm, ite_eq_left (by omega)]

/-- With no odd letters the two-alphabet coefficient is the complete homogeneous one. -/
theorem completeHom_eq_superHom {R : Type*} [CommRing R] (n : ℕ) (x α : ℕ → R) (m : ℕ) :
    Shields.completeHom n m x = Shields.superHom n 0 m x α :=
  (Shields.superHom_zero_odd n m x α).symm

/-- **`lem:app-skew-Schur` on the appendix's own alphabet.**  The skew Jacobi--Trudi determinant
in `ρ_μ` *is* the skew Schur polynomial `s_{λ/ν}(ρ_μ)`.  With no odd letters the two-alphabet
function collapses to the ordinary skew Schur one, so this is the even case of
`skewJacobiTrudi_eq_superSkewSchur` -- and it is what `lem:app-skew-Schur` asserts beyond the
index bookkeeping `SchurBridge` already proves. -/
theorem skewJacobiTrudi_homog_eq_skewSchur {R : Type*} [CommRing R] (n : ℕ) (x : ℕ → R) {p : ℕ}
    (lam nu : Fin p → ℕ) (hlam : Antitone lam) (hnu : Antitone nu) (hle : ∀ i, nu i ≤ lam i) :
    skewJacobiTrudi (homog n x) (fun i => (lam i : ℤ)) (fun j => (nu j : ℤ))
      = Shields.skewSchur (shapeDiagram lam hlam) (shapeDiagram nu hnu) n x := by
  rw [homog_eq_extendZ_completeHom,
    skewJacobiTrudi_eq_superSkewSchur (β := x) (α := x) (b := n) (a := 0)
      (fun m => completeHom_eq_superHom n x x m) lam nu hlam hnu hle,
    Shields.superSkewSchur_zero_odd x x (shapeDiagram_le hlam hnu hle)]

/-- **`prop:app-no-finite`, step (i), with the Jacobi--Trudi identification discharged.**
`SchurBridge.jacobiTrudi_pos_of_colLen_le` carries that identification as the hypothesis `hJT`;
at the reconstructed alphabet -- `M` positive even and `M` positive odd parameters -- it is now a
theorem, so a shape with at most `M` rows has a strictly positive test with nothing assumed. -/
theorem jacobiTrudi_pos_of_colLen_le_of_super {M p : ℕ} {β α d : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i)
    (hd : ∀ m, d m = Shields.superHom M M m β α) {μ : YoungDiagram} (hrows : μ.colLen 0 ≤ M) :
    0 < jacobiTrudi (extendZ d) (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ)) := by
  rw [jacobiTrudi_pos_iff hβ hα hd _ (fun i j hij => μ.rowLen_anti i j hij), padShape]
  split
  · rw [rowLen_eq_zero_of_colLen_le hrows]
    exact Nat.zero_le _
  · exact Nat.zero_le _

end Appendix

/-! ## The staircases, and the oscillation criterion -/

section Oscillation

variable {b a : ℕ} {β α d : ℕ → ℝ}

/-- **The staircase test on the rational class.**  Row `b + 1` of `((k+1)^j, k^{s-j})` has length
`k + 1` when `j > b` and `k` otherwise, so with a surviving rank `k ≤ a` the test is positive as
soon as one of three things holds: the `(k+1)`-run stops by row `b`, the rank has room to grow, or
the staircase has at most `b` rows. -/
theorem windowShape_pos (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hd : ∀ m, d m = Shields.superHom b a m β α) {s k j : ℕ} (hka : k ≤ a)
    (hscope : j ≤ b ∨ k + 1 ≤ a ∨ s ≤ b) :
    0 < jacobiTrudi (extendZ d) (windowShape s k j) := by
  rw [windowShape_eq_natWindowShape,
    jacobiTrudi_pos_iff hβ hα hd _ (antitone_natWindowShape s k j), padShape]
  split
  · rename_i hb
    rw [natWindowShape]
    have hval : ((⟨b, hb⟩ : Fin s) : ℕ) = b := rfl
    rw [hval]
    split <;> omega
  · exact Nat.zero_le _

/-- **`thm:transfer`, the oscillation claim, unconditional on every strict rank-`k` stratum with
`k < R`.**  For a rational symbol with `a` positive numerator and `b` positive denominator
parameters, `R = max a b`, the exterior transfer block satisfies the Gantmacher--Krein criterion.

`k ≤ a` is what a surviving rank `k` means, and `k < R` is the paper's own hypothesis wherever the
terminal analysis runs.  The stratum `ShapeMonotone` left open -- `k = a < b` at sizes `s > b`,
where the rectangle `((k+1)^s)` vanishes -- is inside `k < R`, and the complementary sizes
`s ≤ b` are covered as well, so nothing in the scope is left standing. -/
theorem oscillatoryCriterion_transferBlock_of_hook (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) (hd : ∀ m, d m = Shields.superHom b a m β α)
    {k m s : ℕ} (hn : k + m = s + 1) (hm : m + k = s + 1) (hk : 1 ≤ k)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hW : ∀ r, Shields.MinorsNonneg r (symbolWindow d k (s + 1)))
    (hdet : 0 < (symbolWindow d k (s + 1)).det)
    (hc : ((symbolWindow d k (s + 1)).submatrix (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hka : k ≤ a) (hscope : k + 1 ≤ max a b ∨ s ≤ b) :
    OscillatoryCriterion (transferBlock hn hm (symbolWindow d k (s + 1))) := by
  refine oscillatoryCriterion_transferBlock_of_windowShapes hn hm hk hTN hW hdet hc
    fun j hj => windowShape_pos hβ hα hd hka ?_
  rcases hscope with hR | hsb
  · rcases le_max_iff.mp hR with hRa | hRb
    · exact Or.inr (Or.inl hRa)
    · exact Or.inl (by omega)
  · exact Or.inr (Or.inr hsb)

end Oscillation

/-! ## The paper's own sequence -/

section Rational

variable {b a : ℕ} {β α : ℕ → ℝ}

/-- The rational symbol's Toeplitz matrix is totally nonnegative -- `PolyaFrequency`'s
Aissen--Schoenberg--Whitney half, read at parameters given as functions. -/
theorem isTN_toeplitzMat_superSeq (hβ : ∀ i, i < b → 0 ≤ β i) (hα : ∀ i, i < a → 0 ≤ α i) :
    IsTN (toeplitzMat (extendZ (superSeq β α b a))) := by
  rw [superSeq_eq_edreiSeq]
  refine isTN_toeplitzMat_edreiSeq ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hα i (List.mem_range.mp hi)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact hβ j (List.mem_range.mp hj)

/-- **The hook law, on the paper's own coefficient sequence.** -/
theorem jacobiTrudi_superSeq_pos_iff (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    {p : ℕ} (lam : Fin p → ℕ) (h : Antitone lam) :
    0 < jacobiTrudi (extendZ (superSeq β α b a)) (fun i => (lam i : ℤ)) ↔ padShape lam b ≤ a :=
  jacobiTrudi_pos_iff hβ hα (fun m => (superHom_eq_superSeq β α b a m).symm) lam h

/-- **`thm:transfer`, the oscillation claim on the rational class**, with the alphabet
identification and total nonnegativity both discharged: only the window's own nonsingularity
hypotheses remain, and those are what a strict rank-`k` stratum is. -/
theorem oscillatoryCriterion_transferBlock_superSeq (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) {k m s : ℕ} (hn : k + m = s + 1) (hm : m + k = s + 1)
    (hk : 1 ≤ k)
    (hW : ∀ r, Shields.MinorsNonneg r (symbolWindow (superSeq β α b a) k (s + 1)))
    (hdet : 0 < (symbolWindow (superSeq β α b a) k (s + 1)).det)
    (hc : ((symbolWindow (superSeq β α b a) k (s + 1)).submatrix
      (highIdx hm) (lowIdx hn)).det ≠ 0)
    (hka : k ≤ a) (hscope : k + 1 ≤ max a b ∨ s ≤ b) :
    OscillatoryCriterion (transferBlock hn hm (symbolWindow (superSeq β α b a) k (s + 1))) :=
  oscillatoryCriterion_transferBlock_of_hook hβ hα
    (fun m => (superHom_eq_superSeq β α b a m).symm) hn hm hk
    (isTN_toeplitzMat_superSeq (fun i hi => (hβ i hi).le) (fun i hi => (hα i hi).le))
    hW hdet hc hka hscope

end Rational

end EdreiRecon
