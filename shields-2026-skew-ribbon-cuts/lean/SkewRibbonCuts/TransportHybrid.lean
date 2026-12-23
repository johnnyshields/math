/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.TransportMarked
import SkewRibbonCuts.Bridge
import SkewRibbonCuts.TransportLabels
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The label counts of Schur-equivalent ribbons

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the proof of `thm:positions`(iii)
(`sec:transport`), by a counting induction instead of the three-prefix exchange.

The variables of the polynomial ring `LabelRing` are the length variables `x_g` and the label variables
`y_ℓ`, `ℓ = (j, c)`.  A gap of length `g` starting at `s` has the hybrid weight
`x_g + y_{(g, r)}`, `r` the representative of the class of `s` in `H_{n-g}` (`wtH`); it is
constant on the components of the graphs `H_u` at the offsets `u`, `u + g ≤ n` (`wtH_const`), so
the weighted exchange and the weighted bridge apply (`ctxW_balanced`).  `Psi P Q n R` is the sum
over the coarsenings of `R` of the products of the hybrid weights of their gaps.  Its derivatives
are weighted contexts:

* by the label variable `y_{(j, c)}` the weighted contexts of `R` over the starts of label `(j, c)`
  at the total `n - j` (`pderiv_inr_Psi`);
* by the length variable `x_j` the weighted contexts over all starts (`pderiv_inl_Psi`).

`Claim P Q n d` says that the weighted contexts of `P` and `Q` agree on every union of components
of every `H_t`, modulo the polynomials of degree `> d` in the label variables.  Degree `0` is the
unlabeled bridge with `ctxPoly_univ_eq` (`claim_zero`).  From degree `d`, the coefficients of
`Psi` at the monomials of label degree `1, …, d + 1` agree (`Psi_coeff_pos`, through the
derivatives by the label variables), hence the weighted contexts over all starts agree modulo
degree `> d + 1` (`univ_step`, through the derivative by `x_j`), and `ctxW_balanced` gives degree
`d + 1` (`claim_succ`).  The coefficient of `Psi` at the label monomial of a multiset `Λ` is the
number of coarsenings with the label multiset `Λ` (`coeff_kill_Psi`), whence `labels_count`.
-/

namespace SkewRibbonCuts
namespace Hybrid

open SkewRibbonCoarsenings Finset MvPolynomial Marked Exchange

/-- The variables: `inl g` for a length `g`, `inr ℓ` for a label `ℓ`. -/
abbrev VarIdx : Type := ℕ ⊕ (ℕ × ℕ)

/-- The polynomial ring in the length and label variables. -/
abbrev LabelRing : Type := MvPolynomial VarIdx ℤ

/-- The degree in the label variables. -/
noncomputable def ydeg : (VarIdx →₀ ℕ) →+ ℕ :=
  Finsupp.weight (Sum.elim (fun _ => 0) (fun _ => 1))

lemma ydeg_mono {m m' : VarIdx →₀ ℕ} (h : m ≤ m') : ydeg m ≤ ydeg m' := by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 h
  rw [map_add]
  omega

lemma ydeg_single_inl (g : ℕ) (k : ℕ) : ydeg (Finsupp.single (Sum.inl g) k) = 0 := by
  simp [ydeg, Finsupp.weight_apply]

lemma ydeg_single_inr (ℓ : ℕ × ℕ) (k : ℕ) : ydeg (Finsupp.single (Sum.inr ℓ) k) = k := by
  simp [ydeg, Finsupp.weight_apply]

/-- The monomial ideal of the polynomials of degree `> d` in the label variables. -/
noncomputable def LabelIdeal (d : ℕ) : Ideal LabelRing :=
  Ideal.span ((fun m => monomial m (1 : ℤ)) '' {m | d < ydeg m})

lemma mem_Id {d : ℕ} {p : LabelRing} : p ∈ LabelIdeal d ↔ ∀ m, ydeg m ≤ d → p.coeff m = 0 := by
  unfold LabelIdeal
  rw [mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    by_contra hc
    obtain ⟨si, hsi, hle⟩ := h m (mem_support_iff.2 hc)
    have := ydeg_mono hle
    simp only [Set.mem_ofPred_eq] at hsi
    omega
  · intro h xi hxi
    refine ⟨xi, ?_, le_rfl⟩
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_lt] at hc
    exact (mem_support_iff.1 hxi) (h xi hc)

lemma mk_eq_iff {d : ℕ} {a b : LabelRing} :
    Ideal.Quotient.mk (LabelIdeal d) a = Ideal.Quotient.mk (LabelIdeal d) b ↔
      ∀ m, ydeg m ≤ d → a.coeff m = b.coeff m := by
  rw [Ideal.Quotient.eq, mem_Id]
  simp only [coeff_sub, sub_eq_zero]

/-! ### The weights -/

/-- The hybrid weight of a gap of length `g` starting at `s`: its length variable plus its label
variable. -/
noncomputable def wtH (P Q : Finset ℕ) (n : ℕ) : ℕ → ℕ → LabelRing :=
  fun g s => X (Sum.inl g) + X (Sum.inr (g, labelRep P Q n g s))

/-- The label of a start depends only on its component in `H_u`, `u + g ≤ n`. -/
lemma labelRep_eq_of_reach {P Q : Finset ℕ} {n g u s s' : ℕ} (hug : u + g ≤ n)
    (h : Reach (births P Q u) u s s') : labelRep P Q n g s = labelRep P Q n g s' := by
  have h1 : finest P Q (n - g) s s' :=
    reach_mono (births_mono (by omega : u ≤ n - g)) (by omega : u ≤ n - g) h
  unfold labelRep
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hb => reach_trans (reach_symm h1) hb, fun hb => reach_trans h1 hb⟩

lemma wtH_const {P Q : Finset ℕ} {n : ℕ} :
    ∀ g u s s', u + g ≤ n → Reach (births P Q u) u s s' → wtH P Q n g s = wtH P Q n g s' := by
  intro g u s s' hug h
  simp only [wtH, labelRep_eq_of_reach hug h]

/-- The set of starts of a gap of length `j` with label `(j, c)`. -/
noncomputable def Kcls (P Q : Finset ℕ) (n j c : ℕ) : Finset ℕ :=
  open Classical in (range (n - j + 1)).filter fun a => labelRep P Q n j a = c

lemma isClosed_Kcls (P Q : Finset ℕ) {n j : ℕ} (hj : j ≤ n) (c : ℕ) :
    IsClosed (births P Q (n - j)) (n - j) (Kcls P Q n j c) := by
  classical
  refine ⟨fun a ha => (mem_filter.1 ha).1, fun a ha b hb hr => ?_⟩
  have ha' := (mem_filter.1 ha).2
  refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
  rw [← labelRep_eq_of_reach (by omega : n - j + j ≤ n) hr]
  exact ha'

/-! ### Derivatives of products over the gaps -/

lemma deriv_prod {ι : Type*} [DecidableEq ι] (D : Derivation ℤ LabelRing LabelRing) (S : Finset ι)
    (f : ι → LabelRing) : D (∏ i ∈ S, f i) = ∑ i ∈ S, (∏ j ∈ S.erase i, f j) * D (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-! ### The occurrences as a sum over the starts -/

open Classical in
lemma sum_cons_regroup {R : Type*} [AddCommMonoid R] {n j : ℕ} {T : Finset ℕ} (hT : IsCutSet n T)
    (ψ : ℕ → Prop) [DecidablePred ψ] (F : ℕ × ℕ → R) :
    ∑ q ∈ cons (insert 0 (insert n T)), (if q.2 - q.1 = j ∧ ψ q.1 then F q else 0) =
      ∑ a ∈ range (n - j + 1), if IsGap n T a j ∧ ψ a then F (a, a + j) else 0 := by
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hEn : ∀ y ∈ insert 0 (insert n T), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · have := hTn y h; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => q.1) (fun a => (a, a + j)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, Marked.mem_cons] at hq ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hq
    have := hEn _ h2
    have hq2 : q.1 + j = q.2 := by omega
    refine ⟨mem_range.2 (by omega), (isGap_iff_isConsec hT _ _).2 ⟨by omega, h1, ?_, ?_⟩, h6⟩
    · rwa [hq2]
    · rwa [hq2]
  · intro a ha
    simp only [mem_filter, Marked.mem_cons] at ha ⊢
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hj, hb, hbj, hno⟩ := (isGap_iff_isConsec hT _ _).1 ha2
    exact ⟨⟨hb, hbj, by omega, hno⟩, by simp, ha3⟩
  · intro q hq
    simp only [mem_filter, Marked.mem_cons] at hq
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hq
    ext <;> simp <;> omega
  · intro a ha
    simp
  · intro q hq
    simp only [mem_filter, Marked.mem_cons] at hq
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hq
    congr 1
    ext <;> simp <;> omega

/-! ### The hybrid generating polynomial -/

/-- The sum over the coarsenings `T` of `R` of the product of the hybrid weights of their gaps. -/
noncomputable def Psi (P Q : Finset ℕ) (n : ℕ) (R : Finset ℕ) : LabelRing :=
  ∑ T ∈ R.powerset, wprod (wtH P Q n) (insert 0 (insert n T))

lemma deriv_Psi (P Q : Finset ℕ) (n : ℕ) (R : Finset ℕ) (D : Derivation ℤ LabelRing LabelRing) :
    D (Psi P Q n R) = ∑ T ∈ R.powerset, ∑ q ∈ cons (insert 0 (insert n T)),
      extW n (wtH P Q n) T q * D (wtH P Q n (q.2 - q.1) q.1) := by
  classical
  unfold Psi
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact deriv_prod D _ _

lemma pderiv_wtH_inl (P Q : Finset ℕ) (n g s j : ℕ) :
    pderiv (Sum.inl j) (wtH P Q n g s) = if g = j then 1 else 0 := by
  classical
  simp only [wtH, map_add, pderiv_X, Pi.single_apply]
  simp [eq_comm]

lemma pderiv_wtH_inr (P Q : Finset ℕ) (n g s j c : ℕ) :
    pderiv (Sum.inr (j, c)) (wtH P Q n g s) =
      if g = j ∧ labelRep P Q n g s = c then 1 else 0 := by
  classical
  simp only [wtH, map_add, pderiv_X, Pi.single_apply]
  by_cases h : g = j ∧ labelRep P Q n g s = c
  · obtain ⟨rfl, h2⟩ := h
    simp [h2]
  · simp only [h, ↓reduceIte]
    by_cases h1 : g = j
    · subst h1
      have : labelRep P Q n g s ≠ c := fun h2 => h ⟨rfl, h2⟩
      simp [this]
    · simp [h1]

open Classical in
/-- The occurrences of length `j` whose start satisfies `ψ`, over all coarsenings of `R`, are the
weighted marked coarsenings, over the starts satisfying `ψ`. -/
lemma sum_occ_eq_ctxW {n j : ℕ} {R : Finset ℕ} (hR : IsCutSet n R) (hj1 : 1 ≤ j) (hj : j ≤ n)
    (wt : ℕ → ℕ → LabelRing) (ψ : ℕ → Prop) [DecidablePred ψ] :
    ∑ T ∈ R.powerset, ∑ q ∈ cons (insert 0 (insert n T)),
        (if q.2 - q.1 = j ∧ ψ q.1 then extW n wt T q else 0) =
      ctxW n wt R (n - j) ((range (n - j + 1)).filter ψ) := by
  have h1 : ∀ T ∈ R.powerset, ∑ q ∈ cons (insert 0 (insert n T)),
        (if q.2 - q.1 = j ∧ ψ q.1 then extW n wt T q else 0) =
      ∑ a ∈ range (n - j + 1), if IsGap n T a j ∧ ψ a then extW n wt T (a, a + j) else 0 := by
    intro T hT
    exact sum_cons_regroup (fun x hx => hR (mem_powerset.1 hT hx)) ψ (fun q => extW n wt T q)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold ctxW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hat : a ≤ n - j := Nat.lt_succ_iff.1 (mem_range.1 ha)
  by_cases hψ : ψ a
  · simp only [hψ, and_true, ↓reduceIte]
    rw [← Finset.sum_filter, ← show markedW n wt R (n - j) a =
      pfxW wt R a * pfxW (wtR n wt) (revCuts n R) (n - j - a) by
        rw [markedW_eq hR wt (by omega) hat]
        simp only [pfxW]
        rw [gfw_eq_pfxSum, gfw_eq_pfxSum]
        rfl]
    unfold markedW
    refine Finset.sum_congr ?_ fun T _ => ?_
    · ext T
      simp only [mem_filter, mem_powerset]
      rw [show n - (n - j) = j by omega]
    · rw [show n - (n - j) = j by omega]
  · simp [hψ]

/-- The derivative of the hybrid generating polynomial by a label variable is the weighted context
over the starts of that label. -/
theorem pderiv_inr_Psi (P Q : Finset ℕ) {n : ℕ} {R : Finset ℕ} (hR : IsCutSet n R) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ n) (c : ℕ) :
    pderiv (Sum.inr (j, c)) (Psi P Q n R) = ctxW n (wtH P Q n) R (n - j) (Kcls P Q n j c) := by
  classical
  rw [deriv_Psi]
  have h1 : ∀ T ∈ R.powerset, ∑ q ∈ cons (insert 0 (insert n T)),
        extW n (wtH P Q n) T q * pderiv (Sum.inr (j, c)) (wtH P Q n (q.2 - q.1) q.1) =
      ∑ q ∈ cons (insert 0 (insert n T)), (if q.2 - q.1 = j ∧
        labelRep P Q n j q.1 = c then extW n (wtH P Q n) T q else 0) := by
    intro T _
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_wtH_inr]
    have e : (q.2 - q.1 = j ∧ labelRep P Q n (q.2 - q.1) q.1 = c) ↔
        (q.2 - q.1 = j ∧ labelRep P Q n j q.1 = c) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [h1] at h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [h1]⟩
    simp only [e]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, sum_occ_eq_ctxW hR hj1 hj (wtH P Q n)
    (fun a => labelRep P Q n j a = c)]
  rfl

/-- The derivative of the hybrid generating polynomial by a length variable is the weighted
context over all starts. -/
theorem pderiv_inl_Psi (P Q : Finset ℕ) {n : ℕ} {R : Finset ℕ} (hR : IsCutSet n R) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ n) :
    pderiv (Sum.inl j) (Psi P Q n R) = ctxW n (wtH P Q n) R (n - j) (range (n - j + 1)) := by
  classical
  rw [deriv_Psi]
  have h1 : ∀ T ∈ R.powerset, ∑ q ∈ cons (insert 0 (insert n T)),
        extW n (wtH P Q n) T q * pderiv (Sum.inl j) (wtH P Q n (q.2 - q.1) q.1) =
      ∑ q ∈ cons (insert 0 (insert n T)), (if q.2 - q.1 = j ∧ True then
        extW n (wtH P Q n) T q else 0) := by
    intro T _
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_wtH_inl]
    by_cases h : q.2 - q.1 = j
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl h1, sum_occ_eq_ctxW hR hj1 hj (wtH P Q n) (fun _ => True)]
  simp

/-! ### Ring homomorphisms and the quotients by `LabelIdeal d` -/

section Map
variable {R' S' : Type*} [CommSemiring R'] [CommSemiring S']

lemma map_gfw (φ : R' →+* S') (wt : ℕ → ℕ → R') (μ : ℕ → Prop) (o a : ℕ) :
    φ (gfw wt μ o a) = gfw (fun g s => φ (wt g s)) μ o a := by
  classical
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero => simp [gfw_zero]
    | succ n =>
      rw [gfw_succ, gfw_succ]
      by_cases h : μ (n + 1)
      · simp only [h, ↓reduceIte, map_sum, map_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [ih x (by simpa using hx)]
      · simp [h]

lemma map_ctxW (φ : R' →+* S') (n : ℕ) (wt : ℕ → ℕ → R') (P : Finset ℕ) (t : ℕ) (K : Finset ℕ) :
    φ (ctxW n wt P t K) = ctxW n (fun g s => φ (wt g s)) P t K := by
  unfold ctxW
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  simp only [pfxW, map_gfw]
  rfl

end Map

/-- The quotient ring by the polynomials of degree `> d` in the label variables. -/
abbrev LabelQuot (d : ℕ) : Type := LabelRing ⧸ LabelIdeal d

/-- The weights in the quotient ring. -/
noncomputable def wtd (d : ℕ) (P Q : Finset ℕ) (n : ℕ) : ℕ → ℕ → LabelQuot d :=
  fun g s => Ideal.Quotient.mk (LabelIdeal d) (wtH P Q n g s)

lemma ctxW_wtd (d : ℕ) (P Q : Finset ℕ) (n : ℕ) (R : Finset ℕ) (t : ℕ) (K : Finset ℕ) :
    ctxW n (wtd d P Q n) R t K = Ideal.Quotient.mk (LabelIdeal d) (ctxW n (wtH P Q n) R t K) :=
  (map_ctxW (Ideal.Quotient.mk (LabelIdeal d)) n (wtH P Q n) R t K).symm

lemma mk_Id_X_inr (ℓ : ℕ × ℕ) : Ideal.Quotient.mk (LabelIdeal 0) (X (Sum.inr ℓ) : LabelRing) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨Finsupp.single (Sum.inr ℓ) 1, ?_, by simp [X]⟩
  simp [ydeg_single_inr]

/-- The map of the polynomials in the lengths to the degree-zero quotient. -/
noncomputable def partMonoidHom : Multiplicative (Multiset ℕ) →* LabelQuot 0 where
  toFun M := ((Multiplicative.toAdd M).map
    (fun g => Ideal.Quotient.mk (LabelIdeal 0) (X (Sum.inl g) : LabelRing))).prod
  map_one' := by simp
  map_mul' a b := by simp [Multiset.map_add, Multiset.prod_add]

/-- The ring homomorphism from `Poly` sending the part of length `g` to the length variable. -/
noncomputable def partHom : Poly →+* LabelQuot 0 :=
  (AddMonoidAlgebra.lift ℕ (LabelQuot 0) (Multiset ℕ) partMonoidHom).toRingHom

lemma iota_part (g : ℕ) : partHom (part g) = Ideal.Quotient.mk (LabelIdeal 0) (X (Sum.inl g)) := by
  simp [partHom, part, AddMonoidAlgebra.lift_single]
  show ((Multiplicative.toAdd (Multiplicative.ofAdd ({g} : Multiset ℕ))).map
    (fun g => Ideal.Quotient.mk (LabelIdeal 0) (X (Sum.inl g) : LabelRing))).prod = _
  simp

lemma wtd_zero (P Q : Finset ℕ) (n g s : ℕ) :
    wtd 0 P Q n g s = partHom (part g) := by
  rw [iota_part]
  simp [wtd, wtH, mk_Id_X_inr]

/-- The weighted contexts in the degree-zero quotient are the images of the unweighted ones. -/
lemma ctxW_wtd_zero (P Q : Finset ℕ) (n : ℕ) (R : Finset ℕ) (t : ℕ) (K : Finset ℕ) :
    ctxW n (wtd 0 P Q n) R t K = partHom (ctxPoly n R t K) := by
  unfold ctxW ctxPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  have h1 : ∀ (S : Finset ℕ) (b : ℕ), pfxW (wtd 0 P Q n) S b = partHom (prefPoly S b) := by
    intro S b
    rw [Exchange.prefPoly_eq_gf, map_gfw]
    have : (fun g s => partHom (part g)) = wtd 0 P Q n := by
      funext g s; rw [wtd_zero]
    simp only [pfxW, this]
  have h2 : ∀ (S : Finset ℕ) (b : ℕ), pfxW (wtR n (wtd 0 P Q n)) S b = partHom (prefPoly S b) := by
    intro S b
    rw [Exchange.prefPoly_eq_gf, map_gfw]
    have : (fun g s => partHom (part g)) = wtR n (wtd 0 P Q n) := by
      funext g s; simp only [wtR, wtd_zero]
    simp only [pfxW, this]
  rw [h1, h2]

/-! ### The induction on the label degree -/

lemma exists_inr_of_ydeg_pos {m : VarIdx →₀ ℕ} (h : 0 < ydeg m) : ∃ ℓ, 0 < m (Sum.inr ℓ) := by
  by_contra hc
  push Not at hc
  have : ydeg m = 0 := by
    simp only [ydeg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with g | ℓ
    · simp
    · have := hc ℓ
      simp [Nat.le_zero.1 this]
  omega

/-- The derivative by a label variable of a length outside `1, …, n` vanishes. -/
lemma pderiv_inr_Psi_out (P Q : Finset ℕ) {n : ℕ} {R : Finset ℕ} (hR : IsCutSet n R) {j : ℕ}
    (hj : j = 0 ∨ n < j) (c : ℕ) : pderiv (Sum.inr (j, c)) (Psi P Q n R) = 0 := by
  classical
  rw [deriv_Psi]
  refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun q hq => ?_
  have hTc : IsCutSet n T := fun x hx => hR (mem_powerset.1 hT hx)
  have hEn : ∀ y ∈ insert 0 (insert n T), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · have := Finset.mem_Ioo.mp (hTc h); omega
  obtain ⟨h1, h2, h3, -⟩ := Marked.mem_cons.1 hq
  have := hEn _ h2
  rw [pderiv_wtH_inr]
  simp only [show ¬ (q.2 - q.1 = j ∧ labelRep P Q n (q.2 - q.1) q.1 = c) from fun h => by omega,
    ↓reduceIte, mul_zero]

section Induction

variable {P Q : Finset ℕ} {n : ℕ}

/-- The weighted contexts of `P` and `Q` agree in the quotient by the label degrees `> d`, on every
union of components of every `H_t`. -/
def Claim (P Q : Finset ℕ) (n d : ℕ) : Prop :=
  ∀ t < n, ∀ K, IsClosed (births P Q t) t K →
    Ideal.Quotient.mk (LabelIdeal d) (ctxW n (wtH P Q n) P t K) =
      Ideal.Quotient.mk (LabelIdeal d) (ctxW n (wtH P Q n) Q t K)

lemma coeff_pderiv_inr_eq (hP : IsCutSet n P) (hQ : IsCutSet n Q) {d : ℕ} (hC : Claim P Q n d)
    (ℓ : ℕ × ℕ) {m0 : VarIdx →₀ ℕ} (hm : ydeg m0 ≤ d) :
    (pderiv (Sum.inr ℓ) (Psi P Q n P)).coeff m0 = (pderiv (Sum.inr ℓ) (Psi P Q n Q)).coeff m0 := by
  obtain ⟨j, c⟩ := ℓ
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · rw [pderiv_inr_Psi P Q hP hj.1 hj.2, pderiv_inr_Psi P Q hQ hj.1 hj.2]
    exact mk_eq_iff.1 (hC (n - j) (by omega) _ (isClosed_Kcls P Q hj.2 c)) m0 hm
  · rw [pderiv_inr_Psi_out P Q hP (by omega) c, pderiv_inr_Psi_out P Q hQ (by omega) c]

/-- The hybrid generating polynomials agree at the monomials of label degrees `1, …, d + 1`. -/
lemma Psi_coeff_pos (hP : IsCutSet n P) (hQ : IsCutSet n Q) {d : ℕ} (hC : Claim P Q n d)
    {m : VarIdx →₀ ℕ} (h1 : 0 < ydeg m) (h2 : ydeg m ≤ d + 1) :
    (Psi P Q n P).coeff m = (Psi P Q n Q).coeff m := by
  obtain ⟨ℓ, hℓ⟩ := exists_inr_of_ydeg_pos h1
  set m0 : VarIdx →₀ ℕ := m - Finsupp.single (Sum.inr ℓ) 1 with hm0
  have hm : m = m0 + Finsupp.single (Sum.inr ℓ) 1 := by
    ext v
    by_cases hv : v = Sum.inr ℓ
    · subst hv; simp [hm0]; omega
    · simp [hm0, Ne.symm hv]
  have hy : ydeg m = ydeg m0 + 1 := by rw [hm, map_add, ydeg_single_inr]
  have := coeff_pderiv_inr_eq hP hQ hC ℓ (m0 := m0) (by omega)
  rw [coeff_pderiv, coeff_pderiv, ← hm] at this
  exact mul_right_cancel₀ (by omega : ((m0 (Sum.inr ℓ) : ℤ) + 1) ≠ 0) this

/-- The weighted contexts over all starts agree in the quotient by the label degrees `> d + 1`,
given the claim for degree `d` and the unlabeled contexts over all starts. -/
lemma univ_step (hP : IsCutSet n P) (hQ : IsCutSet n Q) {d : ℕ} (hC : Claim P Q n d)
    (h0 : ∀ m < n, Ideal.Quotient.mk (LabelIdeal 0) (ctxW n (wtH P Q n) P m (range (m + 1))) =
      Ideal.Quotient.mk (LabelIdeal 0) (ctxW n (wtH P Q n) Q m (range (m + 1)))) :
    ∀ m < n, Ideal.Quotient.mk (LabelIdeal (d + 1)) (ctxW n (wtH P Q n) P m (range (m + 1))) =
      Ideal.Quotient.mk (LabelIdeal (d + 1)) (ctxW n (wtH P Q n) Q m (range (m + 1))) := by
  intro m hm
  rw [mk_eq_iff]
  intro m0 hy
  have hj : n - m ≥ 1 := by omega
  have hj' : n - m ≤ n := by omega
  have e : n - (n - m) = m := by omega
  have hP' := pderiv_inl_Psi P Q hP hj hj'
  have hQ' := pderiv_inl_Psi P Q hQ hj hj'
  rw [e] at hP' hQ'
  rw [← hP', ← hQ']
  by_cases hz : ydeg m0 = 0
  · have := mk_eq_iff.1 (h0 m hm) m0 (by omega)
    rwa [← hP', ← hQ'] at this
  · rw [coeff_pderiv, coeff_pderiv]
    have hy' : ydeg (m0 + Finsupp.single (Sum.inl (n - m)) 1) = ydeg m0 := by
      rw [map_add, ydeg_single_inl]; simp
    rw [Psi_coeff_pos hP hQ hC (m := m0 + Finsupp.single (Sum.inl (n - m)) 1) (by omega)
      (by omega)]

end Induction

section Main

variable {P Q : Finset ℕ} {n : ℕ}

/-- The unlabeled contexts over all starts, as elements of the quotient by the label degrees
`> 0`. -/
lemma univ_zero (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) :
    ∀ m < n, Ideal.Quotient.mk (LabelIdeal 0) (ctxW n (wtH P Q n) P m (range (m + 1))) =
      Ideal.Quotient.mk (LabelIdeal 0) (ctxW n (wtH P Q n) Q m (range (m + 1))) := by
  intro m hm
  rw [← ctxW_wtd, ← ctxW_wtd, ctxW_wtd_zero, ctxW_wtd_zero, ctxPoly_univ_eq hP hQ hG hm]

lemma claim_zero (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) :
    Claim P Q n 0 := by
  intro t ht K hK
  have h := ctxW_balanced (n := n) (P := P) (Q := Q) (wtd 0 P Q n)
    (fun g u s s' hug hr => congrArg (Ideal.Quotient.mk (LabelIdeal 0)) (wtH_const g u s s' hug hr))
    (fun m hm => by rw [ctxW_wtd, ctxW_wtd]; exact univ_zero hP hQ hG m hm) t ht K hK
  rwa [ctxW_wtd, ctxW_wtd] at h

lemma claim_succ (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) {d : ℕ}
    (hC : Claim P Q n d) : Claim P Q n (d + 1) := by
  intro t ht K hK
  have h := ctxW_balanced (n := n) (P := P) (Q := Q) (wtd (d + 1) P Q n)
    (fun g u s s' hug hr => congrArg (Ideal.Quotient.mk (LabelIdeal (d + 1))) (wtH_const g u s s' hug hr))
    (fun m hm => by
      rw [ctxW_wtd, ctxW_wtd]
      exact univ_step hP hQ hC (univ_zero hP hQ hG) m hm) t ht K hK
  rwa [ctxW_wtd, ctxW_wtd] at h

theorem claim_all (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) :
    ∀ d, Claim P Q n d := by
  intro d
  induction d with
  | zero => exact claim_zero hP hQ hG
  | succ d ih => exact claim_succ hP hQ hG ih

end Main

/-! ### The label counts -/

section Final

variable {P Q : Finset ℕ} {n : ℕ}

/-- The map from an occurrence `(a, j)` to the pair of consecutive endpoints `(a, a + j)`. -/
def occEmb : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun o => (o.1, o.1 + o.2), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)⟩

@[simp] lemma occEmb_apply (o : ℕ × ℕ) : occEmb o = (o.1, o.1 + o.2) := rfl

open Classical in
/-- The consecutive pairs of the endpoints of a coarsening are its gap occurrences. -/
lemma cons_eq_map_occs {T : Finset ℕ} (hT : IsCutSet n T) :
    Marked.cons (insert 0 (insert n T)) = (occs n T).map occEmb := by
  ext q
  rw [Finset.mem_map]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := Marked.mem_cons.1 h
    have e : q.1 + (q.2 - q.1) = q.2 := by omega
    refine ⟨(q.1, q.2 - q.1), (mem_occs hT).2 ((isGap_iff_isConsec hT _ _).2
      ⟨by omega, h1, by rw [e]; exact h2, ?_⟩), ?_⟩
    · rw [e]; exact h4
    · ext <;> simp <;> omega
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨hj, hb, hbj, hno⟩ := (isGap_iff_isConsec hT _ _).1 ((mem_occs hT).1 ho)
    exact Marked.mem_cons.2 ⟨hb, hbj, by simp only [occEmb_apply]; omega, hno⟩

lemma labels_eq_cons (P Q : Finset ℕ) {T : Finset ℕ} (hT : IsCutSet n T) :
    labels P Q n T = (Marked.cons (insert 0 (insert n T))).val.map
      (fun q => (q.2 - q.1, labelRep P Q n (q.2 - q.1) q.1)) := by
  rw [cons_eq_map_occs hT, Finset.map_val, Multiset.map_map]
  unfold labels
  refine Multiset.map_congr rfl fun o _ => ?_
  simp

lemma cons_nonempty (hn : 0 < n) {T : Finset ℕ} :
    (Marked.cons (insert 0 (insert n T))).Nonempty := by
  classical
  set E := insert 0 (insert n T) with hE
  have hne : (E.filter (0 < ·)).Nonempty := ⟨n, mem_filter.2 ⟨by simp [hE], hn⟩⟩
  refine ⟨(0, (E.filter (0 < ·)).min' hne), Marked.mem_cons.2 ⟨by simp [hE], ?_, ?_, ?_⟩⟩
  · exact (mem_filter.1 (min'_mem _ hne)).1
  · exact (mem_filter.1 (min'_mem _ hne)).2
  · intro y hy ⟨h1, h2⟩
    exact absurd (min'_le _ y (mem_filter.2 ⟨hy, h1⟩)) (by simp only; omega)

lemma labels_ne_zero (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) :
    labels P Q n T ≠ 0 := by
  rw [labels_eq_cons P Q hT]
  intro h
  obtain ⟨q, hq⟩ := cons_nonempty (n := n) hn (T := T)
  have := Multiset.eq_zero_iff_forall_notMem.1 h
  exact this _ (Multiset.mem_map_of_mem _ hq)

lemma kill_wtH (P Q : Finset ℕ) (n g s : ℕ) :
    killCompl (R := ℤ) (Sum.inr_injective (α := ℕ) (β := ℕ × ℕ)) (wtH P Q n g s) =
      X (g, labelRep P Q n g s) := by
  simp [wtH, killCompl]

lemma prod_X_toFinsupp (M : Multiset (ℕ × ℕ)) :
    (M.map (fun ℓ => (X ℓ : MvPolynomial (ℕ × ℕ) ℤ))).prod =
      monomial (Multiset.toFinsupp M) 1 := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul_monomial, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    simp

lemma kill_Psi (P Q : Finset ℕ) {R : Finset ℕ} (hR : IsCutSet n R) :
    killCompl (R := ℤ) (Sum.inr_injective (α := ℕ) (β := ℕ × ℕ)) (Psi P Q n R) =
      ∑ T ∈ R.powerset, monomial (Multiset.toFinsupp (labels P Q n T)) (1 : ℤ) := by
  unfold Psi
  rw [map_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTc : IsCutSet n T := fun x hx => hR (mem_powerset.1 hT hx)
  unfold wprod
  rw [map_prod]
  simp only [kill_wtH]
  rw [labels_eq_cons P Q hTc, ← prod_X_toFinsupp, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]
  rfl

open Classical in
lemma coeff_kill_Psi (P Q : Finset ℕ) {R : Finset ℕ} (hR : IsCutSet n R) (Λ : Multiset (ℕ × ℕ)) :
    (Psi P Q n R).coeff (Finsupp.mapDomain Sum.inr (Multiset.toFinsupp Λ)) =
      ((R.powerset.filter fun T => labels P Q n T = Λ).card : ℤ) := by
  rw [← coeff_killCompl (hf := Sum.inr_injective (α := ℕ) (β := ℕ × ℕ)), kill_Psi P Q hR,
    coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : labels P Q n T = Λ
  · simp [h]
  · have : Multiset.toFinsupp (labels P Q n T) ≠ Multiset.toFinsupp Λ := fun h' =>
      h (Multiset.toFinsupp.injective h')
    simp [h, this]

lemma ydeg_mapDomain_toFinsupp (Λ : Multiset (ℕ × ℕ)) :
    ydeg (Finsupp.mapDomain Sum.inr (Multiset.toFinsupp Λ)) = Multiset.card Λ := by
  induction Λ using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, ydeg_single_inr, ih]
    simp [add_comm]

/-- The number of coarsenings of `P` with a given multiset of labels. -/
theorem labels_count (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) (hn : 0 < n)
    (Λ : Multiset (ℕ × ℕ)) :
    (P.powerset.filter fun T => labels P Q n T = Λ).card =
      (Q.powerset.filter fun T => labels P Q n T = Λ).card := by
  classical
  by_cases h0 : Λ = 0
  · subst h0
    have e : ∀ R : Finset ℕ, IsCutSet n R →
        (R.powerset.filter fun T => labels P Q n T = 0) = ∅ := by
      intro R hR
      rw [Finset.filter_eq_empty_iff]
      intro T hT
      exact labels_ne_zero hn (fun x hx => hR (mem_powerset.1 hT hx))
    rw [e P hP, e Q hQ]
  · have hpos : 0 < ydeg (Finsupp.mapDomain Sum.inr (Multiset.toFinsupp Λ)) := by
      rw [ydeg_mapDomain_toFinsupp]
      exact Multiset.card_pos.2 h0
    have := Psi_coeff_pos hP hQ (claim_all hP hQ hG (Multiset.card Λ - 1))
      (m := Finsupp.mapDomain Sum.inr (Multiset.toFinsupp Λ)) hpos
      (by rw [ydeg_mapDomain_toFinsupp]; omega)
    rw [coeff_kill_Psi P Q hP, coeff_kill_Psi P Q hQ] at this
    exact_mod_cast this

end Final

end Hybrid
end SkewRibbonCuts
