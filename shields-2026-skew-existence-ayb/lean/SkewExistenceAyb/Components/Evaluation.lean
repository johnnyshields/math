/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.CellSchurTableau
import SkewGluing.DualEvaluation
import SkewExistenceAyb.Components.Tableaux

/-!
# The tableau expansion of a skew Schur function

For a skew diagram `D` the value of `s_D = cellSchur D` at `N` independent variables is the
generating polynomial of the semistandard tableaux of shape `D`; hence two skew diagrams have
the same skew Schur function exactly when they have the same numbers of semistandard tableaux of
every content, and, at equal area, exactly when they have the same exact descent-set counts
(`thm:specht-descents`, `eq:descent-content`).
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial

variable {D E : Diagram} {N : ℕ}

/-- The generating polynomial of the semistandard tableaux of shape `D` in `N` variables. -/
noncomputable def genPoly (D : Diagram) (N : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∑ U : SSYT D N, ∏ x : D, X (U.1 x)

/-- The exponent of the monomial of content `γ`. -/
noncomputable def expOf (γ : Fin N → ℕ) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm γ

theorem prod_X_eq_monomial (U : D → Fin N) :
    ∏ x : D, (X (U x) : MvPolynomial (Fin N) ℚ) = monomial (expOf (content U)) 1 := by
  rw [← prod_fiberwise univ U fun x => (X (U x) : MvPolynomial (Fin N) ℚ), monomial_eq, C_1,
    one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl (g := fun _ => X i) fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
  rfl

/-- The coefficient of the monomial of content `γ` is `K_{D,γ}`. -/
theorem coeff_genPoly (γ : Fin N → ℕ) : (genPoly D N).coeff (expOf γ) = kostka D γ := by
  classical
  have h : ∀ U : D → Fin N, (expOf (content U) = expOf γ) = (∀ i, content U i = γ i) := by
    intro U
    refine propext ?_
    rw [expOf, expOf, Equiv.apply_eq_iff_eq, funext_iff]
  simp only [genPoly, prod_X_eq_monomial, coeff_sum, coeff_monomial, h]
  rw [sum_boole, kostka, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem genPoly_eq_iff : genPoly D N = genPoly E N ↔ ∀ γ : Fin N → ℕ, kostka D γ = kostka E γ := by
  constructor
  · intro h γ
    have := congrArg (fun p => p.coeff (expOf γ)) h
    rw [coeff_genPoly, coeff_genPoly] at this
    exact_mod_cast this
  · intro h
    ext d
    have : d = expOf (Finsupp.equivFunOnFinite d) := by simp [expOf]
    rw [this, coeff_genPoly, coeff_genPoly, h]

/-! ### Translation -/

/-- The cells of a translate. -/
def translateCells (v : ℤ × ℤ) (D : Diagram) : D ≃ translate v D where
  toFun x := ⟨x.1 + v, mem_translate.2 (by rw [add_sub_cancel_right]; exact x.2)⟩
  invFun y := ⟨y.1 - v, mem_translate.1 y.2⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

theorem isSemistandard_translate (v : ℤ × ℤ) (T : translate v D → ℕ) :
    IsSemistandard D (T ∘ translateCells v D) ↔ IsSemistandard (translate v D) T := by
  constructor
  · intro h x y h1 h2
    obtain ⟨x', rfl⟩ := (translateCells v D).surjective x
    obtain ⟨y', rfl⟩ := (translateCells v D).surjective y
    simp only [translateCells, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    have := h x' y' (by omega) (by omega)
    exact ⟨this.1, fun a b => this.2 (by omega) (by omega)⟩
  · intro h x y h1 h2
    have := h (translateCells v D x) (translateCells v D y)
      (by simp only [translateCells, Equiv.coe_fn_mk, Prod.fst_add]; omega)
      (by simp only [translateCells, Equiv.coe_fn_mk, Prod.snd_add]; omega)
    refine ⟨this.1, fun a b => this.2 ?_ ?_⟩
    · simp only [translateCells, Equiv.coe_fn_mk, Prod.snd_add]; omega
    · simp only [translateCells, Equiv.coe_fn_mk, Prod.fst_add]; omega

theorem genPoly_translate (v : ℤ × ℤ) : genPoly (translate v D) N = genPoly D N := by
  refine Fintype.sum_equiv
    (Equiv.subtypeEquiv ((translateCells v D).arrowCongr (Equiv.refl (Fin N))).symm
      fun U => ?_) _ _ fun U => ?_
  · exact (isSemistandard_translate v fun x => (U x : ℕ)).symm
  · exact (Fintype.prod_equiv (translateCells v D) _ _ fun x => rfl).symm

/-! ### Shapes `λ / μ` -/

section Pair

variable (lam mu : YoungDiagram)

theorem mem_skewDiagram_of {c : ℕ × ℕ} (h : c ∈ Shields.skewCells lam mu) :
    (((c.1 : ℤ), (c.2 : ℤ)) : ℤ × ℤ) ∈ skewDiagram lam mu :=
  mem_image.2 ⟨c, h, rfl⟩

theorem of_mem_skewDiagram {x : ℤ × ℤ} (h : x ∈ skewDiagram lam mu) :
    (x.1.toNat, x.2.toNat) ∈ Shields.skewCells lam mu ∧
      (((x.1.toNat : ℤ), (x.2.toNat : ℤ)) : ℤ × ℤ) = x := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 h
  exact ⟨by simpa using hc, by simp⟩

/-- The filling of the cell diagram read off a skew tableau. -/
def fillOfTableau (T : Shields.BoundedSkewSSYT lam mu N) (x : skewDiagram lam mu) : Fin N :=
  ⟨T x.1.1.toNat x.1.2.toNat, T.lt_of_mem_cells (of_mem_skewDiagram lam mu x.2).1⟩

theorem fillOfTableau_semistandard (T : Shields.BoundedSkewSSYT lam mu N) :
    IsSemistandard (skewDiagram lam mu) fun x => (fillOfTableau lam mu T x : ℕ) := by
  intro x y h1 h2
  obtain ⟨hx, -⟩ := of_mem_skewDiagram lam mu x.2
  obtain ⟨hy, -⟩ := of_mem_skewDiagram lam mu y.2
  rw [Shields.mem_skewCells] at hx hy
  change T x.1.1.toNat x.1.2.toNat ≤ T y.1.1.toNat y.1.2.toNat ∧
    (_ → _ → T x.1.1.toNat x.1.2.toNat < T y.1.1.toNat y.1.2.toNat)
  have hxnn := (of_mem_skewDiagram lam mu x.2).2
  have hynn := (of_mem_skewDiagram lam mu y.2).2
  have hx1 : (x.1.1.toNat : ℤ) = x.1.1 := congrArg Prod.fst hxnn
  have hy1 : (y.1.1.toNat : ℤ) = y.1.1 := congrArg Prod.fst hynn
  have h1' : x.1.1.toNat ≤ y.1.1.toNat := by omega
  have h2' : x.1.2.toNat ≤ y.1.2.toNat := by omega
  have hcl : (x.1.1.toNat, y.1.2.toNat) ∈ lam :=
    lam.up_left_mem h1' le_rfl hy.1
  have hcm : (x.1.1.toNat, y.1.2.toNat) ∉ mu := fun h =>
    hx.2 (mu.up_left_mem le_rfl h2' h)
  have hrow : T x.1.1.toNat x.1.2.toNat ≤ T x.1.1.toNat y.1.2.toNat := by
    rcases h2'.lt_or_eq with h | h
    · exact T.1.row_weak h hcl hx.2
    · rw [h]
  have hcol : x.1.1.toNat < y.1.1.toNat →
      T x.1.1.toNat y.1.2.toNat < T y.1.1.toNat y.1.2.toNat := fun h =>
    T.1.col_strict h hy.1 hcm
  constructor
  · rcases h1'.lt_or_eq with h | h
    · exact hrow.trans (hcol h).le
    · rw [← h]; exact hrow
  · intro hc hr
    have e : x.1.2.toNat = y.1.2.toNat := by rw [hc]
    rw [e]
    exact hcol (by omega)

/-- The skew tableau of a semistandard filling of the cell diagram. -/
def tableauOfFill (U : SSYT (skewDiagram lam mu) N) : Shields.BoundedSkewSSYT lam mu N :=
  have val : ∀ i j : ℕ, ∀ h : (i, j) ∈ Shields.skewCells lam mu,
      (if h' : (((i : ℤ), (j : ℤ)) : ℤ × ℤ) ∈ skewDiagram lam mu
        then (U.1 ⟨_, h'⟩ : ℕ) else 0) = U.1 ⟨_, mem_skewDiagram_of lam mu h⟩ := fun i j h => by
    rw [dite_eq_left (mem_skewDiagram_of lam mu h)]
  ⟨{ entry := fun i j =>
      if h : (((i : ℤ), (j : ℤ)) : ℤ × ℤ) ∈ skewDiagram lam mu then (U.1 ⟨_, h⟩ : ℕ) else 0
     row_weak' := by
       intro i j₁ j₂ hj hlam hmu
       have c₁ : (i, j₁) ∈ Shields.skewCells lam mu :=
         Shields.mem_skewCells.2 ⟨lam.up_left_mem le_rfl hj.le hlam, hmu⟩
       have c₂ : (i, j₂) ∈ Shields.skewCells lam mu :=
         Shields.mem_skewCells.2 ⟨hlam, fun h => hmu (mu.up_left_mem le_rfl hj.le h)⟩
       rw [val _ _ c₁, val _ _ c₂]
       exact (U.2 ⟨_, mem_skewDiagram_of lam mu c₁⟩ ⟨_, mem_skewDiagram_of lam mu c₂⟩ le_rfl
         (Int.ofNat_le.2 hj.le)).1
     col_strict' := by
       intro i₁ i₂ j hi hlam hmu
       have c₁ : (i₁, j) ∈ Shields.skewCells lam mu :=
         Shields.mem_skewCells.2 ⟨lam.up_left_mem hi.le le_rfl hlam, hmu⟩
       have c₂ : (i₂, j) ∈ Shields.skewCells lam mu :=
         Shields.mem_skewCells.2 ⟨hlam, fun h => hmu (mu.up_left_mem hi.le le_rfl h)⟩
       rw [val _ _ c₁, val _ _ c₂]
       exact (U.2 ⟨_, mem_skewDiagram_of lam mu c₁⟩ ⟨_, mem_skewDiagram_of lam mu c₂⟩
         (Int.ofNat_le.2 hi.le) le_rfl).2 rfl (Int.ofNat_lt.2 hi)
     zeros' := by
       intro i j h
       refine dite_eq_right fun h' => h ?_
       simpa using (of_mem_skewDiagram lam mu h').1 },
    fun i j h => by
      change (if h' : _ then _ else 0) < N
      rw [val i j h]
      exact Fin.isLt _⟩

/-- Skew tableaux of shape `λ / μ` are the semistandard fillings of its cell diagram. -/
def tableauEquivSSYT : Shields.BoundedSkewSSYT lam mu N ≃ SSYT (skewDiagram lam mu) N where
  toFun T := ⟨fillOfTableau lam mu T, fillOfTableau_semistandard lam mu T⟩
  invFun := tableauOfFill lam mu
  left_inv T := by
    refine Shields.BoundedSkewSSYT.ext fun i j => ?_
    change (if h : (((i : ℤ), (j : ℤ)) : ℤ × ℤ) ∈ skewDiagram lam mu
      then (fillOfTableau lam mu T ⟨_, h⟩ : ℕ) else 0) = T i j
    split_ifs with h
    · simp [fillOfTableau]
    · refine (T.zeros fun hc => h (mem_skewDiagram_of lam mu hc)).symm
  right_inv U := by
    refine Subtype.ext (funext fun x => Fin.ext ?_)
    have h := (of_mem_skewDiagram lam mu x.2).2
    change (if h : _ then _ else 0) = (U.1 x : ℕ)
    rw [dite_eq_left (h ▸ x.2 : _ ∈ skewDiagram lam mu)]
    exact congrArg (fun y => (U.1 y : ℕ)) (Subtype.ext h)

theorem skewSchur_varAlphabet_eq_genPoly :
    Shields.skewSchur lam mu N (varAlphabet N) = genPoly (skewDiagram lam mu) N := by
  refine Fintype.sum_equiv (tableauEquivSSYT lam mu) _ _ fun T => ?_
  refine prod_bij (fun c hc => ⟨_, mem_skewDiagram_of lam mu hc⟩) (fun _ _ => mem_univ _)
    (fun a _ b _ h => ?_) (fun x _ => ?_) fun c _ => ?_
  · simpa [Prod.ext_iff] using h
  · obtain ⟨h1, h2⟩ := of_mem_skewDiagram lam mu x.2
    exact ⟨_, h1, Subtype.ext h2⟩
  · exact varAlphabet_val (fillOfTableau lam mu T ⟨_, mem_skewDiagram_of lam mu ‹_›⟩)

end Pair

/-! ### The expansion -/

theorem exists_translate_nonneg (D : Diagram) :
    ∃ v : ℤ × ℤ, ∀ x ∈ translate v D, 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  set M : ℤ := ∑ x ∈ D, (|x.1| + |x.2|) with hM
  refine ⟨(M, M), fun x hx => ?_⟩
  rw [mem_translate] at hx
  have h := single_le_sum (s := D) (f := fun x : ℤ × ℤ => |x.1| + |x.2|)
    (fun _ _ => by positivity) hx
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  rw [← hM] at h
  have h1 := neg_abs_le (x.1 - M)
  have h2 := neg_abs_le (x.2 - M)
  have h3 := abs_nonneg (x.1 - M)
  have h4 := abs_nonneg (x.2 - M)
  omega

/-- **The tableau expansion**: the value of `s_D` at `N` independent variables is the generating
polynomial of the semistandard tableaux of shape `D`. -/
theorem evalComplete_cellSchur (hD : IsSkew D) (N : ℕ) :
    evalComplete N (varAlphabet N) (cellSchur D) = genPoly D N := by
  obtain ⟨v, hv⟩ := exists_translate_nonneg D
  obtain ⟨lam, mu, hmu, h⟩ := exists_young_pair_of_isSkew (isSkew_translate v hD) hv
  rw [← cellSchur_translate v, ← genPoly_translate v, ← h]
  exact (aeval_cellSchur_skewDiagram_all hmu N (varAlphabet N)).trans
    (skewSchur_varAlphabet_eq_genPoly lam mu)

/-- Two skew diagrams have the same skew Schur function if and only if they have the same number
of semistandard tableaux of every content. -/
theorem cellSchur_eq_iff_kostka (hD : IsSkew D) (hE : IsSkew E) :
    cellSchur D = cellSchur E ↔ ∀ (m : ℕ) (γ : Fin m → ℕ), kostka D γ = kostka E γ := by
  constructor
  · intro h m
    rw [← genPoly_eq_iff, ← evalComplete_cellSchur hD, ← evalComplete_cellSchur hE, h]
  · intro h
    refine eq_of_evalComplete_eq fun N => ?_
    rw [evalComplete_cellSchur hD, evalComplete_cellSchur hE, genPoly_eq_iff]
    exact h N

/-- **`thm:specht-descents`, equality of skew Schur functions and descent sets**: at equal area,
`s_D = s_E` if and only if the exact descent-set counts agree. -/
theorem cellSchur_eq_iff_descentCount (hD : IsSkew D) (hE : IsSkew E) (hcard : D.card = E.card) :
    cellSchur D = cellSchur E ↔ ∀ S, descentCount D S = descentCount E S :=
  (cellSchur_eq_iff_kostka hD hE).trans (kostka_eq_iff_descentCount_eq hD hE hcard)

/-- The number of standard tableaux of `D` is the sum of the exact descent-set counts. -/
theorem card_SYT_eq_sum (D : Diagram) :
    Nat.card (SYT D) = ∑ S ∈ (Ico 1 D.card).powerset, descentCount D S := by
  classical
  rw [Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun T : SYT D => desSet T.1) (t := (Ico 1 D.card).powerset)
      (fun T _ => mem_powerset.2 (desSet_subset _))]
  exact sum_congr rfl fun S _ => by
    rw [descentCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end SkewExistenceAyb.Components
