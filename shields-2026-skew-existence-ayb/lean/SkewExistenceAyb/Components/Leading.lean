/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Evaluation

/-!
# The column filling and proportional skew Schur functions

The filling which numbers every column from the top is the smallest semistandard filling.  Its
content has coefficient one in `s_D` and dominates every other content, so proportional skew
Schur functions are equal, and the column lengths are determined by `s_D` (`sec:components`).
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial

variable {D E : Diagram} {N : ℕ}

/-- The number of cells of `D` above `x` in its column. -/
def colIndex (D : Diagram) (x : ℤ × ℤ) : ℕ := #{y ∈ D | y.2 = x.2 ∧ y.1 < x.1}

theorem colIndex_lt_card {x : ℤ × ℤ} (hx : x ∈ D) : colIndex D x < D.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨x, hx, by simp⟩)

theorem colIndex_lt_colIndex {x y : ℤ × ℤ} (hx : x ∈ D) (h2 : x.2 = y.2) (h1 : x.1 < y.1) :
    colIndex D x < colIndex D y := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2
    ⟨x, mem_filter.2 ⟨hx, h2, h1⟩, by simp⟩)
  simp only [mem_filter] at hz ⊢
  exact ⟨hz.1, hz.2.1.trans h2, hz.2.2.trans h1⟩

theorem colIndex_le_of_le (hD : IsSkew D) {x y : ℤ × ℤ} (hx : x ∈ D) (hy : y ∈ D)
    (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) : colIndex D x ≤ colIndex D y := by
  refine card_le_card_of_injOn (fun z => (z.1, y.2))
    (fun z hz => ?_) (fun a ha b hb h => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hzD, hz2, hz1⟩ := hz
    refine ⟨?_, trivial, by omega⟩
    exact hD z hzD y hy (by omega) (by omega) z.1 (mem_Icc.2 ⟨le_rfl, by omega⟩) y.2
      (mem_Icc.2 ⟨by omega, le_rfl⟩)
  · simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    simp only [Prod.mk.injEq, and_true] at h
    exact Prod.ext h (ha.2.1.trans hb.2.1.symm)

/-- The filling numbering every column from the top. -/
def columnFill (h : D.card ≤ N) (x : D) : Fin N :=
  ⟨colIndex D x, (colIndex_lt_card x.2).trans_le h⟩

theorem columnFill_semistandard (hD : IsSkew D) (h : D.card ≤ N) :
    IsSemistandard D fun x => (columnFill h x : ℕ) := fun x y h1 h2 =>
  ⟨colIndex_le_of_le hD x.2 y.2 h1 h2, fun hc hr => colIndex_lt_colIndex x.2 hc hr⟩

/-- Every semistandard filling is at least the column filling. -/
theorem colIndex_le (hD : IsSkew D) {m : ℕ} {T : D → Fin m}
    (hT : IsSemistandard D fun x => (T x : ℕ)) (x : D) : colIndex D x ≤ T x := by
  suffices h : ∀ n (x : D), colIndex D x = n → n ≤ T x from h _ x rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro x hx
    obtain ⟨z, hz⟩ : ({y ∈ D.val.toFinset | y.2 = x.1.2 ∧ y.1 < x.1.1} : Finset _).Nonempty := by
      rw [val_toFinset, ← card_pos]
      unfold colIndex at hx
      omega
    rw [val_toFinset, mem_filter] at hz
    obtain ⟨hzD, hz2, hz1⟩ := hz
    have hmem : (x.1.1 - 1, x.1.2) ∈ D :=
      hD z hzD x.1 x.2 hz1.le hz2.le (x.1.1 - 1) (mem_Icc.2 ⟨by omega, by omega⟩) x.1.2
        (mem_Icc.2 ⟨hz2.le, le_rfl⟩)
    have hstep : colIndex D x = colIndex D (x.1.1 - 1, x.1.2) + 1 := by
      have : ({y ∈ D | y.2 = x.1.2 ∧ y.1 < x.1.1} : Finset _)
          = insert (x.1.1 - 1, x.1.2) {y ∈ D | y.2 = x.1.2 ∧ y.1 < x.1.1 - 1} := by
        ext y
        simp only [mem_filter, mem_insert, Prod.ext_iff]
        constructor
        · rintro ⟨a, b, c⟩
          rcases eq_or_lt_of_le (show y.1 ≤ x.1.1 - 1 by omega) with h | h
          · exact .inl ⟨h, b⟩
          · exact .inr ⟨a, b, h⟩
        · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
          · have : y = (x.1.1 - 1, x.1.2) := Prod.ext a b
            exact ⟨this ▸ hmem, b, by omega⟩
          · exact ⟨a, b, by omega⟩
      rw [colIndex, this, card_insert_of_notMem (by simp)]
      rfl
    have h1 := ih ⟨_, hmem⟩ (show colIndex D (x.1.1 - 1, x.1.2) = n by omega)
    have h2 := (hT ⟨_, hmem⟩ x (show x.1.1 - 1 ≤ x.1.1 by omega) le_rfl).2 rfl
      (show x.1.1 - 1 < x.1.1 by omega)
    simp only at h2
    omega

/-- The number of cells filled with a letter below `k` by the column filling: the sum over the
columns of `min k (length)`. -/
def colCount (D : Diagram) (k : ℕ) : ℕ := #{x : D | colIndex D x < k}

theorem card_lt_le_colCount (hD : IsSkew D) {m : ℕ} {T : D → Fin m}
    (hT : IsSemistandard D fun x => (T x : ℕ)) (k : ℕ) :
    #{x : D | (T x : ℕ) < k} ≤ colCount D k := by
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact (colIndex_le hD hT x).trans_lt hx

theorem card_lt_eq_sum_content {m : ℕ} (T : D → Fin m) (k : ℕ) :
    #{x : D | (T x : ℕ) < k} = ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < k), content T i := by
  rw [card_eq_sum_card_fiberwise (f := T) (t := univ.filter (fun i : Fin m => (i : ℕ) < k))
    (by intro x hx; simpa using hx)]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  unfold content
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact hi

/-- The column filling is the only semistandard filling of its content. -/
theorem kostka_columnFill (hD : IsSkew D) (h : D.card ≤ N) :
    kostka D (content (columnFill h)) = 1 := by
  refine Nat.card_eq_one_iff_exists.2
    ⟨⟨⟨columnFill h, columnFill_semistandard hD h⟩, fun _ => rfl⟩, fun T => ?_⟩
  refine Subtype.ext (Subtype.ext (funext fun x => Fin.ext ?_))
  change (T.1.1 x : ℕ) = colIndex D x
  have hsum : ∀ k, #{y : D | (T.1.1 y : ℕ) < k} = colCount D k := by
    intro k
    rw [card_lt_eq_sum_content, sum_congr rfl fun i _ => T.2 i, ← card_lt_eq_sum_content]
    rfl
  have hset : ∀ k, univ.filter (fun y : D => (T.1.1 y : ℕ) < k)
      = univ.filter (fun y : D => colIndex D y < k) := by
    intro k
    refine eq_of_subset_of_card_le (fun y hy => ?_) (hsum k).ge
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (colIndex_le hD T.1.2 y).trans_lt hy
  have := (Finset.ext_iff.1 (hset (colIndex D x + 1)) x)
  simp only [mem_filter, mem_univ, true_and, Nat.lt_add_one, iff_true] at this
  have := colIndex_le hD T.1.2 x
  omega

theorem coeff_evalComplete (hD : IsSkew D) (γ : Fin N → ℕ) :
    (evalComplete N (varAlphabet N) (cellSchur D)).coeff (expOf γ) = kostka D γ := by
  rw [evalComplete_cellSchur hD, coeff_genPoly]

theorem cellSchur_ne_zero (hD : IsSkew D) : cellSchur D ≠ 0 := by
  intro h
  have := coeff_evalComplete hD (content (columnFill (le_refl D.card)))
  rw [h, map_zero, kostka_columnFill hD] at this
  simp at this

/-- If the column content of `D` occurs in `s_E`, then `E` has at least as many cells in the top
rows of its columns. -/
theorem colCount_le_of_kostka (hE : IsSkew E) (h : D.card ≤ N)
    (hk : kostka E (content (columnFill h)) ≠ 0) (k : ℕ) : colCount D k ≤ colCount E k := by
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.1 hk).1
  calc colCount D k = #{x : D | (columnFill h x : ℕ) < k} := rfl
    _ = #{x : E | (T.1 x : ℕ) < k} := by
      rw [card_lt_eq_sum_content, card_lt_eq_sum_content]
      exact sum_congr rfl fun i _ => (hT i).symm
    _ ≤ colCount E k := card_lt_le_colCount hE T.2 k

/-- **Proportional skew Schur functions are equal**, and then the column lengths agree. -/
theorem eq_and_colCount_eq_of_smul (hD : IsSkew D) (hE : IsSkew E) {c : ℚ}
    (h : cellSchur D = c • cellSchur E) :
    c = 1 ∧ ∀ k, colCount D k = colCount E k := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact cellSchur_ne_zero hD (by rw [h, zero_smul])
  set N := D.card + E.card with hN
  have hDN : D.card ≤ N := by omega
  have hEN : E.card ≤ N := by omega
  have key : ∀ γ : Fin N → ℕ, (kostka D γ : ℚ) = c * kostka E γ := by
    intro γ
    rw [← coeff_evalComplete hD, ← coeff_evalComplete hE, h, map_smul, coeff_smul, smul_eq_mul]
  have h1 := key (content (columnFill hDN))
  rw [kostka_columnFill hD] at h1
  have h2 := key (content (columnFill hEN))
  rw [kostka_columnFill hE] at h2
  have hkE : kostka E (content (columnFill hDN)) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hkD : kostka D (content (columnFill hEN)) ≠ 0 := by
    intro h0
    rw [h0] at h2
    simp [hc, eq_comm] at h2
  have hcol : ∀ k, colCount D k = colCount E k := fun k =>
    le_antisymm (colCount_le_of_kostka hE hDN hkE k) (colCount_le_of_kostka hD hEN hkD k)
  refine ⟨?_, hcol⟩
  have hcont : content (columnFill hDN) = content (columnFill hEN) := by
    funext i
    have e : ∀ (F : Diagram) (hF : F.card ≤ N),
        content (columnFill hF) i + colCount F i = colCount F (i + 1) := by
      intro F hF
      have : univ.filter (fun x : F => colIndex F x < i + 1)
          = univ.filter (fun x : F => columnFill hF x = i)
            ∪ univ.filter (fun x : F => colIndex F x < i) := by
        ext x
        simp only [mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff, columnFill]
        omega
      rw [content, colCount, colCount, this, card_union_of_disjoint]
      refine disjoint_filter.2 fun x _ hx => ?_
      simp only [Fin.ext_iff, columnFill] at hx
      omega
    have a := e D hDN
    have b := e E hEN
    rw [hcol, hcol (i + 1)] at a
    omega
  rw [← hcont, kostka_columnFill hD] at h2
  have h3 : (kostka E (content (columnFill hDN)) : ℚ) = 1 := by
    rw [hcont, kostka_columnFill hE]
    norm_num
  rw [h3] at h1
  simpa using h1.symm

/-! ### Equidistribution of descent sets -/

/-- Every diagram has a standard filling: number the cells along the rows. -/
theorem card_SYT_pos (D : Diagram) : 0 < Nat.card (SYT D) := by
  set key : D → ℤ ×ₗ ℤ := fun x => toLex (x.1.1, x.1.2) with hkey
  have inj : Function.Injective key := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex.injective h)
    exact Subtype.ext (Prod.ext h1 h2)
  set T : D → Fin D.card := fun x =>
    ⟨rank key x, (rank_lt_card _ x).trans_eq (Fintype.card_coe D)⟩ with hT
  have tinj : Function.Injective T := fun x y h =>
    rank_injective key inj (by simpa [hT, Fin.ext_iff] using h)
  have mono : ∀ x y : D, x.1.1 ≤ y.1.1 → x.1.2 ≤ y.1.2 → x ≠ y → T x < T y := by
    intro x y h1 h2 hne
    refine rank_lt_rank key (Prod.Lex.toLex_lt_toLex.2 ?_)
    rcases h1.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, lt_of_le_of_ne h2 fun c => hne (Subtype.ext (Prod.ext h c))⟩
  have : Nonempty (SYT D) := by
    refine ⟨⟨T, fun x y h1 h2 => ⟨?_, fun _ hr => ?_⟩, tinj⟩⟩
    · by_cases h : x = y
      · rw [h]
      · exact (Fin.lt_def.1 (mono x y h1 h2 h)).le
    · exact Fin.lt_def.1 (mono x y h1 h2 fun h => by subst h; exact lt_irrefl _ hr)
  exact Nat.card_pos

/-- If the content counts of two skew diagrams are proportional in the ratio of their numbers
of standard tableaux, their skew Schur functions are equal. -/
theorem cellSchur_eq_of_kostka_mul (hD : IsSkew D) (hE : IsSkew E)
    (hk : ∀ (m : ℕ) (γ : Fin m → ℕ),
      kostka D γ * Nat.card (SYT E) = kostka E γ * Nat.card (SYT D)) :
    cellSchur D = cellSchur E := by
  have hE0 : (Nat.card (SYT E) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_SYT_pos E).ne'
  have hsmul : cellSchur D
      = ((Nat.card (SYT D) : ℚ) / Nat.card (SYT E)) • cellSchur E := by
    refine eq_of_evalComplete_eq fun N => ?_
    rw [map_smul]
    ext d
    have : d = expOf (Finsupp.equivFunOnFinite d) := by simp [expOf]
    rw [this, coeff_smul, coeff_evalComplete hD, coeff_evalComplete hE, smul_eq_mul,
      div_mul_eq_mul_div, eq_div_iff hE0, mul_comm (Nat.card (SYT D) : ℚ)]
    exact_mod_cast hk N _
  rw [hsmul, (eq_and_colCount_eq_of_smul hD hE hsmul).1, one_smul]

/-- **`thm:specht-descents`, equidistribution**: at equal area, `s_D = s_E` if and only if the
descent sets have the same law under the uniform measures on standard tableaux, that is
`d_D(S) / f^D = d_E(S) / f^E`, written without division. -/
theorem cellSchur_eq_iff_equidistributed (hD : IsSkew D) (hE : IsSkew E)
    (hcard : D.card = E.card) :
    cellSchur D = cellSchur E ↔
      ∀ S, descentCount D S * Nat.card (SYT E) = descentCount E S * Nat.card (SYT D) := by
  constructor
  · intro h S
    have hd := (cellSchur_eq_iff_descentCount hD hE hcard).1 h
    have : Nat.card (SYT D) = Nat.card (SYT E) := by
      rw [card_SYT_eq_sum, card_SYT_eq_sum, hcard]
      exact sum_congr rfl fun S _ => hd S
    rw [hd, this]
  · intro h
    refine cellSchur_eq_of_kostka_mul hD hE fun m γ => ?_
    by_cases hsum : ∑ j, γ j = D.card
    · rw [kostka_eq_sum_descentCount hD hsum, kostka_eq_sum_descentCount hE (hcard ▸ hsum),
        sum_mul, sum_mul]
      exact sum_congr rfl fun S _ => h S
    · rw [kostka_eq_zero hsum, kostka_eq_zero (hcard ▸ hsum), zero_mul, zero_mul]

end SkewExistenceAyb.Components
