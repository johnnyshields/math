/-
# Laplace expansion along a set of rows

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`lem:app-Laplace`, `eq:app-Laplace`, `eq:app-valuation-minor`).

`Packing.det_pencil_eq_sum_piecewise` expands the pencil determinant
`eq:app-q-pencil` over subsets of rows, leaving each subset term as the
determinant of the matrix whose rows in `s` come from the first factor and whose
remaining rows come from the second.  What is proved here is the step that
identifies that term with a signed pair of complementary minors,

  det M = ∑_{|t| = |s|} (-1)^(∑ s + ∑ t) det M[s,t] det M[sᶜ,tᶜ],

the classical Laplace expansion along a *set* of rows.  Mathlib expands one row
at a time only (`Matrix.det_succ_row`).  Applied to the row-piecewise matrix the
expansion gives `det_piecewise_eq_sum_minor`, and composed with the pencil
expansion it gives `det_pencil_eq_sum_minor`, which is `eq:app-Laplace` with no
structure assumed of either factor.

The proof is three steps.  Multilinearity in the *columns* writes `det M` as a
sum of `det (colSplit M s t)` over all column sets `t`, where a column in `t`
keeps only its entries in the rows `s` and a column outside `t` only its entries
outside.  A term with `|t| ≠ |s|` vanishes, because a nonvanishing Leibniz term
would force a bijection carrying `t` onto `s`.  A term with `|t| = |s|` becomes
block diagonal once its rows and columns are relisted by the block-monotone
permutations `blockPerm s` and `blockPerm t`, and `BlockMono.sign` supplies the
sign those two permutations contribute.

Indices are `0`-based and every minor lists its rows and columns increasingly,
matching `eq:app-IJ`.  The exponent `∑ s + ∑ t` is insensitive to both
conventions a reader might expect instead: `1`-based indices shift it by
`2|s|`, and the complementary form `∑ sᶜ + ∑ tᶜ` shifts it by `n(n-1)`.

Reading the second factor as the shift closes the rest of `lem:app-Laplace`.
`minor_shiftPow` is the sentence that a minor of `S_n^k` is nonzero exactly at a
pair `(C + k, C)`, where it is `1`; `sign_mul_minor_shiftPow` is the collapse of
the Laplace sign to `(-1)^(k|C|)` there, so the sign depends on a term only
through its exponent.  Together they give `shiftPencil_eq_sum`, the polynomial
form of `eq:app-Laplace`, which discharges the expansion hypothesis of
`Packing.order_eq_min_of_fixed_sign`: `order_eq_min_of_shiftPencil` is
`eq:app-valuation-minor` with only nonnegativity of the minors of the second
factor left to the caller.

Sorry-free.
-/
import EdreiClass.Packing
import EdreiClass.Base.JacobiMinor

open Finset

namespace EdreiClass
namespace LaplaceSet

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The index sum of a selection, `0`-based.  The Laplace sign attached to the
pair `(s, t)` is `(-1) ^ (idxSum s + idxSum t)`. -/
def idxSum (s : Finset (Fin n)) : ℕ := ∑ x ∈ s, (x : ℕ)

/-! ### The permutation that lists a subset first

`BlockPerm` computes the sign of a permutation that is increasing on
`{0,…,k-1}` and on `{k,…,n-1}` separately.  `blockPerm s` is the one attached to
a subset: it lists `s` increasingly below `|s|` and `sᶜ` increasingly above. -/

private theorem sub_card_lt {s : Finset (Fin n)} {i : Fin n} (h : ¬ (i : ℕ) < s.card) :
    (i : ℕ) - s.card < sᶜ.card := by
  have hc := Finset.card_add_card_compl s
  rw [Fintype.card_fin] at hc
  have := i.isLt
  omega

/-- The underlying map of `blockPerm`. -/
def blockFun (s : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (i : ℕ) < s.card then s.orderEmbOfFin rfl ⟨i, h⟩
  else sᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - s.card, sub_card_lt h⟩

theorem blockFun_of_lt (s : Finset (Fin n)) {i : Fin n} (h : (i : ℕ) < s.card) :
    blockFun s i = s.orderEmbOfFin rfl ⟨i, h⟩ := dite_eq_left h

theorem blockFun_of_not_lt (s : Finset (Fin n)) {i : Fin n} (h : ¬ (i : ℕ) < s.card) :
    blockFun s i = sᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - s.card, sub_card_lt h⟩ := dite_eq_right h

theorem blockFun_mem (s : Finset (Fin n)) {i : Fin n} (h : (i : ℕ) < s.card) :
    blockFun s i ∈ s := by
  rw [blockFun_of_lt s h]
  exact s.orderEmbOfFin_mem rfl _

theorem blockFun_notMem (s : Finset (Fin n)) {i : Fin n} (h : ¬ (i : ℕ) < s.card) :
    blockFun s i ∉ s := by
  rw [blockFun_of_not_lt s h]
  have hmem := sᶜ.orderEmbOfFin_mem rfl (⟨(i : ℕ) - s.card, sub_card_lt h⟩)
  rwa [Finset.mem_compl] at hmem

theorem blockFun_injective (s : Finset (Fin n)) : Function.Injective (blockFun s) := by
  intro i j hij
  by_cases hi : (i : ℕ) < s.card <;> by_cases hj : (j : ℕ) < s.card
  · rw [blockFun_of_lt s hi, blockFun_of_lt s hj] at hij
    have h := (s.orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · have h1 : blockFun s i ∈ s := blockFun_mem s hi
    rw [hij] at h1
    exact absurd h1 (blockFun_notMem s hj)
  · have h1 : blockFun s j ∈ s := blockFun_mem s hj
    rw [← hij] at h1
    exact absurd h1 (blockFun_notMem s hi)
  · rw [blockFun_of_not_lt s hi, blockFun_of_not_lt s hj] at hij
    have h := (sᶜ.orderEmbOfFin rfl).injective hij
    have hval : (i : ℕ) - s.card = (j : ℕ) - s.card := by
      simpa using congrArg Fin.val h
    exact Fin.ext (by omega)

/-- **The block permutation of a subset.**  It lists `s` increasingly on
`{0,…,|s|-1}` and `sᶜ` increasingly on `{|s|,…,n-1}`. -/
noncomputable def blockPerm (s : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (blockFun s) (Finite.injective_iff_bijective.mp (blockFun_injective s))

@[simp] theorem blockPerm_apply (s : Finset (Fin n)) (i : Fin n) :
    blockPerm s i = blockFun s i := rfl

theorem blockMono_blockPerm (s : Finset (Fin n)) : BlockMono s.card (blockPerm s) where
  lower := by
    intro i j hij hj
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hi : (i : ℕ) < s.card := by omega
    rw [blockPerm_apply, blockPerm_apply, blockFun_of_lt s hi, blockFun_of_lt s hj]
    exact (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij')
  upper := by
    intro i j hij hi
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hi' : ¬ (i : ℕ) < s.card := by omega
    have hj' : ¬ (j : ℕ) < s.card := by omega
    rw [blockPerm_apply, blockPerm_apply, blockFun_of_not_lt s hi',
      blockFun_of_not_lt s hj']
    exact (sᶜ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- The increasing enumeration of `s` sums to the sum of `s`. -/
theorem sum_orderEmbOfFin_val {m : ℕ} (s : Finset (Fin n)) (h : s.card = m) :
    ∑ a : Fin m, ((s.orderEmbOfFin h a : Fin n) : ℕ) = idxSum s := by
  rw [idxSum]
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.sum_map]
  rfl

/-- **The sign of `blockPerm s`.**  Only a selected position paired with an
unselected one inverts, and `BlockMono.sign` counts those. -/
theorem sign_blockPerm (s : Finset (Fin n)) :
    Equiv.Perm.sign (blockPerm s)
      = (-1) ^ (idxSum s + ∑ a : Fin s.card, (a : ℕ)) := by
  have hcard : s.card ≤ n := by simpa using Finset.card_le_univ s
  rw [(blockMono_blockPerm s).sign]
  congr 1
  have hfil : (univ.filter fun i : Fin n => (i : ℕ) < s.card)
      = univ.image (fun a : Fin s.card => (⟨a, lt_of_lt_of_le a.isLt hcard⟩ : Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  rw [hfil, Finset.sum_image
    (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))]
  have hval : ∀ a : Fin s.card,
      ((blockPerm s ⟨a, lt_of_lt_of_le a.isLt hcard⟩ : Fin n) : ℕ)
        + ((⟨a, lt_of_lt_of_le a.isLt hcard⟩ : Fin n) : ℕ)
      = ((s.orderEmbOfFin rfl a : Fin n) : ℕ) + (a : ℕ) := by
    intro a
    rw [blockPerm_apply, blockFun_of_lt s (show ((⟨a, _⟩ : Fin n) : ℕ) < s.card from a.isLt)]
  rw [Finset.sum_congr rfl (fun a _ => hval a), Finset.sum_add_distrib,
    sum_orderEmbOfFin_val s rfl]

/-! ### Minors

The minor of `M` on rows `s` and columns `t` is `0` unless the two selections
have the same size, which keeps it a total function of the pair. -/

/-- **The minor `eq:app-DeltaC` in its general form.**  Rows and columns are
listed increasingly. -/
noncomputable def minor (M : Matrix (Fin n) (Fin n) R) (s t : Finset (Fin n)) : R :=
  if h : t.card = s.card then
    (M.submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)).det
  else 0

theorem minor_of_card (M : Matrix (Fin n) (Fin n) R) {s t : Finset (Fin n)}
    (h : t.card = s.card) :
    minor M s t = (M.submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)).det := dite_eq_left h

theorem minor_of_card_ne (M : Matrix (Fin n) (Fin n) R) {s t : Finset (Fin n)}
    (h : t.card ≠ s.card) : minor M s t = 0 := dite_eq_right h

/-! ### The column split

Multilinearity in the columns writes `det M` as a sum over column sets. -/

/-- The column split of `M` at the row set `s` and column set `t`: a column in
`t` keeps only its entries in the rows `s`, a column outside `t` only its
entries outside. -/
def colSplit (M : Matrix (Fin n) (Fin n) R) (s t : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i ∈ s then (if j ∈ t then M i j else 0) else (if j ∈ t then 0 else M i j)

theorem colSplit_apply (M : Matrix (Fin n) (Fin n) R) (s t : Finset (Fin n))
    (i j : Fin n) :
    colSplit M s t i j =
      if i ∈ s then (if j ∈ t then M i j else 0) else (if j ∈ t then 0 else M i j) := rfl

/-- **The multilinear step.**  A determinant is multilinear in its columns, so
splitting each column at the row set `s` expands `det M` over the column sets. -/
theorem det_eq_sum_colSplit (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    M.det = ∑ t : Finset (Fin n), (colSplit M s t).det := by
  have hsplit : Matrix.transpose M = (Matrix.of fun j i => if i ∈ s then M i j else 0)
      + (Matrix.of fun j i => if i ∈ s then 0 else M i j) := by
    ext j i
    by_cases h : i ∈ s <;> simp [h]
  rw [← Matrix.det_transpose M, hsplit, Packing.det_add_eq_sum_piecewise]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Matrix.det_transpose (colSplit M s t)]
  congr 1
  ext j i
  by_cases hj : j ∈ t <;> by_cases hi : i ∈ s <;>
    simp [colSplit, Finset.piecewise, hi, hj]

/-- A permutation matching `t` against `s` pointwise forces the two to have the
same size. -/
private theorem card_eq_of_mem_iff {s t : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : ∀ i, (σ i ∈ s ↔ i ∈ t)) : t.card = s.card := by
  have ht : t = s.image σ.symm := by
    ext i
    simp only [Finset.mem_image]
    rw [← h i]
    constructor
    · intro hi
      exact ⟨σ i, hi, σ.symm_apply_apply i⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [σ.apply_symm_apply]
  rw [ht, Finset.card_image_of_injective _ σ.symm.injective]

/-- **The vanishing step.**  A column set of the wrong size contributes nothing:
a nonvanishing Leibniz term would carry `t` bijectively onto `s`. -/
theorem det_colSplit_eq_zero (M : Matrix (Fin n) (Fin n) R) {s t : Finset (Fin n)}
    (h : t.card ≠ s.card) : (colSplit M s t).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  have hzero : ∃ i, colSplit M s t (σ i) i = 0 := by
    by_contra hcon
    push Not at hcon
    refine h (card_eq_of_mem_iff σ (fun i => ⟨fun hi => ?_, fun hj => ?_⟩))
    · by_contra hj
      exact hcon i (by rw [colSplit_apply, ite_eq_left hi, ite_eq_right hj])
    · by_contra hi
      exact hcon i (by rw [colSplit_apply, ite_eq_right hi, ite_eq_left hj])
  obtain ⟨i, hi⟩ := hzero
  have hprod : ∏ j, colSplit M s t (σ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hprod, smul_zero]

/-! ### The block evaluation -/

theorem blockPerm_lowIdx {s t : Finset (Fin n)} (h : t.card = s.card)
    (hsc : s.card + sᶜ.card = n) (a : Fin s.card) :
    blockPerm t (lowIdx hsc a) = t.orderEmbOfFin h a := by
  have hlt : ((lowIdx hsc a : Fin n) : ℕ) < t.card := by
    have := a.isLt
    simp only [lowIdx]
    omega
  rw [blockPerm_apply, blockFun_of_lt t hlt]
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

theorem blockPerm_highIdx {s t : Finset (Fin n)} (h : t.card = s.card)
    (htc : tᶜ.card = sᶜ.card) (hsc : s.card + sᶜ.card = n) (b : Fin sᶜ.card) :
    blockPerm t (highIdx hsc b) = tᶜ.orderEmbOfFin htc b := by
  have hnot : ¬ ((highIdx hsc b : Fin n) : ℕ) < t.card := by
    simp only [highIdx]
    omega
  rw [blockPerm_apply, blockFun_of_not_lt t hnot]
  refine Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr ?_
  simp only [highIdx]
  omega

/-- **The block step.**  At a column set of the right size the split matrix is
block diagonal once its rows and columns are relisted by `blockPerm`, and the
two relistings contribute the Laplace sign. -/
theorem det_colSplit_of_card (M : Matrix (Fin n) (Fin n) R) {s t : Finset (Fin n)}
    (h : t.card = s.card) :
    (colSplit M s t).det
      = (-1) ^ (idxSum s + idxSum t) * (minor M s t * minor M sᶜ tᶜ) := by
  have hsc : s.card + sᶜ.card = n := by
    have := Finset.card_add_card_compl s
    rwa [Fintype.card_fin] at this
  have htc : tᶜ.card = sᶜ.card := by
    have h1 := Finset.card_add_card_compl t
    rw [Fintype.card_fin] at h1
    omega
  -- the relisted matrix is block diagonal
  have hblocks : ((colSplit M s t).submatrix (blockPerm s) (blockPerm t)).submatrix
      (splitEquiv hsc) (splitEquiv hsc)
      = Matrix.fromBlocks
          (M.submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)) 0
          0 (M.submatrix (sᶜ.orderEmbOfFin rfl) (tᶜ.orderEmbOfFin htc)) := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Matrix.submatrix_apply, splitEquiv_inl, Matrix.fromBlocks_apply₁₁,
          blockPerm_lowIdx (t := s) rfl hsc, blockPerm_lowIdx h hsc, colSplit_apply,
          Finset.orderEmbOfFin_mem, ite_eq_left]
      | inr b =>
        simp only [Matrix.submatrix_apply, splitEquiv_inl, splitEquiv_inr,
          Matrix.fromBlocks_apply₁₂, blockPerm_lowIdx (t := s) rfl hsc,
          blockPerm_highIdx h htc hsc, colSplit_apply, Finset.orderEmbOfFin_mem, ite_eq_left,
          Matrix.zero_apply]
        rw [ite_eq_right (Finset.mem_compl.mp (tᶜ.orderEmbOfFin_mem htc b))]
    | inr a =>
      have hanot : (sᶜ.orderEmbOfFin rfl a : Fin n) ∉ s :=
        Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl a)
      cases b with
      | inl b =>
        simp only [Matrix.submatrix_apply, splitEquiv_inl, splitEquiv_inr,
          Matrix.fromBlocks_apply₂₁, blockPerm_highIdx (t := s) rfl rfl hsc,
          blockPerm_lowIdx h hsc, colSplit_apply, Matrix.zero_apply]
        rw [ite_eq_right hanot, ite_eq_left (t.orderEmbOfFin_mem h b)]
      | inr b =>
        simp only [Matrix.submatrix_apply, splitEquiv_inr, Matrix.fromBlocks_apply₂₂,
          blockPerm_highIdx (t := s) rfl rfl hsc, blockPerm_highIdx h htc hsc,
          colSplit_apply]
        rw [ite_eq_right hanot, ite_eq_right (Finset.mem_compl.mp (tᶜ.orderEmbOfFin_mem htc b))]
  have hdet1 : ((colSplit M s t).submatrix (blockPerm s) (blockPerm t)).det
      = minor M s t * minor M sᶜ tᶜ := by
    rw [← Matrix.det_submatrix_equiv_self (splitEquiv hsc), hblocks,
      Matrix.det_fromBlocks_zero₁₂, minor_of_card M h, minor_of_card M htc]
  have hdet2 : ((colSplit M s t).submatrix (blockPerm s) (blockPerm t)).det
      = ((Equiv.Perm.sign (blockPerm s) : ℤ) : R)
        * ((Equiv.Perm.sign (blockPerm t) : ℤ) : R) * (colSplit M s t).det :=
    det_submatrix_perm _ _ _
  have hsign : ((Equiv.Perm.sign (blockPerm s) : ℤ) : R)
      * ((Equiv.Perm.sign (blockPerm t) : ℤ) : R)
      = (-1 : R) ^ (idxSum s + idxSum t) := by
    rw [sign_blockPerm, sign_blockPerm]
    push_cast
    rw [← pow_add]
    have hc : (∑ a : Fin t.card, (a : ℕ)) = ∑ a : Fin s.card, (a : ℕ) := by
      rw [h]
    rw [hc]
    have hexp : (idxSum s + ∑ a : Fin s.card, (a : ℕ))
        + (idxSum t + ∑ a : Fin s.card, (a : ℕ))
        = (idxSum s + idxSum t) + 2 * ∑ a : Fin s.card, (a : ℕ) := by
      omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign] at hdet2
  set e := idxSum s + idxSum t with he
  have hsq : ((-1 : R) ^ e) * ((-1 : R) ^ e) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (colSplit M s t).det
      = ((-1 : R) ^ e * (-1 : R) ^ e) * (colSplit M s t).det := by rw [hsq, one_mul]
    _ = (-1 : R) ^ e * ((-1 : R) ^ e * (colSplit M s t).det) := by ring
    _ = (-1 : R) ^ e * (minor M s t * minor M sᶜ tᶜ) := by rw [← hdet2, hdet1]

/-! ### The expansion -/

/-- **Laplace expansion along a set of rows.**  For a fixed row set `s` the
determinant is the signed sum, over the column sets of the same size, of the
minor on `(s, t)` times the complementary minor on `(sᶜ, tᶜ)`.  Mathlib carries
only the one-row form `Matrix.det_succ_row`. -/
theorem det_eq_sum_minor_mul_compl (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    M.det = ∑ t ∈ Finset.univ.powersetCard s.card,
      (-1) ^ (idxSum s + idxSum t) * (minor M s t * minor M sᶜ tᶜ) := by
  rw [det_eq_sum_colSplit M s,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard s.card))
      (fun t _ ht => det_colSplit_eq_zero M (by
        simpa [Finset.mem_powersetCard] using ht))]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  exact det_colSplit_of_card M (Finset.mem_powersetCard.mp ht).2

/-- **`eq:app-Laplace` for one subset term.**  The row-piecewise matrix of
`Packing.det_add_eq_sum_piecewise` expands into minors of the two factors
separately: the rows in `s` see only `A`, the rows outside only `B`. -/
theorem det_piecewise_eq_sum_minor (A B : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    (Matrix.of (s.piecewise A B)).det
      = ∑ t ∈ Finset.univ.powersetCard s.card,
          (-1) ^ (idxSum s + idxSum t) * (minor A s t * minor B sᶜ tᶜ) := by
  rw [det_eq_sum_minor_mul_compl _ s]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  congr 2
  · unfold minor
    split_ifs with hc
    · congr 1
      ext a b
      simp [Finset.piecewise]
    · rfl
  · unfold minor
    split_ifs with hc
    · congr 1
      ext a b
      have hnot : (sᶜ.orderEmbOfFin rfl a : Fin n) ∉ s :=
        Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl a)
      simp [Finset.piecewise, hnot]
    · rfl

/-- **`eq:app-Laplace`.**  The pencil determinant `eq:app-q-pencil` expanded over
subsets of rows and then over the complementary minors those subsets select.
Nothing is assumed of either matrix; the appendix reads the second factor as the
shift matrix, where all but one minor of each complementary pair vanishes. -/
theorem det_pencil_eq_sum_minor (A B : Matrix (Fin n) (Fin n) R) (p : R) :
    (p • A + (1 - p) • B).det
      = ∑ s : Finset (Fin n), ∑ t ∈ Finset.univ.powersetCard s.card,
          p ^ s.card * (1 - p) ^ sᶜ.card
            * ((-1) ^ (idxSum s + idxSum t) * (minor A s t * minor B sᶜ tᶜ)) := by
  rw [Packing.det_pencil_eq_sum_piecewise]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [det_piecewise_eq_sum_minor, Finset.mul_sum]

/-- **The expansion in the form the appendix's proof displays it.**  Every pair of
selections of equal size contributes, and pairs of unequal size contribute
nothing because `minor` is `0` there. -/
theorem det_add_eq_sum_minor (A B : Matrix (Fin n) (Fin n) R) :
    (A + B).det
      = ∑ s : Finset (Fin n), ∑ t ∈ Finset.univ.powersetCard s.card,
          (-1) ^ (idxSum s + idxSum t) * (minor A s t * minor B sᶜ tᶜ) := by
  rw [Packing.det_add_eq_sum_piecewise]
  exact Finset.sum_congr rfl (fun s _ => det_piecewise_eq_sum_minor A B s)

/-! ### Minors of the shift

`shiftPow k n` is the `k`-fold shift transposed, and `eq:app-Laplace` reads its
minors as the complementary factor.  Only the identity permutation contributes to
a minor on increasing selections: two band conditions `g a = f (σ a) + k` cannot
reverse two increasing selections at once.  So the minor is a product along the
diagonal, hence `1` when the selected columns are the selected rows moved up by
`k` and `0` otherwise. -/

theorem det_submatrix_shiftPow {r k : ℕ} (f g : Fin r → Fin n)
    (hf : StrictMono f) (hg : StrictMono g) :
    ((shiftPow (R := R) k n).submatrix f g).det
      = ∏ a, shiftPow (R := R) k n (f a) (g a) := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp
  · intro σ _ hσ
    have hinv : ∃ a b, a < b ∧ σ b < σ a := by
      by_contra hc
      push Not at hc
      exact hσ (perm_eq_one_of_strictMono fun a b hab => lt_of_le_of_ne (hc a b hab)
        (fun he => absurd (σ.injective he) (ne_of_lt hab)))
    obtain ⟨a, b, hab, hba⟩ := hinv
    have hband : ∀ i : Fin r, ((shiftPow (R := R) k n).submatrix f g) (σ i) i ≠ 0 →
        (g i : ℕ) = (f (σ i) : ℕ) + k := by
      intro i hi
      by_contra hc
      exact hi (by simp [Matrix.submatrix_apply, shiftPow, hc])
    by_cases ha : ((shiftPow (R := R) k n).submatrix f g) (σ a) a = 0
    · exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ha)
    · by_cases hb : ((shiftPow (R := R) k n).submatrix f g) (σ b) b = 0
      · exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ b) hb)
      · exfalso
        have h1 := hband a ha
        have h2 := hband b hb
        have hfba : (f (σ b) : ℕ) < (f (σ a) : ℕ) := hf hba
        have hgab : (g a : ℕ) < (g b : ℕ) := hg hab
        omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`lem:app-Laplace`, the shift factor.**  A minor of the shift is `1` when the
selected columns are the selected rows moved up by `k`, and `0` for every other
pair of selections. -/
theorem minor_shiftPow (k : ℕ) {u v : Finset (Fin n)} (h : v.card = u.card) :
    minor (shiftPow (R := R) k n) u v
      = if ∀ a : Fin u.card, ((v.orderEmbOfFin h a : Fin n) : ℕ)
            = ((u.orderEmbOfFin rfl a : Fin n) : ℕ) + k then 1 else 0 := by
  rw [minor_of_card _ h,
    det_submatrix_shiftPow (⇑(u.orderEmbOfFin rfl)) (⇑(v.orderEmbOfFin h))
      (u.orderEmbOfFin rfl).strictMono (v.orderEmbOfFin h).strictMono]
  by_cases hall : ∀ a : Fin u.card, ((v.orderEmbOfFin h a : Fin n) : ℕ)
      = ((u.orderEmbOfFin rfl a : Fin n) : ℕ) + k
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one (fun a _ => ?_)
    simp only [shiftPow, Matrix.of_apply]
    rw [ite_eq_left (hall a)]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [shiftPow, Matrix.of_apply]
    rw [ite_eq_right ha]

/-! ### The sign at a surviving term

Where the shift factor does not vanish the selections are `sᶜ = C` and
`tᶜ = C + k`, and the Laplace sign collapses to `(-1)^(k|C|)`.  It therefore
depends on the pair only through the exponent `|s| = n - |C|`, which is the
fixed-sign hypothesis `eq:app-valuation-minor` runs on. -/

theorem idxSum_add_compl (s : Finset (Fin n)) :
    idxSum s + idxSum sᶜ = ∑ x : Fin n, (x : ℕ) :=
  Finset.sum_add_sum_compl s _

theorem idxSum_of_shift {k : ℕ} {u v : Finset (Fin n)} (h : v.card = u.card)
    (hs : ∀ a : Fin u.card, ((v.orderEmbOfFin h a : Fin n) : ℕ)
      = ((u.orderEmbOfFin rfl a : Fin n) : ℕ) + k) :
    idxSum v = idxSum u + k * u.card := by
  rw [← sum_orderEmbOfFin_val v h, ← sum_orderEmbOfFin_val u rfl,
    Finset.sum_congr rfl (fun a _ => hs a), Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

private theorem neg_one_pow_eq_of_even_sum {a c : ℕ} (h : ∃ m, a + c = 2 * m) :
    (-1 : R) ^ a = (-1 : R) ^ c := by
  obtain ⟨m, hm⟩ := h
  have h1 : (-1 : R) ^ a * (-1 : R) ^ c = 1 := by
    rw [← pow_add, hm, pow_mul, neg_one_sq, one_pow]
  have h2 : (-1 : R) ^ c * (-1 : R) ^ c = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ c * (-1 : R) ^ c) := by rw [h2, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ c) * (-1 : R) ^ c := by rw [mul_assoc]
    _ = (-1 : R) ^ c := by rw [h1, one_mul]

theorem sign_of_shift {k : ℕ} {s t : Finset (Fin n)} (h : tᶜ.card = sᶜ.card)
    (hs : ∀ a : Fin sᶜ.card, ((tᶜ.orderEmbOfFin h a : Fin n) : ℕ)
      = ((sᶜ.orderEmbOfFin rfl a : Fin n) : ℕ) + k) :
    (-1 : R) ^ (idxSum s + idxSum t) = (-1 : R) ^ (k * sᶜ.card) := by
  have h1 := idxSum_add_compl s
  have h2 := idxSum_add_compl t
  have h3 := idxSum_of_shift h hs
  exact neg_one_pow_eq_of_even_sum ⟨(∑ x : Fin n, (x : ℕ)) - idxSum sᶜ, by omega⟩

/-- **`lem:app-Laplace`, the fixed-sign clause.**  Against the shift factor the
Laplace sign may be replaced by `(-1)^(k|sᶜ|)`, which depends on the pair only
through `|s|`: at a pair where the two differ the shift minor is `0`. -/
theorem sign_mul_minor_shiftPow (k : ℕ) (s t : Finset (Fin n)) :
    (-1 : R) ^ (idxSum s + idxSum t) * minor (shiftPow (R := R) k n) sᶜ tᶜ
      = (-1 : R) ^ (k * sᶜ.card) * minor (shiftPow (R := R) k n) sᶜ tᶜ := by
  by_cases h : tᶜ.card = sᶜ.card
  · rw [minor_shiftPow k h]
    by_cases hs : ∀ a : Fin sᶜ.card, ((tᶜ.orderEmbOfFin h a : Fin n) : ℕ)
        = ((sᶜ.orderEmbOfFin rfl a : Fin n) : ℕ) + k
    · rw [ite_eq_left hs, sign_of_shift h hs]
    · rw [ite_eq_right hs, mul_zero, mul_zero]
  · rw [minor_of_card_ne _ h, mul_zero, mul_zero]

/-! ### `eq:app-Laplace` as a polynomial identity in `q` -/

theorem minor_smul (c : R) (A : Matrix (Fin n) (Fin n) R) (s t : Finset (Fin n)) :
    minor (c • A) s t = c ^ s.card * minor A s t := by
  unfold minor
  split_ifs with h
  · rw [show ((c • A).submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h))
        = c • (A.submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)) from rfl,
      Matrix.det_smul, Fintype.card_fin]
  · rw [mul_zero]

theorem minor_map {R' : Type*} [CommRing R'] (f : R →+* R')
    (A : Matrix (Fin n) (Fin n) R) (s t : Finset (Fin n)) :
    minor (A.map f) s t = f (minor A s t) := by
  unfold minor
  split_ifs with h
  · rw [Matrix.submatrix_map]
    exact (RingHom.map_det f (A.submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h))).symm
  · rw [map_zero]

/-- **`eq:app-q-pencil`** with the parameter an indeterminate: `det (S + qT)` for
the `k`-fold shift `S` and an arbitrary second matrix.

`shiftPow` is the transposed shift, so taking `A` to be `symbolWindow d k n`
gives `det ((S + qT)ᵀ)`, which is `eq:app-q-pencil` itself.  The transposition
carries through the expansion below: a surviving pair has `sᶜ = C` and
`tᶜ = C + k`, so `s = J_C` and `t = I_C`, and `minor A s t` is then
`det [d_{k+j-i}]_{i ∈ I_C, j ∈ J_C}`, the `Δ_C` of `eq:app-DeltaC`. -/
noncomputable def shiftPencil (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  Matrix.det ((shiftPow (R := R) k n).map (Polynomial.C : R →+* Polynomial R)
    + (Polynomial.X : Polynomial R) • A.map (Polynomial.C : R →+* Polynomial R))

/-- **`eq:app-Laplace`.**  The pencil determinant is a sum over pairs of
selections, with amplitude the product of a minor of `A` and a minor of the
shift, exponent `|s|`, and a sign that depends on the pair only through that
exponent.  Pairs of unequal size and pairs the shift does not match contribute
nothing, so the surviving terms are the sets `C` of `eq:app-IJ`. -/
theorem shiftPencil_eq_sum (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    shiftPencil k A
      = ∑ st : Finset (Fin n) × Finset (Fin n),
          Polynomial.C ((-1 : R) ^ (k * (n - st.1.card))
              * (minor A st.1 st.2 * minor (shiftPow (R := R) k n) st.1ᶜ st.2ᶜ))
            * Polynomial.X ^ st.1.card := by
  rw [shiftPencil, add_comm, det_add_eq_sum_minor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard s.card))
    (fun t _ ht => ?_)]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    have hcs : sᶜ.card = n - s.card := by
      have := Finset.card_add_card_compl s
      rw [Fintype.card_fin] at this
      omega
    rw [minor_smul, minor_map, minor_map, ← hcs]
    have hsign := sign_mul_minor_shiftPow (R := R) k s t
    calc (-1 : Polynomial R) ^ (idxSum s + idxSum t)
          * (Polynomial.X ^ s.card * Polynomial.C (minor A s t)
            * Polynomial.C (minor (shiftPow (R := R) k n) sᶜ tᶜ))
        = Polynomial.C ((-1 : R) ^ (idxSum s + idxSum t)
            * (minor A s t * minor (shiftPow (R := R) k n) sᶜ tᶜ))
          * Polynomial.X ^ s.card := by
            simp only [map_mul, map_pow, map_neg, map_one]
            ring
      _ = Polynomial.C ((-1 : R) ^ (k * sᶜ.card)
            * (minor A s t * minor (shiftPow (R := R) k n) sᶜ tᶜ))
          * Polynomial.X ^ s.card := by
            congr 2
            calc (-1 : R) ^ (idxSum s + idxSum t)
                  * (minor A s t * minor (shiftPow (R := R) k n) sᶜ tᶜ)
                = minor A s t * ((-1 : R) ^ (idxSum s + idxSum t)
                    * minor (shiftPow (R := R) k n) sᶜ tᶜ) := by ring
              _ = minor A s t * ((-1 : R) ^ (k * sᶜ.card)
                    * minor (shiftPow (R := R) k n) sᶜ tᶜ) := by rw [hsign]
              _ = (-1 : R) ^ (k * sᶜ.card)
                    * (minor A s t * minor (shiftPow (R := R) k n) sᶜ tᶜ) := by ring
  · have hne : t.card ≠ s.card := by
      simpa [Finset.mem_powersetCard] using ht
    dsimp only
    rw [minor_of_card_ne A hne, zero_mul, mul_zero, map_zero, zero_mul]

/-- **`eq:app-valuation-minor` with `eq:app-Laplace` discharged.**  For the pencil
`det (S + qT)` the order of vanishing at `q = 0` is the least `|s|` carrying a
strictly positive amplitude.  The expansion is no longer a hypothesis; what
remains is nonnegativity of the amplitudes, which is total nonnegativity of `A`,
and the identification of the minimizing selection. -/
theorem order_eq_min_of_shiftPencil (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hΔ : ∀ st : Finset (Fin n) × Finset (Fin n),
      0 ≤ minor A st.1 st.2 * minor (shiftPow (R := ℝ) k n) st.1ᶜ st.2ᶜ)
    (m : ℕ)
    (hm : ∃ st : Finset (Fin n) × Finset (Fin n), st.1.card = m ∧
      0 < minor A st.1 st.2 * minor (shiftPow (R := ℝ) k n) st.1ᶜ st.2ᶜ)
    (hmin : ∀ st : Finset (Fin n) × Finset (Fin n),
      0 < minor A st.1 st.2 * minor (shiftPow (R := ℝ) k n) st.1ᶜ st.2ᶜ → m ≤ st.1.card) :
    (shiftPencil k A).coeff m ≠ 0 ∧ ∀ j < m, (shiftPencil k A).coeff j = 0 := by
  obtain ⟨st₀, hf₀, hpos₀⟩ := hm
  exact Packing.order_eq_min_of_fixed_sign
    (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))) (fun st => st.1.card)
    (fun st => minor A st.1 st.2 * minor (shiftPow (R := ℝ) k n) st.1ᶜ st.2ᶜ)
    (fun m => (-1 : ℝ) ^ (k * (n - m))) (fun st _ => hΔ st)
    (fun m => pow_ne_zero _ (by norm_num)) (shiftPencil k A)
    (shiftPencil_eq_sum k A) m ⟨st₀, Finset.mem_univ st₀, hf₀, hpos₀⟩
    (fun st _ hpos => hmin st hpos)

end LaplaceSet
end EdreiClass
