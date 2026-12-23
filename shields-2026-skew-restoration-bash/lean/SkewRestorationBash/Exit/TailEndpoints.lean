/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ForestRecognition
import SkewRestorationBash.Exit.SingleFaithfulDiagram
import SkewRestorationBash.SelfRotation

/-!
# Literal tails: the parents are literal when the cut is within the horizon

Under the tail-block form, equal wholes and a literal common tail, the parents are literal
(`tail_endpoints_le`) when the cut `a` satisfies `a ≤ C + 1`, and (`tail_endpoints_two`) when
`a = C + 2` and the parents have equally many rows, with `C = N - a`.

For `a ≤ C + 1` the full prefix coframes agree below `a` and the recognition tests return the
prefix flags.  For `a = C + 2` only the position `a - 1` is undecided: equal row counts and the
literal tail give equal prefix ranks, so the occupancy of the last column agrees; if present,
weak feasibility forces the row `a - 1` too, as a scalar unit whose equation expresses the
coefficient at `a - 1` through the lower ones.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- Strictly decreasing lists with the same set of values are equal. -/
theorem eq_of_strictAnti_image_eq {p : ℕ} {f g : Fin p → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  classical
  have hcard : (Finset.univ.image f).card = p := by
    rw [Finset.card_image_of_injective _ hf.injective]; simp
  have hf' : StrictMono (fun i => f (Fin.rev i)) := fun a b hab => hf (Fin.rev_lt_rev.mpr hab)
  have hg' : StrictMono (fun i => g (Fin.rev i)) := fun a b hab => hg (Fin.rev_lt_rev.mpr hab)
  have e1 := Finset.orderEmbOfFin_unique hcard (f := fun i => f (Fin.rev i))
    (fun x => Finset.mem_image_of_mem f (Finset.mem_univ _)) hf'
  have e2 := Finset.orderEmbOfFin_unique hcard (f := fun i => g (Fin.rev i))
    (fun x => h ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)) hg'
  funext i
  have := congrFun (e1.trans e2.symm) (Fin.rev i)
  simpa using this

/-- Strictly decreasing lists of any lengths with the same set of values have equal lengths and
agree entrywise. -/
theorem eq_of_strictAnti_labels {p q : ℕ} {f : Fin p → ℤ} {g : Fin q → ℤ} (hf : StrictAnti f)
    (hg : StrictAnti g) (h : ∀ u : ℤ, (∃ i, f i = u) ↔ ∃ j, g j = u) :
    ∃ hpq : p = q, ∀ i, f i = g (Fin.cast hpq i) := by
  classical
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact h u
  have hpq : p = q := by
    have h1 : (Finset.univ.image f).card = p := by
      rw [Finset.card_image_of_injective _ hf.injective]; simp
    have h2 : (Finset.univ.image g).card = q := by
      rw [Finset.card_image_of_injective _ hg.injective]; simp
    rw [← h1, ← h2, himg]
  subst hpq
  have := eq_of_strictAnti_image_eq hf hg himg
  exact ⟨rfl, fun i => by simp [this]⟩

/-- Two forests whose lower coframes agree below `T` have the same labels in `(0, T)`. -/
theorem labels_eq_of_truncEq {n n' : ℕ} {I C : Fin n → ℤ} {I' C' : Fin n' → ℤ}
    (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) (hpos : ∀ j, 0 < C j)
    (hI' : StrictAnti I') (hC' : StrictAnti C') (hle' : ∀ i, C' i ≤ I' i)
    (hpos' : ∀ j, 0 < C' j) {T : ℕ} (hT : TruncEq T (srcR I C) (srcR I' C')) {u : ℕ}
    (hu : 0 < u) (huT : u < T) :
    ((∃ j, C j = u) ↔ ∃ j, C' j = u) ∧ ((∃ i, I i = u) ↔ ∃ i, I' i = u) := by
  constructor
  · rw [← srcR_coeff_ne_zero_iff hI hC hle hpos hu, ← srcR_coeff_ne_zero_iff hI' hC' hle' hpos' hu,
      hT u huT]
  · rw [← rowCoeff_srcR_eq_zero_iff hI hC hle hpos hu,
      ← rowCoeff_srcR_eq_zero_iff hI' hC' hle' hpos' hu]
    have : rowCoeff (srcR I C) u = rowCoeff (srcR I' C') u := by
      unfold rowCoeff
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hT k (by have := Finset.mem_range.mp hk; omega)]
    rw [this]

/-- **The parents are literal once the prefix label sets agree.** -/
theorem literal_of_prefix_labels {r r' m : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C')
    (hIa : StrictAnti (I ∘ tailIdx r m h.m_le)) (hIb : StrictAnti (I' ∘ tailIdx r' m h'.m_le))
    (hCa' : StrictAnti (C ∘ tailIdx r m h.m_le)) (hCb : StrictAnti (C' ∘ tailIdx r' m h'.m_le))
    (hlab : ∀ u : ℤ, (∃ i, (I ∘ tailIdx r m h.m_le) i = u) ↔
      ∃ i, (I' ∘ tailIdx r' m h'.m_le) i = u)
    (hlabC : ∀ u : ℤ, (∃ i, (C ∘ tailIdx r m h.m_le) i = u) ↔
      ∃ i, (C' ∘ tailIdx r' m h'.m_le) i = u) :
    ∃ hr : r = r', ∀ i, I i = I' (Fin.cast hr i) ∧ C i = C' (Fin.cast hr i) := by
  obtain ⟨hq, hIe⟩ := eq_of_strictAnti_labels hIa hIb hlab
  obtain ⟨_, hCe⟩ := eq_of_strictAnti_labels hCa' hCb hlabC
  have hrr : r = r' := by have := h.m_le; have := h'.m_le; omega
  refine ⟨hrr, fun i => ?_⟩
  by_cases hi : (i : ℕ) < m
  · obtain ⟨e1, e2⟩ := hsame i i.isLt (by have := i.isLt; omega) hi
    exact ⟨e1, e2⟩
  · have hm := h.m_le
    let t : Fin (r - m) := ⟨i - m, by have := i.isLt; omega⟩
    have hti : tailIdx r m h.m_le t = i := Fin.ext (by simp [tailIdx, t]; omega)
    have hti' : tailIdx r' m h'.m_le (Fin.cast hq t) = Fin.cast hrr i :=
      Fin.ext (by simp [tailIdx, t]; omega)
    constructor
    · have := hIe t
      simp only [Function.comp_apply, hti, hti'] at this
      exact this
    · have := hCe t
      simp only [Function.comp_apply, hti, hti'] at this
      exact this


/-- **The parents are literal once the prefix coframes agree below `a`.** -/
theorem literal_of_prefix_truncEq {r r' m : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C')
    (hpre : TruncEq a (srcR (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le))
      (srcR (I' ∘ tailIdx r' m h'.m_le) (C' ∘ tailIdx r' m h'.m_le))) :
    ∃ hr : r = r', ∀ i, I i = I' (Fin.cast hr i) ∧ C i = C' (Fin.cast hr i) := by
  -- the prefix forests
  have hIa : StrictAnti (I ∘ tailIdx r m h.m_le) := h.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCa' : StrictAnti (C ∘ tailIdx r m h.m_le) := h.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hIb : StrictAnti (I' ∘ tailIdx r' m h'.m_le) :=
    h'.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCb : StrictAnti (C' ∘ tailIdx r' m h'.m_le) :=
    h'.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hlea : ∀ i, (C ∘ tailIdx r m h.m_le) i ≤ (I ∘ tailIdx r m h.m_le) i := fun i => h.le _
  have hleb : ∀ i, (C' ∘ tailIdx r' m h'.m_le) i ≤ (I' ∘ tailIdx r' m h'.m_le) i :=
    fun i => h'.le _
  have hposa : ∀ j, 0 < (C ∘ tailIdx r m h.m_le) j := fun j => h.pos _
  have hposb : ∀ j, 0 < (C' ∘ tailIdx r' m h'.m_le) j := fun j => h'.pos _
  -- the labels of the two prefixes are the same, all lying in `(0, a)`
  have hlab : ∀ u : ℤ, (∃ i, (I ∘ tailIdx r m h.m_le) i = u) ↔
      ∃ i, (I' ∘ tailIdx r' m h'.m_le) i = u := by
    intro u
    constructor
    · rintro ⟨i, rfl⟩
      have h1 := h.pre_rows (tailIdx r m h.m_le i) (by simp [tailIdx])
      have h2 := h.pos (tailIdx r m h.m_le i)
      have h3 := h.le (tailIdx r m h.m_le i)
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (I ∘ tailIdx r m h.m_le) i :=
        ⟨((I ∘ tailIdx r m h.m_le) i).toNat, by simp only [Function.comp_apply]; omega⟩
      have hl := labels_eq_of_truncEq hIa hCa' hlea hposa hIb hCb hleb hposb hpre
        (u := u') (by simp only [Function.comp_apply] at hu'; omega)
        (by simp only [Function.comp_apply] at hu'; omega)
      obtain ⟨i', hi'⟩ := hl.2.mp ⟨i, hu'.symm⟩
      exact ⟨i', by rw [← hu']; exact_mod_cast hi'⟩
    · rintro ⟨i, rfl⟩
      have h1 := h'.pre_rows (tailIdx r' m h'.m_le i) (by simp [tailIdx])
      have h2 := h'.pos (tailIdx r' m h'.m_le i)
      have h3 := h'.le (tailIdx r' m h'.m_le i)
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (I' ∘ tailIdx r' m h'.m_le) i :=
        ⟨((I' ∘ tailIdx r' m h'.m_le) i).toNat, by simp only [Function.comp_apply]; omega⟩
      have hl := labels_eq_of_truncEq hIa hCa' hlea hposa hIb hCb hleb hposb hpre
        (u := u') (by simp only [Function.comp_apply] at hu'; omega)
        (by simp only [Function.comp_apply] at hu'; omega)
      obtain ⟨i', hi'⟩ := hl.2.mpr ⟨i, hu'.symm⟩
      exact ⟨i', by rw [← hu']; exact_mod_cast hi'⟩
  have hlabC : ∀ u : ℤ, (∃ i, (C ∘ tailIdx r m h.m_le) i = u) ↔
      ∃ i, (C' ∘ tailIdx r' m h'.m_le) i = u := by
    intro u
    constructor
    · rintro ⟨i, rfl⟩
      have h1 := h.pre_cols (tailIdx r m h.m_le i) (by simp [tailIdx])
      have h2 := h.pos (tailIdx r m h.m_le i)
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (C ∘ tailIdx r m h.m_le) i :=
        ⟨((C ∘ tailIdx r m h.m_le) i).toNat, by simp only [Function.comp_apply]; omega⟩
      have hl := labels_eq_of_truncEq hIa hCa' hlea hposa hIb hCb hleb hposb hpre
        (u := u') (by simp only [Function.comp_apply] at hu'; omega)
        (by simp only [Function.comp_apply] at hu'; omega)
      obtain ⟨i', hi'⟩ := hl.1.mp ⟨i, hu'.symm⟩
      exact ⟨i', by rw [← hu']; exact_mod_cast hi'⟩
    · rintro ⟨i, rfl⟩
      have h1 := h'.pre_cols (tailIdx r' m h'.m_le i) (by simp [tailIdx])
      have h2 := h'.pos (tailIdx r' m h'.m_le i)
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (C' ∘ tailIdx r' m h'.m_le) i :=
        ⟨((C' ∘ tailIdx r' m h'.m_le) i).toNat, by simp only [Function.comp_apply]; omega⟩
      have hl := labels_eq_of_truncEq hIa hCa' hlea hposa hIb hCb hleb hposb hpre
        (u := u') (by simp only [Function.comp_apply] at hu'; omega)
        (by simp only [Function.comp_apply] at hu'; omega)
      obtain ⟨i', hi'⟩ := hl.1.mpr ⟨i, hu'.symm⟩
      exact ⟨i', by rw [← hu']; exact_mod_cast hi'⟩
  exact literal_of_prefix_labels h h' hsame hIa hIb hCa' hCb hlab hlabC

/-- **`hi:tail-endpoints`, the range `a ≤ C + 1`.**  Under the tail-block form with equal wholes
and a literal common tail, the parents are literal. -/
theorem tail_endpoints_le {r r' m Cc : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C') (hCa : (a : ℤ) + Cc = N)
    (hF : srcF I C N = srcF I' C' N) (ha : 1 ≤ a) (hle : a ≤ Cc + 1) :
    ∃ hr : r = r', ∀ i, I i = I' (Fin.cast hr i) ∧ C i = C' (Fin.cast hr i) := by
  have hT := tail_srcR_truncEq h h' hsame hCa hF ha
  have hp := tail_srcR_prefix_truncEq h ha
  have hp' := tail_srcR_prefix_truncEq h' ha
  exact literal_of_prefix_truncEq h h' hsame fun t ht =>
    ((hp t ht).symm.trans (hT t (by omega))).trans (hp' t ht)


/-- A finite set of integers bounded by `s` has the elements below `s` plus at most `s`. -/
theorem card_eq_filter_lt_add (A : Finset ℤ) (s : ℤ) (h : ∀ x ∈ A, x ≤ s) :
    A.card = (A.filter (· < s)).card + if s ∈ A then 1 else 0 := by
  classical
  by_cases hs : s ∈ A
  · rw [if_pos hs]
    have : A = insert s (A.filter (· < s)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_or_eq_of_le (h x hx) with hlt | heq
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl heq
      · rintro (rfl | ⟨hx, -⟩)
        · exact hs
        · exact hx
    conv_lhs => rw [this]
    rw [Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hs, add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨hx, lt_of_le_of_ne (h x hx) (fun e => hs (e ▸ hx))⟩
    · exact And.left

/-- Equal numbers of columns, all at most `s`, agreeing below `s`: the occupancy of `s` agrees. -/
theorem col_occupancy_eq {p p' : ℕ} {s : ℕ} {C : Fin p → ℤ} {C' : Fin p' → ℤ}
    (hC : StrictAnti C) (hC' : StrictAnti C') (hle : ∀ j, C j ≤ s) (hle' : ∀ j, C' j ≤ s)
    (hpp : p = p')
    (hlow : ∀ u : ℤ, u < s → ((∃ j, C j = u) ↔ ∃ j, C' j = u)) :
    (∃ j, C j = s) ↔ ∃ j, C' j = s := by
  classical
  have hA := card_eq_filter_lt_add (Finset.univ.image C) s (fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hle j)
  have hA' := card_eq_filter_lt_add (Finset.univ.image C') s (fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hle' j)
  have hcard : (Finset.univ.image C).card = (Finset.univ.image C').card := by
    rw [Finset.card_image_of_injective _ hC.injective,
      Finset.card_image_of_injective _ hC'.injective]
    simp [hpp]
  have hB : (Finset.univ.image C).filter (· < (s : ℤ)) =
      (Finset.univ.image C').filter (· < (s : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxs⟩
      exact ⟨(hlow x hxs).mp hx, hxs⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨(hlow x hxs).mpr hx, hxs⟩
  rw [hA, hA', hB] at hcard
  have hmem : ∀ {q : ℕ} (f : Fin q → ℤ), ((s : ℤ) ∈ Finset.univ.image f) ↔ ∃ j, f j = s := by
    intro q f
    simp
  rw [← hmem C, ← hmem C']
  by_cases h1 : (s : ℤ) ∈ Finset.univ.image C <;> by_cases h2 : (s : ℤ) ∈ Finset.univ.image C' <;>
    simp_all

/-- The scalar unit equation: if the test vanishes at `s` for two series that agree below `s`, they
agree at `s`. -/
theorem coeff_eq_of_rowCoeff_zero {G G' : Polynomial LamK} {s : ℕ} (h0 : rowCoeff G s = 0)
    (h0' : rowCoeff G' s = 0) (hlow : ∀ k < s, G.coeff k = G'.coeff k) :
    G.coeff s = G'.coeff s := by
  unfold rowCoeff at h0 h0'
  rw [Finset.sum_range_succ] at h0 h0'
  have hs : ((s : ℤ) - ((s : ℕ) : ℤ)) = 0 := sub_self _
  rw [hs, hh_zero, map_one, one_mul] at h0 h0'
  have : ∑ k ∈ Finset.range s, iota (hh ((s : ℤ) - k)) * G.coeff k =
      ∑ k ∈ Finset.range s, iota (hh ((s : ℤ) - k)) * G'.coeff k :=
    Finset.sum_congr rfl fun k hk => by rw [hlow k (Finset.mem_range.mp hk)]
  linear_combination h0 - h0' - this


/-- **`hi:tail-endpoints`, the case `a = C + 2`.**  Only the position `a - 1` is undecided.  Equal
row counts and the literal tail give equal prefix ranks, so the occupancy of the last column
agrees; if present, weak feasibility forces the row `a - 1` too, and the scalar unit equation
`[z^{a-1}] G = -h_{a-1} - ∑_{0<c<a-1} h_{a-1-c} [z^c] G` fixes the coefficient. -/
theorem tail_endpoints_two {r r' m Cc : ℕ} {N : ℤ} {a : ℕ} {I C : Fin r → ℤ}
    {I' C' : Fin r' → ℤ} (h : TailBlock N a I C m) (h' : TailBlock N a I' C' m)
    (hsame : SameTail m I C I' C') (hCa : (a : ℤ) + Cc = N)
    (hF : srcF I C N = srcF I' C' N) (ha : a = Cc + 2) (hrr : r = r') :
    ∃ hr : r = r', ∀ i, I i = I' (Fin.cast hr i) ∧ C i = C' (Fin.cast hr i) := by
  have ha1 : 1 ≤ a := by omega
  have hT := tail_srcR_truncEq h h' hsame hCa hF ha1
  have hp := tail_srcR_prefix_truncEq h ha1
  have hp' := tail_srcR_prefix_truncEq h' ha1
  set s : ℕ := Cc + 1 with hs
  have hlow : ∀ t < s, (srcR (I ∘ tailIdx r m h.m_le) (C ∘ tailIdx r m h.m_le)).coeff t =
      (srcR (I' ∘ tailIdx r' m h'.m_le) (C' ∘ tailIdx r' m h'.m_le)).coeff t := fun t ht =>
    ((hp t (by omega)).symm.trans (hT t ht)).trans (hp' t (by omega))
  have hIa : StrictAnti (I ∘ tailIdx r m h.m_le) := h.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCa' : StrictAnti (C ∘ tailIdx r m h.m_le) := h.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hIb : StrictAnti (I' ∘ tailIdx r' m h'.m_le) :=
    h'.anti_I.comp_strictMono (tailIdx_strictMono _)
  have hCb : StrictAnti (C' ∘ tailIdx r' m h'.m_le) :=
    h'.anti_C.comp_strictMono (tailIdx_strictMono _)
  have hlea : ∀ i, (C ∘ tailIdx r m h.m_le) i ≤ (I ∘ tailIdx r m h.m_le) i := fun i => h.le _
  have hleb : ∀ i, (C' ∘ tailIdx r' m h'.m_le) i ≤ (I' ∘ tailIdx r' m h'.m_le) i :=
    fun i => h'.le _
  have hposa : ∀ j, 0 < (C ∘ tailIdx r m h.m_le) j := fun j => h.pos _
  have hposb : ∀ j, 0 < (C' ∘ tailIdx r' m h'.m_le) j := fun j => h'.pos _
  have hCs : ∀ j, (C ∘ tailIdx r m h.m_le) j ≤ s := fun j => by
    have := h.pre_cols (tailIdx r m h.m_le j) (by simp [tailIdx]); simp only [Function.comp_apply]
    omega
  have hCs' : ∀ j, (C' ∘ tailIdx r' m h'.m_le) j ≤ s := fun j => by
    have := h'.pre_cols (tailIdx r' m h'.m_le j) (by simp [tailIdx]); simp only [Function.comp_apply]
    omega
  have hIs : ∀ j, (I ∘ tailIdx r m h.m_le) j ≤ s := fun j => by
    have := h.pre_rows (tailIdx r m h.m_le j) (by simp [tailIdx]); simp only [Function.comp_apply]
    omega
  have hIs' : ∀ j, (I' ∘ tailIdx r' m h'.m_le) j ≤ s := fun j => by
    have := h'.pre_rows (tailIdx r' m h'.m_le j) (by simp [tailIdx]); simp only [Function.comp_apply]
    omega
  have hlab := fun (u : ℕ) (hu : 0 < u) (hus : u < s) =>
    labels_eq_of_truncEq hIa hCa' hlea hposa hIb hCb hleb hposb (T := s) hlow hu hus
  have hocc : (∃ j, (C ∘ tailIdx r m h.m_le) j = (s : ℤ)) ↔
      ∃ j, (C' ∘ tailIdx r' m h'.m_le) j = (s : ℤ) := by
    refine col_occupancy_eq hCa' hCb hCs hCs' (by have := h.m_le; have := h'.m_le; omega)
      (fun u hu => ?_)
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (C ∘ tailIdx r m h.m_le) j :=
        ⟨_, Int.toNat_of_nonneg (hposa j).le⟩
      have hl := hlab u' (by have := hposa j; omega) (by omega)
      obtain ⟨j', hj'⟩ := hl.1.mp ⟨j, hu'.symm⟩
      exact ⟨j', by rw [← hu']; exact_mod_cast hj'⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = (C' ∘ tailIdx r' m h'.m_le) j :=
        ⟨_, Int.toNat_of_nonneg (hposb j).le⟩
      have hl := hlab u' (by have := hposb j; omega) (by omega)
      obtain ⟨j', hj'⟩ := hl.1.mpr ⟨j, hu'.symm⟩
      exact ⟨j', by rw [← hu']; exact_mod_cast hj'⟩
  have hs0 : 0 < s := by omega
  refine literal_of_prefix_truncEq h h' hsame (fun t ht => ?_)
  rcases Nat.lt_or_ge t s with hts | hts
  · exact hlow t hts
  · have hteq : t = s := by omega
    rw [hteq]
    by_cases hc : ∃ j, (C ∘ tailIdx r m h.m_le) j = (s : ℤ)
    · -- the scalar unit: the row at `t` is forced, and the test vanishes at `t`
      have hc' := hocc.mp hc
      obtain ⟨j, hj⟩ := hc
      obtain ⟨j', hj'⟩ := hc'
      have hi : ∃ i, (I ∘ tailIdx r m h.m_le) i = (s : ℤ) :=
        ⟨j, le_antisymm (hIs j) (hj ▸ hlea j)⟩
      have hi' : ∃ i, (I' ∘ tailIdx r' m h'.m_le) i = (s : ℤ) :=
        ⟨j', le_antisymm (hIs' j') (hj' ▸ hleb j')⟩
      have e1 := (rowCoeff_srcR_eq_zero_iff hIa hCa' hlea hposa hs0).mpr hi
      have e2 := (rowCoeff_srcR_eq_zero_iff hIb hCb hleb hposb hs0).mpr hi'
      exact coeff_eq_of_rowCoeff_zero e1 e2 hlow
    · have hc' : ¬ ∃ j, (C' ∘ tailIdx r' m h'.m_le) j = (s : ℤ) := fun hh => hc (hocc.mpr hh)
      have z1 := (srcR_coeff_ne_zero_iff hIa hCa' hlea hposa hs0).not.mpr hc
      have z2 := (srcR_coeff_ne_zero_iff hIb hCb hleb hposb hs0).not.mpr hc'
      simp only [not_not] at z1 z2
      rw [z1, z2]


/-- The monic whole of a profile is determined by its whole and its span. -/
theorem profileMonicWhole_eq_of_whole {r r' : ℕ} (P : Profile r) (P' : Profile r')
    (hwhole : P.schur = P'.schur) (hN : P.xi 0 = P'.xi 0) :
    srcF (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) =
      srcF (wholeProperRowFlags P') (wholeProperColFlags P') (P'.xi 0) := by
  obtain ⟨N, hNP⟩ := Bridge.exists_top_index P
  have hNP' : ((N : ℕ) : ℤ) = P'.xi 0 := hNP.trans hN
  have e1 := profile_monic_whole_eq_div P N hNP
  have e2 := profile_monic_whole_eq_div P' N hNP'
  have h1 : profileMonicWhole P = srcF (wholeProperRowFlags P) (wholeProperColFlags P) (P.xi 0) := rfl
  have h2 : profileMonicWhole P' =
      srcF (wholeProperRowFlags P') (wholeProperColFlags P') (P'.xi 0) := rfl
  rw [← h1, ← h2, e1, e2, hwhole]

/-- **`hi:tail-endpoints` for actual whole-equal connected parents, `a ≤ C + 2`.**  The parents of
span `N = a + C`, with the same literal proper tail in the block form at the cut `a`, are literal
when `a ≤ C + 1`, and when `a = C + 2` and they have the same number of rows. -/
theorem tail_endpoints_profiles {r r' m Cc : ℕ} {a : ℕ} (P : Profile r) (P' : Profile r')
    (hwhole : P.schur = P'.schur) (hN : P.xi 0 = P'.xi 0)
    (h : TailBlock (P.xi 0) a (wholeProperRowFlags P) (wholeProperColFlags P) m)
    (h' : TailBlock (P.xi 0) a (wholeProperRowFlags P') (wholeProperColFlags P') m)
    (hsame : SameTail m (wholeProperRowFlags P) (wholeProperColFlags P)
      (wholeProperRowFlags P') (wholeProperColFlags P'))
    (hCa : (a : ℤ) + Cc = P.xi 0) (ha : 1 ≤ a) (hCle : a ≤ Cc + 1 ∨ (a = Cc + 2 ∧ r = r')) :
    ∃ hr : r = r', ∀ i, wholeProperRowFlags P i = wholeProperRowFlags P' (Fin.cast hr i) ∧
      wholeProperColFlags P i = wholeProperColFlags P' (Fin.cast hr i) := by
  have hF := profileMonicWhole_eq_of_whole P P' hwhole hN
  rw [← hN] at hF
  rcases hCle with hle | ⟨ha2, hrr⟩
  · exact tail_endpoints_le h h' hsame hCa hF ha hle
  · exact tail_endpoints_two h h' hsame hCa hF ha2 hrr

end SkewRestorationBash
