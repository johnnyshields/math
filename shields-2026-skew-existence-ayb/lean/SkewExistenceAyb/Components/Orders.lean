/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Factorization
import SkewExistenceAyb.Classification.Necessity
import SkewExistenceAyb.Components.ComponentClasses

/-!
# Matching through presentations, the class count and comparisons of the counts

`thm:component-classes` in the form using the presentations and the class size of
`thm:connected`, the row lengths of `sec:components`, and the comparisons and examples of
`subsec:component-counts`: `T ≥ 2^R ≥ U` with the cases of equality, the two examples with
isolated cells, dominoes and corners, and the two functions `h₁h₃ - h₄`, `h₂² - h₄`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing SkewExistenceAyb.Classification MvPolynomial
open scoped Nat

variable {D E C : Diagram}

/-! ### Row and column lengths -/

/-- Equal skew Schur functions have the same column lengths and the same row lengths: the numbers
of cells among the first `k` of their columns, and among the first `k` of their rows, agree. -/
theorem colCount_and_rowCount_eq (hD : IsSkew D) (hE : IsSkew E) (h : cellSchur D = cellSchur E)
    (k : ℕ) : colCount D k = colCount E k
      ∧ colCount (SkewGluing.transpose D) k = colCount (SkewGluing.transpose E) k :=
  ⟨colCount_eq_of_cellSchur_eq hD hE h k,
    colCount_eq_of_cellSchur_eq (isSkew_transpose hD) (isSkew_transpose hE)
      (by rw [cellSchur_transpose, cellSchur_transpose, h]) k⟩

/-! ### Matching by presentations -/

/-- **`thm:component-classes`, matching**: the functions agree exactly when the components can be
matched bijectively so that matched pairs have the presentations of `thm:connected`(i).
Conditional on `thm:connected`(i). -/
theorem cellSchur_eq_iff_matching_presentations (h : ConnectedPresentationStatement)
    (hD : IsSkew D) (hE : IsSkew E) :
    cellSchur D = cellSchur E ↔ ∃ e : edgeComponents D ≃ edgeComponents E, ∀ C,
      ∃ P Q : Presentation, P.IsLegal ∧ P.Related Q ∧ P.Presents C.1 ∧ Q.Presents (e C).1 := by
  rw [cellSchur_eq_iff_exists_matching hD hE]
  refine exists_congr fun e => forall_congr' fun C => ?_
  rw [eq_comm]
  exact h C.1 (e C).1 (isConnectedSkew_component hD C.2) (isConnectedSkew_component hE (e C).2)

/-! ### The class size of the connected theorem -/

theorem below_of_interval {s : Finset ℤ} {a i : ℤ} {c : ℕ} (h : s = Ico a (a + c)) (hi : i ∈ s) :
    below s i = i - a := by
  rw [h, mem_Ico] at hi
  have : ({x ∈ s | x < i} : Finset ℤ) = Ico a i := by
    ext x
    rw [mem_filter, h, mem_Ico, mem_Ico]
    omega
  rw [below, this, Int.card_Ico]
  omega

/-- Compression of a connected skew diagram is a translation. -/
theorem compress_eq_translate (hC : IsConnectedSkew C) :
    ∃ v : ℤ × ℤ, compress C = SkewGluing.translate v C := by
  have hne : C.Nonempty := hC.2.1
  have r := eq_Ico_of_ordConnected (hne.image Prod.fst) fun a ha b hb k h1 h2 => by
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    exact mem_image_of_between hC.2 Prod.fst abs_fst_le_of_adj ha' hb' h1 h2
  have c := eq_Ico_of_ordConnected (hne.image Prod.snd) fun a ha b hb k h1 h2 => by
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    exact mem_image_of_between hC.2 Prod.snd abs_snd_le_of_adj ha' hb' h1 h2
  refine ⟨(-(C.image Prod.fst).min' (hne.image _), -(C.image Prod.snd).min' (hne.image _)), ?_⟩
  refine image_congr fun x hx => ?_
  refine Prod.ext ?_ ?_
  · change below (rowSet C) x.1 = x.1 + _
    rw [below_of_interval (s := rowSet C) r (mem_image_of_mem _ hx)]
    rfl
  · change below (colSet C) x.2 = x.2 + _
    rw [below_of_interval (s := colSet C) c (mem_image_of_mem _ hx)]
    rfl

theorem compress_translate (v : ℤ × ℤ) (C : Diagram) :
    compress (SkewGluing.translate v C) = compress C := by
  have shift : ∀ (s : Finset ℤ) (a i : ℤ), below (s.image (· + a)) (i + a) = below s i := by
    intro s a i
    unfold below
    rw [filter_image, card_image_of_injective _ (add_left_injective a)]
    congr 2
    exact filter_congr fun x _ => add_lt_add_iff_right a
  unfold compress
  conv_lhs => arg 2; unfold SkewGluing.translate
  rw [image_image]
  refine image_congr fun x _ => Prod.ext ?_ ?_
  · change below (rowSet (SkewGluing.translate v C)) (x.1 + v.1) = below (rowSet C) x.1
    rw [rowSet_translate, shift]
  · change below (colSet (SkewGluing.translate v C)) (x.2 + v.2) = below (colSet C) x.2
    rw [colSet_translate, shift]

theorem compress_of_isReduced (h : IsReduced C) : compress C = C := by
  have key : ∀ (s : Finset ℤ) (n : ℕ), s = Ico 0 (n : ℤ) → ∀ i ∈ s, below s i = i := by
    intro s n hs i hi
    rw [below_of_interval (a := 0) (c := n) (by rwa [zero_add]) hi, sub_zero]
  unfold compress
  conv_rhs => rw [← image_id (s := C)]
  refine image_congr fun x hx => Prod.ext ?_ ?_
  · exact key _ _ h.1 _ (mem_image_of_mem _ hx)
  · exact key _ _ h.2 _ (mem_image_of_mem _ hx)

/-- The number of shapes with the function of a connected diagram is the size of its connected
class `𝒞(F)`. -/
theorem classSize_eq_ncard_normalizedSchurClass {F : Diagram} (hF : IsConnectedSkew F) :
    classSize (cellSchur F) = (normalizedSchurClass F).ncard := by
  have image : SkewGluing.normalize '' fiberSet IsShape cellSchur (cellSchur F)
      = normalizedSchurClass F := by
    ext G
    constructor
    · rintro ⟨C, ⟨hC, h⟩, rfl⟩
      refine ⟨isConnectedSkew_translate _ hC.1, (cellSchur_translate _ _).trans h, ?_⟩
      unfold SkewGluing.normalize
      rw [sw_translate hC.1.2.1, add_neg_cancel]
    · rintro ⟨hG, h, hsw⟩
      obtain ⟨v, hv⟩ := compress_eq_translate hG
      refine ⟨compress G, ⟨isShape_compress hG, (cellSchur_compress hG.1).trans h⟩, ?_⟩
      rw [hv, normalize_translate hG.2.1 v]
      unfold SkewGluing.normalize
      rw [hsw, neg_zero]
      ext x
      rw [mem_translate, sub_zero]
  have inj : Set.InjOn SkewGluing.normalize (fiberSet IsShape cellSchur (cellSchur F)) := by
    intro A hA B hB h
    have := congrArg compress h
    unfold SkewGluing.normalize at this
    rwa [compress_translate, compress_translate, compress_of_isReduced hA.1.2,
      compress_of_isReduced hB.1.2] at this
  rw [classSize, ← image, inj.ncard_image]

/-- **`eq:component-count` with the exponents of `thm:connected`(ii)**: there are irreducible
factorizations of the component classes with `T = k!/∏ m! · 2^R`, `R = ∑ m_C r_C`.
Conditional on `thm:connected`(ii). -/
theorem ncard_mates_of_connectedCount (h : ConnectedCountStatement) (hD : IsSkew D) :
    ∃ P : Lambda → Presentation,
      (∀ f ∈ componentFunctions D, ∃ C ∈ edgeComponents D, cellSchur C = f ∧
        IsIrreducibleFactorization (P f).first (P f).marks ∧ (P f).Presents C) ∧
      (mates D).ncard =
        Nat.multinomial (componentFunctions D).toFinset
            (fun f => (componentFunctions D).count f) *
          2 ^ ∑ f ∈ (componentFunctions D).toFinset,
            (componentFunctions D).count f * (P f).asymmetryCount := by
  classical
  have choice : ∀ f, ∃ P : Presentation, f ∈ componentFunctions D →
      ∃ C ∈ edgeComponents D, cellSchur C = f ∧
        IsIrreducibleFactorization P.first P.marks ∧ P.Presents C := by
    intro f
    by_cases hf : f ∈ componentFunctions D
    · obtain ⟨C, hC, e⟩ := Multiset.mem_map.1 hf
      obtain ⟨P, h1, h2⟩ := exists_irreducibleFactorization (isConnectedSkew_component hD hC)
      exact ⟨P, fun _ => ⟨C, hC, e, h1, h2⟩⟩
    · exact ⟨⟨∅, []⟩, fun h => absurd h hf⟩
  choose P hP using choice
  refine ⟨P, hP, ncard_mates_two_pow hD (fun f => (P f).asymmetryCount) fun f hf => ?_⟩
  obtain ⟨C, hC, e, h1, h2⟩ := hP f hf
  rw [← e, classSize_eq_ncard_normalizedSchurClass (isConnectedSkew_component hD hC)]
  exact h C (P (cellSchur C)) (e.symm ▸ h1) (e.symm ▸ h2)

/-! ### `T ≥ 2^R ≥ U` -/

theorem multichoose_le_pow (c m : ℕ) : c.multichoose m ≤ c ^ m := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    induction c with
    | zero => simp
    | succ c ihc =>
      rw [Nat.multichoose_succ_succ]
      have h1 := ih (c + 1)
      have h2 : c ^ (m + 1) + (c + 1) ^ m ≤ (c + 1) ^ (m + 1) := by
        have : c ^ m ≤ (c + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ c) m
        calc c ^ (m + 1) + (c + 1) ^ m = c ^ m * c + (c + 1) ^ m := by rw [pow_succ]
          _ ≤ (c + 1) ^ m * c + (c + 1) ^ m := by
              exact Nat.add_le_add_right (Nat.mul_le_mul_right c this) _
          _ = (c + 1) ^ (m + 1) := by ring
      omega

theorem multichoose_lt_pow {c m : ℕ} (hc : 2 ≤ c) (hm : 2 ≤ m) : c.multichoose m < c ^ m := by
  have step : ∀ m, c.multichoose (m + 2) < c ^ (m + 2) := by
    intro m
    induction c, hc using Nat.le_induction with
    | base =>
      have : (2 : ℕ).multichoose (m + 2) = m + 3 := by
        rw [Nat.multichoose_two]
      rw [this, pow_add]
      have := Nat.lt_two_pow_self (n := m)
      norm_num
      omega
    | succ c hc ih =>
      rw [Nat.multichoose_succ_succ]
      have h1 := multichoose_le_pow (c + 1) (m + 1)
      have h2 : c ^ (m + 2) + (c + 1) ^ (m + 1) ≤ (c + 1) ^ (m + 2) := by
        have : c ^ (m + 1) ≤ (c + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ c) _
        calc c ^ (m + 2) + (c + 1) ^ (m + 1) = c ^ (m + 1) * c + (c + 1) ^ (m + 1) := by
              rw [pow_succ]
          _ ≤ (c + 1) ^ (m + 1) * c + (c + 1) ^ (m + 1) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right c this) _
          _ = (c + 1) ^ (m + 2) := by ring
      exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ih h1) h2
  have := step (m - 2)
  rwa [Nat.sub_add_cancel hm] at this

/-- The ordered factor `∏ c_C ^ m_C`, which is `2^R` when `c_C = 2^{r_C}`. -/
noncomputable def powerCount (D : Diagram) : ℕ :=
  ∏ f ∈ (componentFunctions D).toFinset, classSize f ^ (componentFunctions D).count f

/-- The multiset count `U`. -/
noncomputable def multisetCount (D : Diagram) : ℕ :=
  (msetSet IsShape cellSchur (componentFunctions D)).ncard

/-- **`T ≥ 2^R ≥ U`**. -/
theorem multisetCount_le_powerCount_le (hD : IsSkew D) :
    multisetCount D ≤ powerCount D ∧ powerCount D ≤ (mates D).ncard := by
  constructor
  · rw [multisetCount, ncard_shape_multisets hD]
    exact prod_le_prod' fun f _ => multichoose_le_pow _ _
  · rw [(ncard_mates hD).2]
    exact Nat.le_mul_of_pos_left _ (Nat.multinomial_pos _ _)

/-- The first inequality is strict exactly when more than one type occurs. -/
theorem powerCount_lt_iff (hD : IsSkew D) :
    powerCount D < (mates D).ncard ↔ 1 < (componentFunctions D).toFinset.card := by
  set t := (componentFunctions D).toFinset with ht
  set m := fun f => (componentFunctions D).count f with hm
  have pos : 0 < powerCount D := prod_pos fun f hf =>
    pow_pos (classSize_pos hD f (Multiset.mem_toFinset.1 hf)) _
  rw [(ncard_mates hD).2, ← powerCount, ← ht, ← hm, lt_mul_iff_one_lt_left pos]
  constructor
  · intro h
    by_contra hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (not_lt.1 hc) with h0 | h1
    · rw [card_eq_zero.1 h0] at h
      simp at h
    · obtain ⟨f, hf⟩ := card_eq_one.1 h1
      rw [hf, Nat.multinomial_singleton] at h
      exact lt_irrefl _ h
  · intro h
    obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 h
    have mpos : ∀ f ∈ t, 0 < m f := fun f hf =>
      Multiset.count_pos.2 (Multiset.mem_toFinset.1 hf)
    have split : Nat.multinomial t m
        = (∑ j ∈ t, m j).choose (m f) * Nat.multinomial (t.erase f) m := by
      conv_lhs => rw [← insert_erase hf]
      rw [Nat.multinomial_insert (notMem_erase _ _), add_sum_erase _ _ hf]
    have rest : m g ≤ ∑ j ∈ t.erase f, m j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hfg.symm, hg⟩)
    have two : 2 ≤ (∑ j ∈ t, m j).choose (m f) := by
      rw [← add_sum_erase _ _ hf]
      have a := mpos f hf
      have b := mpos g hg
      have h1 := Nat.choose_le_choose (m f) (show m f + 1 ≤ m f + ∑ j ∈ t.erase f, m j by omega)
      rw [Nat.choose_succ_self_right] at h1
      omega
    rw [split]
    exact lt_of_lt_of_le one_lt_two
      (two.trans (Nat.le_mul_of_pos_right _ (Nat.multinomial_pos _ _)))

/-- The second inequality is strict exactly when a nonsingleton type is repeated. -/
theorem multisetCount_lt_iff (hD : IsSkew D) :
    multisetCount D < powerCount D
      ↔ ∃ f ∈ componentFunctions D, 2 ≤ classSize f ∧ 2 ≤ (componentFunctions D).count f := by
  rw [multisetCount, ncard_shape_multisets hD, powerCount]
  have cpos : ∀ f ∈ (componentFunctions D).toFinset, 0 < classSize f := fun f hf =>
    classSize_pos hD f (Multiset.mem_toFinset.1 hf)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine h.ne (prod_congr rfl fun f hf => ?_)
    have hmem := Multiset.mem_toFinset.1 hf
    have c1 := cpos f hf
    rcases Nat.lt_or_ge (classSize f) 2 with h2 | h2
    · rw [show classSize f = 1 by omega, Nat.multichoose_one, one_pow]
    · have m1 := Multiset.count_pos.2 hmem
      have m2 := hc f hmem h2
      rw [show (componentFunctions D).count f = 1 by omega, Nat.multichoose_one_right, pow_one]
  · rintro ⟨f, hf, h1, h2⟩
    have le : ∀ g ∈ (componentFunctions D).toFinset,
        (classSize g).multichoose ((componentFunctions D).count g)
          ≤ classSize g ^ (componentFunctions D).count g := fun g _ => multichoose_le_pow _ _
    have pos : ∀ g ∈ (componentFunctions D).toFinset,
        0 < (classSize g).multichoose ((componentFunctions D).count g) := fun g hg => by
      rw [Nat.multichoose_eq]
      have := cpos g hg
      exact Nat.choose_pos (by omega)
    have mem : f ∈ (componentFunctions D).toFinset := Multiset.mem_toFinset.2 hf
    rw [← mul_prod_erase _ _ mem, ← mul_prod_erase _ (fun g => classSize g ^ _) mem]
    exact Nat.mul_lt_mul_of_lt_of_le (multichoose_lt_pow h1 h2)
      (prod_le_prod fun g hg => le g (mem_of_mem_erase hg))
      (prod_pos fun g hg => pow_pos (cpos g (mem_of_mem_erase hg)) _)

end SkewExistenceAyb.Components
