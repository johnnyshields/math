/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Descent.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Cuts
import SkewRibbonAYB.RibbonWeight

/-!
# Descent on outer ribbons

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:outer-descent`
(`prop:paired-lists`).

Ribbons are carried by their lists of parts.  `FactorPaired β γ` says that `β` and `γ` have ordered
product presentations `β = α₁ ∘ ⋯ ∘ α_r`, `γ = α₁' ∘ ⋯ ∘ α_r'` whose corresponding factors are
equal or reversals of one another (`compProd` is the right-nested product, and `compProd []` is
the unit `(1)`).  Sufficiency uses the substitution laws of `sec:cuts`.  Necessity is the strong
induction on the weight; it takes `thm:common-inner` as the explicit hypothesis
`CommonInnerStatement`, the binder `hcommon` of `factorPaired_of_Gparts_eq`, `paired_lists` and
`paired_lists_ribbon`, which `Assembly.common_inner_unconditional` supplies.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- The statement of `thm:common-inner` in cut-set form.  Let `F, H` be connected ribbons of the
same weight `N` (cut sets) with equal Schur functions (equal unsigned inventories), neither a
translate nor a rotation of one another (`H ∉ {F, F*}`).  Then there are `H' ∈ {H, H*}` and ribbons
`δ, ζ, ε` of weights `m, m, p` (cut sets `A, Z, E`), each of weight at least three and strictly less
than `N`, with `F = δ ∘ ε`, `H' = ζ ∘ ε` and `G_δ = G_ζ`. -/
def CommonInnerStatement : Prop :=
  ∀ (N : ℕ) (F H : Finset ℕ), IsCutSet N F → IsCutSet N H → G N F = G N H →
    H ≠ F → H ≠ revCuts N F →
    ∃ H' : Finset ℕ, (H' = H ∨ H' = revCuts N H) ∧
      ∃ (m p : ℕ) (A Z E : Finset ℕ), m * p = N ∧ 3 ≤ m ∧ m < N ∧ 3 ≤ p ∧ p < N ∧
        IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet p E ∧
        F = compCuts m A p E ∧ H' = compCuts m Z p E ∧ G m A = G m Z

/-- The list presentation predicate of `prop:paired-lists`: `β` and `γ` have ordered product
presentations `β = α₁ ∘ ⋯ ∘ α_r` and `γ = α₁' ∘ ⋯ ∘ α_r'` with the same number of factors, each
factor of the second equal to or the reversal of the corresponding factor of the first. -/
def FactorPaired (β γ : List ℕ) : Prop :=
  ∃ αs βs : List (List ℕ), IsFactorList αs ∧ β = compProd αs ∧ γ = compProd βs ∧
    List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs βs

/-! ### Elementary facts on `compProd` -/

lemma compose_one_right {α : List ℕ} (hα : IsParts α) : compose α [1] = α := by
  induction α with
  | nil => rfl
  | cons a α ih =>
    have ha := head_pos hα
    rw [compose_cons, ih (isParts_tail hα)]
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have : ∀ k : ℕ, nearPow [1] (k + 1) = [k + 1] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [nearPow_succ, ih]; rfl
    rw [this]; rfl

lemma compose_one_left {ε : List ℕ} : compose [1] ε = ε := by
  simp [compose]

lemma compProd_singleton {α : List ℕ} (hα : IsParts α) : compProd [α] = α := by
  simp [compProd, compose_one_right hα]

lemma compProd_append_singleton (as : List (List ℕ)) (h : IsFactorList as) {ε : List ℕ}
    (hε : IsParts ε) : compProd (as ++ [ε]) = compose (compProd as) ε :=
  match as, h, ε, hε with
  | [], _, ε, hε => by simp [compProd, compose_one_left, compose_one_right hε]
  | a :: as, h, ε, hε => by
    obtain ⟨ha, has⟩ := isFactorList_cons.mp h
    have ih := compProd_append_singleton as has hε
    obtain ⟨hp, _⟩ := isParts_compProd' has
    rw [List.cons_append, compProd, ih, compProd, compose_assoc ha.1 hp hε]

lemma compProd_reverse (βs : List (List ℕ)) (h : IsFactorList βs) :
    (compProd βs).reverse = compProd (βs.map List.reverse) :=
  match βs, h with
  | [], _ => by simp [compProd]
  | b :: bs, h => by
    obtain ⟨hb, hbs⟩ := isFactorList_cons.mp h
    obtain ⟨hp, _⟩ := isParts_compProd' hbs
    rw [compProd, compose_reverse hb.1 hp, compProd_reverse bs hbs, List.map_cons, compProd]

/-! ### Sufficiency -/

lemma forall₂_append' {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β} {a : α} {b : β}
    (h : List.Forall₂ R as bs) (hab : R a b) : List.Forall₂ R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => simpa using hab
  | cons h _ ih => exact List.Forall₂.cons h ih

lemma isFactorList_of_rel {αs βs : List (List ℕ)} (hα : IsFactorList αs)
    (h : List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs βs) : IsFactorList βs := by
  induction h with
  | nil => exact isFactorList_nil
  | @cons a b as bs hab _ ih =>
    obtain ⟨ha, has⟩ := isFactorList_cons.mp hα
    refine isFactorList_cons.mpr ⟨?_, ih has⟩
    rcases hab with rfl | rfl
    · exact ha
    · exact ⟨fun x hx => ha.1 x (List.mem_reverse.mp hx), by simpa using ha.2⟩

lemma rel_map_reverse' {αs βs : List (List ℕ)}
    (h : List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs βs) :
    List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs (βs.map List.reverse) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b as bs hab _ ih =>
    refine List.Forall₂.cons ?_ ih
    rcases hab with rfl | rfl
    · right; rfl
    · left; simp

lemma exists_flags {αs βs : List (List ℕ)}
    (h : List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs βs) :
    ∃ fl : List Bool, fl.length = αs.length ∧ βs = reverseFactors fl αs := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a b as bs hab _ ih =>
    obtain ⟨fl, hl, hfl⟩ := ih
    rcases hab with rfl | rfl
    · refine ⟨false :: fl, by simp [hl], ?_⟩
      simp only [reverseFactors, List.zipWith_cons_cons, revIf, Bool.false_eq_true, ↓reduceIte,
        List.cons.injEq, true_and] at hfl ⊢
      exact hfl
    · refine ⟨true :: fl, by simp [hl], ?_⟩
      simp only [reverseFactors, List.zipWith_cons_cons, revIf, ↓reduceIte, List.cons.injEq,
        true_and] at hfl ⊢
      exact hfl

/-- `prop:paired-lists`, sufficiency: factor-paired ribbons have equal inventories and equal
substitution maps (by `prop:substitution`). -/
theorem FactorPaired.gparts_eq {β γ : List ℕ} (h : FactorPaired β γ) : Gparts β = Gparts γ := by
  obtain ⟨αs, βs, hα, rfl, rfl, hrel⟩ := h
  obtain ⟨fl, hl, rfl⟩ := exists_flags hrel
  exact (Gparts_compProd_reverseFactors hα hl).symm

theorem FactorPaired.psiParts_eq {β γ : List ℕ} (h : FactorPaired β γ) :
    PsiParts β = PsiParts γ := by
  obtain ⟨αs, βs, hα, rfl, rfl, hrel⟩ := h
  obtain ⟨fl, hl, rfl⟩ := exists_flags hrel
  exact (PsiParts_compProd_reverseFactors hα hl).symm

/-- Factor-paired ribbons have equal ribbon Schur functions. -/
theorem FactorPaired.ribbonParts_eq {β γ : List ℕ} (h : FactorPaired β γ) :
    ribbonParts β = ribbonParts γ := by
  obtain ⟨αs, βs, hα, rfl, rfl, hrel⟩ := h
  obtain ⟨fl, hl, rfl⟩ := exists_flags hrel
  exact (ribbonParts_compProd_reverseFactors hα hl).symm

/-! ### Equal inventories have equal weight -/

/-- The specialization `h_j ↦ t^j`. -/
noncomputable def weightHom : Lam →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ)) fun j : ℕ+ => Polynomial.X ^ (j : ℕ)

lemma weightHom_hgen (j : ℕ) : weightHom (hgen j) = Polynomial.X ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hgen]
  · have h1 : hgen j = MvPolynomial.X (Nat.toPNat j hj) := by simp [hgen, hj]; rfl
    rw [h1, weightHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    simp [Nat.toPNat]

lemma prod_X_pow_map (M : Multiset ℕ) :
    (M.map fun j => (Polynomial.X : Polynomial ℤ) ^ j).prod = Polynomial.X ^ M.sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih => simp [ih, pow_add]

lemma weightHom_G {n : ℕ} {S : Finset ℕ} (hS : IsCutSet n S) :
    weightHom (G n S) = Polynomial.monomial n ((2 : ℤ) ^ S.card) := by
  unfold G
  rw [map_sum]
  have : ∀ T ∈ S.powerset, weightHom (((gaps n T).map hgen).prod)
      = (Polynomial.X : Polynomial ℤ) ^ n := by
    intro T hT
    have hT' : IsCutSet n T := fun x hx => hS (Finset.mem_powerset.mp hT hx)
    rw [map_multiset_prod, Multiset.map_map]
    have : ((gaps n T).map (weightHom ∘ hgen)) = (gaps n T).map fun j => Polynomial.X ^ j :=
      Multiset.map_congr rfl fun j _ => weightHom_hgen j
    rw [this, prod_X_pow_map, sum_gaps hT']
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
    ← Polynomial.C_eq_natCast, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp

/-- Equal unsigned inventories of ribbons have equal weight. -/
theorem weight_eq_of_G_eq {n n' : ℕ} {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n' S')
    (h : G n S = G n' S') : n = n' := by
  have := congrArg weightHom h
  rw [weightHom_G hS, weightHom_G hS'] at this
  have h2 := congrArg (fun p => p.coeff n) this
  simp only [Polynomial.coeff_monomial] at h2
  by_contra hne
  have h3 : ¬ (n' = n) := fun h => hne h.symm
  simp only [ite_true, h3, ite_false] at h2
  exact pow_ne_zero _ (by norm_num) h2

theorem weight_eq_of_Gparts_eq {β γ : List ℕ} (hβ : IsParts β) (hγ : IsParts γ)
    (h : Gparts β = Gparts γ) : β.sum = γ.sum :=
  weight_eq_of_G_eq (partsCuts_isCutSet hβ) (partsCuts_isCutSet hγ) h

/-! ### Necessity: strong induction on the weight -/

lemma compose_eq_of_cuts {m p : ℕ} {δ ε : List ℕ} {A E : Finset ℕ} (hδ : IsParts δ)
    (hε : IsParts ε) (hδs : δ.sum = m) (hεs : ε.sum = p) (hδc : partsCuts δ = A)
    (hεc : partsCuts ε = E) (hp : 0 < p) {l : List ℕ} (hl : IsParts l) (hls : l.sum = m * p)
    (hc : partsCuts l = compCuts m A p E) : l = compose δ ε := by
  have hε0 : ε ≠ [] := by rintro rfl; simp at hεs; omega
  apply partsCuts_injective hl (isParts_compose hε)
  · rw [sum_compose, hδs, hεs, hls]
  · rw [partsCuts_compose hδ hε0, hδs, hεs, hδc, hεc, hc]

/-- `prop:paired-lists`, necessity, by strong induction on the weight `N`.  The binder `hcommon`
is `thm:common-inner`, produced by `Assembly.common_inner_unconditional`. -/
theorem factorPaired_of_Gparts_eq (hcommon : CommonInnerStatement) (N : ℕ) (β γ : List ℕ)
    (hβ : IsParts β) (hγ : IsParts γ) (hβ0 : β ≠ []) (hγ0 : γ ≠ []) (hN : β.sum = N)
    (hG : Gparts β = Gparts γ) : FactorPaired β γ := by
  induction N using Nat.strong_induction_on generalizing β γ with
  | _ N ih =>
  have hsum : γ.sum = N := by rw [← hN]; exact (weight_eq_of_Gparts_eq hβ hγ hG).symm
  have hNpos : 0 < N := hN ▸ sum_pos_of_ne_nil hβ hβ0
  by_cases hid : γ = β
  · subst hid
    exact ⟨[γ], [γ], by
      intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact ⟨hβ, hβ0⟩,
      (compProd_singleton hβ).symm, (compProd_singleton hβ).symm, by simp⟩
  by_cases hrev : γ = β.reverse
  · subst hrev
    refine ⟨[β], [β.reverse], ?_, (compProd_singleton hβ).symm, ?_, by simp⟩
    · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact ⟨hβ, hβ0⟩
    · exact (compProd_singleton (fun x hx => hβ x (List.mem_reverse.mp hx))).symm
  -- generic case: common inner factor
  have hFc := partsCuts_isCutSet hβ
  have hHc := partsCuts_isCutSet hγ
  rw [hN] at hFc
  rw [hsum] at hHc
  have hGcut : G N (partsCuts β) = G N (partsCuts γ) := by
    simpa only [Gparts, hN, hsum] using hG
  have hne1 : partsCuts γ ≠ partsCuts β :=
    fun h => hid (partsCuts_injective hγ hβ (by rw [hN, hsum]) h)
  have hne2 : partsCuts γ ≠ revCuts N (partsCuts β) := by
    intro h
    apply hrev
    refine partsCuts_injective hγ (fun x hx => hβ x (List.mem_reverse.mp hx)) ?_ ?_
    · simp [hN, hsum]
    · rw [partsCuts_reverse hβ, hN]; exact h
  obtain ⟨H', hH', m, p, A, Z, E, hmp, hm3, hmN, hp3, hpN, hA, hZ, hE, hF, hH'c, hGAZ⟩ :=
    hcommon N _ _ hFc hHc hGcut hne1 hne2
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := by omega
  obtain ⟨δ, hδ, hδs, hδc⟩ := exists_parts_of_isCutSet m A hA
  obtain ⟨ζ, hζ, hζs, hζc⟩ := exists_parts_of_isCutSet m Z hZ
  obtain ⟨ε, hε, hεs, hεc⟩ := exists_parts_of_isCutSet p E hE
  have hδ0 : δ ≠ [] := by rintro rfl; simp at hδs; omega
  have hζ0 : ζ ≠ [] := by rintro rfl; simp at hζs; omega
  have hε0 : ε ≠ [] := by rintro rfl; simp at hεs; omega
  have hβe : β = compose δ ε :=
    compose_eq_of_cuts hδ hε hδs hεs hδc hεc hp0 hβ (by rw [hN, hmp]) hF
  -- the aligned mate
  set γ' : List ℕ := if H' = partsCuts γ then γ else γ.reverse with hγ'
  have hγ'p : IsParts γ' := by
    rw [hγ']; split_ifs
    · exact hγ
    · exact fun x hx => hγ x (List.mem_reverse.mp hx)
  have hγ's : γ'.sum = m * p := by
    rw [hγ']; split_ifs <;> simp [hsum, hmp]
  have hγ'c : partsCuts γ' = compCuts m Z p E := by
    rw [← hH'c, hγ']
    split_ifs with h
    · exact h.symm
    · rw [partsCuts_reverse hγ, hsum]
      rcases hH' with h' | h'
      · exact absurd h' h
      · exact h'.symm
  have hγ'e : γ' = compose ζ ε :=
    compose_eq_of_cuts hζ hε hζs hεs hζc hεc hp0 hγ'p hγ's hγ'c
  have hGδζ : Gparts δ = Gparts ζ := by
    unfold Gparts; rw [hδs, hζs, hδc, hζc]; exact hGAZ
  obtain ⟨αs, βs, hαs, hδe, hζe, hrel⟩ :=
    ih m hmN δ ζ hδ hζ hδ0 hζ0 hδs hGδζ
  have hεf : IsFactorList [ε] := fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact ⟨hε, hε0⟩
  have hβs : IsFactorList βs := isFactorList_of_rel hαs hrel
  have hFP : FactorPaired β γ' := by
    refine ⟨αs ++ [ε], βs ++ [ε], ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hαs a h
      · exact hεf a h
    · rw [hβe, hδe, compProd_append_singleton αs hαs hε]
    · rw [hγ'e, hζe, compProd_append_singleton βs hβs hε]
    · exact forall₂_append' hrel (Or.inl rfl)
  by_cases hcase : H' = partsCuts γ
  · have : γ' = γ := by rw [hγ']; simp [hcase]
    rwa [this] at hFP
  · have hγr : γ' = γ.reverse := by rw [hγ']; simp [hcase]
    obtain ⟨αs', βs', hαs', hβe', hγe', hrel'⟩ := hFP
    refine ⟨αs', βs'.map List.reverse, hαs', hβe', ?_, ?_⟩
    · have hβs'f : IsFactorList βs' := isFactorList_of_rel hαs' hrel'
      have : γ = γ'.reverse := by rw [hγr]; simp
      rw [this, hγe', compProd_reverse βs' hβs'f]
    · exact rel_map_reverse' hrel'

/-- `prop:paired-lists`.  Two ribbon inventories are equal if and only if the ribbons have ordered
product presentations whose corresponding factors are equal or reversed; equal inventories also
give equal substitution maps.  Necessity takes `thm:common-inner` as the hypothesis
`CommonInnerStatement`, whose producer is `Assembly.common_inner_unconditional`. -/
theorem paired_lists (hcommon : CommonInnerStatement) {β γ : List ℕ} (hβ : IsParts β)
    (hγ : IsParts γ) (hβ0 : β ≠ []) (hγ0 : γ ≠ []) :
    (Gparts β = Gparts γ ↔ FactorPaired β γ) ∧
      (Gparts β = Gparts γ → PsiParts β = PsiParts γ) := by
  have key : Gparts β = Gparts γ → FactorPaired β γ := fun h =>
    factorPaired_of_Gparts_eq hcommon _ β γ hβ hγ hβ0 hγ0 rfl h
  exact ⟨⟨key, FactorPaired.gparts_eq⟩, fun h => (key h).psiParts_eq⟩

/-- `prop:paired-lists`, Schur-function form: ribbons of equal weight have the same Schur function
if and only if they are factor-paired.  Equal ribbon Schur functions have equal weight
(`ribbon_weight_eq`), so no weight hypothesis is carried.  The binder `hcommon` is
`thm:common-inner`, produced by `Assembly.common_inner_unconditional`. -/
theorem paired_lists_ribbon (hcommon : CommonInnerStatement) {β γ : List ℕ} (hβ : IsParts β)
    (hγ : IsParts γ) (hβ0 : β ≠ []) (hγ0 : γ ≠ []) :
    ribbonParts β = ribbonParts γ ↔ FactorPaired β γ := by
  constructor
  · intro h
    have hsum : β.sum = γ.sum := by
      rw [← ribbon_partsCuts hβ, ← ribbon_partsCuts hγ] at h
      exact ribbon_weight_eq (sum_pos_of_ne_nil hβ hβ0) (sum_pos_of_ne_nil hγ hγ0)
        (partsCuts_isCutSet hβ) (partsCuts_isCutSet hγ) h
    exact ((paired_lists hcommon hβ hγ hβ0 hγ0).1).mp ((ribbonParts_eq_iff hβ hγ hβ0 hsum).mp h)
  · exact FactorPaired.ribbonParts_eq

end SkewRibbonAYB
