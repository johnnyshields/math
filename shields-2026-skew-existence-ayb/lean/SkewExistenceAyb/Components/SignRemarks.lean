/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Sign

/-!
# Consequences of sign invariance

The statements following `cor:sign-criteria`: the character vanishes on odd permutations, the
parity of the number of standard tableaux, the descent probabilities and the symmetry of the
descent number and major index, the dimension of `S^D` over every field, even dimension in odd
characteristic, and the two dominoes in characteristic two.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv MvPolynomial
open scoped MonoidAlgebra

variable {K : Type*} [Field K] {n m : ℕ} {D F : Diagram}

/-! ### The character criterion -/

/-- **`cor:sign-criteria`, characters**: in characteristic zero, `s_F = s_{F'}` if and only if
the character of `S^F` vanishes on the odd permutations. -/
theorem cellSchur_transpose_eq_iff_char [CharZero K] (hF : IsSkew F) (hn : F.card = n) :
    cellSchur F = cellSchur (SkewGluing.transpose F)
      ↔ ∀ g : Perm (Fin n), Perm.sign g = -1 → spechtChar K F n g = 0 := by
  have hK : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hF' := isSkew_transpose hF
  have hn' : (SkewGluing.transpose F).card = n := (card_transpose' F).trans hn
  have tw : ∀ g, spechtChar K (SkewGluing.transpose F) n g = permSign K g * spechtChar K F n g := by
    intro g
    obtain ⟨e⟩ := spechtMod_transpose_equiv (K := K) hF hn hK
    set a := spechtEquiv K (SkewGluing.transpose F) n with ha
    set b := spechtEquiv K F n with hb
    set e' : spechtModule K (SkewGluing.transpose F) n ≃ₗ[K] spechtModule K F n :=
      (a.symm.trans (e.restrictScalars K)).trans ((untwist _).trans b) with he'
    have inter : ∀ v, e' (spechtRep K (SkewGluing.transpose F) n g v)
        = (permSign K g • spechtRep K F n g) (e' v) := by
      intro v
      change b (untwist _ (e (a.symm (spechtRep K _ n g v))))
        = permSign K g • spechtRep K F n g (b (untwist _ (e (a.symm v))))
      rw [ha, spechtEquiv_symm_rho, e.map_smul, untwist_smul, signAut_of, smul_assoc, map_smul b,
        hb, asModuleEquiv_of_smul]
    have h := trace_eq_of_intertwine (K := K) (V := spechtModule K (SkewGluing.transpose F) n)
      (W := spechtModule K F n) e' _ _ inter
    rw [map_smul, smul_eq_mul] at h
    exact h
  have one : spechtChar K (SkewGluing.transpose F) n 1 = spechtChar K F n 1 := by
    rw [tw, permSign_one, one_mul]
  have f0 : spechtChar K F n 1 ≠ 0 := by
    rw [spechtChar_one hF hn hK]
    exact Nat.cast_ne_zero.2 (card_SYT_pos F).ne'
  rw [cellSchur_eq_iff_spechtChar (K := K) hF hF' hn hn', one]
  refine forall_congr' fun g => ?_
  rw [tw, div_left_inj' f0]
  rcases Int.units_eq_one_or (Perm.sign g) with h | h
  · simp [permSign, h]
  · have : permSign K g = -1 := by simp [permSign, h]
    rw [this, neg_one_mul]
    constructor
    · intro e _
      have h2 : (2 : K) * spechtChar K F n g = 0 := by
        rw [two_mul]
        nth_rewrite 2 [e]
        exact add_neg_cancel _
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    · intro e
      rw [e h, neg_zero]

/-! ### Parity and probabilities -/

theorem sign_invariant_descentCount (hF : IsSkew F)
    (h : cellSchur F = cellSchur (SkewGluing.transpose F)) {S : Finset ℕ}
    (hS : S ⊆ Ico 1 F.card) : descentCount F S = descentCount F (Ico 1 F.card \ S) :=
  (cellSchur_transpose_eq_iff_descentCount hF).1 h S hS

/-- At `n ≥ 2`, a sign-invariant diagram has an even number of standard tableaux. -/
theorem even_card_SYT (hF : IsSkew F) (h : cellSchur F = cellSchur (SkewGluing.transpose F))
    (h2 : 2 ≤ F.card) : 2 ∣ Nat.card (SYT F) := by
  rw [card_SYT_eq_sum]
  set I := Ico 1 F.card with hI
  have h1 : 1 ∈ I := mem_Ico.2 ⟨le_rfl, h2⟩
  have split := sum_filter_add_sum_filter_not I.powerset (fun S => 1 ∈ S) (descentCount F)
  have swap : ∑ S ∈ I.powerset.filter (fun S => 1 ∈ S), descentCount F S
      = ∑ S ∈ I.powerset.filter (fun S => 1 ∉ S), descentCount F S := by
    refine sum_bij' (fun S _ => I \ S) (fun S _ => I \ S) (fun S hS => ?_) (fun S hS => ?_)
      (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
    · rw [mem_filter, mem_powerset] at hS ⊢
      exact ⟨sdiff_subset, fun h => (mem_sdiff.1 h).2 hS.2⟩
    · rw [mem_filter, mem_powerset] at hS ⊢
      exact ⟨sdiff_subset, mem_sdiff.2 ⟨h1, hS.2⟩⟩
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
    · exact sign_invariant_descentCount hF h (mem_powerset.1 (mem_filter.1 hS).1)
  rw [← split, swap]
  exact ⟨_, (two_mul _).symm⟩

/-- Each position is a descent with probability `1/2`. -/
theorem two_mul_card_descent_at (hF : IsSkew F)
    (h : cellSchur F = cellSchur (SkewGluing.transpose F)) {i : ℕ} (hi : i ∈ Ico 1 F.card) :
    2 * ∑ S ∈ (Ico 1 F.card).powerset.filter (fun S => i ∈ S), descentCount F S
      = Nat.card (SYT F) := by
  rw [card_SYT_eq_sum]
  set I := Ico 1 F.card with hI
  have split := sum_filter_add_sum_filter_not I.powerset (fun S => i ∈ S) (descentCount F)
  have swap : ∑ S ∈ I.powerset.filter (fun S => i ∈ S), descentCount F S
      = ∑ S ∈ I.powerset.filter (fun S => i ∉ S), descentCount F S := by
    refine sum_bij' (fun S _ => I \ S) (fun S _ => I \ S) (fun S hS => ?_) (fun S hS => ?_)
      (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
    · rw [mem_filter, mem_powerset] at hS ⊢
      exact ⟨sdiff_subset, fun h => (mem_sdiff.1 h).2 hS.2⟩
    · rw [mem_filter, mem_powerset] at hS ⊢
      exact ⟨sdiff_subset, mem_sdiff.2 ⟨hi, hS.2⟩⟩
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
    · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
    · exact sign_invariant_descentCount hF h (mem_powerset.1 (mem_filter.1 hS).1)
  rw [← split, ← swap, two_mul]

/-- The major index of a descent set. -/
def majorIndex (S : Finset ℕ) : ℕ := ∑ i ∈ S, i

/-- The number of standard tableaux with `k` descents and major index `j`. -/
noncomputable def jointCount (D : Diagram) (p : Finset ℕ → Prop) [DecidablePred p] : ℕ :=
  ∑ S ∈ (Ico 1 D.card).powerset.filter p, descentCount D S

theorem sum_Ico_one (n : ℕ) : ∑ i ∈ Ico 1 n, i = n.choose 2 := by
  rw [Nat.choose_two_right, ← sum_range_id]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]
  simp

/-- The joint counts of descent number and major index at `(k, j)` and
`(n - 1 - k, C(n, 2) - j)` agree. -/
theorem jointCount_symm (hF : IsSkew F) (h : cellSchur F = cellSchur (SkewGluing.transpose F))
    {k j : ℕ} (hk : k ≤ F.card - 1) (hj : j ≤ F.card.choose 2) :
    jointCount F (fun S => S.card = k ∧ majorIndex S = j)
      = jointCount F (fun S => S.card = F.card - 1 - k ∧ majorIndex S = F.card.choose 2 - j) := by
  unfold jointCount
  set I := Ico 1 F.card with hI
  have cardI : I.card = F.card - 1 := Nat.card_Ico _ _
  have card : ∀ S ⊆ I, (I \ S).card + S.card = F.card - 1 := fun S hS => by
    rw [card_sdiff_add_card_eq_card hS, cardI]
  have maj : ∀ S ⊆ I, majorIndex (I \ S) + majorIndex S = F.card.choose 2 := fun S hS => by
    unfold majorIndex
    rw [sum_sdiff hS, sum_Ico_one]
  refine sum_bij' (fun S _ => I \ S) (fun S _ => I \ S) (fun S hS => ?_) (fun S hS => ?_)
    (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
  · rw [mem_filter, mem_powerset] at hS ⊢
    have a := card S hS.1
    have b := maj S hS.1
    exact ⟨sdiff_subset, by omega, by omega⟩
  · rw [mem_filter, mem_powerset] at hS ⊢
    have a := card S hS.1
    have b := maj S hS.1
    exact ⟨sdiff_subset, by omega, by omega⟩
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hS).1)
  · exact sign_invariant_descentCount hF h (mem_powerset.1 (mem_filter.1 hS).1)

/-! ### Dimension over every field -/

/-- The integral column alternation. -/
noncomputable def colAltZ (U : D → Fin m) : (ℤ × Fin m → ℕ) →₀ ℤ :=
  ∑ σ : colGroup D, ((Perm.sign σ.1 : ℤ)) • Finsupp.single (rowColor (U ∘ ⇑σ.1⁻¹)) 1

theorem colAlt_eq_map (L : Type*) [Field L] (U : D → Fin m) :
    colAlt L U = Finsupp.mapRange.addMonoidHom (Int.castAddHom L) (colAltZ U) := by
  unfold colAlt colAltZ
  rw [map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_single]
  simp [sgn]

/-- **Integral straightening**: every column alternation is an integral combination of the
semistandard ones. -/
theorem exists_int_straightening (hD : IsSkew D) {γ : Fin m → ℕ} (U : D → Fin m)
    (hγ : ∀ i, content U i = γ i) :
    ∃ c : {T : SSYT D m // ∀ i, content T.1 i = γ i} → ℤ,
      colAltZ U = ∑ W, c W • colAltZ W.1.1 := by
  classical
  have hQ : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.card.factorial_ne_zero
  have h := colAlt_mem_semistandardSpan hD hQ U hγ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
  have integral : ∀ W, ∃ z : ℤ, (z : ℚ) = c W := by
    by_contra hcon
    push Not at hcon
    obtain ⟨W1, hW1⟩ := hcon
    obtain ⟨W0, hW0, hmax⟩ := exists_max_image
      ({W | ∀ z : ℤ, (z : ℚ) ≠ c W} : Finset {T : SSYT D m // ∀ i, content T.1 i = γ i})
      (fun W => rowWeight W.1.1) ⟨W1, by simpa using hW1⟩
    simp only [mem_filter, mem_univ, true_and] at hW0 hmax
    have strict : ∀ V : SSYT D m, ColStrict V.1 := fun V x y h1 h2 =>
      (V.2 x y h2.le h1.le).2 h1 h2
    have coeffZ : ∀ V : D → Fin m, ∀ L : (ℤ × Fin m → ℕ),
        colAlt ℚ V L = ((colAltZ V L : ℤ) : ℚ) := by
      intro V L
      rw [colAlt_eq_map]
      rfl
    have self : colAltZ W0.1.1 (rowColor W0.1.1) = 1 := by
      unfold colAltZ
      rw [Finsupp.finsetSum_apply, sum_eq_single (1 : colGroup D)]
      · have : W0.1.1 ∘ ⇑(1 : colGroup D).1⁻¹ = W0.1.1 := by
          rw [OneMemClass.coe_one, inv_one]
          rfl
        rw [this]
        simp
      · intro σ _ hσ
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro e
        have w := rowWeight_le (strict W0.1) (inv_mem σ.2)
        have h1 := w.2 (rowWeight_eq_of_rowColor_eq e.symm)
        rw [inv_eq_one] at h1
        exact hσ (Subtype.ext h1)
      · exact fun h => absurd (mem_univ _) h
    have other : ∀ V, V ≠ W0 → colAltZ V.1.1 (rowColor W0.1.1) ≠ 0 →
        rowWeight W0.1.1 < rowWeight V.1.1 := by
      intro V hV hne
      unfold colAltZ at hne
      rw [Finsupp.finsetSum_apply] at hne
      obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.smul_apply] at hσ
      have e : rowColor (V.1.1 ∘ ⇑σ.1⁻¹) = rowColor W0.1.1 := by
        by_contra h
        rw [Finsupp.single_eq_of_ne (Ne.symm h), smul_zero] at hσ
        exact hσ rfl
      have w := rowWeight_le (strict V.1) (inv_mem σ.2)
      have we := rowWeight_eq_of_rowColor_eq e
      refine lt_of_le_of_ne (we ▸ w.1) fun eq => hV ?_
      have h1 := w.2 (we.trans eq)
      rw [inv_eq_one] at h1
      refine Subtype.ext (Subtype.ext (eq_of_rowColor_eq V.1.2 W0.1.2 ?_))
      rw [← e, h1, inv_one]
      rfl
    have rest : ∃ z : ℤ, (z : ℚ) = ∑ V ∈ univ.erase W0, c V * colAlt ℚ V.1.1 (rowColor W0.1.1) := by
      refine sum_induction _ (fun q => ∃ z : ℤ, (z : ℚ) = q) (fun a b ⟨x, hx⟩ ⟨y, hy⟩ =>
        ⟨x + y, by push_cast; rw [hx, hy]⟩) ⟨0, by simp⟩ fun V hV => ?_
      rw [coeffZ]
      by_cases h0 : colAltZ V.1.1 (rowColor W0.1.1) = 0
      · exact ⟨0, by simp [h0]⟩
      have lt := other V (ne_of_mem_erase hV) h0
      have : ∃ z : ℤ, (z : ℚ) = c V := by
        by_contra h
        push Not at h
        exact absurd (hmax V h) (not_le.2 lt)
      obtain ⟨z, hz⟩ := this
      exact ⟨z * colAltZ V.1.1 (rowColor W0.1.1), by push_cast; rw [hz]⟩
    obtain ⟨z, hz⟩ := rest
    have e := congrArg (fun f => f (rowColor W0.1.1)) hc
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at e
    rw [← add_sum_erase _ _ (mem_univ W0), ← hz] at e
    have e1 : colAlt ℚ W0.1.1 (rowColor W0.1.1) = 1 := by rw [coeffZ, self, Int.cast_one]
    rw [e1, mul_one, coeffZ U] at e
    exact hW0 (colAltZ U (rowColor W0.1.1) - z) (by push_cast; linarith)
  choose z hz using integral
  refine ⟨z, Finsupp.mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective ?_⟩
  change Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) (colAltZ U)
    = Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) (∑ W, z W • colAltZ W.1.1)
  rw [← colAlt_eq_map, ← hc, map_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [map_zsmul, ← colAlt_eq_map, ← hz, Int.cast_smul_eq_zsmul]

/-- **The dimension of `S^D` is the number of standard tableaux over every field.** -/
theorem finrank_spechtModule_of_field (hD : IsSkew D) (hn : D.card = n) :
    Module.finrank K (spechtModule K D n) = Nat.card (SYT D) := by
  classical
  have hγ : ∑ _j : Fin n, 1 = n := by simp
  set π : ((Fin n → ℤ) →₀ K) →ₗ[K] ((ℤ × Fin n → ℕ) →₀ K) :=
    Finsupp.lmapDomain K K (labelColor hγ) with hπ
  have one : ∀ l, blockColor hγ l = l := by
    intro l
    refine Fin.ext ?_
    refine (blk_eq_iff (fun _ : Fin n => 1) l).2 ?_
    have : ∀ k ≤ n, psum (fun _ : Fin n => 1) k = k := by
      intro k hk
      induction k with
      | zero => exact psum_zero _
      | succ k ih =>
        rw [psum_succ (fun _ : Fin n => 1) ⟨k, hk⟩, ih (by omega)]
    rw [this _ l.2.le, this _ l.2]
    omega
  have inj : Function.Injective π := by
    refine Finsupp.mapDomain_injective fun t t' h => funext fun l => ?_
    have h1 := congrFun h (t l, l)
    have c : ∀ s : Fin n → ℤ, labelColor hγ s (t l, l) = if s l = t l then 1 else 0 := by
      intro s
      unfold labelColor
      split_ifs with hs
      · refine card_eq_one.2 ⟨l, ?_⟩
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton, one]
        exact ⟨And.right, fun e => ⟨by rw [e]; exact hs, e⟩⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro k - ⟨a, b⟩
        rw [one] at b
        have h : k = l := b
        subst h
        exact hs a
    rw [c, c, ite_eq_left rfl] at h1
    split_ifs at h1 with h2
    exact h2.symm
  have πpoly : ∀ T : D ≃ Fin n,
      π (polytabloid K T) = colAlt K fun x => blockColor hγ (T x) := by
    intro T
    unfold polytabloid colAlt
    rw [map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_smul, hπ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, labelColor_tabloid]
  have img : (spechtModule K D n).map π = semistandardSpan D K (fun _ : Fin n => 1) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [spechtModule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, πpoly]
      have cont : ∀ i, content (fun x => blockColor hγ (T x)) i = 1 := by
        intro i
        refine card_eq_one.2 ⟨T.symm i, ?_⟩
        ext x
        rw [mem_filter, mem_singleton]
        simp only [one, mem_univ, true_and]
        exact ⟨fun h => by rw [← h, symm_apply_apply], fun h => by rw [h, apply_symm_apply]⟩
      obtain ⟨c, hc⟩ := exists_int_straightening hD _ cont
      rw [colAlt_eq_map, hc, map_sum]
      refine sum_mem fun W _ => ?_
      rw [map_zsmul, ← colAlt_eq_map]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self W)) _
    · rintro _ ⟨U, rfl⟩
      have e : ∀ i : Fin n, {x : D // U.1.1 x = i} ≃ {l : Fin n // blockColor hγ l = i} :=
        fun i => Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype, card_blockColor]
          exact U.2 i)
      have : (fun x => blockColor hγ (Equiv.ofFiberEquiv e x)) = U.1.1 :=
        funext fun x => Equiv.ofFiberEquiv_map e x
      refine ⟨polytabloid K (Equiv.ofFiberEquiv e), polytabloid_mem K D n _, ?_⟩
      rw [πpoly, this]
  rw [← kostka_ones hn, ← finrank_semistandardSpan (K := K), ← img]
  exact ((spechtModule K D n).equivMapOfInjective π inj).finrank_eq

/-! ### Odd and even characteristic -/

/-- An involution anticommuting with an automorphism, away from characteristic two, lives in
even dimension. -/
theorem even_finrank_of_anticommute {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (ρ : V →ₗ[K] V) (sq : ∀ v, ρ (ρ v) = v)
    (f : V ≃ₗ[K] V) (anti : ∀ v, f (ρ v) = (-1 : K) • ρ (f v)) :
    2 ∣ Module.finrank K V := by
  set P := LinearMap.ker (ρ - LinearMap.id) with hP
  set Q := LinearMap.ker (ρ + LinearMap.id) with hQ
  have memP : ∀ v, v ∈ P ↔ ρ v = v := fun v => by
    rw [hP, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have memQ : ∀ v, v ∈ Q ↔ ρ v = -v := fun v => by
    rw [hQ, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  simp only [neg_one_smul] at anti
  have compl : IsCompl P Q := by
    constructor
    · rw [Submodule.disjoint_def]
      intro v h1 h3
      rw [memP] at h1
      rw [memQ, h1] at h3
      have : (2 : K) • v = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h3]
        exact add_neg_cancel _
      exact (smul_eq_zero.1 this).resolve_left h2
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      refine Submodule.mem_sup.2 ⟨(2 : K)⁻¹ • (v + ρ v), ?_, (2 : K)⁻¹ • (v - ρ v), ?_, ?_⟩
      · rw [memP, map_smul, map_add, sq, add_comm]
      · rw [memQ, map_smul, map_sub, sq, ← smul_neg, neg_sub]
      · rw [← smul_add, show v + ρ v + (v - ρ v) = (2 : K) • v by rw [two_smul]; abel,
          inv_smul_smul₀ h2]
  have image : P.map f.toLinearMap = Q := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, memP] at hv
      rw [memQ]
      change ρ (f v) = -f v
      have := anti v
      rw [hv] at this
      conv_rhs => rw [this]
      rw [neg_neg]
    · refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      rw [SetLike.mem_coe, memP]
      rw [memQ] at hw
      refine f.injective ?_
      rw [anti, f.apply_symm_apply, hw, neg_neg]
  have dim : Module.finrank K P = Module.finrank K Q := by
    rw [← image]
    exact (f.finrank_map_eq P).symm
  have total := Submodule.finrank_add_eq_of_isCompl compl
  rw [← total, ← dim]
  exact ⟨_, (two_mul _).symm⟩

/-- In odd characteristic an isomorphism of `S^D` with its sign twist forces even dimension,
for `n ≥ 2`. -/
theorem even_finrank_of_twist (h2 : (2 : K) ≠ 0) (hn : 2 ≤ n)
    (e : SpechtMod K D n ≃ₗ[K[Perm (Fin n)]] Twist K n (SpechtMod K D n)) :
    2 ∣ Module.finrank K (spechtModule K D n) := by
  set τ : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hτ
  set ρ := spechtRep K D n τ with hρ
  set a := spechtEquiv K D n with ha
  set f : spechtModule K D n ≃ₗ[K] spechtModule K D n :=
    (a.symm.trans (e.restrictScalars K)).trans ((untwist _).trans a) with hf
  have sq : ∀ v, ρ (ρ v) = v := by
    intro v
    rw [hρ, ← Module.End.mul_apply, ← map_mul, hτ, swap_mul_self, map_one, Module.End.one_apply]
  have anti : ∀ v, f (ρ v) = (-1 : K) • ρ (f v) := by
    intro v
    change a (untwist _ (e (a.symm (spechtRep K D n τ v))))
      = (-1 : K) • spechtRep K D n τ (a (untwist _ (e (a.symm v))))
    have s : permSign K τ = -1 := by
      rw [permSign, hτ, Perm.sign_swap (by simp [Fin.ext_iff])]
      simp
    rw [ha, spechtEquiv_symm_rho, e.map_smul, untwist_smul, signAut_of, smul_assoc, map_smul,
      asModuleEquiv_of_smul, s]
  exact even_finrank_of_anticommute (K := K) (V := spechtModule K D n) h2 ρ sq f anti

/-- In characteristic two every skew Specht module is its own sign twist. -/
theorem twist_equiv_of_two_eq_zero (h2 : (2 : K) = 0) (M : Type*) [AddCommGroup M] [Module K M]
    [Module K[Perm (Fin n)] M] [IsScalarTower K K[Perm (Fin n)] M] :
    Nonempty (M ≃ₗ[K[Perm (Fin n)]] Twist K n M) := by
  have sign : ∀ r : K[Perm (Fin n)], signAut K n r = r := by
    intro r
    have s : ∀ g : Perm (Fin n), permSign K g = 1 := by
      intro g
      rcases Int.units_eq_one_or (Perm.sign g) with h | h
      · simp [permSign, h]
      · have : (-1 : K) = 1 := by
          rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
        simp [permSign, h, this]
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [signAut_of, s, one_smul]
    | add a b ha hb => rw [map_add, ha, hb]
    | smul c a ha => rw [map_smul, ha]
  exact ⟨{ toFun := fun x => (untwist M).symm x
           invFun := fun x => untwist M x
           map_add' := fun _ _ => rfl
           map_smul' := fun r x => (untwist (K := K) (n := n) M).injective (by
             rw [untwist_smul, sign]
             rfl)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }⟩

end SkewExistenceAyb.Components
