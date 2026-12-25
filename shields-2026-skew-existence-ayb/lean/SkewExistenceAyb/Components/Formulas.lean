/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Remarks
import SkewExistenceAyb.Components.Ribbons
import SkewExistenceAyb.Components.GapCount

/-!
# The characteristic, the principal specialization and the remaining examples

The Frobenius characteristic `ch S^D = s_D` of `subsec:color-tableaux`; the descent-preserving
bijection of `subsec:descent-probes`; the principal specialization of a skew Schur function by
descent numbers and the determinant identity of the two diagrams of `subsec:coarse-descent`; the
repeated constituent of `(4,3,2)/(2,1)`; and the hook example of sign invariance.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial Equiv

variable {D E : Diagram} {n N m : ℕ}

/-! ### Descent-preserving bijections -/

/-- Equal exact descent counts are the existence of a descent-preserving bijection of standard
tableaux. -/
theorem descentCount_eq_iff_exists_equiv :
    (∀ S, descentCount D S = descentCount E S)
      ↔ ∃ e : SYT D ≃ SYT E, ∀ T, desSet (e T).1 = desSet T.1 := by
  constructor
  · intro h
    have e : ∀ S, {T : SYT D // desSet T.1 = S} ≃ {T : SYT E // desSet T.1 = S} := fun S =>
      Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact h S)
    exact ⟨Equiv.ofFiberEquiv e, fun T => Equiv.ofFiberEquiv_map e T⟩
  · rintro ⟨e, he⟩ S
    exact Nat.card_congr (e.subtypeEquiv fun T => by rw [he])

/-! ### The Frobenius characteristic -/

/-- The cycles of a permutation, fixed points included. -/
abbrev Cycles (g : Perm (Fin n)) : Type := Quotient (Perm.SameCycle.setoid g)

noncomputable instance (g : Perm (Fin n)) : Fintype (Cycles g) := Fintype.ofFinite _

open scoped Classical in
/-- The length of a cycle. -/
noncomputable def cycleLength (g : Perm (Fin n)) (c : Cycles g) : ℕ :=
  #{l : Fin n | (Quotient.mk _ l : Cycles g) = c}

open scoped Classical in
/-- The power-sum product `p_{ρ(g)}` over the cycles of `g` counts the colorings fixed by `g`. -/
theorem prod_psum_cycles (K : Type*) [CommRing K] (g : Perm (Fin n)) :
    ∏ c : Cycles g, MvPolynomial.psum (Fin N) K (cycleLength g c)
      = ∑ w ∈ univ.filter (fun w : Fin n → Fin N => w ∘ g = w), ∏ l, X (w l) := by
  unfold MvPolynomial.psum
  rw [prod_univ_sum]
  have inv : ∀ w : Fin n → Fin N, w ∘ g = w → ∀ a b, g.SameCycle a b → w a = w b := by
    intro w h a b ⟨k, hk⟩
    have : ∀ k : ℤ, w ((g ^ k) a) = w a := by
      intro k
      have step : ∀ x, w (g x) = w x := fun x => congrFun h x
      have back : ∀ x, w (g⁻¹ x) = w x := fun x => by
        conv_rhs => rw [show x = g (g⁻¹ x) by simp]
        rw [step]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [add_comm, zpow_one_add, Perm.mul_apply, step]
        exact ih
      | pred k ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, back]
        exact ih
    rw [← hk, this]
  refine sum_bij (fun f _ l => f (Quotient.mk _ l)) (fun f _ => ?_) (fun a _ b _ h => ?_)
    (fun w hw => ?_) fun f _ => ?_
  · refine mem_filter.2 ⟨mem_univ _, funext fun l => congrArg f (Quotient.sound ?_)⟩
    exact Perm.SameCycle.symm ⟨1, by simp⟩
  · funext c
    induction c using Quotient.inductionOn with
    | h l => exact congrFun h l
  · rw [mem_filter] at hw
    refine ⟨fun c => Quotient.lift w (inv w hw.2) c, Fintype.mem_piFinset.2 fun _ => mem_univ _,
      rfl⟩
  · rw [← prod_fiberwise univ (fun l => (Quotient.mk _ l : Cycles g))
      fun l => (X (f (Quotient.mk _ l)) : MvPolynomial (Fin N) K)]
    refine prod_congr rfl fun c _ => ?_
    rw [prod_congr rfl (g := fun _ => X (f c)) fun l hl => by rw [(mem_filter.1 hl).2],
      prod_const]
    rfl

theorem card_words_mul (γ : Fin m → ℕ) (hγ : ∑ j, γ j = n) :
    #{w : Fin n → Fin m | ∀ i, content' w i = γ i} * Nat.card (youngSubgroup hγ)
      = n.factorial := by
  classical
  have mem : ∀ h : Perm (Fin n),
      (blockColor hγ ∘ ⇑h⁻¹) ∈ univ.filter fun w : Fin n → Fin m => ∀ i, content' w i = γ i := by
    intro h
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    rw [← card_blockColor hγ i]
    exact card_bij (fun l _ => h⁻¹ l) (fun l hl => by simpa [content'] using hl)
      (fun a _ b _ e => h⁻¹.injective e) fun l hl => ⟨h l, by simpa [content'] using hl, by simp⟩
  have total := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n))))
    (f := fun h : Perm (Fin n) => (blockColor hγ ∘ ⇑h⁻¹ : Fin n → Fin m)) fun h _ => mem h
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at total
  rw [total, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_filter] at hw
  have e : ∀ i : Fin m, {l : Fin n // blockColor hγ l = i} ≃ {l : Fin n // w l = i} :=
    fun i => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_blockColor]
      exact (hw.2 i).symm)
  set h0 : Perm (Fin n) := Equiv.ofFiberEquiv e with hh0
  have hw0 : ∀ l, w (h0 l) = blockColor hγ l := fun l => Equiv.ofFiberEquiv_map e l
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun g => ⟨h0 * g.1, mem_filter.2 ⟨mem_univ _, funext fun l => ?_⟩⟩
      invFun := fun h => ⟨h0⁻¹ * h.1, fun l => ?_⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun h => Subtype.ext (mul_inv_cancel_left _ _) }
  · simp only [Function.comp_apply]
    have inv : (h0 * g.1)⁻¹ l = g.1⁻¹ (h0⁻¹ l) := by
      rw [mul_inv_rev, Perm.mul_apply]
    rw [inv]
    have := (youngSubgroup hγ).inv_mem g.2 (h0⁻¹ l)
    rw [this, ← hw0]
    simp
  · have h2 := congrFun (mem_filter.1 h.2).2 (h.1 l)
    simp only [Function.comp_apply, Perm.inv_def, symm_apply_apply] at h2
    rw [Perm.mul_apply, ← hw0, ← hw0]
    have : h0 (h0⁻¹ (h.1 l)) = h.1 l := by simp
    rw [this, ← h2, hw0]

/-- **`ch S^D = s_D`** in characteristic zero: the mean of the character against the power-sum
products is the tableau generating polynomial of `D` in any number of variables. -/
theorem frobenius_spechtChar (K : Type*) [Field K] [CharZero K] (hD : IsSkew D) (hn : D.card = n)
    (N : ℕ) :
    ∑ g : Perm (Fin n), C (spechtChar K D n g) * ∏ c : Cycles g, MvPolynomial.psum (Fin N) K (cycleLength g c)
      = (n.factorial : MvPolynomial (Fin N) K) *
        ∑ U : SSYT D N, ∏ x : D, X (U.1 x) := by
  classical
  have hK : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  -- the character sum over the stabilizer of a coloring
  have stab : ∀ w : Fin n → Fin N, ∑ g ∈ univ.filter (fun g : Perm (Fin n) => w ∘ g = w),
        spechtChar K D n g
      = (#(univ.filter fun g : Perm (Fin n) => w ∘ g = w) : K) * kostka D (content' w) := by
    intro w
    have hγ : ∑ j, content' w j = n := by
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := w) (t := univ)
        fun _ _ => mem_univ _
      rw [card_univ, Fintype.card_fin] at h
      exact h.symm
    have e : ∀ i : Fin N, {l : Fin n // blockColor hγ l = i} ≃ {l : Fin n // w l = i} :=
      fun i => Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype, card_blockColor]
        rfl)
    set h0 : Perm (Fin n) := Equiv.ofFiberEquiv e with hh0
    have hw0 : ∀ l, w (h0 l) = blockColor hγ l := fun l => Equiv.ofFiberEquiv_map e l
    have iff : ∀ g : Perm (Fin n), w ∘ ⇑(h0 * g * h0⁻¹) = w ↔ g ∈ youngSubgroup hγ := by
      intro g
      constructor
      · intro h l
        have := congrFun h (h0 l)
        simp only [Function.comp_apply, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at this
        rwa [hw0, hw0] at this
      · intro h
        funext l
        simp only [Function.comp_apply, Perm.mul_apply]
        rw [hw0, h, ← hw0]
        simp
    set F : youngSubgroup hγ ≃ {g : Perm (Fin n) // w ∘ g = w} :=
      { toFun := fun g => ⟨h0 * g.1 * h0⁻¹, (iff _).2 g.2⟩
        invFun := fun g => ⟨h0⁻¹ * g.1 * h0, (iff _).1 (by
          have : h0 * (h0⁻¹ * g.1 * h0) * h0⁻¹ = g.1 := by group
          rw [this]
          exact g.2)⟩
        left_inv := fun g => Subtype.ext (by group)
        right_inv := fun g => Subtype.ext (by group) } with hF
    have conj : ∀ g h : Perm (Fin n), spechtChar K D n (h * g * h⁻¹) = spechtChar K D n g := by
      intro g h
      unfold spechtChar
      rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
      congr 2
      group
    have card : #(univ.filter fun g : Perm (Fin n) => w ∘ g = w)
        = Nat.card (youngSubgroup hγ) := by
      rw [Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [card, ← sum_spechtChar_young hD hn hγ,
      sum_subtype (p := fun g : Perm (Fin n) => w ∘ g = w)
        (univ.filter fun g : Perm (Fin n) => w ∘ g = w) (by simp)]
    exact (Fintype.sum_equiv F _ _ fun g => (conj g.1 h0).symm).symm
  -- exchange the sums
  have step : ∑ g : Perm (Fin n), C (spechtChar K D n g) *
        ∏ c : Cycles g, MvPolynomial.psum (Fin N) K (cycleLength g c)
      = ∑ w : Fin n → Fin N, C ((#(univ.filter fun g : Perm (Fin n) => w ∘ g = w) : K)
          * kostka D (content' w)) * ∏ l, X (w l) := by
    simp only [prod_psum_cycles, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← stab w, map_sum, sum_mul, sum_filter]
    exact sum_congr rfl fun g _ => by rw [mul_ite, mul_zero]
  rw [step]
  -- group the colorings by content
  have mono : ∀ w : Fin n → Fin N, ∏ l, (X (w l) : MvPolynomial (Fin N) K)
      = monomial (expOf (content' w)) 1 := by
    intro w
    rw [← prod_fiberwise univ w fun l => (X (w l) : MvPolynomial (Fin N) K), monomial_eq, C_1,
      one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_congr rfl (g := fun _ => X i) fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
    rfl
  have tab : ∀ x : D, True := fun _ => trivial
  have gen : ∑ U : SSYT D N, ∏ x : D, (X (U.1 x) : MvPolynomial (Fin N) K)
      = ∑ U : SSYT D N, monomial (expOf (content U.1)) 1 := by
    refine sum_congr rfl fun U _ => ?_
    rw [← prod_fiberwise univ U.1 fun x => (X (U.1 x) : MvPolynomial (Fin N) K), monomial_eq,
      C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_congr rfl (g := fun _ => X i) fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
    rfl
  rw [gen]
  ext d
  obtain ⟨γ, rfl⟩ : ∃ γ : Fin N → ℕ, expOf γ = d :=
    ⟨Finsupp.equivFunOnFinite d, by simp [expOf]⟩
  have inj : ∀ a b : Fin N → ℕ, (expOf a = expOf b) = (a = b) := fun a b =>
    propext (Finsupp.equivFunOnFinite.symm.injective.eq_iff)
  have nat : ((n.factorial : ℕ) : MvPolynomial (Fin N) K) = C (n.factorial : K) := by
    rw [map_natCast]
  rw [coeff_sum, nat, coeff_C_mul, coeff_sum]
  simp only [mono, coeff_C_mul, coeff_monomial, inj, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have rhs : ∑ U : SSYT D N, (if content U.1 = γ then (1 : K) else 0) = kostka D γ := by
    rw [sum_boole, kostka, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    exact filter_congr fun U _ => funext_iff
  rw [rhs]
  have val : ∀ w ∈ univ.filter (fun w : Fin n → Fin N => content' w = γ),
      ((#(univ.filter fun g : Perm (Fin n) => w ∘ g = w) : K) * kostka D (content' w))
        = (#(univ.filter fun g : Perm (Fin n) => w ∘ g = w) : K) * kostka D γ := by
    intro w hw
    rw [(mem_filter.1 hw).2]
  rw [sum_congr rfl val, ← sum_mul]
  by_cases hγ : ∑ j, γ j = n
  swap
  · rw [kostka_eq_zero (hn ▸ hγ), Nat.cast_zero, mul_zero, mul_zero]
  congr 1
  have size : ∀ w ∈ univ.filter (fun w : Fin n → Fin N => content' w = γ),
      #(univ.filter fun g : Perm (Fin n) => w ∘ g = w) = Nat.card (youngSubgroup hγ) := by
    intro w hw
    have hc := (mem_filter.1 hw).2
    have e : ∀ i : Fin N, {l : Fin n // blockColor hγ l = i} ≃ {l : Fin n // w l = i} :=
      fun i => Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype, card_blockColor, ← hc]
        rfl)
    set h0 : Perm (Fin n) := Equiv.ofFiberEquiv e with hh0
    have hw0 : ∀ l, w (h0 l) = blockColor hγ l := fun l => Equiv.ofFiberEquiv_map e l
    have iff : ∀ g : Perm (Fin n), w ∘ ⇑(h0 * g * h0⁻¹) = w ↔ g ∈ youngSubgroup hγ := by
      intro g
      constructor
      · intro h l
        have := congrFun h (h0 l)
        simp only [Function.comp_apply, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at this
        rwa [hw0, hw0] at this
      · intro h
        funext l
        simp only [Function.comp_apply, Perm.mul_apply]
        rw [hw0, h, ← hw0]
        simp
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun g => ⟨h0⁻¹ * g.1 * h0, (iff _).1 (by
          have : h0 * (h0⁻¹ * g.1 * h0) * h0⁻¹ = g.1 := by group
          rw [this]
          exact g.2)⟩
        invFun := fun g => ⟨h0 * g.1 * h0⁻¹, (iff _).2 g.2⟩
        left_inv := fun g => Subtype.ext (by group)
        right_inv := fun g => Subtype.ext (by group) }
  have count := card_words_mul (n := n) γ hγ
  have set_eq : univ.filter (fun w : Fin n → Fin N => content' w = γ)
      = univ.filter (fun w : Fin n → Fin N => ∀ i, content' w i = γ i) :=
    filter_congr fun w _ => funext_iff
  rw [sum_congr rfl fun w hw => by rw [size w hw], sum_const, nsmul_eq_mul, set_eq]
  exact_mod_cast count

/-! ### The principal specialization -/

theorem pairwise_le_ofFn {p : ℕ} {w : Fin n → Fin p} :
    (List.ofFn w).Pairwise (· ≤ ·) ↔ Monotone w := by
  rw [List.pairwise_ofFn]
  refine ⟨fun h a b hab => ?_, fun h a b hab => h hab.le⟩
  rcases hab.lt_or_eq with c | c
  · exact h c
  · rw [c]

/-- Weakly increasing words on `m` letters which increase strictly at the positions of `S`. -/
def strictWords (n m : ℕ) (S : Finset ℕ) : Finset (Fin n → Fin m) :=
  univ.filter fun w => ∀ a b : Fin n, (a : ℕ) + 1 = b →
    (w a : ℕ) + (if (b : ℕ) ∈ S then 1 else 0) ≤ w b

theorem add_rk_le_of_strict {S : Finset ℕ} {w : Fin n → Fin m} (hw : w ∈ strictWords n m S)
    {a b : Fin n} (hab : (a : ℕ) ≤ b) : (w a : ℕ) + rk S b ≤ w b + rk S a := by
  have h := (mem_filter.1 hw).2
  suffices H : ∀ k (b : Fin n), (b : ℕ) = a + k → (w a : ℕ) + rk S b ≤ w b + rk S a from
    H (b - a) b (by omega)
  intro k
  induction k with
  | zero =>
    intro b hb
    rw [Fin.ext (show (b : ℕ) = a by omega)]
  | succ k ih =>
    intro b hb
    set c : Fin n := ⟨a + k, by have := b.2; omega⟩ with hc
    have h1 := ih c rfl
    have hcb : (c : ℕ) + 1 = b := by simp [hc]; omega
    have h2 := h c b hcb
    have h3 := rk_succ S c
    rw [hcb] at h3
    omega

/-- The number of words which are strict at `S` is that of multisets of size `n` on `m - |S|`
letters. -/
theorem card_strictWords {S : Finset ℕ} (hS : S ⊆ Ico 1 n) (hn : 0 < n) :
    (strictWords n m S).card = (m - S.card).multichoose n := by
  have top : rk S (n - 1) = S.card := rk_top hS
  have zero : rk S 0 = 0 := by
    rw [rk, card_eq_zero, filter_eq_empty_iff]
    intro s hs
    have := (mem_Ico.1 (hS hs)).1
    omega
  have bounds : ∀ w ∈ strictWords n m S, ∀ l : Fin n,
      rk S l ≤ (w l : ℕ) ∧ (w l : ℕ) - rk S l < m - S.card := by
    intro w hw l
    have l0 := add_rk_le_of_strict hw (a := ⟨0, hn⟩) (b := l) (Nat.zero_le _)
    have l1 := add_rk_le_of_strict hw (a := l) (b := ⟨n - 1, by omega⟩)
      (show (l : ℕ) ≤ n - 1 by have := l.2; omega)
    simp only [zero] at l0
    simp only [top] at l1
    have := (w ⟨n - 1, by omega⟩).2
    omega
  -- subtracting the required increases gives a weakly increasing word
  have weak : (strictWords n m S).card = (strictWords n (m - S.card) ∅).card := by
    refine card_bij (fun w hw l => ⟨(w l : ℕ) - rk S l, (bounds w hw l).2⟩) (fun w hw => ?_)
      (fun a ha b hb e => ?_) fun v hv => ?_
    · refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩
      have h := (mem_filter.1 hw).2 a b hab
      have h3 := rk_succ S a
      rw [hab] at h3
      have ba := (bounds w hw a).1
      simp only [notMem_empty, ite_false, add_zero]
      omega
    · funext l
      have h := congrArg Fin.val (congrFun e l)
      simp only at h
      have x := (bounds a ha l).1
      have y := (bounds b hb l).1
      exact Fin.ext (by omega)
    · have le : ∀ l : Fin n, rk S l ≤ S.card := fun l => card_filter_le _ _
      set w : Fin n → Fin m := fun l => ⟨(v l : ℕ) + rk S l, by
        have := (v l).2
        have := le l
        omega⟩ with hw
      have mem : w ∈ strictWords n m S := by
        refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩
        have h := (mem_filter.1 hv).2 a b hab
        have h3 := rk_succ S a
        rw [hab] at h3
        simp only [notMem_empty, ite_false, add_zero] at h
        simp only [hw]
        omega
      exact ⟨w, mem, funext fun l => Fin.ext (by simp [hw])⟩
  -- weakly increasing words are multisets
  have mono : ∀ (p : ℕ) (w : Fin n → Fin p), w ∈ strictWords n p ∅ ↔ Monotone w := by
    intro p w
    constructor
    · intro hw a b hab
      have := add_rk_le_of_strict hw (a := a) (b := b) hab
      have r : ∀ l, rk ∅ l = 0 := fun l => by simp [rk]
      simp only [r, add_zero] at this
      exact Fin.le_def.2 this
    · intro h
      refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩
      simp only [notMem_empty, ite_false, add_zero]
      exact Fin.le_def.1 (h (Fin.le_def.2 (by omega)))
  set p := m - S.card with hp
  rw [weak, ← Fintype.card_fin p, ← Sym.card_sym_eq_multichoose, Fintype.card_fin,
    ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun w : strictWords n p ∅ =>
    (⟨(List.ofFn w.1 : Multiset (Fin p)), by simp⟩ : Sym (Fin p) n)) ⟨fun a b e => ?_, fun s => ?_⟩
  · have h := congrArg Subtype.val e
    simp only [Multiset.coe_eq_coe] at h
    have sa := (mono p a.1).1 a.2
    have sb := (mono p b.1).1 b.2
    have := h.eq_of_pairwise' (pairwise_le_ofFn.2 sa) (pairwise_le_ofFn.2 sb)
    exact Subtype.ext (List.ofFn_injective this)
  · set l := s.1.sort (· ≤ ·) with hl
    have len : l.length = n := by rw [hl, Multiset.length_sort]; exact s.2
    set w : Fin n → Fin p := fun i => l[i.1]'(by have := i.2; omega) with hw
    have ofn : List.ofFn w = l :=
      List.ext_getElem (by simp [len]) fun k h1 h2 => by simp [hw]
    have mw : Monotone w := by
      rw [← pairwise_le_ofFn, ofn, hl]
      exact Multiset.pairwise_sort _ _
    refine ⟨⟨w, (mono p w).2 mw⟩, Subtype.ext ?_⟩
    change (List.ofFn w : Multiset (Fin p)) = s.1
    rw [ofn, hl, Multiset.sort_eq]

/-- **The principal specialization by descents**: the number of semistandard tableaux of `D`
with letters below `m` is `∑_T binom(m - des T + n - 1, n)`. -/
theorem card_SSYT_eq_sum_descents (hD : IsSkew D) (hn : D.card = n) (h0 : 0 < n) (m : ℕ) :
    Nat.card (SSYT D m) = ∑ T : SYT D, (m - (desSet T.1).card).multichoose n := by
  classical
  -- semistandard fillings are pairs of a standard one and a word strict at its descents
  set I := {p : SYT D × (Fin n → Fin m) // p.2 ∈ strictWords n m (desSet p.1.1)} with hI
  have lt : ∀ (T : SYT D) (x : D), (T.1 x : ℕ) < n := fun T x => (T.1 x).2.trans_eq hn
  have count : Nat.card I = ∑ T : SYT D, (m - (desSet T.1).card).multichoose n := by
    have e : I ≃ Σ T : SYT D, strictWords n m (desSet T.1) :=
      { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine sum_congr rfl fun T _ => ?_
    rw [Fintype.card_coe]
    exact card_strictWords (hn ▸ desSet_subset T.1) h0
  rw [← count]
  -- the content of a filling determines the word
  have bycontent : ∀ γ : Fin m → ℕ, ∑ j, γ j = n →
      Nat.card {U : SSYT D m // ∀ i, content U.1 i = γ i}
        = Nat.card {p : I // ∀ i, content' p.1.2 i = γ i} := by
    intro γ hγ
    rw [Nat.card_congr (standardizationEquiv hD (hγ.trans hn.symm))]
    have word : ∀ T : SYT D, desSet T.1 ⊆ cutSet γ →
        blockColor hγ ∈ strictWords n m (desSet T.1) ∧ ∀ i, content' (blockColor hγ) i = γ i := by
      intro T h
      refine ⟨mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩, card_blockColor hγ⟩
      have mono := blk_mono γ (show (a : ℕ) ≤ b by omega)
      change blk γ a + _ ≤ blk γ b
      split_ifs with hb
      · have := blk_ne_of_mem_cutSet γ (h hb)
        rw [show (b : ℕ) - 1 = a by omega] at this
        omega
      · omega
    have unique : ∀ w : Fin n → Fin m, (∀ a b : Fin n, (a : ℕ) + 1 = b → w a ≤ w b) →
        (∀ i, content' w i = γ i) → w = blockColor hγ := by
      intro w hw hc
      have mw : Monotone w := by
        intro a b hab
        have : ∀ k (b : Fin n), (b : ℕ) = a + k → w a ≤ w b := by
          intro k
          induction k with
          | zero =>
            intro b hb
            rw [Fin.ext (show (b : ℕ) = a by omega)]
          | succ k ih =>
            intro b hb
            set c : Fin n := ⟨a + k, by have := b.2; omega⟩ with hc'
            exact (ih c rfl).trans (hw c b (by simp [hc']; omega))
        exact this (b - a) b (by have := Fin.le_def.1 hab; omega)
      have mb : Monotone (blockColor hγ) := fun a b hab => Fin.le_def.2 (blk_mono γ hab)
      have perm : (List.ofFn w).Perm (List.ofFn (blockColor hγ)) := by
        rw [← Multiset.coe_eq_coe]
        ext i
        have c : ∀ v : Fin n → Fin m,
            Multiset.count i (List.ofFn v : Multiset (Fin m)) = content' v i := by
          intro v
          rw [List.ofFn_eq_map, ← Multiset.map_coe, Multiset.count_map, content', card_def,
            filter_val]
          congr 1
          exact Multiset.filter_congr fun _ _ => eq_comm
        rw [c, c, hc]
        exact (card_blockColor hγ i).symm
      exact List.ofFn_injective (perm.eq_of_pairwise' (pairwise_le_ofFn.2 mw)
        (pairwise_le_ofFn.2 mb))
    refine Nat.card_congr
      { toFun := fun T => ⟨⟨(T.1, blockColor hγ), (word T.1 T.2).1⟩, (word T.1 T.2).2⟩
        invFun := fun p => ⟨p.1.1.1, fun i hi => ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun p => ?_ }
    · have str := (mem_filter.1 p.1.2).2
      have e := unique p.1.1.2 (fun a b hab => Fin.le_def.2
        (le_trans (Nat.le_add_right _ _) (str a b hab))) p.2
      have hI' := mem_Ico.1 (desSet_subset _ hi)
      have h := str ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by simp; omega)
      rw [ite_eq_left hi, e] at h
      refine mem_cutSet_of_blk_ne γ (by omega) (by omega) fun hb => ?_
      change blk γ (i - 1) + 1 ≤ blk γ i at h
      omega
    · have str := (mem_filter.1 p.1.2).2
      have e := unique p.1.1.2 (fun a b hab => Fin.le_def.2
        (le_trans (Nat.le_add_right _ _) (str a b hab))) p.2
      exact Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))
  -- sum over the contents
  set Γ := gapVectors m n with hΓ
  have split : ∀ {α : Type} [Fintype α] (c : α → Fin m → ℕ), (∀ a, ∑ j, c a j = n) →
      Nat.card α = ∑ γ ∈ Γ, Nat.card {a : α // ∀ i, c a i = γ i} := by
    intro α _ c hc
    rw [Nat.card_eq_fintype_card, ← card_univ,
      card_eq_sum_card_fiberwise (f := c) (t := Γ) fun a _ => mem_gapVectors.2 (hc a)]
    refine sum_congr rfl fun γ _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg card (filter_congr fun a _ => funext_iff)
  have c1 : ∀ U : SSYT D m, ∑ j, content U.1 j = n := by
    intro U
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset D)) (f := U.1) (t := univ)
      fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_coe, hn] at h
    exact h.symm
  have c2 : ∀ p : I, ∑ j, content' p.1.2 j = n := by
    intro p
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := p.1.2) (t := univ)
      fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at h
    exact h.symm
  rw [split (fun U : SSYT D m => content U.1) c1, split (fun p : I => content' p.1.2) c2]
  exact sum_congr rfl fun γ hγ => bycontent γ (mem_gapVectors.1 hγ)

/-- The specialization `h_k ↦ binom(m + k - 1, k)` of `s_D` counts the semistandard tableaux. -/
theorem aeval_cellSchur_ones (hD : IsSkew D) (m : ℕ) :
    aeval (fun k : ℕ+ => (m.multichoose k : ℚ)) (cellSchur D) = Nat.card (SSYT D m) := by
  have h := congrArg (MvPolynomial.aeval fun _ : Fin m => (1 : ℚ)) (evalComplete_cellSchur hD m)
  have comp : (MvPolynomial.aeval fun _ : Fin m => (1 : ℚ)).comp (evalComplete m (varAlphabet m))
      = aeval fun k : ℕ+ => (m.multichoose k : ℚ) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    rw [AlgHom.comp_apply, aeval_X, ← hPos_pnat, evalComplete_hPos, completeHom_varAlphabet,
      hsymm, map_sum]
    have : ∀ s : Sym (Fin m) k,
        aeval (fun _ : Fin m => (1 : ℚ)) ((s.1.map X).prod : MvPolynomial (Fin m) ℚ) = 1 := by
      intro s
      rw [map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      simp
    rw [sum_congr rfl fun s _ => this s, sum_const, card_univ, Sym.card_sym_eq_multichoose,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show aeval (fun k : ℕ+ => (m.multichoose k : ℚ)) (cellSchur D)
    = (MvPolynomial.aeval fun _ : Fin m => (1 : ℚ))
        (evalComplete m (varAlphabet m) (cellSchur D)) by rw [← comp]; rfl, h, genPoly, map_sum]
  rw [sum_congr rfl (g := fun _ => (1 : ℚ)) fun U _ => by
    rw [map_prod]
    exact prod_eq_one fun x _ => aeval_X _ _, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

end SkewExistenceAyb.Components
