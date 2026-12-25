/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-!
# The private tensor comparison

The order argument in the earlier case of `lem:smaller-grid`.  Two families of vectors of Laurent
series, indexed by the characters of a finite cyclic group, satisfy the symmetrized identity
`(L_μ - L_{μ-ν}^{(ν)}) ⊗ V_ν + V_μ ⊗ (L_ν - L_{ν-μ}^{(μ)}) = 0` through a fixed degree, where the
twist `(ν)` preserves orders, `L_0 = 0`, and opposite frequencies have equal orders.  Then each of
the two tensors vanishes separately.
-/

namespace SkewExistenceAyb.Grids

open Finset HahnSeries

variable {K ι G : Type*} [Field K]

/-- The order of a vector of Laurent series. -/
noncomputable def vecOrder [Fintype ι] (X : ι → LaurentSeries K) : WithTop ℤ :=
  univ.inf fun c => (X c).orderTop

/-- `X ⊗ Y` vanishes through degree `B`. -/
def TensorVanishes (B : ℤ) (X Y : ι → LaurentSeries K) : Prop :=
  ∀ c b, ∀ n ≤ B, (X c * Y b).coeff n = 0

variable [Fintype ι] {B : ℤ} {X Y : ι → LaurentSeries K}

theorem vecOrder_le (X : ι → LaurentSeries K) (c : ι) : vecOrder X ≤ (X c).orderTop :=
  inf_le (mem_univ c)

theorem le_vecOrder {a : WithTop ℤ} (h : ∀ c, a ≤ (X c).orderTop) : a ≤ vecOrder X :=
  Finset.le_inf fun c _ => h c

theorem exists_orderTop_eq_vecOrder (h : vecOrder X ≠ ⊤) : ∃ c, (X c).orderTop = vecOrder X := by
  have hne : (univ : Finset ι).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro e
    exact h (by rw [vecOrder, e, inf_empty])
  obtain ⟨c, -, hc⟩ := exists_mem_eq_inf _ hne fun c => (X c).orderTop
  exact ⟨c, hc.symm⟩

theorem tensorVanishes_of_lt (h : (B : WithTop ℤ) < vecOrder X + vecOrder Y) :
    TensorVanishes B X Y := by
  intro c b n hn
  refine coeff_eq_zero_of_lt_orderTop ?_
  rw [orderTop_mul]
  exact (WithTop.coe_le_coe.2 hn).trans_lt
    (h.trans_le (add_le_add (vecOrder_le X c) (vecOrder_le Y b)))

theorem lt_of_tensorVanishes (h : TensorVanishes B X Y) :
    (B : WithTop ℤ) < vecOrder X + vecOrder Y := by
  by_contra hc
  rw [not_lt] at hc
  have ht : vecOrder X + vecOrder Y ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hc
  rw [WithTop.add_ne_top] at ht
  obtain ⟨c, hcX⟩ := exists_orderTop_eq_vecOrder ht.1
  obtain ⟨b, hbY⟩ := exists_orderTop_eq_vecOrder ht.2
  rw [← hcX, ← hbY, ← orderTop_mul] at hc
  have h0 : X c * Y b ≠ 0 := fun e => by
    rw [e, orderTop_zero, top_le_iff] at hc
    exact WithTop.coe_ne_top hc
  rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe] at hc
  exact coeff_order_eq_zero.not.2 h0 (h c b _ hc)

/-- **The diagonal estimate**: a vanishing symmetrized tensor forces the sum of the orders past
the degree. -/
theorem lt_of_symm_tensor [CharZero K]
    (h : ∀ c b, ∀ n ≤ B, (X c * Y b + Y c * X b).coeff n = 0) :
    (B : WithTop ℤ) < vecOrder X + vecOrder Y := by
  by_contra hc
  rw [not_lt] at hc
  have ht : vecOrder X + vecOrder Y ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hc
  rw [WithTop.add_ne_top] at ht
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 ht.1
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 ht.2
  rw [← hx, ← hy, ← WithTop.coe_add, WithTop.coe_le_coe] at hc
  -- the leading coefficient of a product
  have lead : ∀ (a b : LaurentSeries K), (x : WithTop ℤ) ≤ a.orderTop →
      (y : WithTop ℤ) ≤ b.orderTop → (a * b).coeff (x + y) = a.coeff x * b.coeff y := by
    intro a b ha hb
    have strict : ∀ a b : LaurentSeries K, ((x + y : ℤ) : WithTop ℤ) < a.orderTop + b.orderTop →
        (a * b).coeff (x + y) = 0 := fun a b h =>
      coeff_eq_zero_of_lt_orderTop (by rwa [orderTop_mul])
    rcases ha.eq_or_lt with ea | la
    swap
    · rw [coeff_eq_zero_of_lt_orderTop la, zero_mul]
      refine strict a b ?_
      rw [WithTop.coe_add]
      exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top la hb
    rcases hb.eq_or_lt with eb | lb
    swap
    · rw [coeff_eq_zero_of_lt_orderTop lb, mul_zero]
      refine strict a b ?_
      rw [WithTop.coe_add]
      exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top ha lb
    have a0 : a ≠ 0 := fun e => by
      rw [e, orderTop_zero] at ea
      exact WithTop.coe_ne_top ea
    have b0 : b ≠ 0 := fun e => by
      rw [e, orderTop_zero] at eb
      exact WithTop.coe_ne_top eb
    rw [← order_eq_orderTop_of_ne_zero a0, WithTop.coe_inj] at ea
    rw [← order_eq_orderTop_of_ne_zero b0, WithTop.coe_inj] at eb
    rw [ea, eb, coeff_mul_order_add_order, leadingCoeff_eq, leadingCoeff_eq]
  have key : ∀ c b, (X c).coeff x * (Y b).coeff y + (Y c).coeff y * (X b).coeff x = 0 := by
    intro c b
    have hX : ∀ c, (x : WithTop ℤ) ≤ (X c).orderTop := fun c => hx ▸ vecOrder_le X c
    have hY : ∀ c, (y : WithTop ℤ) ≤ (Y c).orderTop := fun c => hy ▸ vecOrder_le Y c
    have h1 := h c b _ hc
    rwa [coeff_add, lead _ _ (hX c) (hY b), mul_comm (Y c), lead _ _ (hX b) (hY c),
      mul_comm ((X b).coeff x)] at h1
  have nz : ∀ (Z : ι → LaurentSeries K) (z : ℤ), (z : WithTop ℤ) = vecOrder Z →
      ∃ c, (Z c).coeff z ≠ 0 := by
    intro Z z hz
    obtain ⟨c, hc⟩ := exists_orderTop_eq_vecOrder (X := Z) (hz ▸ WithTop.coe_ne_top)
    refine ⟨c, ?_⟩
    have z0 : Z c ≠ 0 := fun e => by
      rw [e, orderTop_zero, ← hz] at hc
      exact WithTop.top_ne_coe hc
    rw [← hz, ← order_eq_orderTop_of_ne_zero z0, WithTop.coe_inj] at hc
    rw [← hc]
    exact coeff_order_eq_zero.not.2 z0
  obtain ⟨c0, hc0⟩ := nz X x hx
  obtain ⟨b0, hb0⟩ := nz Y y hy
  have h1 : (Y c0).coeff y = 0 := by
    have h2 : 2 * ((X c0).coeff x * (Y c0).coeff y) = 0 := by
      linear_combination key c0 c0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_left hc0
  have h3 := key c0 b0
  rw [h1, zero_mul, add_zero] at h3
  exact (mul_eq_zero.1 h3).elim hc0 hb0

/-- **The private tensor comparison.**  `L`, `V` are indexed by the frequencies `G`; `T ν κ` is
the twist of `L κ` by `ν`.  The symmetrized identity through degree `B` forces each tensor to
vanish. -/
theorem private_tensor [CharZero K] [AddCommGroup G] (L V : G → ι → LaurentSeries K)
    (T : G → G → ι → LaurentSeries K) (hT : ∀ ν κ c, (T ν κ c).orderTop = (L κ c).orderTop)
    (hL0 : L 0 = 0) (hLneg : ∀ μ, vecOrder (L (-μ)) = vecOrder (L μ))
    (hVneg : ∀ μ, vecOrder (V (-μ)) = vecOrder (V μ))
    (hid : ∀ μ ν c b, ∀ n ≤ B, ((L μ c - T ν (μ - ν) c) * V ν b +
      V μ c * (L ν b - T μ (ν - μ) b)).coeff n = 0) (μ ν : G) :
    TensorVanishes B (fun c => L μ c - T ν (μ - ν) c) (V ν) := by
  have T0 : ∀ κ c, T κ 0 c = 0 := fun κ c => by
    rw [← orderTop_eq_top, hT, hL0]
    exact orderTop_zero
  have diag : ∀ μ, (B : WithTop ℤ) < vecOrder (L μ) + vecOrder (V μ) := fun μ =>
    lt_of_symm_tensor fun c b n hn => by
      have := hid μ μ c b n hn
      rwa [sub_self, T0, T0, sub_zero, sub_zero] at this
  -- the order of a difference
  have sub_le : ∀ (μ ν : G) (a : WithTop ℤ), a ≤ vecOrder (L μ) → a ≤ vecOrder (L (μ - ν)) →
      a ≤ vecOrder fun c => L μ c - T ν (μ - ν) c := by
    intro μ ν a h1 h2
    refine le_vecOrder fun c => le_trans (le_min (h1.trans (vecOrder_le _ c)) ?_)
      min_orderTop_le_orderTop_sub
    rw [hT]
    exact h2.trans (vecOrder_le _ c)
  have flip : ∀ μ ν : G, vecOrder (L (ν - μ)) = vecOrder (L (μ - ν)) := fun μ ν => by
    rw [← neg_sub, hLneg]
  -- the case in which the least order is at the first frequency
  have first : ∀ μ ν : G, vecOrder (L μ) ≤ vecOrder (L ν) →
      vecOrder (L μ) ≤ vecOrder (L (μ - ν)) →
      TensorVanishes B (fun c => L μ c - T ν (μ - ν) c) (V ν) := by
    intro μ ν h1 h2 c b n hn
    have h3 : TensorVanishes B (V μ) fun b => L ν b - T μ (ν - μ) b := by
      refine tensorVanishes_of_lt ?_
      refine (diag μ).trans_le ?_
      rw [add_comm]
      exact add_le_add le_rfl (sub_le ν μ _ h1 (by rwa [flip]))
    have h4 := hid μ ν c b n hn
    rwa [coeff_add, h3 c b n hn, add_zero] at h4
  have second : ∀ μ ν : G, vecOrder (L ν) ≤ vecOrder (L μ) →
      vecOrder (L ν) ≤ vecOrder (L (μ - ν)) →
      TensorVanishes B (fun c => L μ c - T ν (μ - ν) c) (V ν) := fun μ ν h1 h2 =>
    tensorVanishes_of_lt ((diag ν).trans_le (add_le_add (sub_le μ ν _ h1 h2) le_rfl))
  by_cases h1 : vecOrder (L μ) ≤ vecOrder (L ν) ∧ vecOrder (L μ) ≤ vecOrder (L (μ - ν))
  · exact first μ ν h1.1 h1.2
  by_cases h2 : vecOrder (L ν) ≤ vecOrder (L μ) ∧ vecOrder (L ν) ≤ vecOrder (L (μ - ν))
  · exact second μ ν h2.1 h2.2
  -- the least order is strictly at the difference
  obtain ⟨l1, l2⟩ : vecOrder (L (μ - ν)) < vecOrder (L μ) ∧
      vecOrder (L (μ - ν)) < vecOrder (L ν) := by
    rcases le_total (vecOrder (L μ)) (vecOrder (L ν)) with h | h
    · have := lt_of_not_ge fun c => h1 ⟨h, c⟩
      exact ⟨this, this.trans_le h⟩
    · have := lt_of_not_ge fun c => h2 ⟨h, c⟩
      exact ⟨this.trans_le h, this⟩
  set κ := μ - ν with hκ
  have e : κ - -ν = μ := by rw [hκ]; abel
  have hv := lt_of_tensorVanishes (first κ (-ν) (by rw [hLneg]; exact l2.le)
    (by rw [e]; exact l1.le))
  rw [e, hVneg] at hv
  -- the first multiplier has exactly the order of `L κ`
  have hord : vecOrder (fun c => L κ c - T (-ν) μ c) ≤ vecOrder (L κ) := by
    obtain ⟨c, hc⟩ := exists_orderTop_eq_vecOrder (X := L κ) (ne_top_of_lt l1)
    refine (vecOrder_le _ c).trans_eq ?_
    rw [orderTop_sub, hc]
    rw [hT, hc]
    exact l1.trans_le (vecOrder_le _ c)
  refine tensorVanishes_of_lt (hv.trans_le (add_le_add (le_trans hord ?_) le_rfl))
  exact sub_le μ ν _ l1.le le_rfl

/-- **Distinct powers do not cancel**: if a Laurent series `a` times `v` vanishes through degree
`B`, every monomial of `a` separately carries `v` past `B`. -/
theorem coeff_eq_zero_of_mul_vanishes {a v : LaurentSeries K}
    (h : ∀ n ≤ B, (a * v).coeff n = 0) {k d : ℤ} (hk : a.coeff k ≠ 0) (hd : k + d ≤ B) :
    v.coeff d = 0 := by
  by_contra hv
  have h1 := lt_of_tensorVanishes (ι := Unit) (B := B) (X := fun _ => a) (Y := fun _ => v)
    fun _ _ => h
  have e : ∀ x : LaurentSeries K, vecOrder (fun _ : Unit => x) = x.orderTop := fun x => by
    simp [vecOrder]
  rw [e, e] at h1
  have h2 := add_le_add (orderTop_le_of_coeff_ne_zero hk) (orderTop_le_of_coeff_ne_zero hv)
  rw [← WithTop.coe_add] at h2
  exact absurd (h1.trans_le (h2.trans (WithTop.coe_le_coe.2 hd))) (lt_irrefl _)

end SkewExistenceAyb.Grids
