/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2TensorOrder.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Int.Basic

/-!
# The order argument on the Fourier tensor of `lem:two-input`

Formalizes the passage of `shields-2026-skew-restoration-clock.tex`, `lem:two-input`, from
`eq:private-tensor` to the vanishing of each summand: "Let `r_μ, v_μ` be the orders of the two
vectors ... At `μ = ν`, `R_0 = 0` gives `r_μ + v_μ > C` ... If the minimum of `r_μ, r_ν, r_{μ-ν}`
occurs at `μ`, the second tensor vanishes through `C`, hence both do.  A minimum at `ν` is symmetric.
If only `λ = μ - ν` attains it, apply the preceding case to `(λ, -ν)`."

The vectors are `R_μ = (Σ_a R̂_a^c(μ) z^a)_c` and `V_μ = (Σ_t V̂_t^b(μ) z^{-t})_b`, `c, b ∈ Fin g`, as
Laurent series in one variable over a field of characteristic zero.  The congruences of the text enter as the supports
`g ∣ c + a` of `R` and `b - t ≡ σ (mod g)` of `V`; `Rt ν λ` is the twist `R_λ^{(ν)}` (it multiplies
coefficients by scalars, so it only shrinks the support).

* `tensor_vanish`: from the tensor identity through cost `C`, `R_0 = 0`, equal orders of opposite
  characters, both summands of the tensor vanish through `C`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open HahnSeries Finset

variable {F : Type*} [Field F] {g : ℕ}

/-- `x` has no coefficient below the order bound `ρ`. -/
def Van (x : HahnSeries ℤ F) (ρ : WithTop ℤ) : Prop := ∀ e : ℤ, (e : WithTop ℤ) < ρ → x.coeff e = 0

theorem van_iff {x : HahnSeries ℤ F} {ρ : WithTop ℤ} : Van x ρ ↔ ρ ≤ x.orderTop := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    cases hx : x.orderTop with
    | top => rw [hx] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe e =>
      rw [hx] at hlt
      exact coeff_orderTop_ne hx (h e hlt)
  · intro h e he
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le he h)

theorem Van.mono {x : HahnSeries ℤ F} {ρ ρ' : WithTop ℤ} (h : Van x ρ) (hle : ρ' ≤ ρ) : Van x ρ' :=
  fun e he => h e (lt_of_lt_of_le he hle)

theorem Van.sub {x y : HahnSeries ℤ F} {ρ : WithTop ℤ} (hx : Van x ρ) (hy : Van y ρ) :
    Van (x - y) ρ := fun e he => by
  rw [coeff_sub, hx e he, hy e he, sub_zero]

theorem Van.mul {x y : HahnSeries ℤ F} {ρ τ : WithTop ℤ} (hx : Van x ρ) (hy : Van y τ) :
    Van (x * y) (ρ + τ) := by
  rw [van_iff] at hx hy ⊢
  exact (add_le_add hx hy).trans orderTop_add_le_mul

/-- The order of a vector of Laurent series. -/
noncomputable def ordv (X : Fin g → HahnSeries ℤ F) : WithTop ℤ :=
  Finset.univ.inf fun c => (X c).orderTop

theorem le_ordv_iff {X : Fin g → HahnSeries ℤ F} {ρ : WithTop ℤ} :
    ρ ≤ ordv X ↔ ∀ c, Van (X c) ρ := by
  unfold ordv
  rw [Finset.le_inf_iff]
  simp only [Finset.mem_univ, forall_true_left, van_iff]

/-- The leading coefficient of a product, from lower bounds on the two orders. -/
theorem coeff_mul_lead {A B : HahnSeries ℤ F} {r v : ℤ} (hA : Van A r) (hB : Van B v) :
    (A * B).coeff (r + v) = A.coeff r * B.coeff v := by
  classical
  rw [coeff_mul]
  have hz : ∀ ij ∈ Finset.antidiagonal A.isPWO_support B.isPWO_support (r + v),
      ij ≠ (r, v) → A.coeff ij.1 * B.coeff ij.2 = 0 := by
    intro ij hij hne
    obtain ⟨-, -, hs⟩ := Finset.mem_antidiagonal.1 hij
    by_cases h1 : ij.1 < r
    · rw [hA ij.1 (by exact_mod_cast h1), zero_mul]
    · have h2 : ij.2 < v := by
        by_contra h2
        apply hne
        have e1 : ij.1 = r := by omega
        have e2 : ij.2 = v := by omega
        exact Prod.ext e1 e2
      rw [hB ij.2 (by exact_mod_cast h2), mul_zero]
  by_cases h : (r, v) ∈ Finset.antidiagonal A.isPWO_support B.isPWO_support (r + v)
  · exact Finset.sum_eq_single (r, v) hz (fun h' => absurd h h')
  · rw [Finset.sum_eq_zero fun ij hij => hz ij hij (fun he => h (he ▸ hij))]
    by_contra hne
    apply h
    refine Finset.mem_antidiagonal.2 ⟨?_, ?_, rfl⟩
    · exact fun h0 => hne (by simp [h0])
    · exact fun h0 => hne (by simp [h0])

/-- A leading pair of two vectors of finite order has a nonzero product coefficient. -/
theorem exists_pair_ne {X Y : Fin g → HahnSeries ℤ F} {r v : ℤ} (hX : ordv X = r)
    (hY : ordv Y = v) : ∃ c b, (X c * Y b).coeff (r + v) ≠ 0 := by
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h; simp [ordv] at hX
    · exact h
  haveI : Nonempty (Fin g) := ⟨⟨0, hgpos⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun c => (X c).orderTop)
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun c => (Y c).orderTop)
  have hXc : (X c).orderTop = r := by rw [← hc]; exact hX
  have hYb : (Y b).orderTop = v := by rw [← hb]; exact hY
  refine ⟨c, b, ?_⟩
  rw [coeff_mul_lead (le_ordv_iff.1 hX.ge c) (le_ordv_iff.1 hY.ge b)]
  exact mul_ne_zero (coeff_orderTop_ne hXc) (coeff_orderTop_ne hYb)

theorem eq_of_dvd_add {c b : Fin g} {k : ℤ} (hc : (g : ℤ) ∣ ((c : ℕ) : ℤ) + k)
    (hb : (g : ℤ) ∣ ((b : ℕ) : ℤ) + k) : c = b := by
  have h1 : (g : ℤ) ∣ ((c : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by
    have := dvd_sub hc hb
    convert this using 1; ring
  have h2 : |((c : ℕ) : ℤ) - ((b : ℕ) : ℤ)| < g := by
    have := c.2; have := b.2
    rw [abs_lt]; omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  exact Fin.ext (by omega)

/-- **The symmetric leading term.**  If the symmetrized tensor `X ⊗ Y + Y ⊗ X` vanishes through
cost `C`, the leading vectors of `X` and `Y` are supported on one coordinate each (the congruence
of `Y`), so `ord X + ord Y > C`. -/
theorem sym_lead [CharZero F] {σ : ℤ} {X Y : Fin g → HahnSeries ℤ F}
    (hYs : ∀ b e, (Y b).coeff e ≠ 0 → (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - σ))
    {r v : ℤ} (hX : ordv X = r) (hY : ordv Y = v) {C : ℤ} (hrv : r + v ≤ C)
    (h : ∀ (c b : Fin g) (e : ℤ), e ≤ C → (X c * Y b + Y c * X b).coeff e = 0) : False := by
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h; simp [ordv] at hX
    · exact h
  haveI : Nonempty (Fin g) := ⟨⟨0, hgpos⟩⟩
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun c => (X c).orderTop)
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (fun c => (Y c).orderTop)
  have hXc : (X c).orderTop = r := by rw [← hc]; exact hX
  have hYb : (Y b).orderTop = v := by rw [← hb]; exact hY
  have hx : (X c).coeff r * (Y b).coeff v ≠ 0 :=
    mul_ne_zero (coeff_orderTop_ne hXc) (coeff_orderTop_ne hYb)
  have e0 := h c b (r + v) hrv
  have h2 := coeff_mul_lead (le_ordv_iff.1 hY.ge c) (le_ordv_iff.1 hX.ge b)
  rw [add_comm v r] at h2
  rw [coeff_add, coeff_mul_lead (le_ordv_iff.1 hX.ge c) (le_ordv_iff.1 hY.ge b), h2] at e0
  by_cases hcb : c = b
  · subst hcb
    apply hx
    have h3 : (2 : F) * ((X c).coeff r * (Y c).coeff v) = 0 := by
      rw [two_mul]; nth_rw 2 [mul_comm]; exact e0
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  · have hz : (Y c).coeff v = 0 := by
      by_contra hne
      exact hcb (eq_of_dvd_add (k := v - σ) (hYs c v hne) (hYs b v (coeff_orderTop_ne hYb)))
    rw [hz, zero_mul, add_zero] at e0
    exact hx e0

/-- **`eq:private-tensor`: both summands vanish through the cost `C`.** -/
theorem tensor_vanish {ι : Type*} [AddCommGroup ι] [CharZero F] (σ C : ℤ)
    (R V : ι → Fin g → HahnSeries ℤ F) (Rt : ι → ι → Fin g → HahnSeries ℤ F)
    (hVsupp : ∀ μ b e, (V μ b).coeff e ≠ 0 → (g : ℤ) ∣ ((b : ℕ) : ℤ) + (e - σ))
    (hRt : ∀ ν l c e, (Rt ν l c).coeff e ≠ 0 → (R l c).coeff e ≠ 0)
    (hR0 : ∀ c, R 0 c = 0)
    (hcR : ∀ μ, ordv (R (-μ)) = ordv (R μ)) (hcV : ∀ μ, ordv (V (-μ)) = ordv (V μ))
    (hT : ∀ μ ν (c b : Fin g) (e : ℤ), e ≤ C →
      ((R μ c - Rt ν (μ - ν) c) * V ν b + V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0) :
    ∀ μ ν (c b : Fin g) (e : ℤ), e ≤ C →
      ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 ∧
      (V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
  have hVanRt : ∀ ν l c ρ, Van (R l c) ρ → Van (Rt ν l c) ρ := fun ν l c ρ h e he => by
    by_contra hne
    exact hRt ν l c e hne (h e he)
  have hRt0 : ∀ ν c, Rt ν 0 c = 0 := fun ν c => by
    ext e
    by_contra hne
    have := hRt ν 0 c e hne
    rw [hR0 c] at this
    exact this (by simp)
  have hVanR : ∀ μ ρ, ρ ≤ ordv (R μ) → ∀ c, Van (R μ c) ρ := fun μ ρ h => le_ordv_iff.1 h
  have hVanV : ∀ μ ρ, ρ ≤ ordv (V μ) → ∀ c, Van (V μ c) ρ := fun μ ρ h => le_ordv_iff.1 h
  have hcoe : ∀ {A B : HahnSeries ℤ F} {ρ τ : WithTop ℤ} {e : ℤ}, Van A ρ → Van B τ →
      ((C : ℤ) : WithTop ℤ) < ρ + τ → e ≤ C → (A * B).coeff e = 0 := by
    intro A B ρ τ e hA hB hlt he
    exact (hA.mul hB) e (lt_of_le_of_lt (WithTop.coe_le_coe.2 he) hlt)
  -- the gap at each character
  have hgap : ∀ μ, ((C : ℤ) : WithTop ℤ) < ordv (R μ) + ordv (V μ) := by
    intro μ
    by_contra hle
    push_neg at hle
    cases hr : ordv (R μ) with
    | top => rw [hr] at hle; simp at hle
    | coe r =>
      cases hv : ordv (V μ) with
      | top => rw [hv] at hle; simp at hle
      | coe v =>
        rw [hr, hv] at hle
        have hrv : r + v ≤ C := by exact_mod_cast hle
        refine sym_lead (σ := σ) (hVsupp μ) hr hv hrv ?_
        intro c b e he
        have := hT μ μ c b e he
        rw [sub_self, hRt0, hRt0, sub_zero, sub_zero] at this
        exact this
  -- minimum at the first character
  have caseA : ∀ μ ν, ordv (R μ) ≤ ordv (R ν) → ordv (R μ) ≤ ordv (R (μ - ν)) →
      ∀ (c b : Fin g) (e : ℤ), e ≤ C →
        ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 ∧
        (V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
    intro μ ν h1 h2 c b e he
    have hs : (V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
      refine hcoe (ρ := ordv (V μ)) (τ := ordv (R μ)) (hVanV μ _ le_rfl c) ?_ ?_ he
      · refine Van.sub (hVanR ν _ h1 b) (hVanRt μ _ b _ ?_)
        have h3 : ordv (R μ) ≤ ordv (R (ν - μ)) := by
          rw [← neg_sub, hcR]; exact h2
        exact hVanR (ν - μ) _ h3 b
      · rw [add_comm]; exact hgap μ
    refine ⟨?_, hs⟩
    have := hT μ ν c b e he
    rw [coeff_add, hs, add_zero] at this
    exact this
  -- minimum at the second character
  have caseB : ∀ μ ν, ordv (R ν) ≤ ordv (R μ) → ordv (R ν) ≤ ordv (R (μ - ν)) →
      ∀ (c b : Fin g) (e : ℤ), e ≤ C →
        ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 ∧
        (V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
    intro μ ν h1 h2 c b e he
    have hf : ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 := by
      refine hcoe (ρ := ordv (R ν)) (τ := ordv (V ν)) ?_ (hVanV ν _ le_rfl b) (hgap ν) he
      exact Van.sub (hVanR μ _ h1 c) (hVanRt ν _ c _ (hVanR (μ - ν) _ h2 c))
    refine ⟨hf, ?_⟩
    have := hT μ ν c b e he
    rw [coeff_add, hf, zero_add] at this
    exact this
  -- the minimum attained only at `μ - ν`
  have caseC : ∀ μ ν, ordv (R (μ - ν)) < ordv (R μ) → ordv (R (μ - ν)) < ordv (R ν) →
      ∀ (c b : Fin g) (e : ℤ), e ≤ C →
        ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 ∧
        (V μ c * (R ν b - Rt μ (ν - μ) b)).coeff e = 0 := by
    intro μ ν h1 h2
    have hA := caseA (μ - ν) (-ν) (by rw [hcR]; exact h2.le)
      (by rw [sub_neg_eq_add, sub_add_cancel]; exact h1.le)
    rw [sub_neg_eq_add, sub_add_cancel] at hA
    have hbig : ((C : ℤ) : WithTop ℤ) < ordv (R (μ - ν)) + ordv (V ν) := by
      by_contra hle
      push_neg at hle
      cases hr : ordv (R (μ - ν)) with
      | top => rw [hr] at hle; simp at hle
      | coe r =>
        rw [← hcV ν] at hle
        cases hv : ordv (V (-ν)) with
        | top => rw [hv] at hle; simp at hle
        | coe v =>
          rw [hr, hv] at hle
          have hrv : r + v ≤ C := by exact_mod_cast hle
          have hrμ : ((r : ℤ) : WithTop ℤ) < ordv (R μ) := by rw [← hr]; exact h1
          have hordX : ordv (fun c => R (μ - ν) c - Rt (-ν) μ c) = r := by
            apply le_antisymm
            · have hgpos : 0 < g := by
                rcases Nat.eq_zero_or_pos g with h | h
                · subst h; simp [ordv] at hr
                · exact h
              haveI : Nonempty (Fin g) := ⟨⟨0, hgpos⟩⟩
              obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
                (fun c => (R (μ - ν) c).orderTop)
              have hc0' : (R (μ - ν) c0).orderTop = r := by rw [← hc0]; exact hr
              have hRtz : (Rt (-ν) μ c0).coeff r = 0 :=
                hVanRt (-ν) μ c0 _ (hVanR μ _ le_rfl c0) r hrμ
              have hne : (R (μ - ν) c0 - Rt (-ν) μ c0).coeff r ≠ 0 := by
                rw [coeff_sub, hRtz, sub_zero]; exact coeff_orderTop_ne hc0'
              exact (Finset.inf_le (Finset.mem_univ c0)).trans (orderTop_le_of_coeff_ne_zero hne)
            · rw [le_ordv_iff]
              intro c
              refine Van.sub (hVanR (μ - ν) _ (le_of_eq hr.symm) c) (hVanRt (-ν) μ c _ ?_)
              exact hVanR μ _ hrμ.le c
          obtain ⟨c, b, hcb⟩ := exists_pair_ne hordX (show ordv (V (-ν)) = v from hv)
          exact hcb ((hA c b (r + v) hrv).1)
    have hf : ∀ (c b : Fin g) (e : ℤ), e ≤ C →
        ((R μ c - Rt ν (μ - ν) c) * V ν b).coeff e = 0 := by
      intro c b e he
      refine hcoe (ρ := ordv (R (μ - ν))) (τ := ordv (V ν)) ?_ (hVanV ν _ le_rfl b) hbig he
      exact Van.sub (hVanR μ _ h1.le c) (hVanRt ν _ c _ (hVanR (μ - ν) _ le_rfl c))
    intro c b e he
    refine ⟨hf c b e he, ?_⟩
    have := hT μ ν c b e he
    rw [coeff_add, hf c b e he, zero_add] at this
    exact this
  intro μ ν c b e he
  by_cases hA : ordv (R μ) ≤ ordv (R ν) ∧ ordv (R μ) ≤ ordv (R (μ - ν))
  · exact caseA μ ν hA.1 hA.2 c b e he
  by_cases hB : ordv (R ν) ≤ ordv (R μ) ∧ ordv (R ν) ≤ ordv (R (μ - ν))
  · exact caseB μ ν hB.1 hB.2 c b e he
  have hC : ordv (R (μ - ν)) < ordv (R μ) ∧ ordv (R (μ - ν)) < ordv (R ν) := by
    rcases le_total (ordv (R μ)) (ordv (R ν)) with hab | hab
    · have : ordv (R (μ - ν)) < ordv (R μ) := by
        by_contra hc; push_neg at hc; exact hA ⟨hab, hc⟩
      exact ⟨this, lt_of_lt_of_le this hab⟩
    · have : ordv (R (μ - ν)) < ordv (R ν) := by
        by_contra hc; push_neg at hc; exact hB ⟨hab, hc⟩
      exact ⟨lt_of_lt_of_le this hab, this⟩
  exact caseC μ ν hC.1 hC.2 c b e he

end SkewRestorationClock.Compensation
