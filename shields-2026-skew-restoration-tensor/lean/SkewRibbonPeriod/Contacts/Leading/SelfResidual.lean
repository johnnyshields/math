-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/SelfResidual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/SelfResidual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/SelfResidual.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.SelfLimit

/-!
# The residual at the omitted row when it is also a column

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-self-limit`).

When the contact row `ρ` is also a column of the system, its row residual carries the diagonal
entry `ν` against the anchor unknown `u_ρ`.  If the anchor input carries `ν` (the contact column is
an anchor row), `u = -D⁻¹(P v + b₀ + ν β)` has `ν`-part `-ν D⁻¹β`, so the residual is
`ν² (-(D⁻¹β)_ρ) + O(ν)`.  `OrdGe n x` says the coefficients of `x` below `ν^{-n}` vanish.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries Matrix

/-- All coefficients of `x` below `n` vanish. -/
def OrdGe (n : ℤ) (x : HahnSeries ℤ ℝ) : Prop := ∀ k < n, x.coeff k = 0

theorem OrdGe.add {n : ℤ} {x y : HahnSeries ℤ ℝ} (hx : OrdGe n x) (hy : OrdGe n y) :
    OrdGe n (x + y) := fun k hk => by rw [coeff_add, hx k hk, hy k hk, add_zero]

theorem OrdGe.neg {n : ℤ} {x : HahnSeries ℤ ℝ} (hx : OrdGe n x) : OrdGe n (-x) := fun k hk => by
  rw [coeff_neg, hx k hk, neg_zero]

theorem OrdGe.mono {n m : ℤ} {x : HahnSeries ℤ ℝ} (hx : OrdGe n x) (h : m ≤ n) : OrdGe m x :=
  fun k hk => hx k (lt_of_lt_of_le hk h)

theorem OrdGe.sum {ι : Type*} (s : Finset ι) {n : ℤ} {f : ι → HahnSeries ℤ ℝ}
    (h : ∀ i ∈ s, OrdGe n (f i)) : OrdGe n (∑ i ∈ s, f i) := fun k hk => by
  rw [coeff_sum_series]
  exact sum_eq_zero fun i hi => h i hi k hk

theorem OrdGe.C_mul {n : ℤ} {x : HahnSeries ℤ ℝ} (a : ℝ) (hx : OrdGe n x) :
    OrdGe n (HahnSeries.C a * x) := fun k hk => by
  rw [C_mul_eq_smul, coeff_smul, hx k hk, smul_zero]

theorem OrdGe.nu_mul {n : ℤ} {x : HahnSeries ℤ ℝ} (hx : OrdGe n x) : OrdGe (n - 1) (nu * x) :=
  fun k hk => by
    have := coeff_single_mul_add (r := (1 : ℝ)) (x := x) (a := k + 1) (b := -1)
    rw [show k + 1 + -1 = k by ring] at this
    rw [nu, this, hx (k + 1) (by omega), mul_zero]

theorem ordGe_C (a : ℝ) : OrdGe 0 (HahnSeries.C a) := fun k hk => by
  rw [C_apply, coeff_single_of_ne (by omega)]

theorem ordGe_ofPowerSeries (p : PowerSeries ℝ) : OrdGe 0 (ofPowerSeries ℤ ℝ p) :=
  fun k hk => coeff_ofPowerSeries_neg p hk

theorem hasLead_two (c : ℝ) (hc : c ≠ 0) : HasLead (HahnSeries.single (-2 : ℤ) c) 2 c := by
  have h := hasLead_of_series (-2) (PowerSeries.C c) (by simpa using hc)
  have e : (HahnSeries.single (-2 : ℤ) (1 : ℝ) * ofPowerSeries ℤ ℝ (PowerSeries.C c)) = HahnSeries.single (-2) c := by
    rw [ofPowerSeries_C, C_apply, single_mul_single]
    simp
  rw [e] at h
  simpa using h

section System

variable {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ]

/-- `lem:contact-self-limit` at the matrix level, anchor input carrying `ν`: the residual at the
omitted row, `C c' + q'·u + p'·v + ν u_{k₀}`, is `ν² (-(D⁻¹β)_{k₀}) + O(ν)`. -/
theorem system_self_one (D : Matrix ι κ ℝ) (Dinv : Matrix κ ι ℝ) (hD : Dinv * D = 1)
    (P : Matrix ι ζ ℝ) (Q : Matrix ζ κ ℝ) (S : Matrix ζ ζ ℝ) (b₀ β : ι → ℝ) (c : ζ → ℝ)
    (u : κ → HahnSeries ℤ ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (e1 : cm D *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0)
    (e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0)
    (q' : κ → ℝ) (p' : ζ → ℝ) (c' : ℝ) (k0 : κ) :
    -(Dinv *ᵥ β) k0 ≠ 0 →
      HasLead (HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v + nu * u k0) 2 (-(Dinv *ᵥ β) k0) := by
  intro hne
  obtain ⟨hred, hu⟩ := reduced_equation D Dinv hD P Q S b₀ β c u v e1 e2
  obtain ⟨r, hr, -⟩ := nonanchor_series (S - Q * Dinv * P) (c - (Q * Dinv) *ᵥ b₀)
    (-((Q * Dinv) *ᵥ β)) v hred
  have hv : ∀ z, OrdGe 0 (v z) := fun z => by rw [hr z]; exact ordGe_ofPowerSeries _
  set s : ι → HahnSeries ℤ ℝ := fun i => ∑ z, HahnSeries.C (P i z) * v z + HahnSeries.C (b₀ i)
    with hs
  have hso : ∀ i, OrdGe 0 (s i) := fun i =>
    ((OrdGe.sum _ fun z _ => (hv z).C_mul (P i z))).add (ordGe_C _)
  have huk : ∀ k, u k = -(∑ i, HahnSeries.C (Dinv k i) * s i) -
      nu * HahnSeries.C ((Dinv *ᵥ β) k) := by
    intro k
    rw [hu]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, cm, Matrix.map_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, cv, hs, mul_add, sum_add_distrib]
    simp only [map_sum, map_mul, mul_sum]
    have e : ∑ x, HahnSeries.C (Dinv k x) * (nu * HahnSeries.C (β x)) =
        ∑ i, nu * (HahnSeries.C (Dinv k i) * HahnSeries.C (β i)) :=
      sum_congr rfl fun i _ => by ring
    rw [e]
    ring
  -- the residual
  have hA : ∀ k, OrdGe 0 (∑ i, HahnSeries.C (Dinv k i) * s i) := fun k =>
    OrdGe.sum _ fun i _ => (hso i).C_mul _
  set c2 : κ → ℝ := fun k => (Dinv *ᵥ β) k with hc2
  have hW : HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v + nu * u k0 - HahnSeries.single (-2 : ℤ) (-(c2 k0)) =
      HahnSeries.C c' + ∑ k, (-(HahnSeries.C (q' k) * ∑ i, HahnSeries.C (Dinv k i) * s i) -
        nu * (HahnSeries.C (q' k) * HahnSeries.C (c2 k))) +
      ∑ z, HahnSeries.C (p' z) * v z - nu * ∑ i, HahnSeries.C (Dinv k0 i) * s i := by
    have hsn : HahnSeries.single (-2 : ℤ) (-(c2 k0)) = -(nu * nu * HahnSeries.C (c2 k0)) := by
      rw [nu, C_apply, single_mul_single, single_mul_single]
      simp
    rw [hsn]
    simp only [dotProduct, cv]
    rw [huk k0]
    have : ∑ k, HahnSeries.C (q' k) * u k = ∑ k, (-(HahnSeries.C (q' k) *
        ∑ i, HahnSeries.C (Dinv k i) * s i) - nu * (HahnSeries.C (q' k) * HahnSeries.C (c2 k))) :=
      sum_congr rfl fun k _ => by rw [huk k]; ring
    rw [this]
    ring
  have hWo : OrdGe (-1) (HahnSeries.C c' + ∑ k, (-(HahnSeries.C (q' k) *
        ∑ i, HahnSeries.C (Dinv k i) * s i) -
        nu * (HahnSeries.C (q' k) * HahnSeries.C (c2 k))) +
      ∑ z, HahnSeries.C (p' z) * v z - nu * ∑ i, HahnSeries.C (Dinv k0 i) * s i) := by
    have o1 : OrdGe (-1) (HahnSeries.C c') := (ordGe_C c').mono (by omega)
    have o2 : OrdGe (-1) (∑ k, (-(HahnSeries.C (q' k) * ∑ i, HahnSeries.C (Dinv k i) * s i) -
        nu * (HahnSeries.C (q' k) * HahnSeries.C (c2 k)))) := by
      refine OrdGe.sum _ fun k _ => ?_
      rw [sub_eq_add_neg]
      refine OrdGe.add (((hA k).C_mul (q' k)).neg.mono (by omega)) ?_
      rw [← map_mul]
      exact ((ordGe_C _).nu_mul).neg.mono (by omega)
    have o3 : OrdGe (-1) (∑ z, HahnSeries.C (p' z) * v z) :=
      (OrdGe.sum _ fun z _ => (hv z).C_mul (p' z)).mono (by omega)
    have o4 : OrdGe (-1) (nu * ∑ i, HahnSeries.C (Dinv k0 i) * s i) :=
      ((hA k0).nu_mul).mono (by omega)
    rw [sub_eq_add_neg]
    exact ((o1.add o2).add o3).add o4.neg
  have hlead : HasLead (HahnSeries.single (-2 : ℤ) (-(c2 k0))) 2 (-(c2 k0)) :=
    hasLead_two _ hne
  have := hasLead_add_of_coeff hlead (T := HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v +
    nu * u k0 - HahnSeries.single (-2 : ℤ) (-(c2 k0))) (by
      intro n hn
      rw [hW]
      exact hWo n (by omega))
  rw [add_sub_cancel] at this
  exact this

end System

section Label

variable {Rw Cl : Finset ℤ} {ρ τ : ℤ}

/-- `lem:contact-self-limit`, both contacts units: the residual at the omitted row `ρ`, which is
also a column, is `ν² (-D⁻¹_{ρτ}) + O(ν)` when the contact column `τ` is an anchor row. -/
theorem label_self_one (g : ℤ → ℤ → ℝ) (hρ : ρ ∈ Rw) (hτ : τ ∈ Cl) (hρτ : ρ ≠ τ)
    (hρA : ρ ∈ anchorCols Rw Cl ρ τ)
    (x : ℤ → HahnSeries ℤ ℝ) (hxτ : x τ = 1)
    (hx : ∀ a ∈ Rw, a ≠ ρ → ∑ b ∈ Cl, ent g a b * x b = 0)
    (hτI : τ ∈ anchorRows Rw Cl ρ τ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ)
    (hD : Dinv * anchorBlock g Rw Cl ρ τ = 1) :
    -Dinv ⟨ρ, hρA⟩ ⟨τ, hτI⟩ ≠ 0 →
      HasLead (∑ b ∈ Cl, ent g ρ b * x b) 2 (-Dinv ⟨ρ, hρA⟩ ⟨τ, hτI⟩) := by
  classical
  intro hne
  let P : Matrix ↥(anchorRows Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ := Matrix.of fun i z => g i z
  let Q : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(anchorCols Rw Cl ρ τ) ℝ := Matrix.of fun z k => g z k
  let S : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ :=
    Matrix.of fun z z' => if (z : ℤ) = z' then 0 else g z z'
  let b₀ : ↥(anchorRows Rw Cl ρ τ) → ℝ := fun i => if (i : ℤ) = τ then 0 else g i τ
  let β : ↥(anchorRows Rw Cl ρ τ) → ℝ := fun i => if i = ⟨τ, hτI⟩ then 1 else 0
  let c : ↥(nonanchor Rw Cl ρ τ) → ℝ := fun z => g z τ
  let u : ↥(anchorCols Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun k => x k
  let v : ↥(nonanchor Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun z => x z
  have hsC : ∀ F : ℤ → HahnSeries ℤ ℝ,
      ∑ k ∈ (anchorCols Rw Cl ρ τ), F k = ∑ k : ↥(anchorCols Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (anchorCols Rw Cl ρ τ) F).symm
  have hsZ : ∀ F : ℤ → HahnSeries ℤ ℝ,
      ∑ k ∈ (nonanchor Rw Cl ρ τ), F k = ∑ k : ↥(nonanchor Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (nonanchor Rw Cl ρ τ) F).symm
  have hτC : τ ∈ Cl := hτ
  have e1 : cm (anchorBlock g Rw Cl ρ τ) *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0 := by
    funext i
    have h := hx i (mem_anchorRows.mp i.2).1 (mem_anchorRows.mp i.2).2.1
    rw [expand_anchor_row g x hτC i.2, hxτ, mul_one, hsC, hsZ] at h
    have hent : ent g i τ = HahnSeries.C (b₀ i) + nu * HahnSeries.C (β i) := by
      by_cases hi : (i : ℤ) = τ
      · have : i = ⟨τ, hτI⟩ := Subtype.ext hi
        simp [ent, hi, b₀, β, this]
      · have : i ≠ ⟨τ, hτI⟩ := fun h' => hi (congrArg Subtype.val h')
        simp [ent, hi, b₀, β, this]
    rw [hent] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, anchorBlock, P, Matrix.of_apply, u, v]
    linear_combination h
  have e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0 := by
    funext z
    have h := hx z (mem_nonanchor.mp z.2).1 (mem_nonanchor.mp z.2).2.2.1
    rw [expand_nonanchor_row g x hτC z.2, hxτ, mul_one, hsC, hsZ] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Q, S, Matrix.of_apply, u, v, c]
    linear_combination h
  have key := system_self_one (anchorBlock g Rw Cl ρ τ) Dinv hD P Q S b₀ β c u v e1 e2
    (fun k => if (k : ℤ) = ρ then 0 else g ρ k) (fun z => g ρ z) (g ρ τ) ⟨ρ, hρA⟩
  have hcoef : (Dinv *ᵥ β) ⟨ρ, hρA⟩ = Dinv ⟨ρ, hρA⟩ ⟨τ, hτI⟩ := by
    simp [Matrix.mulVec, dotProduct, β, mul_ite]
  rw [hcoef] at key
  have hres : ∑ b ∈ Cl, ent g ρ b * x b =
      HahnSeries.C (g ρ τ) + cv (fun k : ↥(anchorCols Rw Cl ρ τ) => if (k : ℤ) = ρ then 0 else g ρ k)
          ⬝ᵥ u + cv (fun z : ↥(nonanchor Rw Cl ρ τ) => g ρ z) ⬝ᵥ v + nu * u ⟨ρ, hρA⟩ := by
    rw [sum_cols hτC (Rw := Rw) (ρ := ρ) (F := fun b => ent g ρ b * x b), hsC, hsZ, hxτ, mul_one,
      ent_of_ne g hρτ]
    have hk : ∀ k : ↥(anchorCols Rw Cl ρ τ), ent g ρ k * x k =
        HahnSeries.C (if (k : ℤ) = ρ then 0 else g ρ k) * u k +
          (if (k : ℤ) = ρ then nu * u k else 0) := by
      intro k
      by_cases hk : (k : ℤ) = ρ
      · simp [ent, hk, u]
      · simp [ent_of_ne g (Ne.symm hk), hk, u]
    have hz : ∀ z : ↥(nonanchor Rw Cl ρ τ), ent g ρ z * x z = HahnSeries.C (g ρ z) * v z := by
      intro z
      have : ρ ≠ (z : ℤ) := fun h => (mem_nonanchor.mp z.2).2.2.1 h.symm
      rw [ent_of_ne g this]
    rw [sum_congr rfl fun k _ => hk k, sum_add_distrib, sum_congr rfl fun z _ => hz z]
    have : ∑ k : ↥(anchorCols Rw Cl ρ τ), (if (k : ℤ) = ρ then nu * u k else 0) =
        nu * u ⟨ρ, hρA⟩ := by
      rw [Finset.sum_eq_single ⟨ρ, hρA⟩]
      · simp
      · intro k _ hk
        have : (k : ℤ) ≠ ρ := fun h => hk (Subtype.ext h)
        simp [this]
      · simp
    rw [this]
    simp only [dotProduct, cv]
    ring
  rw [hres]
  exact key hne

end Label

end Contacts

end SkewRibbonPeriod
