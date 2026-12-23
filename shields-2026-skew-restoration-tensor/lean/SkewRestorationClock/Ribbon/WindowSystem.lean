/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowSystem.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChainStep

/-!
# The reduced relation on a window of blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Keep each selected opening column and closing
row, eliminating all other proper seats."

`window_relation`: let a square system `Mat u = f` over `Frac Λ`, lower block triangular for
`b : α → ℕ` with entries the images of polynomials, and a window of blocks `lo ≤ b ≤ hi`.  Let two
columns `cl`, `cκ` (the left and right opening seats) and a row `rκ` (the right closing seat) lie in
the window, and let `κ' : E → α` enumerate the other columns of the window, with the rows `ρ e`
in the window.  The window equations, with the columns of earlier blocks moved to the forcing,
give `chain_step`: if `Mat rκ cl = h_j`, the entries involved are in the letters below `h_j`, the
eliminated determinant has a nonzero value at the pole and the Schur coefficient of `u_{cκ}`
expands to `T`, then `s u_{cl} + T u_{cκ} = g` with `s` a power series of positive constant
coefficient and `g` of pole order at most that of the forcing of the window.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators Matrix

section Window

variable {α : Type*} [Fintype α]

/-- **The window equations.**  For a row `r` of the window and a vector solving the system, the sum
over the columns of the window equals the forcing minus the contribution of the earlier blocks. -/
theorem window_sum (b : α → ℕ) (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, b r < b c → MatΛ r c = 0) (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c = f r) {lo hi : ℕ} (r : α)
    (hr : b r ≤ hi) :
    ∑ c ∈ Finset.univ.filter (fun c => lo ≤ b c ∧ b c ≤ hi),
        algebraMap Lambda LambdaField (MatΛ r c) * u c =
      f r - ∑ c ∈ Finset.univ.filter (fun c => b c < lo),
        algebraMap Lambda LambdaField (MatΛ r c) * u c := by
  classical
  have h1 := hsolve r
  have hsplit : ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c =
      ∑ c ∈ Finset.univ.filter (fun c => b c < lo),
        algebraMap Lambda LambdaField (MatΛ r c) * u c +
      ∑ c ∈ Finset.univ.filter (fun c => lo ≤ b c ∧ b c ≤ hi),
        algebraMap Lambda LambdaField (MatΛ r c) * u c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => b c < lo)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun c => ¬ b c < lo)
      (fun c => b c ≤ hi)]
    have h1' : (Finset.univ.filter fun c => ¬ b c < lo).filter (fun c => b c ≤ hi) =
        Finset.univ.filter (fun c => lo ≤ b c ∧ b c ≤ hi) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h2 : ∑ c ∈ (Finset.univ.filter fun c => ¬ b c < lo).filter (fun c => ¬ b c ≤ hi),
        algebraMap Lambda LambdaField (MatΛ r c) * u c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [hlow r c (by omega), map_zero, zero_mul]
    rw [h1', h2, add_zero]
  rw [← h1, hsplit]; ring

/-- The window, split into the eliminated columns and the two seat columns. -/
theorem window_split {E : Type*} [Fintype E] [DecidableEq E] (b : α → ℕ) {lo hi : ℕ}
    (cl cκ : α) (hne : cl ≠ cκ) (hcl : lo ≤ b cl ∧ b cl ≤ hi) (hcκ : lo ≤ b cκ ∧ b cκ ≤ hi)
    (κ' : E → α) (hinj : Function.Injective κ')
    (hrange : ∀ c, (lo ≤ b c ∧ b c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c)
    {M : Type*} [AddCommMonoid M] (t : α → M) :
    ∑ c ∈ Finset.univ.filter (fun c => lo ≤ b c ∧ b c ≤ hi), t c =
      ∑ e, t (κ' e) + t cl + t cκ := by
  classical
  have hfilter : Finset.univ.filter (fun c => lo ≤ b c ∧ b c ≤ hi) =
      insert cl (insert cκ (Finset.univ.image κ')) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hc
      by_cases h1 : c = cl
      · exact Or.inl h1
      · by_cases h2 : c = cκ
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ((hrange c).mp ⟨hc.1, hc.2, h1, h2⟩))
    · rintro (rfl | rfl | ⟨e, rfl⟩)
      · exact hcl
      · exact hcκ
      · have := (hrange (κ' e)).mpr ⟨e, rfl⟩
        exact ⟨this.1, this.2.1⟩
  rw [hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_image fun x _ y _ h => hinj h]
  · abel
  · intro h
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp h
    have := ((hrange (κ' e)).mpr ⟨e, rfl⟩).2.2.2
    exact this (by rw [he])
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hne h
    · obtain ⟨e, -, he⟩ := Finset.mem_image.mp h
      have := ((hrange (κ' e)).mpr ⟨e, rfl⟩).2.2.1
      exact this (by rw [he])


/-- **The two window equations in the form of `chain_step`.**  The eliminated equations of the
window and the seat equation of `rκ`, for any solution `(u, f)`. -/
theorem window_eqs {j : ℕ+} (φ : Lambda →+* LambdaField) (hφ : φ = algebraMap Lambda LambdaField)
    [DecidableEq α] (blk : α → ℕ) (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, blk r < blk c → MatΛ r c = 0) (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c = f r)
    {lo hi : ℕ} (cl cκ rκ : α) (hne : cl ≠ cκ) (hcl : lo ≤ blk cl ∧ blk cl ≤ hi)
    (hcκ : lo ≤ blk cκ ∧ blk cκ ≤ hi) (hrκ : blk rκ ≤ hi)
    {E : Type*} [Fintype E] [DecidableEq E] (κ' ρ : E → α) (hinj : Function.Injective κ')
    (hrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c)
    (hρ : ∀ e, blk (ρ e) ≤ hi) (hdl : MatΛ rκ cl = MvPolynomial.X j) :
    ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).map φ *ᵥ (fun e => u (κ' e)) +
      u cκ • (φ ∘ fun e => MatΛ (ρ e) cκ) + u cl • (φ ∘ fun e => MatΛ (ρ e) cl) =
      fun e => f (ρ e) - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ (ρ e) c) * u c) ∧
    ((φ ∘ fun e => MatΛ rκ (κ' e)) ⬝ᵥ (fun e => u (κ' e)) + φ (MatΛ rκ cκ) * u cκ +
      φ (MvPolynomial.X j) * u cl =
      f rκ - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ rκ c) * u c) := by
  classical
  subst hφ
  constructor
  · funext e
    have h1 := window_sum blk MatΛ hlow u f hsolve (lo := lo) (hi := hi) (ρ e) (hρ e)
    rw [window_split blk cl cκ hne hcl hcκ κ' hinj hrange
      (fun c => algebraMap Lambda LambdaField (MatΛ (ρ e) c) * u c)] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h1]; ring
  · have h1 := window_sum blk MatΛ hlow u f hsolve (lo := lo) (hi := hi) rκ hrκ
    rw [window_split blk cl cκ hne hcl hcκ κ' hinj hrange
      (fun c => algebraMap Lambda LambdaField (MatΛ rκ c) * u c)] at h1
    simp only [dotProduct, Function.comp_apply]
    rw [← h1, hdl]; ring

/-- **The reduced relation of a window.** -/
theorem window_relation {b j : ℕ+} {c₀ : KK} (hc₀ : c₀ ∈ lowSub b j) (hjb : j ≠ b)
    (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p)
    [DecidableEq α] (blk : α → ℕ) (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, blk r < blk c → MatΛ r c = 0) (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c = f r)
    {lo hi : ℕ} (cl cκ rκ : α) (hne : cl ≠ cκ) (hcl : lo ≤ blk cl ∧ blk cl ≤ hi)
    (hcκ : lo ≤ blk cκ ∧ blk cκ ≤ hi) (hrκ : blk rκ ≤ hi)
    {E : Type*} [Fintype E] [DecidableEq E] (κ' ρ : E → α) (hinj : Function.Injective κ')
    (hrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c)
    (hρ : ∀ e, blk (ρ e) ≤ hi)
    (hdl : MatΛ rκ cl = MvPolynomial.X j)
    (hA : ∀ e e', ∀ k ∈ (MatΛ (ρ e) (κ' e')).vars, k < j)
    (hbl : ∀ e, ∀ k ∈ (MatΛ (ρ e) cl).vars, k < j)
    (hc : ∀ e, ∀ k ∈ (MatΛ rκ (κ' e)).vars, k < j)
    (hD0 : (expandHom b c₀ (Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).det).coeff 0 ≠ 0)
    (hκ : expandHom b c₀ ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).det * MatΛ rκ cκ -
      (fun e => MatΛ rκ (κ' e)) ⬝ᵥ ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).adjugate *ᵥ
        fun e => MatΛ (ρ e) cκ)) =
      HahnSeries.single (1 : ℤ) (1 : KK) *
        expandHom b c₀ (Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).det)
    {a : ℤ}
    (hFr : PoleLE (ι (f rκ - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
      algebraMap Lambda LambdaField (MatΛ rκ c) * u c)) a)
    (hFE : ∀ e, PoleLE (ι (f (ρ e) - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo),
      algebraMap Lambda LambdaField (MatΛ (ρ e) c) * u c)) a) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g a ∧ s * ι (u cl) + HahnSeries.single (1 : ℤ) (1 : KK) * ι (u cκ) = g := by
  classical
  set φ := algebraMap Lambda LambdaField with hφ
  obtain ⟨he1, he2⟩ := window_eqs φ hφ blk MatΛ hlow u f hsolve cl cκ rκ hne hcl hcκ hrκ κ' ρ
    hinj hrange hρ hdl
  refine chain_step hc₀ hjb ι hι (Matrix.of fun e e' => MatΛ (ρ e) (κ' e'))
    (fun e => MatΛ (ρ e) cκ) (fun e => MatΛ (ρ e) cl) (fun e => MatΛ rκ (κ' e)) (MatΛ rκ cκ)
    hA hbl hc hD0 hκ (u cκ) (u cl)
    (f rκ - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ rκ c) * u c)
    (fun e => u (κ' e))
    (fun e => f (ρ e) - ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ (ρ e) c) * u c)
    he1 he2 hFr hFE

/-- **The Schur coefficient of `u_{cκ}` from the unit forcing at `rκ`.**  If `y` solves the system
with the unit forcing at the seat row `rκ`, vanishes on the earlier blocks and at `cl`, then
`(det A d_κ - c adj(A) b_κ) y_{cκ} = det A`.  With `y_{cκ} = L[cκ, rκ]` and `ι(L[cκ, rκ]) = T⁻¹`
this gives `expandHom (det A d_κ - c adj(A) b_κ) = T expandHom (det A)`, the hypothesis `hκ` of
`window_relation`. -/
theorem window_kappa {j : ℕ+} [DecidableEq α] (blk : α → ℕ) (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, blk r < blk c → MatΛ r c = 0) (y : α → LambdaField)
    {lo hi : ℕ} (cl cκ rκ : α)
    (hy : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * y c = if r = rκ then 1 else 0)
    (hne : cl ≠ cκ) (hcl : lo ≤ blk cl ∧ blk cl ≤ hi)
    (hcκ : lo ≤ blk cκ ∧ blk cκ ≤ hi) (hrκ : blk rκ ≤ hi)
    {E : Type*} [Fintype E] [DecidableEq E] (κ' ρ : E → α) (hinj : Function.Injective κ')
    (hrange : ∀ c, (lo ≤ blk c ∧ blk c ≤ hi ∧ c ≠ cl ∧ c ≠ cκ) ↔ ∃ e, κ' e = c)
    (hρ : ∀ e, blk (ρ e) ≤ hi) (hdl : MatΛ rκ cl = MvPolynomial.X j)
    (hylow : ∀ c, blk c < lo → y c = 0) (hyl : y cl = 0) (hρne : ∀ e, ρ e ≠ rκ) :
    algebraMap Lambda LambdaField
        ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).det * MatΛ rκ cκ -
          (fun e => MatΛ rκ (κ' e)) ⬝ᵥ ((Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).adjugate *ᵥ
            fun e => MatΛ (ρ e) cκ)) * y cκ =
      algebraMap Lambda LambdaField (Matrix.of fun e e' => MatΛ (ρ e) (κ' e')).det := by
  classical
  set φ := algebraMap Lambda LambdaField with hφ
  set A : Matrix E E Lambda := Matrix.of fun e e' => MatΛ (ρ e) (κ' e') with hA
  obtain ⟨he1, he2⟩ := window_eqs φ hφ blk MatΛ hlow y (fun r => if r = rκ then 1 else 0) hy cl cκ
    rκ hne hcl hcκ hrκ κ' ρ hinj hrange hρ hdl
  have hsum : ∀ r, ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ r c) * y c = 0 :=
    fun r => Finset.sum_eq_zero fun c hc => by
      rw [hylow c (Finset.mem_filter.mp hc).2, mul_zero]
  have hFE : (fun e => (fun r => if r = rκ then (1 : LambdaField) else 0) (ρ e) -
      ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ (ρ e) c) * y c) = 0 := by
    funext e; simp [hsum, hρne e]
  have hFr : (fun r => if r = rκ then (1 : LambdaField) else 0) rκ -
      ∑ c ∈ Finset.univ.filter (fun c => blk c < lo), φ (MatΛ rκ c) * y c = 1 := by
    simp [hsum]
  rw [hFE] at he1
  rw [hFr] at he2
  have hcl' := schur_cleared (A.map φ) (φ ∘ fun e => MatΛ (ρ e) cκ) (φ ∘ fun e => MatΛ (ρ e) cl)
    (φ ∘ fun e => MatΛ rκ (κ' e)) (φ (MatΛ rκ cκ)) (φ (MvPolynomial.X j)) (y cκ) (y cl) 1
    (fun e => y (κ' e)) 0 he1 he2
  have hdet : (A.map φ).det = φ A.det := (RingHom.map_det φ A).symm
  rw [hyl, mul_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero, mul_one, sub_zero, hdet] at hcl'
  rw [map_cleared φ A (fun e => MatΛ (ρ e) cκ) (fun e => MatΛ rκ (κ' e)) (MatΛ rκ cκ), hdet]
  exact hcl'

end Window

/-- **`hκ` from the extreme entry.**  If `φ(N) y = φ(D)` and `ι(y) = T⁻¹`, then
`expandHom N = T expandHom D`. -/
theorem expand_of_unit_forcing {b : ℕ+} {c₀ : KK} (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p)
    (N D : Lambda) (y : LambdaField)
    (h : algebraMap Lambda LambdaField N * y = algebraMap Lambda LambdaField D)
    (hext : ι y = HahnSeries.single (-1 : ℤ) (1 : KK)) :
    expandHom b c₀ N = HahnSeries.single (1 : ℤ) (1 : KK) * expandHom b c₀ D := by
  have h1 := congrArg ι h
  rw [map_mul, hι, hι, hext] at h1
  rw [← h1, mul_comm, mul_assoc, HahnSeries.single_mul_single]
  simp

end SkewRestorationClock.Ribbon
