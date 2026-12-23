/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PoleBound.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChainStep

/-!
# The upper bound on the pole order of the gauge

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Earlier seats have order at most `i - 1` by the
cuts and regular eliminated solves."

`pole_bound_blocks`: let a square matrix over `Frac Λ` indexed by `α` be lower block triangular for
`b : α → ℕ` (`Mat r c = 0` for `b r < b c`) with entries the images of polynomials, and let `u`
solve `Mat u = f` with regular `ι f`.  If the determinant of the diagonal block `β` expands as
`T^{ε β}` times a power series with nonzero constant term, then the pole order of `ι u_c` is at most
`Σ_{k ≤ b c} ε k`, the number of blocks with a pole in the determinant up to the block of `c`.
The solve inside a block is by the adjugate (regular numerators), so a block with `ε = 0` creates no
new pole and a block with `ε = 1` creates one.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators Matrix

section Bound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The pole order of the inverse of `T^ε g`, `g` a unit power series. -/
theorem poleLE_inv_pow_mul {ε : ℕ} {g : LaurentSeries KK} (hg : Regular g) (hg0 : g.coeff 0 ≠ 0) :
    PoleLE (HahnSeries.single (ε : ℤ) (1 : KK) * g)⁻¹ (ε : ℤ) := by
  obtain ⟨hginv, -, hgg⟩ := regular_inv_of_coeff hg hg0
  have hs : (HahnSeries.single (ε : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun x : LaurentSeries KK => x.coeff (ε : ℤ)) h0
    simp at this
  have hgne : g ≠ 0 := fun h => hg0 (by rw [h]; simp)
  unfold PoleLE
  have hinv : (HahnSeries.single (ε : ℤ) (1 : KK) * g)⁻¹ =
      HahnSeries.single (-(ε : ℤ)) (1 : KK) * g⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc (HahnSeries.single (ε : ℤ) (1 : KK) * g) *
          (HahnSeries.single (-(ε : ℤ)) (1 : KK) * g⁻¹)
        = (HahnSeries.single (ε : ℤ) (1 : KK) * HahnSeries.single (-(ε : ℤ)) (1 : KK)) *
          (g * g⁻¹) := by ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, hgg]; simp
  rw [hinv, ← mul_assoc, HahnSeries.single_mul_single]
  simpa using hginv

/-- **The upper bound on the pole order.** -/
theorem pole_bound_blocks (ι : LambdaField →+* LaurentSeries KK) (b : α → ℕ)
    (MatΛ : Matrix α α Lambda)
    (hlow : ∀ r c, b r < b c → MatΛ r c = 0)
    (hreg : ∀ p : Lambda, Regular (ι (algebraMap Lambda LambdaField p)))
    (ε : ℕ → ℕ)
    (hdet : ∀ β, (∃ c, b c = β) → ∃ g : LaurentSeries KK, Regular g ∧ g.coeff 0 ≠ 0 ∧
      ι (algebraMap Lambda LambdaField ((MatΛ.toSquareBlock b β).det)) =
        HahnSeries.single (ε β : ℤ) (1 : KK) * g)
    (u f : α → LambdaField)
    (hsolve : ∀ r, ∑ c, algebraMap Lambda LambdaField (MatΛ r c) * u c = f r)
    (hf : ∀ r, Regular (ι (f r))) :
    ∀ c, PoleLE (ι (u c)) ((∑ k ∈ Finset.range (b c + 1), ε k : ℕ) : ℤ) := by
  classical
  set φ := algebraMap Lambda LambdaField with hφ
  suffices H : ∀ β, ∀ c, b c = β → PoleLE (ι (u c)) ((∑ k ∈ Finset.range (β + 1), ε k : ℕ) : ℤ) by
    intro c; exact H (b c) c rfl
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
    intro c hc
    -- the forcing seen by the block `β`
    set G : α → LambdaField := fun r =>
      f r - ∑ c' ∈ Finset.univ.filter (fun c' => b c' < β), φ (MatΛ r c') * u c' with hG
    have hGle : ∀ r, PoleLE (ι (G r)) ((∑ k ∈ Finset.range β, ε k : ℕ) : ℤ) := by
      intro r
      rw [hG]
      simp only [map_sub, map_sum, map_mul]
      refine PoleLE.sub ((Regular.poleLE (hf r)).mono (by positivity)) ?_
      refine PoleLE.sum _ _ fun c' hc' => ?_
      have hb := (Finset.mem_filter.mp hc').2
      refine PoleLE.mul_regular (hreg _) ((ih (b c') hb c' rfl).mono ?_)
      have : (∑ k ∈ Finset.range (b c' + 1), ε k) ≤ ∑ k ∈ Finset.range β, ε k :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      exact_mod_cast this
    -- the block equation
    have hblock : ∀ r, b r = β → ∑ c' ∈ Finset.univ.filter (fun c' => b c' = β),
        φ (MatΛ r c') * u c' = G r := by
      intro r hr
      have h1 := hsolve r
      have hsplit : ∑ c', φ (MatΛ r c') * u c' =
          ∑ c' ∈ Finset.univ.filter (fun c' => b c' < β), φ (MatΛ r c') * u c' +
          ∑ c' ∈ Finset.univ.filter (fun c' => b c' = β), φ (MatΛ r c') * u c' := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c' => b c' < β)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun c' => ¬ b c' < β)
          (fun c' => b c' = β)]
        have h1' : (Finset.univ.filter fun c' => ¬ b c' < β).filter (fun c' => b c' = β) =
            Finset.univ.filter (fun c' => b c' = β) := by
          ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have h2 : ∑ c' ∈ (Finset.univ.filter fun c' => ¬ b c' < β).filter
            (fun c' => ¬ b c' = β), φ (MatΛ r c') * u c' = 0 := by
          refine Finset.sum_eq_zero fun c' hc' => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
          rw [hlow r c' (by omega), map_zero, zero_mul]
        rw [h1', h2, add_zero]
      rw [hG]; simp only
      rw [← h1, hsplit]; ring
    -- the solve by the adjugate of the block
    set Mb : Matrix {a // b a = β} {a // b a = β} Lambda := MatΛ.toSquareBlock b β with hMb
    set ub : {a // b a = β} → LambdaField := fun x => u x with hub
    set Gb : {a // b a = β} → LambdaField := fun x => G x with hGb
    have hMbu : (Mb.map φ) *ᵥ ub = Gb := by
      funext x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMb, Matrix.toSquareBlock_def,
        hub, hGb]
      rw [← hblock x.1 x.2]
      exact (Finset.sum_subtype (Finset.univ.filter fun c' => b c' = β)
        (by intro a; simp) (fun a => φ (MatΛ x.1 a) * u a)).symm
    have hadj : (Mb.map φ).adjugate *ᵥ Gb = φ Mb.det • ub := by
      rw [← hMbu, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, show (Mb.map φ).det = φ Mb.det from (RingHom.map_det φ Mb).symm]
    have hentry := congrFun hadj ⟨c, hc⟩
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hub, hGb] at hentry
    obtain ⟨g, hgreg, hg0, hgd⟩ := hdet β ⟨c, hc⟩
    have hε : ∑ k ∈ Finset.range (β + 1), ε k = ∑ k ∈ Finset.range β, ε k + ε β := by
      rw [Finset.sum_range_succ]
    have hιe := congrArg ι hentry
    simp only [map_mul, map_sum] at hιe
    have hDe : ι (φ Mb.det) = HahnSeries.single (ε β : ℤ) (1 : KK) * g := hgd
    rw [hDe] at hιe
    have hne : (HahnSeries.single (ε β : ℤ) (1 : KK) * g : LaurentSeries KK) ≠ 0 := by
      intro h0
      have hs : (HahnSeries.single (ε β : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
        intro h0'
        have := congrArg (fun x : LaurentSeries KK => x.coeff (ε β : ℤ)) h0'
        simp at this
      have hgne : g ≠ 0 := fun h => hg0 (by rw [h]; simp)
      exact mul_ne_zero hs hgne h0
    have hu : ι (u c) = (HahnSeries.single (ε β : ℤ) (1 : KK) * g)⁻¹ *
        ∑ y : {a // b a = β}, ι (φ ((Mb.adjugate) ⟨c, hc⟩ y)) * ι (G y) := by
      have hadjmap : (Mb.map φ).adjugate = Mb.adjugate.map φ := by
        have := RingHom.map_adjugate φ Mb
        simpa [RingHom.mapMatrix_apply] using this.symm
      simp only [hadjmap, Matrix.map_apply] at hιe
      have hgne : g ≠ 0 := fun h => hg0 (by rw [h]; simp)
      rw [hιe]
      field_simp
    rw [hu, hε, Nat.cast_add]
    have := (poleLE_inv_pow_mul (ε := ε β) hgreg hg0).mul (PoleLE.sum Finset.univ
      (fun y : {a // b a = β} => ι (φ ((Mb.adjugate) ⟨c, hc⟩ y)) * ι (G y))
      (fun y _ => PoleLE.mul_regular (hreg _) (hGle y.1)))
    rw [add_comm] at this
    exact this

end Bound

end SkewRestorationClock.Ribbon
