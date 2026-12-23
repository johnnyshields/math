/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndEdge.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndEnergy
import SkewRestorationClock.Operators.HeadsSignPath
import SkewRestorationClock.Operators.PoleRegular

/-!
# The double pole of the energy of an edge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:energy`, `eq:sign-path`): "On an interior edge take the double
pole coefficient in `eq:energy` at `v = d`; the two moving constants have residues `u_1, 1 - u_1`,
and the two changes are opposite."

`SimplePole f a`: `f = a T⁻¹ + g` with `g` a power series in the pole coordinate `T`.  For two
simple poles the coefficient of `T⁻²` of the product is the product of the residues
(`SimplePole.mul_coeff_neg_two`).  `edge_sign_path`: for the two readings of an edge, with changes
`Δ^±` of the heads vanishing above the displacement `d > 0`, the energy sum of the edge
(`edgeEnergy`) equal to the energy sum of a stationary source (`edgeEnergy_zero`), the `d`-diagonals
of `Δ^+`, `Δ^-` simple poles with opposite residues `z_x`, `-z_x`, and the moving constants simple
poles with residues `u`, `1 - u`, the integers `z_x` satisfy `eq:sign-path` with sign `2u - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset HahnSeries SkewRestorationClock.Ribbon

section Pole

/-- `f` has at most a simple pole with residue `a`: `f = a T⁻¹ + g`, `g` a power series. -/
def SimplePole (f : LaurentSeries KK) (a : KK) : Prop :=
  ∃ g, Regular g ∧ f = HahnSeries.single (-1 : ℤ) a + g

theorem Regular.coeff_neg {g : LaurentSeries KK} (hg : Regular g) {n : ℤ} (hn : n < 0) :
    g.coeff n = 0 := by
  obtain ⟨φ, rfl⟩ := hg
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  have : (k : ℤ) = n := hk
  omega

theorem SimplePole.zero_of_regular {g : LaurentSeries KK} (hg : Regular g) : SimplePole g 0 :=
  ⟨g, hg, by simp⟩

theorem SimplePole.coeff_neg_one {f : LaurentSeries KK} {a : KK} (h : SimplePole f a) :
    f.coeff (-1) = a := by
  obtain ⟨g, hg, rfl⟩ := h
  simp [HahnSeries.coeff_single_same, hg.coeff_neg (show (-1 : ℤ) < 0 by norm_num)]

theorem SimplePole.mul_coeff_neg_two {f f' : LaurentSeries KK} {a b : KK} (h : SimplePole f a)
    (h' : SimplePole f' b) : (f * f').coeff (-2) = a * b := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  have e1 : ((HahnSeries.single (-1 : ℤ) a) * (HahnSeries.single (-1 : ℤ) b) :
      LaurentSeries KK).coeff (-2) = a * b := by
    rw [HahnSeries.single_mul_single]
    have : (-1 : ℤ) + -1 = -2 := by norm_num
    rw [this, HahnSeries.coeff_single_same]
  have e2 : ((HahnSeries.single (-1 : ℤ) a) * g' : LaurentSeries KK).coeff (-2) = 0 := by
    have := HahnSeries.coeff_single_mul_add (r := a) (x := g') (a := (-1 : ℤ)) (b := (-1 : ℤ))
    have h2 : (-1 : ℤ) + -1 = -2 := by norm_num
    rw [h2] at this
    rw [this, hg'.coeff_neg (show (-1 : ℤ) < 0 by norm_num), mul_zero]
  have e3 : (g * (HahnSeries.single (-1 : ℤ) b) : LaurentSeries KK).coeff (-2) = 0 := by
    have := HahnSeries.coeff_mul_single_add (r := b) (x := g) (a := (-1 : ℤ)) (b := (-1 : ℤ))
    have h2 : (-1 : ℤ) + -1 = -2 := by norm_num
    rw [h2] at this
    rw [this, hg.coeff_neg (show (-1 : ℤ) < 0 by norm_num), zero_mul]
  have e4 : (g * g').coeff (-2) = 0 := (hg.mul hg').coeff_neg (by norm_num)
  have : (HahnSeries.single (-1 : ℤ) a + g) * (HahnSeries.single (-1 : ℤ) b + g') =
      HahnSeries.single (-1 : ℤ) a * HahnSeries.single (-1 : ℤ) b +
        HahnSeries.single (-1 : ℤ) a * g' + g * HahnSeries.single (-1 : ℤ) b + g * g' := by ring
  rw [this, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add, e1, e2, e3, e4]
  ring

theorem SimplePole.neg {f : LaurentSeries KK} {a : KK} (h : SimplePole f a) : SimplePole (-f) (-a) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨-g, (neg_mem hg : _), ?_⟩
  rw [neg_add, HahnSeries.single_neg]

end Pole

section Edge

variable {F : Type*} [Field F] {w : ℕ}

/-- The energy of an edge from a head with change `Δ`: `tr (T² Δ) + tr ((T Δ)²) - 2 tr (T Z Δ)`
(`eq:energy`, `T = M_{z^d}`, `Z = M_ζ`). -/
noncomputable def edgeEnergy (d : ℕ) (ζ : F⟦X⟧) (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) F) : F :=
  Matrix.trace (mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) * mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) * Δ) +
    Matrix.trace ((mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) * Δ) *
      (mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) * Δ)) -
    2 * Matrix.trace (mulMat w ((PowerSeries.X : F⟦X⟧) ^ d) * mulMat w ζ * Δ)

/-- A stationary source (`Δ = 0`) has energy zero. -/
theorem edgeEnergy_zero (d : ℕ) (ζ : F⟦X⟧) : edgeEnergy (w := w) d ζ 0 = 0 := by
  simp [edgeEnergy]

theorem edgeEnergy_eq (d : ℕ) (hd : 0 < d) (ζ : F⟦X⟧) (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (hv : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → Δ a b = 0) :
    edgeEnergy d ζ Δ =
      ∑ x ∈ range (w + 1), (dDiag Δ d x ^ 2 - 2 * PowerSeries.constantCoeff ζ * dDiag Δ d x) :=
  energy_diag d hd Δ hv ζ

/-- **The double pole coefficient of the energy of an edge.**  For the two readings, with the
changes `Δ^±` vanishing above displacement `d`, the energy sum of the edge equal to zero, the
`d`-diagonals simple poles with residues `zP`, `zM` and the moving constants simple poles with
residues `cP`, `cM`: `∑ (zP² - 2 cP zP) + ∑ (zM² - 2 cM zM) = 0`. -/
theorem edge_double_pole (ι : F →+* LaurentSeries KK) (d : ℕ) (hd : 0 < d)
    (ΔP ΔM : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (hvP : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔP a b = 0)
    (hvM : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔM a b = 0)
    (ζP ζM : F⟦X⟧) (hE : edgeEnergy d ζP ΔP + edgeEnergy d ζM ΔM = 0)
    (zP zM : ℕ → KK) (cP cM : KK)
    (hP : ∀ x, SimplePole (ι (dDiag ΔP d x)) (zP x))
    (hM : ∀ x, SimplePole (ι (dDiag ΔM d x)) (zM x))
    (hcP : SimplePole (ι (PowerSeries.constantCoeff ζP)) cP)
    (hcM : SimplePole (ι (PowerSeries.constantCoeff ζM)) cM) :
    ∑ x ∈ range (w + 1), (zP x ^ 2 - 2 * cP * zP x) +
      ∑ x ∈ range (w + 1), (zM x ^ 2 - 2 * cM * zM x) = 0 := by
  rw [edgeEnergy_eq d hd ζP ΔP hvP, edgeEnergy_eq d hd ζM ΔM hvM] at hE
  have key : ∀ (ζ : F⟦X⟧) (Δ : Matrix (Fin (w + 1)) (Fin (w + 1)) F) (z : ℕ → KK) (c : KK),
      (∀ x, SimplePole (ι (dDiag Δ d x)) (z x)) → SimplePole (ι (PowerSeries.constantCoeff ζ)) c →
      ∀ x, (ι (dDiag Δ d x ^ 2 - 2 * PowerSeries.constantCoeff ζ * dDiag Δ d x)).coeff (-2) =
        z x ^ 2 - 2 * c * z x := by
    intro ζ Δ z c hz hc x
    have e1 := (hz x).mul_coeff_neg_two (hz x)
    have e2 := hc.mul_coeff_neg_two (hz x)
    have : dDiag Δ d x ^ 2 - 2 * PowerSeries.constantCoeff ζ * dDiag Δ d x =
        dDiag Δ d x * dDiag Δ d x - (PowerSeries.constantCoeff ζ * dDiag Δ d x +
          PowerSeries.constantCoeff ζ * dDiag Δ d x) := by ring
    rw [this]
    simp only [map_sub, map_add, map_mul, HahnSeries.coeff_sub, HahnSeries.coeff_add]
    rw [e1, e2]
    ring
  have h : (ι (∑ x ∈ range (w + 1), (dDiag ΔP d x ^ 2 - 2 * PowerSeries.constantCoeff ζP * dDiag ΔP d x) +
      ∑ x ∈ range (w + 1), (dDiag ΔM d x ^ 2 - 2 * PowerSeries.constantCoeff ζM * dDiag ΔM d x))).coeff
      (-2) = 0 := by
    rw [hE]; simp
  rw [map_add, map_sum, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum] at h
  rw [← h]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => (key ζP ΔP zP cP hP hcP x).symm
  · exact Finset.sum_congr rfl fun x _ => (key ζM ΔM zM cM hM hcM x).symm

/-- **`eq:sign-path` on an interior edge.**  The integers `z_x` (changes of indicators) with the
`d`-diagonals of the two readings simple poles of residues `z_x`, `-z_x`, the moving constants simple
poles of residues `u`, `1 - u`, and the energy sum of the edge equal to that of a stationary
source, satisfy `∑ z_x² = (2u - 1) ∑ z_x`. -/
theorem edge_sign_path (ι : F →+* LaurentSeries KK) (d : ℕ) (hd : 0 < d)
    (ΔP ΔM : Matrix (Fin (w + 1)) (Fin (w + 1)) F)
    (hvP : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔP a b = 0)
    (hvM : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔM a b = 0)
    (ζP ζM : F⟦X⟧) (ΔS : Matrix (Fin (w + 1)) (Fin (w + 1)) F) (ζS : F⟦X⟧)
    (hS : ΔS = 0) (hE : edgeEnergy d ζP ΔP + edgeEnergy d ζM ΔM = edgeEnergy d ζS ΔS)
    (z : ℕ → ℤ) (u : ℤ)
    (hP : ∀ x, SimplePole (ι (dDiag ΔP d x)) (z x : KK))
    (hM : ∀ x, SimplePole (ι (dDiag ΔM d x)) (-(z x : KK)))
    (hcP : SimplePole (ι (PowerSeries.constantCoeff ζP)) (u : KK))
    (hcM : SimplePole (ι (PowerSeries.constantCoeff ζM)) (1 - (u : KK))) :
    SignPath (range (w + 1)) z (2 * u - 1) := by
  rw [hS, edgeEnergy_zero] at hE
  have h := edge_double_pole ι d hd ΔP ΔM hvP hvM ζP ζM hE (fun x => (z x : KK))
    (fun x => -(z x : KK)) (u : KK) (1 - (u : KK)) hP hM hcP hcM
  have h3 : ∑ x ∈ range (w + 1), (2 * (z x : KK) ^ 2 - 2 * (2 * (u : KK) - 1) * z x) = 0 := by
    rw [← h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  unfold SignPath
  apply Int.cast_injective (α := KK)
  push_cast
  linear_combination (1 / 2 : KK) * h3

end Edge

end SkewRestorationClock.Operators
