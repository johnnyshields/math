/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndChange.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndResidue
import SkewRestorationClock.Ribbon.CompInv

/-!
# The change of the `d`-diagonal is the change of indicators

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`): "All changes above displacement `d` vanish, also at
the terminal edge by reflection.  Undoing the gauges thus leaves their `d`-diagonal unchanged.  At the
selected monic the residue of this bare diagonal is the change of indicators ... On an interior edge
take the double pole coefficient in `eq:energy` at `v = d`; the two moving constants have residues
`u_1, 1 - u_1`, and the two changes are opposite."

* `gauge_peel`: if `ΔB = M_u ΔL M_v` with `u(0) = v(0) = 1` has no entry above displacement `d`, then
  neither has `ΔL`, and the `d`-diagonals of `ΔB` and `ΔL` agree.
* `HeadBoard`: a head, the padded inverse of `M_H` for an order-paired weak selection; `startInd`
  is the indicator that a positive block of the color `s` opens at a local position.
* `interior_edge_sign_path`: the changes `n_{i+1}(x) - n_i(x)` of the start indicators of a color
  on an interior edge satisfy `eq:sign-path`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries MvPolynomial Matrix HahnSeries Finset

section Peel

variable {K : Type*} [Field K] {w : ℕ}

/-- **Undoing the gauges.** -/
theorem gauge_peel (u v : K⟦X⟧) (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (d : ℕ)
    (ΔL ΔB : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hB : ΔB = mulMat w u * ΔL * mulMat w v)
    (hvan : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔB a b = 0) :
    (∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔL a b = 0) ∧
      ∀ x, dDiag ΔL d x = dDiag ΔB d x := by
  have hu0 : constantCoeff u ≠ 0 := by rw [hu]; exact one_ne_zero
  have hv0 : constantCoeff v ≠ 0 := by rw [hv]; exact one_ne_zero
  have hL : ΔL = mulMat w u⁻¹ * ΔB * mulMat w v⁻¹ := by
    rw [hB]
    calc ΔL = (mulMat w u⁻¹ * mulMat w u) * ΔL * (mulMat w v * mulMat w v⁻¹) := by
          rw [mulMat_inv_mul hu0, mulMat_mul_inv hv0]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hA : ∀ a x : Fin (w + 1), a < x → mulMat w u⁻¹ a x = 0 := fun a x h => mulMat_lower _ a x h
  have hB' : ∀ y b : Fin (w + 1), y < b → mulMat w v⁻¹ y b = 0 := fun a x h => mulMat_lower _ a x h
  have hvan' : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → ΔL a b = 0 := by
    intro a b hab
    by_contra hne
    rw [hL] at hne
    obtain ⟨x, y, hx, hy, hne'⟩ := proj_entry_exists _ _ _ hA hB' a b hne
    have := hvan x y
    have hxv := Fin.le_def.mp hx
    have hyv := Fin.le_def.mp hy
    exact hne' (hvan x y (by omega))
  refine ⟨hvan', fun x => ?_⟩
  unfold dDiag
  split_ifs with h
  · set a : Fin (w + 1) := ⟨x, by omega⟩
    set b : Fin (w + 1) := ⟨x + d, h⟩
    have ha : (a : ℕ) = x := rfl
    have hb : (b : ℕ) = x + d := rfl
    rw [hL]
    have := proj_entry_extreme (mulMat w u⁻¹) ΔB (mulMat w v⁻¹) hA hB' a b (by
      intro x' y' hx hy hne
      have h1 := Fin.le_def.mp hx
      have h2 := Fin.le_def.mp hy
      have h3 : ¬ ((x' : ℕ) + d < y') := fun hh => hne (hvan x' y' hh)
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
    rw [this, mulMat_diag, mulMat_diag, PowerSeries.constantCoeff_inv, hu, PowerSeries.constantCoeff_inv, hv]
    simp
  · rfl

/-- The first row of the gauged head: the `d`-entry of row `0` is that of the bare head when the
bare row `0` has no entry above displacement `d`. -/
theorem gauge_row0 (u v : K⟦X⟧) (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (d : ℕ)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hrow : ∀ y : Fin (w + 1), d < (y : ℕ) → L 0 y = 0) :
    dDiag (mulMat w u * L * mulMat w v) d 0 = dDiag L d 0 := by
  unfold dDiag
  split_ifs with h
  · have hA : ∀ a x : Fin (w + 1), a < x → mulMat w u a x = 0 := fun a x h => mulMat_lower _ a x h
    have hB : ∀ y b : Fin (w + 1), y < b → mulMat w v y b = 0 := fun a x h => mulMat_lower _ a x h
    have := proj_entry_extreme (mulMat w u) L (mulMat w v) hA hB ⟨0, by omega⟩ ⟨0 + d, h⟩ (by
      intro x' y' hx hy hne
      have h1 := Fin.le_def.mp hx
      have h2 := Fin.le_def.mp hy
      have h3 : ¬ (d < (y' : ℕ)) := fun hh => hne (by
        have := hrow y' hh
        have hx0 : x' = 0 := Fin.ext (by simp at h1; omega)
        rw [hx0]; exact this)
      exact ⟨Fin.ext (by simp at h1 ⊢; omega), Fin.ext (by simp at h2 ⊢; omega)⟩)
    rw [this, mulMat_diag, mulMat_diag, hu, hv]
    simp
  · rfl

theorem dDiag_sub (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (d x : ℕ) :
    dDiag (A - B) d x = dDiag A d x - dDiag B d x := by
  unfold dDiag
  split_ifs <;> simp

end Peel

section Board

/-- A head: the padded inverse of `M_H` on a window of length `w + 1` for an order-paired weak
selection. -/
structure HeadBoard (w : ℕ) where
  C : Finset (Fin (w + 1))
  I : Finset (Fin (w + 1))
  e : C ≃ I
  L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField
  hL : IsPaddedInverse (mulMat w jtSeries) L C I
  he : ∀ c d : C, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
    ((e c : Fin (w + 1)) : ℕ) < ((e d : Fin (w + 1)) : ℕ)
  hweak : ∀ c : C, ((c : Fin (w + 1)) : ℕ) ≤ ((e c : Fin (w + 1)) : ℕ)

open Classical in
/-- The indicator that a positive block of the color `s` opens at the local position `x`. -/
noncomputable def HeadBoard.start {w : ℕ} (h : HeadBoard w) (s : Lambda) (x : ℕ) : ℤ :=
  if ColorStart h.e s x then 1 else 0

theorem SimplePole.sub {f g : LaurentSeries KK} {a b : KK} (hf : SimplePole f a)
    (hg : SimplePole g b) : SimplePole (f - g) (a - b) := by
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  refine ⟨f' - g', hf'.sub hg', ?_⟩
  rw [HahnSeries.single_sub]
  ring

theorem SimplePole.zero : SimplePole (0 : LaurentSeries KK) 0 :=
  SimplePole.zero_of_regular ⟨0, by simp⟩

/-- A block of the color opening at `x` closes inside the window. -/
theorem colorStart_lt {w : ℕ} (h : HeadBoard w) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) {x : ℕ} (hx : ColorStart h.e s x) : x + b < w + 1 := by
  obtain ⟨k, P, hass, hx⟩ := hx
  obtain ⟨R, hlin⟩ := P.linForm h.he
  have hb : b = P.span h.he := assoc_top_eq hs hlin hass
  have hspan := P.span_eq h.he
  rw [← hb] at hspan
  simp only [PosBlock.rows, PosBlock.cols] at hspan
  have := ((h.e P.closeC : h.I) : Fin (w + 1)).2
  simp only [PosBlock.openC] at hx
  simp only [PosBlock.closeC] at this
  omega

/-- The `d`-diagonal of a head at the pole of a color has simple poles with residues the start
indicators. -/
theorem simplePole_dDiag {w : ℕ} (h : HeadBoard w) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (x : ℕ) : SimplePole (ι (dDiag h.L b x)) ((h.start s x : ℤ) : KK) := by
  classical
  unfold dDiag
  split_ifs with hx
  · have := upper_diag_expansion h.he h.hweak h.hL hs hirr ι hι ⟨x, by omega⟩ ⟨x + b, hx⟩ rfl
    unfold HeadBoard.start
    by_cases hc : ColorStart h.e s x
    · rw [if_pos hc]; rw [if_pos hc] at this; simpa using this
    · rw [if_neg hc]; rw [if_neg hc] at this; simpa using this
  · have : ¬ ColorStart h.e s x := fun hc => hx (colorStart_lt h hs hc)
    unfold HeadBoard.start
    rw [if_neg this, map_zero]
    simpa using (SimplePole.zero)

/-- **`eq:sign-path` on an interior edge, from the boards.**  Two readings, each with a head
`H0` at the start and `H1` at the end of the edge, and the head `Hr` of the spacing (the head `1`: the moving multiplier `Z = M_{B_1 u}` of every interior edge has its constant coefficient from `Hr`); the gauges `M_u`, `M_v` of a reading common to its
two heads with `u(0) = v(0) = 1`; the gauged change has no entry above the displacement `b`, the
span of the color of `s`, and the gauged first row of `Hr` has none; the energy of the edge equals
that of a stationary source; the changes of the start indicators of the two readings are opposite
and the indicators of `Hr` at `0` are complementary.  Then the changes `n_1(x) - n_0(x)` of the
start indicators of the plus reading satisfy `∑ z² = (2 n_r(0) - 1) ∑ z`. -/
theorem interior_edge_sign_path {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (H0P H1P H0M H1M HrP HrM : HeadBoard w) (uP vP uM vM : LambdaField⟦X⟧)
    (huP : constantCoeff uP = 1) (hvP : constantCoeff vP = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1)
    (hvanP : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) a c = 0)
    (hvanM : ∀ a c : Fin (w + 1), (a : ℕ) + b < (c : ℕ) →
      (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) a c = 0)
    (hrowP : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HrP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), (b : ℕ) < (y : ℕ) → HrM.L 0 y = 0)
    (ζP ζM ζS : LambdaField⟦X⟧) (ΔS : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hζP : constantCoeff ζP = dDiag (mulMat w uP * HrP.L * mulMat w vP) b 0)
    (hζM : constantCoeff ζM = dDiag (mulMat w uM * HrM.L * mulMat w vM) b 0)
    (hS : ΔS = 0)
    (hE : edgeEnergy b ζP (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP) +
        edgeEnergy b ζM (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) = edgeEnergy b ζS ΔS)
    (hopp : ∀ x, H1M.start s x - H0M.start s x = -(H1P.start s x - H0P.start s x))
    (h0 : HrM.start s 0 = 1 - HrP.start s 0) :
    SignPath (range (w + 1)) (fun x => H1P.start s x - H0P.start s x)
      (2 * HrP.start s 0 - 1) := by
  have pP := gauge_peel uP vP huP hvP b (H1P.L - H0P.L) _ rfl hvanP
  have pM := gauge_peel uM vM huM hvM b (H1M.L - H0M.L) _ rfl hvanM
  have hdiag : ∀ (H0 H1 : HeadBoard w) (u v : LambdaField⟦X⟧)
      (hD : ∀ x, dDiag (H1.L - H0.L) b x = dDiag (mulMat w u * (H1.L - H0.L) * mulMat w v) b x) x,
      SimplePole (ι (dDiag (mulMat w u * (H1.L - H0.L) * mulMat w v) b x))
        ((H1.start s x - H0.start s x : ℤ) : KK) := by
    intro H0 H1 u v hD x
    rw [← hD, dDiag_sub, map_sub, Int.cast_sub]
    exact (simplePole_dDiag H1 hs hirr ι hι x).sub (simplePole_dDiag H0 hs hirr ι hι x)
  refine edge_sign_path ι b b.pos (mulMat w uP * (H1P.L - H0P.L) * mulMat w vP)
    (mulMat w uM * (H1M.L - H0M.L) * mulMat w vM) hvanP hvanM ζP ζM ΔS ζS hS hE
    (fun x => H1P.start s x - H0P.start s x) (HrP.start s 0) ?_ ?_ ?_ ?_
  · exact fun x => hdiag H0P H1P uP vP pP.2 x
  · intro x
    have := hdiag H0M H1M uM vM pM.2 x
    rw [hopp x, Int.cast_neg] at this
    exact this
  · rw [hζP, gauge_row0 uP vP huP hvP b _ hrowP]
    exact simplePole_dDiag HrP hs hirr ι hι 0
  · rw [hζM, gauge_row0 uM vM huM hvM b _ hrowM]
    have := simplePole_dDiag HrM hs hirr ι hι 0
    rw [h0, Int.cast_sub, Int.cast_one] at this
    exact this

end Board

end SkewRestorationClock.Operators
