/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleInvertible
import SkewRestorationBash.GridAllDer0
import SkewRestorationBash.ResidueProbeMonic

/-!
# The short native row probes on a board of size `d₀ + 1`

The binder `hshort` of `grid_unknowns_general_der₀`: for every `1 ≤ m < M`, the profile of the
`m`-period native row probe, embedded by its flag positions in the board `Fin (d₀ + 1)` with
`M p ≤ d₀ + 1`, with the inverse of its proper raw block there.  The inverse exists at every
selected prime of top at least the period: the top cofactor of the probe is a product of the normal
marks, all of span below the period (`residue_native_row_probe_cofactor_regular`).
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section Short

/-- The flag positions of a profile embed it in any board containing its top. -/
theorem profile_embeddings {n d₀ : ℕ} (Q : CornerGluing.Profile n) (hQ : Q.xi 0 < ((d₀ + 1 : ℕ) : ℤ)) :
    ∃ R C : Fin (n + 1) ↪ Fin (d₀ + 1),
      (∀ i, ((R i).val : ℤ) = Q.xi i) ∧ (∀ i, ((C i).val : ℤ) = Q.zeta i) := by
  have hxpos : ∀ i, 0 < Q.xi i := Q.xi_pos
  have hxiLe : ∀ i, Q.xi i ≤ Q.xi 0 := fun i => Q.xi_strictAnti.antitone (Fin.zero_le i)
  have hxz : ∀ i, Q.zeta i < Q.xi i := fun i => by
    have := Q.xi_sub_zeta i
    have h2 : (0 : ℤ) < Q.r i := by exact_mod_cast Q.r_pos i
    omega
  have hz0 : ∀ i, 0 ≤ Q.zeta i := Q.zeta_nonneg
  let f : Fin (n + 1) → Fin (d₀ + 1) := fun i =>
    ⟨(Q.xi i).toNat, by have := hxiLe i; have := hxpos i; omega⟩
  let g : Fin (n + 1) → Fin (d₀ + 1) := fun i =>
    ⟨(Q.zeta i).toNat, by have := hxiLe i; have := hxz i; have := hz0 i; omega⟩
  have hf : ∀ i, ((f i).val : ℤ) = Q.xi i := fun i => by
    have := hxpos i; simp only [f]; omega
  have hg : ∀ i, ((g i).val : ℤ) = Q.zeta i := fun i => by
    have := hz0 i; simp only [g]; omega
  have hfi : Function.Injective f := fun a b hab => by
    have h1 := hf a
    have h2 := hf b
    rw [hab] at h1
    exact Q.xi_strictAnti.injective (h1.symm.trans h2)
  have hgi : Function.Injective g := fun a b hab => by
    have h1 := hg a
    have h2 := hg b
    rw [hab] at h1
    exact Q.zeta_strictAnti.injective (h1.symm.trans h2)
  exact ⟨⟨f, hfi⟩, ⟨g, hgi⟩, hf, hg⟩

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX)

/-- **`hshort` of `grid_unknowns_general_der₀`.** -/
theorem short_probe_data {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period ≤ (c.top : ℤ))
    {M d₀ : ℕ} (hdd₀ : M * ω.period.toNat ≤ d₀ + 1) :
    ∀ m, 1 ≤ m → m < M → ∃ (n : ℕ) (P : CornerGluing.Profile n)
      (R C : Fin (n + 1) ↪ Fin (d₀ + 1)) (B : Matrix (Fin n) (Fin n) (OtherField c.top)),
      (∃ u, P.cells = CornerGluing.translate u (nativeRowProbe ω m)) ∧
      (∀ i, ((R i).val : ℤ) = P.xi i) ∧ (∀ i, ((C i).val : ℤ) = P.zeta i) ∧
      (residuePhysicalRawMatrix c (d₀ + 1)).submatrix ((Fin.succEmb n).trans R)
        (Fin.castSuccEmb.trans C) * B = 1 := by
  intro m hm1 hmM
  have hωc := SkewRibbonPeriod.toCornerMark_isLegal hω
  have hm0 : 0 < m := hm1
  have hX : IsConnectedSkew (nativeRowProbe ω m) :=
    hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by exact_mod_cast hm0))
  obtain ⟨v, hv⟩ := hX.exists_translate_cells
  have key : ∀ S : Diagram, SkewGluing.translate (-v) (SkewGluing.translate v S) = S := by
    intro S
    rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  set P : CornerGluing.Profile (cellProfile (nativeRowProbe ω m)).1 :=
    SkewRibbonPeriod.toCornerProfile (cellProfile (nativeRowProbe ω m)).2 with hPdef
  have hPc : P.cells = SkewGluing.translate (-v) (nativeRowProbe ω m) := by
    have : P.cells = (cellProfile (nativeRowProbe ω m)).2.cells := rfl
    rw [this]
    conv_rhs => rw [hv]
    exact (key _).symm
  obtain ⟨hschur, htop⟩ := Rational.native_probe_schur_top hω hm0 P ⟨-v, hPc⟩
  have hpz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hxtop : (P.topVar : ℤ) = P.xi 0 := CornerGluing.Profile.topVar_coe P
  have htopP : P.xi 0 < ((d₀ + 1 : ℕ) : ℤ) := by
    have h1 : ((m : ℤ) + 1) ≤ M := by exact_mod_cast hmM
    have h2 : ((M * ω.period.toNat : ℕ) : ℤ) ≤ ((d₀ + 1 : ℕ) : ℤ) := by exact_mod_cast hdd₀
    have h3 : P.xi 0 = (m : ℤ) * ω.period + ω.width := by
      rw [← hxtop]; exact htop
    push_cast at h2 ⊢
    rw [hpz] at h2
    have hpp : 0 < ω.period := hω.period_pos
    nlinarith
  obtain ⟨R, C, hR, hC⟩ := profile_embeddings P htopP
  have hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0 := by
    rw [hschur]
    exact residue_native_row_probe_cofactor_regular c hωc (by
      change ω.period ≤ _; exact hp) ⟨m, hm0⟩ P.topVar htop
  obtain ⟨B, hAB, -⟩ := original_proper_residue_inverse_exists c P ((Fin.succEmb _).trans R)
    (Fin.castSuccEmb.trans C) (fun i => hR i.succ) (fun i => hC i.castSucc) hreg
  exact ⟨_, P, R, C, B, ⟨-v, hPc⟩, hR, hC, hAB⟩

end Short

end SkewRestorationBash
