/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridAllDer0

/-!
# The long native row probe embeds in a board of its own size

For every legal mark and every `M > 0`, the profile `Q` of the `M`-block native row probe, together
with embeddings `R₀`, `C₀ : Fin (r₀ + 1) ↪ Fin (d₀ + 1)` carrying `Q.xi` and `Q.zeta`, exists on the
board of size `d₀ + 1 = Q.xi 0 + 1` (its top plus one), and `M p ≤ d₀ + 1`.  This is the
non-vacuity witness for the binders `hQ`, `R₀`, `hR₀`, `C₀`, `hC₀` of `grid_unknowns_general_der₀`
together with `hdM`: the earlier statements put `R₀` on the grid board `d + 1 = M p`, which cannot
carry the top.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The binders for the long probe are satisfiable.** -/
theorem exists_long_probe_embeddings {ω : MarkedInner} (hω : ω.IsLegal) {M : ℕ} (hM : 0 < M) :
    ∃ (r₀ : ℕ) (Q : CornerGluing.Profile r₀),
      (∃ v, Q.cells = translate v (nativeRowProbe ω M)) ∧
      ∃ (d₀ : ℕ) (R₀ C₀ : Fin (r₀ + 1) ↪ Fin (d₀ + 1)), M * ω.period.toNat ≤ d₀ + 1 ∧
        (∀ i, ((R₀ i).val : ℤ) = Q.xi i) ∧ (∀ i, ((C₀ i).val : ℤ) = Q.zeta i) := by
  have hX : IsConnectedSkew (nativeRowProbe ω M) :=
    hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by exact_mod_cast hM))
  obtain ⟨v, hv⟩ := hX.exists_translate_cells
  have key : ∀ S : Diagram, SkewGluing.translate (-v) (SkewGluing.translate v S) = S := by
    intro S
    rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  obtain ⟨r₀, Q, hQ⟩ : ∃ (r₀ : ℕ) (Q : CornerGluing.Profile r₀),
      ∃ v, Q.cells = translate v (nativeRowProbe ω M) := by
    refine ⟨_, SkewRibbonPeriod.toCornerProfile (cellProfile (nativeRowProbe ω M)).2, -v, ?_⟩
    have : (SkewRibbonPeriod.toCornerProfile (cellProfile (nativeRowProbe ω M)).2).cells =
        (cellProfile (nativeRowProbe ω M)).2.cells := rfl
    rw [this]
    conv_rhs => rw [hv]
    exact (key _).symm
  have htop := (Rational.native_probe_schur_top hω hM Q hQ).2
  have hxtop : (Q.topVar : ℤ) = Q.xi 0 := CornerGluing.Profile.topVar_coe Q
  refine ⟨r₀, Q, hQ, ?_⟩
  have hxpos : ∀ i, 0 < Q.xi i := Q.xi_pos
  have hxiLe : ∀ i, Q.xi i ≤ Q.xi 0 := fun i => Q.xi_strictAnti.antitone (Fin.zero_le i)
  have hxz : ∀ i, Q.zeta i < Q.xi i := fun i => by
    have := Q.xi_sub_zeta i
    have h2 : (0 : ℤ) < Q.r i := by exact_mod_cast Q.r_pos i
    omega
  have hz0 : ∀ i, 0 ≤ Q.zeta i := Q.zeta_nonneg
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.period_toNat_cast
  have hw : (0 : ℤ) ≤ ω.width := Int.natCast_nonneg _
  have hMp : M * ω.period.toNat ≤ (Q.xi 0).toNat + 1 := by
    have h : (Q.topVar : ℤ) = (M : ℤ) * ω.period + ω.width := htop
    have h2 : ((M * ω.period.toNat : ℕ) : ℤ) ≤ Q.xi 0 := by push_cast; rw [hpZ]; omega
    omega
  let f : Fin (r₀ + 1) → Fin ((Q.xi 0).toNat + 1) :=
    fun i => ⟨(Q.xi i).toNat, by have := hxiLe i; have := hxpos i; omega⟩
  let g : Fin (r₀ + 1) → Fin ((Q.xi 0).toNat + 1) :=
    fun i => ⟨(Q.zeta i).toNat, by have := hxiLe i; have := hxz i; have := hz0 i; omega⟩
  have hf : ∀ i, ((f i).val : ℤ) = Q.xi i := fun i => by
    have := hxpos i
    simp only [f]
    omega
  have hg : ∀ i, ((g i).val : ℤ) = Q.zeta i := fun i => by
    have := hz0 i
    simp only [g]
    omega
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
  exact ⟨(Q.xi 0).toNat, ⟨f, hfi⟩, ⟨g, hgi⟩, hMp, hf, hg⟩

/-- **The grid board and the probe board binders are jointly satisfiable.**  There is a grid board
of size `d + 1 = M p` and a probe board of size `d₀ + 1`, with the long probe's embeddings, as in
`grid_unknowns_general_der₀`; the statement it replaces had both on one board. -/
theorem grid_board_binders_consistent {ω : MarkedInner} (hω : ω.IsLegal) {M : ℕ} (hM : 0 < M) :
    ∃ (d d₀ r₀ : ℕ) (Q : CornerGluing.Profile r₀),
      d + 1 = M * ω.period.toNat ∧ M * ω.period.toNat ≤ d₀ + 1 ∧
      (∃ v, Q.cells = translate v (nativeRowProbe ω M)) ∧
      ∃ R₀ C₀ : Fin (r₀ + 1) ↪ Fin (d₀ + 1),
        (∀ i, ((R₀ i).val : ℤ) = Q.xi i) ∧ (∀ i, ((C₀ i).val : ℤ) = Q.zeta i) := by
  obtain ⟨r₀, Q, hQ, d₀, R₀, C₀, hMp, hR, hC⟩ := exists_long_probe_embeddings hω hM
  have hp : 0 < ω.period.toNat := by
    have := hω.period_pos
    omega
  exact ⟨M * ω.period.toNat - 1, d₀, r₀, Q, by have := Nat.mul_pos hM hp; omega, hMp, hQ,
    R₀, C₀, hR, hC⟩

end SkewRestorationBash
