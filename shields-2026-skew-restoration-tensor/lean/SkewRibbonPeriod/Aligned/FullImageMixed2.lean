-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageMixed2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageMixed2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageMixed2.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageMixed
import SkewRibbonPeriod.Aligned.FullImageDegree

/-!
# Divisibility and reduction for a mixed source

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): the connected
function `s_E` of a legal mark does not divide a nonzero polynomial in the generators below the
period, in particular not `ρ χ` of a mixed mark, and the reduced form of the mixed terminal ratio.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The connected inner function does not divide a nonzero polynomial in the generators below the
period. -/
theorem not_dvd_of_supported_below {η : MarkedInner} (hη : η.IsLegal) {g : Lambda} (hg0 : g ≠ 0)
    (hg : g ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat}) : ¬ cellSchur η.E ∣ g := by
  have hsp : genSpan g < η.period.toNat := by
    have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
    refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hq.ne')
    have := mem_supported.1 hg (Finset.mem_coe.2 hk)
    simp only [Set.mem_ofPred_eq] at this
    exact Nat.le_pred_of_lt this
  have hE : IsConnectedSkew η.E := hη.1.1
  have hL : (span η.E : ℕ) ≥ η.period.toNat := by
    have h := hη.1.span_eq
    have hp := hη.period_pos
    have hw := hη.2.2.1.1
    omega
  set L : ℕ+ := ⟨span η.E, by omega⟩ with hLdef
  have hdeg : degreeOf L (cellSchur η.E) = 1 :=
    SkewRibbonPeriod.degreeOf_cellSchur_span hE L rfl
  have hmem : L ∈ (cellSchur η.E).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hdeg]; exact one_ne_zero
  have hge : (span η.E : ℕ) ≤ genSpan (cellSchur η.E) := le_genSpan hmem
  exact not_dvd_of_genSpan_lt hg0 (by omega)

/-- `mixedChi` is supported below the period. -/
theorem mixedChi_mem_supported {η : MarkedInner} (hη : η.IsLegal) :
    mixedChi η ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
  obtain ⟨h1, h2, h3⟩ := normalizers_mem_supported hη
  unfold mixedChi
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) h3)
  exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _

/-- **`s_E` does not divide `ρ χ`** for a mixed mark with nonzero `ρ`. -/
theorem not_dvd_mixedChi {η : MarkedInner} (hη : η.IsLegal) {ρ : ℚ} (hρ : ρ ≠ 0) :
    ¬ cellSchur η.E ∣ C ρ * mixedChi η := by
  refine not_dvd_of_supported_below hη (mul_ne_zero ?_ (mixedChi_ne_zero hη)) ?_
  · intro h
    exact hρ (by simpa using congrArg (fun p => p.coeff 0) h)
  · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ρ) (mixedChi_mem_supported hη)

/-- **The last coarse word of a mixed source has nonzero fine image** (analog of
`terminal_image_ne_zero`): `N V_p^M s_F = χ_f^{kM} Φ(T_M)` with `V_p^M s_F ≠ 0`. -/
theorem mixed_terminal_image_ne_zero {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hN0 : N ≠ 0) (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) :
    Φ (mixedWord pf ρf (List.replicate D.card k) sC) ≠ 0 := by
  obtain ⟨κ, -, -, hV0, -, -, -⟩ := mixed_chain hω hd hph hlt hD
  have := wWord_cov q pf ρf Φ χf N hχf hN hcov (List.replicate D.card k)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; omega) sC (cellSchur (ω.compose D)) 1
    (VKilled.one q) (by rw [one_mul, hNP])
  rw [wWord_replicate, ← hper, one_mul] at this
  intro h0
  rw [h0, mul_zero] at this
  exact mul_ne_zero hN0 hV0 this

/-- **The reduced mixed source identity** (analog of `reduced_identity`): there are relatively
prime `P`, `G` with `Φ(G) ≠ 0` and `ρ_s χ_s Φ(P) = χ_f^k s_E Φ(G)`, the coprime reduction of
`(T_{M-1}, T_M)`. -/
theorem mixed_reduced_identity {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hχ0 : χf ≠ 0) (hN0 : N ≠ 0) (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) :
    ∃ P G : Lambda, IsRelPrime P G ∧ Φ G ≠ 0 ∧
      C (((s - t : ℤ) : ℚ)) * mixedChi ω * Φ P = χf ^ k * cellSchur ω.E * Φ G ∧
      ∃ c : Lambda, mixedWord pf ρf (List.replicate (D.card - 1) k) sC = c * P ∧
        mixedWord pf ρf (List.replicate D.card k) sC = c * G := by
  have hne := mixed_terminal_image_ne_zero hω hd hph hlt hD hk hper Φ χf N hχf hN hN0 pf ρf hcov
    sC hNP
  have hb : mixedWord pf ρf (List.replicate D.card k) sC ≠ 0 := fun h => hne (by rw [h, map_zero])
  obtain ⟨P, G, c, hPG, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (mixedWord pf ρf (List.replicate (D.card - 1) k) sC)
    (mixedWord pf ρf (List.replicate D.card k) sC) hb
  have hid := mixed_source_ratio hω hd hph hlt hD hk hper Φ χf N hχf hN hχ0 pf ρf hcov sC hNP
  rw [← h1, ← h2, map_mul, map_mul] at hid
  rw [← h2, map_mul] at hne
  have hc0 : Φ c ≠ 0 := left_ne_zero_of_mul hne
  have hG0 : Φ G ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨P, G, hPG, hG0, ?_, c, h1.symm, h2.symm⟩
  apply mul_left_cancel₀ hc0
  linear_combination hid

/-- **The cofactor of the mixed numerator has the top degree of `Φ(G)`** (analog of
`cofactor_top_degree`).  With `L = span E`: `Φ(P) = s_E c` and `deg_{h_L} c = deg_{h_L} Φ(G)`; the
fine factor `χ_f` is supported below `q`. -/
theorem mixed_cofactor_top_degree {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hχ0 : χf ≠ 0) (hN0 : N ≠ 0) (hχfs : χf ∈ supported ℚ {j : ℕ+ | (j : ℕ) < q})
    (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) (L : ℕ+)
    (hL : (L : ℕ) = span ω.E) :
    ∃ P G c : Lambda, IsRelPrime P G ∧ Φ G ≠ 0 ∧ Φ P = cellSchur ω.E * c ∧
      c.degreeOf L = (Φ G).degreeOf L := by
  obtain ⟨P, G, hPG, hG0, hid, -⟩ :=
    mixed_reduced_identity hω hd hph hlt hD hk hper Φ χf N hχf hN hχ0 hN0 pf ρf hcov sC hNP
  have hωl : ω.IsLegal := hω.1
  have hprime : Prime (cellSchur ω.E) := (irreducible_cellSchur_connected hωl.1.1).prime
  have hρ : (((s - t : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : s - t ≠ 0)
  have hdvd : cellSchur ω.E ∣ Φ P := by
    have hdd : cellSchur ω.E ∣ (C (((s - t : ℤ) : ℚ)) * mixedChi ω) * Φ P := by
      rw [hid]; exact (dvd_mul_left _ _).mul_right _
    exact (hprime.dvd_or_dvd hdd).resolve_left (not_dvd_mixedChi hωl hρ)
  obtain ⟨c, hc⟩ := hdvd
  have he0 : cellSchur ω.E ≠ 0 := hprime.ne_zero
  have hx0 : C (((s - t : ℤ) : ℚ)) * mixedChi ω ≠ 0 := by
    refine mul_ne_zero ?_ (mixedChi_ne_zero hωl)
    intro h; exact hρ (MvPolynomial.C_eq_zero.mp h)
  have hcx : c * (C (((s - t : ℤ) : ℚ)) * mixedChi ω) = χf ^ k * Φ G := by
    apply mul_left_cancel₀ he0
    rw [hc] at hid
    linear_combination hid
  have hqL : q ≤ (L : ℕ) := by
    have h1 : (span ω.E : ℕ) ≥ ω.period.toNat := by
      have h := hωl.1.span_eq
      have hp := hωl.period_pos
      have hw := hωl.2.2.1.1
      omega
    have : q ≤ ω.period.toNat := by rw [hper]; exact Nat.le_mul_of_pos_left _ hk
    omega
  have hxL : (C (((s - t : ℤ) : ℚ)) * mixedChi ω).degreeOf L = 0 := by
    apply degreeOf_eq_zero_of_notMem_supported (T := {j : ℕ+ | (j : ℕ) < ω.period.toNat})
    · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (mixedChi_mem_supported hωl)
    · intro h
      have h1 : (span ω.E : ℕ) ≥ ω.period.toNat := by
        have h := hωl.1.span_eq
        have hp := hωl.period_pos
        have hw := hωl.2.2.1.1
        omega
      have : (L : ℕ) < ω.period.toNat := h
      omega
  have hrL : (χf ^ k).degreeOf L = 0 := by
    apply degreeOf_eq_zero_of_notMem_supported (T := {j : ℕ+ | (j : ℕ) < q})
    · exact Subalgebra.pow_mem _ hχfs _
    · intro h
      have : (L : ℕ) < q := h
      omega
  exact ⟨P, G, c, hPG, hG0, hc, degreeOf_balance hx0 (pow_ne_zero _ hχ0) hG0 hxL hrL hcx⟩

/-- **`s_E` divides the image of the penultimate word** (analog of `source_dvd_image`): from
`ρ χ Φ(T_{M-1}) = χ_f^k s_E Φ(T_M)` and `s_E ∤ ρ χ`. -/
theorem mixed_source_dvd_image {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hχ0 : χf ≠ 0) (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) :
    cellSchur ω.E ∣ Φ (mixedWord pf ρf (List.replicate (D.card - 1) k) sC) := by
  have hprime : Prime (cellSchur ω.E) := (irreducible_cellSchur_connected hω.1.1.1).prime
  have hρ : (((s - t : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : s - t ≠ 0)
  have hid := mixed_source_ratio hω hd hph hlt hD hk hper Φ χf N hχf hN hχ0 pf ρf hcov sC hNP
  have hdd : cellSchur ω.E ∣ (C (((s - t : ℤ) : ℚ)) * mixedChi ω) *
      Φ (mixedWord pf ρf (List.replicate (D.card - 1) k) sC) := by
    have e : (C (((s - t : ℤ) : ℚ)) * mixedChi ω) *
        Φ (mixedWord pf ρf (List.replicate (D.card - 1) k) sC) =
        χf ^ k * cellSchur ω.E * Φ (mixedWord pf ρf (List.replicate D.card k) sC) := by
      rw [← hid]
    rw [e]
    exact ⟨χf ^ k * Φ (mixedWord pf ρf (List.replicate D.card k) sC), by ring⟩
  exact (hprime.dvd_or_dvd hdd).resolve_left (not_dvd_mixedChi hω.1 hρ)

/-- **Source case `(c)` through the whole rotation.**  If `ω.rotate` is the case-`(d)` form with
positive phases and `D` has ribbon rotation, the terminal ratio of `ω`'s source reads the same:
the rotation preserves `χ`, `s_E` and the function of the composite. -/
theorem mixed_source_ratio_rotated {ω : MarkedInner} (hω : ω.rotate.IsLegalNonempty)
    (hd : ω.rotate.case = .d) {s t : ℤ} (hph : ω.rotate.IsPhases s t) (hlt : t < s)
    {D : Diagram} (hDne : D.Nonempty) (hD : IsRibbon (SkewGluing.rotate D))
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hχ0 : χf ≠ 0) (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) :
    C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        Φ (mixedWord pf ρf (List.replicate (D.card - 1) k) sC) =
      χf ^ k * cellSchur ω.E * Φ (mixedWord pf ρf (List.replicate D.card k) sC) := by
  have hl : ω.IsLegal := SkewGluing.MarkedInner.isLegal_rotate_iff.mp hω.1
  have hcomp : cellSchur (ω.rotate.compose (SkewGluing.rotate D)) = cellSchur (ω.compose D) := by
    rw [SkewGluing.MarkedInner.rotate_compose hDne, SkewGluing.cellSchur_rotate]
  have := mixed_source_ratio hω hd hph hlt hD hk (by rw [SkewGluing.MarkedInner.period_rotate]; exact hper)
    Φ χf N hχf hN hχ0 pf ρf hcov sC (by rw [hcomp]; exact hNP)
  have hcard : (SkewGluing.rotate D).card = D.card :=
    Finset.card_image_of_injective _ neg_injective
  rw [mixedChi_rotate hl, SkewGluing.MarkedInner.rotate_E, SkewGluing.cellSchur_rotate,
    hcard] at this
  exact this

/-- **Mixed source, any ordinary fine mark** (cases `(a)` and `(b)`), in the read-outer convention:
the fine map is `readoutMap η` (`Ψ_η` in case `(a)`, `Ψ_η ∘ ω` in case `(b)`), the coarse outer is
`readoutOuter η Cd`, and `ρ_s χ_s Φ(T_{M-1}) = ξ_η^k s_E Φ(T_M)` with
`T_i = (q V_k + θ δ_k)^i s_{Cd}^{read}`, `θ = readoutOffset η`. -/
theorem mixed_source_ratio_readout {ω η : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    (hη : η.IsLegal) (ho : η.IsOrdinary) {Cd : Diagram} (hC : IsConnectedSkew Cd) {k : ℕ}
    (hk : 1 ≤ k) (hper : ω.period.toNat = k * η.period.toNat)
    (hs : cellSchur (ω.compose D) = cellSchur (η.compose Cd)) :
    C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        readoutMap η (mixedWord (η.period : ℚ) ((readoutOffset η : ℤ) : ℚ)
          (List.replicate (D.card - 1) k) (readoutOuter η Cd)) =
      xi η ^ k * cellSchur ω.E * readoutMap η (mixedWord (η.period : ℚ)
        ((readoutOffset η : ℤ) : ℚ) (List.replicate D.card k) (readoutOuter η Cd)) := by
  have hx : VKilled η.period.toNat (xi η) := by
    rw [xi_factor_normalizers hη.readoutLegal ho]
    obtain ⟨hA, hB, hC'⟩ := vKilled_normalizers hη
    have hint : VKilled η.period.toNat ((edgeSign η 1 : ℤ) : Lambda) := fun a _ => by simp
    exact ((hint.mul hA).mul hB).mul hC'
  exact mixed_source_ratio hω hd hph hlt hD hk hper (readoutMap η) (xi η)
    (fullNormalizer η Cd) hx (vKilled_fullNormalizer hη Cd) (xi_ne_zero hη.readoutLegal ho)
    (η.period : ℚ) ((readoutOffset η : ℤ) : ℚ)
    (fun j hj f => readout_weighted_covariance hη ho hj f) (readoutOuter η Cd)
    (by rw [hs]; exact (readoutMap_outer hη hC).symm)

end SkewRibbonPeriod
