-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/CellOnlyRealization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/CellOnlyRealization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/CellOnlyRealization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CellOnlyProfile
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewRibbonPeriod.CellCut.Saturation.Core.CellCutTheorem

/-!
# The cell-only realization

Formalizes the cell-only branch of `prop:aligned-reconstruction` in
`shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper interior",
"Application to the original aligned comparison" (`app:cell-cut`).

When the fine outer `C` has only cells in its proper interior, `κ(C) = h_1^c`
(`betaDet_cellOnly`), `lem:derivative-stock` gives `∂_{h_R} P = ± h_1^a` with `a ≤ c`, and the
span law gives `N_C = L + R` with `L = (M - 1) k`.  `thm:cell-cut` (`thm_cell_cut_full_int`) is
then applied to the ray `Q_0 = h_1^{c-a} P` (with `P` replaced by `-P` when the sign is
negative), and `Q_0 = h_1^{c-a} Q_J` gives `P = ± Q_J`.

The one input is `CellOnlyCurrents`: the two current identities `V_L Q_C = m h_1^{c-a} P`,
`δ_L Q_C = α h_1^{c-a} P` with integers `m ≠ 0`, `α`, displayed in the paper before
"Put `m = a_s/q`".  It is proved as `cellOnly_currents` (`CellCurrents.lean`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- **The two current identities** of the aligned cell-only comparison (statement). -/
def CellOnlyCurrents : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → ¬ NoncellInterior χ' →
    ∀ a : ℕ, (pderiv R P = (X 1 : Lambda) ^ a ∨ pderiv R P = -(X 1 : Lambda) ^ a) →
    ∀ (n' : ℕ) (Pc : Profile n') (v : ℤ × ℤ), χ'.D = translate v Pc.cells →
      ∃ m α : ℤ, m ≠ 0 ∧
        weightDer ((χ.D.card - 1) * k) (boardQ Pc.xi Pc.zeta) =
          (m : ℚ) • ((X 1 : Lambda) ^
            ((edgeComponents (χ'.D.filter fun x => x + eCell ∈ χ'.D)).card - a) * P) ∧
        hallDer ((χ.D.card - 1) * k) (boardQ Pc.xi Pc.zeta) =
          (α : ℚ) • ((X 1 : Lambda) ^
            ((edgeComponents (χ'.D.filter fun x => x + eCell ∈ χ'.D)).card - a) * P)

theorem isPrimitiveIntegral_neg {P : Lambda} (h : IsPrimitiveIntegral P) :
    IsPrimitiveIntegral (-P) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m => ?_, neg_ne_zero.2 h2, fun n hn hall => h3 n hn fun m => ?_⟩
  · obtain ⟨z, hz⟩ := h1 m
    exact ⟨-z, by rw [coeff_neg, hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := hall m
    exact ⟨-z, by rw [coeff_neg] at hz; push_cast; linarith⟩

theorem genSpan_neg (P : Lambda) : genSpan (-P) = genSpan P := by
  unfold genSpan; rw [vars_neg]

/-- **The cell-only realization**, from the current identities. -/
theorem cellOnly_realization_of (hcur : CellOnlyCurrents) :
    CellOnlyRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  have hyp' := hyp
  obtain ⟨hχ, hχ', hF, hH, hs, hrib, hD2, hk, hp, hw, hu, hbk, huq⟩ := hyp'
  have hdata' := hdata
  obtain ⟨hPprim, hPirr, hPspan, -, -, -, -, -, -⟩ := hdata'
  set C := χ'.D with hCdef
  have hCc : IsConnectedSkew C := hχ'.1
  have hcell : CellOnlyInterior C := fun Z hZ => by
    by_contra h2; exact hnc ⟨Z, hZ, by omega⟩
  set I := C.filter fun x => x + eCell ∈ C with hI
  set c := (edgeComponents I).card with hc
  -- the derivative stock: `∂_R P = ± h_1^a`, `a ≤ c`
  obtain ⟨ε, Z, hε, hZ, -, hεP⟩ := derivative_stock F H χ χ' k b u P L R hyp hR hdata
  have hZcell : (Z.map cellSchur).prod = (X 1 : Lambda) ^ Multiset.card Z := by
    rw [← Multiset.prod_replicate]
    congr 1
    rw [Multiset.eq_replicate]
    refine ⟨by simp, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    have hzI : z ∈ edgeComponents I := Multiset.mem_of_le hZ hz
    have hI' : IsSkew I := CornerGluing.IsSkew.interior hCc.1
    obtain ⟨x, hx⟩ := component_nonempty hzI
    have hz1 : z = {x} := by
      have hcz := hcell z hzI
      have h1 : z.card = 1 := by have := Finset.card_pos.2 ⟨x, hx⟩; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
      rw [hy] at hx ⊢; rw [Finset.mem_singleton.1 hx]
    rw [hz1, cellSchur_singleton]
  set a := Multiset.card Z with ha
  have hac : a ≤ c := by
    have := Multiset.card_le_card hZ
    simpa [hc] using this
  have hder : pderiv R P = (X 1 : Lambda) ^ a ∨ pderiv R P = -(X 1 : Lambda) ^ a := by
    rw [hZcell] at hεP
    rcases hε with rfl | rfl
    · left; simpa using hεP
    · right; rw [← hεP]; simp
  -- the profile of `C`
  obtain ⟨v, hv⟩ := hCc.exists_translate_cells
  set n' := (cellProfile C).1
  set Pc := (cellProfile C).2
  have hκ : betaDet (fun i : Fin n' => Pc.xi i.succ) (fun i : Fin n' => Pc.zeta i.castSucc) =
      (X 1 : Lambda) ^ c := betaDet_cellOnly Pc hv hCc.1 hcell
  have hint := hint_cellOnly Pc hv hcell
  -- the currents
  obtain ⟨m, α, hm0, hV, hδ⟩ := hcur n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc a hder
    n' Pc v hv
  -- spans: `N_C = (M - 1) k + R`
  set M := χ.D.card with hM
  set Lc := (M - 1) * k with hLc
  have hR2 : 2 ≤ (R : ℕ) := by omega
  set d := (R : ℕ) - 1 with hd
  have hL2 : 2 ≤ Lc := by
    have : 1 ≤ M - 1 := by omega
    calc 2 ≤ 1 * k := by omega
      _ ≤ (M - 1) * k := Nat.mul_le_mul_right _ this
  have hspanC : Pc.xi 0 = Lc + d + 1 := by
    have hFc := connected_of_chart_parent hχ
    have hHc := connected_of_chart_parent hχ'
    have hsp : span χ.parent = span χ'.parent := by
      obtain ⟨t, ht⟩ := hF; obtain ⟨t', ht'⟩ := hH
      have : cellSchur χ.parent = cellSchur χ'.parent := by
        have h0 := hs
        rw [ht, ht', cellSchur_translate, cellSchur_translate] at h0
        exact h0
      exact span_eq_of_cellSchur_eq hFc hHc this
    have h1 := MarkedInner.span_compose hχ.1 hχ.2.2.2
    have h2 := MarkedInner.span_compose hχ'.1 hχ'.2.2.2
    have hDsp : (χ.D.card : ℤ) = span χ.D := by
      exact_mod_cast (interior_eq_empty_iff_card_eq_span hχ.1.1).1 hrib
    have hCsp : (span C : ℤ) = Pc.xi 0 := by
      have e := congrArg (fun D => (span D : ℤ)) hv
      simp only [span_translate] at e
      rw [e]; exact Profile.span_cells _
    have hq0 : 0 < χ'.ω.period := hχ'.2.2.2.period_pos
    have hqn : (χ'.ω.period : ℤ) = (χ'.period.toNat : ℤ) := (Int.toNat_of_nonneg hq0.le).symm
    have hpe : χ.ω.period = (k : ℤ) * χ'.ω.period := hp
    have e1 : ((span χ.parent : ℕ) : ℤ) = ((span χ'.parent : ℕ) : ℤ) := by exact_mod_cast hsp
    change ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = ((span (χ'.ω.compose χ'.D) : ℕ) : ℤ) at e1
    rw [h1, h2, hpe, ← hDsp, ← hCdef, hCsp] at e1
    change _ + ((χ.ω.width : ℕ) : ℤ) = _ + ((χ'.ω.width : ℕ) : ℤ) at e1
    rw [hw, hu, hqn] at e1
    have hqp : (0 : ℤ) < χ'.period.toNat := by
      have := hq0; rw [hqn] at this; exact this
    have hM1 : 1 ≤ M := by omega
    have e2 : (Pc.xi 0) * (χ'.period.toNat : ℤ) =
        ((Lc + d + 1 : ℕ) : ℤ) * (χ'.period.toNat : ℤ) := by
      push_cast at e1 ⊢
      rw [hLc, hd]
      have hRk : ((R : ℕ) : ℤ) = k + b := by exact_mod_cast hR
      push_cast [Nat.cast_sub hM1, Nat.cast_sub (by omega : 1 ≤ (R : ℕ))]
      rw [hRk]
      linarith
    have := mul_right_cancel₀ hqp.ne' e2
    exact_mod_cast this
  -- the sign of `P`
  have hRd : (⟨d + 1, Nat.succ_pos d⟩ : ℕ+) = R := PNat.eq (by simp [hd]; omega)
  obtain ⟨P', hP'prim, hP'irr, hP'span, hP'der, hPP'⟩ : ∃ P' : Lambda, IsPrimitiveIntegral P' ∧
      Irreducible P' ∧ genSpan P' = R ∧ pderiv R P' = (X 1 : Lambda) ^ a ∧
      (P' = P ∨ P' = -P) := by
    rcases hder with h | h
    · exact ⟨P, hPprim, hPirr, hPspan, h, Or.inl rfl⟩
    · refine ⟨-P, isPrimitiveIntegral_neg hPprim, (Associated.refl P).neg_right.irreducible hPirr, by rw [genSpan_neg]; exact hPspan,
        by rw [map_neg, h, neg_neg], Or.inr rfl⟩
  obtain ⟨hQi, hQv, hQd, hQ1, hQ2⟩ := ray_gates hR2 hP'prim hP'irr hP'span hac hP'der
  set Q₀ := (X 1 : Lambda) ^ (c - a) * P' with hQ₀
  obtain ⟨m', α', hm'0, hV', hδ'⟩ : ∃ m' α' : ℤ, m' ≠ 0 ∧
      weightDer Lc (boardQ Pc.xi Pc.zeta) = (m' : ℚ) • Q₀ ∧
      hallDer Lc (boardQ Pc.xi Pc.zeta) = (α' : ℚ) • Q₀ := by
    rcases hPP' with rfl | rfl
    · exact ⟨m, α, hm0, hV, hδ⟩
    · refine ⟨-m, -α, neg_ne_zero.2 hm0, ?_, ?_⟩
      · rw [hV, hQ₀]; push_cast; rw [neg_smul, ← smul_neg, mul_neg, neg_neg]
      · rw [hδ, hQ₀]; push_cast; rw [neg_smul, ← smul_neg, mul_neg, neg_neg]
  have hQder' : pderiv ⟨d + 1, Nat.succ_pos d⟩ Q₀ = (X 1 : Lambda) ^ c := by rw [hRd]; exact hQd
  have hQv' : ∀ j : ℕ+, (d + 1) < (j : ℕ) → degreeOf j Q₀ = 0 := fun j hj =>
    hQv j (by omega)
  obtain ⟨n'', J, hJ, -, -, -⟩ := thm_cell_cut_full_int Pc c hκ hint hL2 (by omega) hspanC
    hm'0 hQi hV' hδ' hQder' hQv' (c - a) hQ1 hQ2
  -- `P' = ± Q_J`
  have hX0 : ((X 1 : Lambda) ^ (c - a)) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hP'J : P' = (-1) ^ n'' * J.schur := mul_left_cancel₀ hX0 hJ
  refine ⟨J.cells, J.isConnectedSkew_cells, ?_⟩
  rw [cellSchur_cells]
  have hPJ : P = (-1) ^ n'' * J.schur ∨ P = -((-1) ^ n'' * J.schur) := by
    rcases hPP' with rfl | rfl
    · left; exact hP'J
    · right; rw [← hP'J, neg_neg]
  rcases neg_one_pow_eq_or Lambda n'' with h1 | h1 <;> rw [h1] at hPJ <;>
    rcases hPJ with h | h
  · left; rw [h, one_mul]
  · right; rw [h, one_mul]
  · right; rw [h, neg_one_mul]
  · left; rw [h, neg_one_mul, neg_neg]

end SkewRibbonPeriod
