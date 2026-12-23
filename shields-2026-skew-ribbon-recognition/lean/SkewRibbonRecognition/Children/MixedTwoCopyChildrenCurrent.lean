/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedTwoCopyCurrent
import SkewRibbonRecognition.Cofaces.ToepMixedPrivateZ

/-!
# Strict amplified children and their full component products

Formalizes the child and product consequences of a vanishing row in
`ph:two-copy-equation` of `shields-2026-skew-ribbon-recognition.tex`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

private theorem exists_twoCopy_translation {μ : MarkedInner} (hcd : μ.case = .d) {V : Diagram} (hV : IsSkew V)
    (hVn : V.Nonempty) (hd : ∃ d ∈ V, d + (0, 1) ∈ V) :
    ∃ u : ℤ × ℤ, SkewGluing.translate u (twoCopy μ) ⊆ μ.compose V := by
  obtain ⟨d, hdV, hdV', hh0, hh1⟩ := exists_domino_diagHi hV hd
  have hrow : row2.Nonempty := ⟨(0, 0), by simp [row2]⟩
  have orig : ∀ (D : Diagram) (x : ℤ × ℤ), μ.origin D x =
      content x • μ.v - (diagHi D (content x) - x.1) • eCell := by
    intro D x; unfold MarkedInner.origin; rw [hcd]
  have o0 : μ.origin V d = content d • μ.v := by
    rw [orig, hh0]; simp
  have o1 : μ.origin V (d + (0, 1)) = (content d + 1) • μ.v := by
    have hc : content (d + (0, 1)) = content d + 1 := by simp only [content]; simp; ring
    rw [orig, hc, hh1]; simp
  have r0 : μ.origin row2 (0, 0) = (0 : ℤ × ℤ) := by
    rw [orig]; simp [content, diagHi_row2_zero]
  have r1 : μ.origin row2 (0, 1) = μ.v := by
    have hc : content ((0 : ℤ), (1 : ℤ)) = 1 := by simp [content]
    rw [orig, hc, diagHi_row2_one]; simp
  have sub : SkewGluing.translate (content d • μ.v) (twoCopy μ) ⊆ μ.compose V := by
    intro y hy
    rw [mem_translate] at hy
    change y - _ ∈ μ.compose row2 at hy
    rw [MarkedInner.mem_compose hrow] at hy
    rw [MarkedInner.mem_compose hVn]
    rcases hy with ⟨x, hx, hxE⟩ | ⟨x, hx, hS, -⟩
    · left
      refine ⟨d + x, ?_, ?_⟩
      · simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d]; exact hdV
        · exact hdV'
      · rw [mem_translate] at hxE ⊢
        simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [show d + ((0 : ℤ), (0 : ℤ)) = d from add_zero d, o0]
          rw [r0] at hxE
          convert hxE using 1
          simp
        · rw [o1]
          rw [r1] at hxE
          convert hxE using 1
          rw [add_smul, one_smul]; abel
    · exfalso
      unfold MarkedInner.SameRibbon at hS
      have := hS.1
      simp only [row2, Finset.mem_insert, Finset.mem_singleton] at hx this
      rcases hx with rfl | rfl <;> simp at this
  exact ⟨_, sub⟩

/-- The actual two-copy parent is strictly smaller than its landing source. -/
theorem mixed_twoCopy_card_lt_source {L : LandingData} (hc : L.μ.case = .d) :
    (twoCopy L.μ).card < L.E.card := by
  have hdom : ∃ d ∈ L.V, d + (0, 1) ∈ L.V := by
    by_contra hno
    push Not at hno
    exact landing_outer_not_column L (column_of_no_domino L.connV hno)
  obtain ⟨u, hu⟩ := exists_twoCopy_translation hc L.connV.1 L.connV.2.1 hdom
  have hspan : span (SkewGluing.translate u (twoCopy L.μ)) < span L.E := by
    rw [span_translate]
    have hZ := span_twoCopy L.legal
    have hE : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have hr := L.legal.period_pos
    have hM : (3 : ℤ) ≤ span L.V := by exact_mod_cast L.span_ge
    exact_mod_cast (show (span (twoCopy L.μ) : ℤ) < span L.E by rw [hZ, hE]; nlinarith)
  rw [← card_translate' u (twoCopy L.μ)]
  refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hu, ?_⟩)
  intro eq
  exact hspan.ne (congrArg span eq)

/-- Both children are read from the actual profile of the amplified diagram. The products
include the full coface factors and retain the actual sorting signs. -/
structure MixedTwoCopyChildren (L : LandingData) (n : ℕ) (s t : ℕ) (j k : ℤ) (c : ℚ) : Prop where
  children :
    let P := (cellProfile (twoCopy L.μ)).2
    let a := 2 * L.μ.period + L.μ.width - (j - L.δ)
    let b := j - L.δ
    let y := L.μ.period + k
    ∃ (jk : Fin (cellProfile (twoCopy L.μ)).1) (mS mT cG cQ : ℕ) (S : Profile mS) (T : Profile mT)
        (ξ : ℚ) (NW DW : Diagram),
      properCols P jk = y ∧ S.xi 0 = T.xi 0 ∧ L.μ.period + L.μ.width < S.xi 0 ∧
      S.xi 0 < 2 * L.μ.period ∧ y ≤ S.xi 0 ∧ a ≤ T.xi 0 ∧
      (∀ x, (∃ i, S.xi i = x) ↔ 0 < x ∧ x ≤ S.xi 0 ∧ ∃ i, P.xi i = x) ∧
      (∀ z, (∃ i, S.zeta i = z) ↔ 0 ≤ z ∧ z ≤ S.xi 0 ∧ z ≠ y ∧ ∃ i, P.zeta i = z) ∧
      (∀ x, (∃ i, T.xi i = x) ↔ 0 ≤ x ∧ x ≤ T.xi 0 ∧ ∃ i, P.xi i = x + (P.xi 0 - T.xi 0)) ∧
      (∀ z, (∃ i, T.zeta i = z) ↔ 0 ≤ z ∧ z < T.xi 0 ∧
        (z + (P.xi 0 - T.xi 0) = b ∨ ∃ i, P.zeta i = z + (P.xi 0 - T.xi 0))) ∧
      IsConnectedSkew S.cells ∧ IsConnectedSkew T.cells ∧ cellSchur S.cells = cellSchur T.cells ∧
      S.cells.card < (twoCopy L.μ).card ∧ T.cells.card < (twoCopy L.μ).card ∧
      (twoCopy L.μ).card < L.E.card ∧ L.E.card < n ∧
      IsSkew (lowerCells P cG) ∧ IsSkew (lowerCells P.rotate cQ) ∧
      IsSkew NW ∧ IsSkew DW ∧
      mixedEta L.μ s t * mixedGt L.μ.E t =
        (ξ : FractionRing Lambda) * algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur DW) ∧
      cellSchur NW * cellSchur (lowerCells P cG) = cellSchur DW * cellSchur (lowerCells P.rotate cQ) ∧
      c * (-1) ^ ((cellProfile (twoCopy L.μ)).1 - jk.val) * (-1) ^
        (Finset.univ.filter fun i => properRows P.rotate i < a).card = ξ

set_option maxHeartbeats 4000000 in
/-- A zero supplied response gives two actual strict children, their whole Schur equality,
and the full component-product equality. The scalar is the original physical coefficient. -/
theorem mixed_twoCopy_children_of_zero {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (j k : OutsideG L.μ.E L.μ.width)
    (hpriv : PrivateMixed L.μ L.δ j.val k.val) {c : ℚ} (hc0 : c ≠ 0)
    (he : mixedEta L.μ s t * mixedQ (twoCopy L.μ) (2 * L.μ.period + L.μ.width - (j.val - L.δ)) =
      (c : FractionRing Lambda) * mixedG (twoCopy L.μ) (L.μ.period + k.val) / mixedGt L.μ.E t) :
    MixedTwoCopyChildren L n s t j.val k.val c := by
  classical
  constructor
  dsimp only
  let Z := twoCopy L.μ
  let P := (cellProfile Z).2
  let a := 2 * L.μ.period + L.μ.width - (j.val - L.δ)
  let y := L.μ.period + k.val
  have hZ : IsConnectedSkew Z := L.legal.isConnectedSkew_compose row2_connected
  have hspan : (span Z : ℤ) = 2 * L.μ.period + L.μ.width := span_twoCopy L.legal
  have hN : P.xi 0 = 2 * L.μ.period + L.μ.width := (span_eq_xi_zero hZ).symm.trans hspan
  have hrz := L.legal.period_toNat_cast
  obtain ⟨_, hkv, hjdv, _, _, hkr, hjdr, _⟩ := hpriv
  obtain ⟨jk, hjk⟩ := Z_properCol_wave L.legal hc hph (n := (cellProfile Z).1) (P := P) rfl k hkr
  have hk : properCols P jk = y := by dsimp only [y]; rw [← hrz]; exact hjk
  have hG : mixedG Z y = cofaceG P jk := by
    unfold mixedG
    have hex : ∃ i, properCols P i = y := ⟨jk, hk⟩
    rw [dite_eq_left hex, (properCols_strictAnti _).injective (hex.choose_spec.trans hk.symm)]
  obtain ⟨ξ, NW, DW, hξ, hNW, hDW, hNWs, hDWs, hgt, hnorm⟩ := mixed_eta_gt L.legal hc hph
  have hξ0 : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
  change mixedEta L.μ s t * cofaceP P.rotate a = (c : FractionRing Lambda) * mixedG Z y / _ at he
  rw [hG] at he
  have hnon : cofaceP P.rotate a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact (div_ne_zero (mul_ne_zero (by exact_mod_cast hc0) (cofaceG_ne_zero P jk)) hgt) he.symm
  have ha : L.μ.width < a := by dsimp [a]; have := L.legal.period_pos; omega
  have haN : a < P.xi 0 := by dsimp [a]; rw [hN]; omega
  have hb' : ∀ i, P.zeta i ≠ P.xi 0 - a := by
    intro i hi
    apply hnon
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have hz := cofaceP_row_zero P.rotate i.rev
      rw [Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev, hi] at hz
      simpa using hz
    · rw [Profile.zeta_last] at hi
      omega
  have hcleared : cofaceP P.rotate a * ((ξ : FractionRing Lambda) *
      algebraMap Lambda (FractionRing Lambda) (cellSchur NW) /
      algebraMap Lambda (FractionRing Lambda) (cellSchur DW)) = (c : FractionRing Lambda) * cofaceG P jk := by
    rw [← hnorm]
    have he' := (eq_div_iff hgt).mp he
    linear_combination he'
  obtain ⟨mS, mT, cG, cQ, S, T, hST, hSN, hSy, hTa, hSx, hSz, hTx, hTz, hS, hT, hschur,
    hSarea, hTarea, hGsk, hQsk, hprod, hsign⟩ :=
    cleared_children P jk a (by have := L.legal.period_pos; omega) haN hb' hNW hDW hNWs hDWs
      (by rw [hk]; dsimp [y]; have := L.legal.period_pos; omega) ha hξ0 hcleared
  have hxi : Finset.univ.image P.xi = betaX Z := rfl
  have hzeta : Finset.univ.image P.zeta = betaY Z := rfl
  have hh := height_twoCopy_d_pred L.legal hc hph
  rw [← hxi, ← hzeta] at hh
  have hhead := head_le_of_height_one (c := properCols P jk) hSx hSz ⟨jk.castSucc, rfl⟩
    (show properCols P jk ≤ 2 * L.μ.period - 1 by rw [hk]; dsimp [y]; omega) hh
  have hcard : Z.card = P.cells.card := by
    obtain ⟨u, hu⟩ := hZ.exists_translate_cells
    change Z = P.cells.image (· + u) at hu
    conv_lhs => rw [hu]
    exact Finset.card_image_of_injective _ (add_left_injective u)
  have e : P.xi 0 - a = j.val - L.δ := by rw [hN]; dsimp [a]; ring
  rw [hk] at hSy hSz
  rw [e] at hTz
  exact ⟨jk, mS, mT, cG, cQ, S, T, ξ, NW, DW, hk, hST, by dsimp [y] at hSy; omega,
    by omega, hSy, hTa, hSx, hSz, hTx, hTz, hS, hT, hschur, hcard ▸ hSarea, hcard ▸ hTarea,
    mixed_twoCopy_card_lt_source hc, hb.2.2.2.2.2, hGsk, hQsk, hNW, hDW, hnorm,
    by simpa only [mul_comm] using hprod, hsign⟩

end SkewRibbonRecognition
