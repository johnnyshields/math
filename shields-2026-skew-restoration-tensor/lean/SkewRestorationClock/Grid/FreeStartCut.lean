/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeStartCut.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.ChartLayout
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The cuts at the free heads from the positive components of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads on a grid» (`lem:cell-blocks`, "Free
heads have their two actual cuts") and «Calibration on the pitch grid».

A head that no large positive component covers has its two cuts `i p` and `i p + w + 1` in the
proper board of the mate (`freeHeadCuts_of_posComp`): the weak height of the flags vanishes at both
positions (`isCut_of_hAt`), because a positive component with `A < d ≤ B` containing the position is
either of span at least `p`, hence grid aligned and covering the head (`hgrid`), or of span below `p`
and not containing a grid point (`hSmall`).  `hgrid` is the first clause of `lem:windows` for each
large component; `hSmall` is a reading checked at ten held boards (`census/census_free_hat.py`), not
a statement of the paper.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip PowerSeries

variable {n : ℕ}

/-- **A position that no positive component contains in its interior is a cut.** -/
theorem isCut_of_no_component (P : Profile n) {d : ℕ} (hd1 : 1 ≤ d) (hdS : d ≤ Prof.span P)
    (hno : ∀ A B, IsPosComp (profRows P, profCols P) A B → A < d → d ≤ B → False) :
    IsCut (Prof.properPaddedInverse P) d := by
  by_cases h0 : hAt (profRows P, profCols P) d = 0
  · exact isCut_of_hAt P h0
  · obtain ⟨A, B, hc, hA, hB⟩ := exists_posComp_of_noCut P (a := d - 1) (b := d) (by omega) hdS
      (fun d' h1 h2 => by
        have : d' = d := by omega
        subst this; exact h0)
    exact (hno A B hc (by omega) hB).elim

/-- **The two cuts of a free head.** -/
theorem freeHeadCuts_of_posComp (P : Profile n) {p w M : ℕ} (hp : 0 < p) (hwp : w < p)
    (hsp : Prof.span P = M * p + w)
    (hgrid : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A →
      ∃ a l, A = a * p ∧ B = (a + l) * p + w)
    (hSmall : ∀ A B, IsPosComp (profRows P, profCols P) A B → B - A < p → ∀ i,
      ¬ (A < i * p ∧ i * p ≤ B) ∧ ¬ (A < i * p + w + 1 ∧ i * p + w + 1 ≤ B)) :
    FreeHeadCuts (Prof.properPaddedInverse P) p w M
      (fun i => ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l) := by
  intro i hi hfree
  have hip : i * p ≤ M * p := Nat.mul_le_mul_right p hi
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.zero_mul]; exact fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)
    · refine isCut_of_no_component P (by nlinarith) (by omega) ?_
      intro A B hc hAd hdB
      by_cases hpb : p ≤ B - A
      · obtain ⟨a, l, hA, hB⟩ := hgrid A B hc hpb
        refine hfree ⟨a, l, ⟨A, B, hc, hpb, hA, hB⟩, ?_, ?_⟩
        · by_contra hlt
          push_neg at hlt
          have : i * p ≤ a * p := Nat.mul_le_mul_right p hlt.le
          omega
        · by_contra hlt
          push_neg at hlt
          have : (a + l + 1) * p ≤ i * p := Nat.mul_le_mul_right p hlt
          nlinarith
      · exact (hSmall A B hc (by omega) i).1 ⟨hAd, hdB⟩
  · by_cases htop : i * p + (w + 1) = Prof.span P + 1
    · rw [htop]; exact Cell.isCut_top _
    · refine isCut_of_no_component P (by omega) (by omega) ?_
      intro A B hc hAd hdB
      by_cases hpb : p ≤ B - A
      · obtain ⟨a, l, hA, hB⟩ := hgrid A B hc hpb
        refine hfree ⟨a, l, ⟨A, B, hc, hpb, hA, hB⟩, ?_, ?_⟩
        · by_contra hlt
          push_neg at hlt
          have : (i + 1) * p ≤ a * p := Nat.mul_le_mul_right p hlt
          nlinarith
        · by_contra hlt
          push_neg at hlt
          have : (a + l + 1) * p ≤ i * p := Nat.mul_le_mul_right p hlt
          nlinarith
      · have := (hSmall A B hc (by omega) i).2
        exact this ⟨by omega, by omega⟩

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **`lem_calibration_of_chart_source` with `hfree` derived from the positive components.** -/
theorem lem_calibration_of_chart_source' {t : ℕ} {ω : MarkedInner} (S : Setting p w s f P₁ P₂)
    (hps : p ≤ s) (hwp : w < p) (hst : s = t * p + w)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1))
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ω.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ω.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    (hextp : ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ω.compose T)))
    (hextm : ExtendsThrough p w (LargeComp P₂.rotate p w) (ratioM P₂ (ω.compose T)))
    {M : ℕ} (hM : Prof.span P₂ = M * p + w)
    (hgrid : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      ∃ a l, A = a * p ∧ B = (a + l) * p + w)
    (hSmall : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → B - A < p → ∀ i,
      ¬ (A < i * p ∧ i * p ≤ B) ∧ ¬ (A < i * p + w + 1 ∧ i * p + w + 1 ≤ B))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ω.compose T)) =
      coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, LargeComp P₂ p w a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ω.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ω.compose T)) := by
  have hp0 : 0 < p := by omega
  have hMdiv : M = Prof.span P₂ / p := by
    rw [hM, Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hwp, zero_add]
  exact lem_calibration_of_chart_source S hps hwp hst h1 hω hper hf2 hR hT hAF hspR hspT hspF
    hRrow hTN hFN hnT hnF hcellsF hocc₁ hocc₂ hkY hextp hextm hMdiv
    (freeHeadCuts_of_posComp P₂ hp0 hwp hM hgrid hSmall) hlT sT hlowT

end SkewRestorationClock.Grid
