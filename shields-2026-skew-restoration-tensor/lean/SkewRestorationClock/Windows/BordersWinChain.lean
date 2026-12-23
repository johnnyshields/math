/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinChain.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinEnds

/-!
# The chain hypothesis from the products of the borders

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the
extreme windows of the composition.  This is also the intrinsic product of each matched child by
function equality.  Starting with the forward parent input, division of the first border product by
that input fixes the opposite input of the first child."

`Setting.ChainSource` records the series `P` (the source product) with integral coefficients, the
equality of the products of the boards of the source borders with `P` modulo `f` below `p`, and of
the products of the boards of the children of the mate.  `Setting.chainHypC_of_source` derives
`ChainHypC` from it, the matching, `p ≤ s` and the length `p` of the last gap: below `p`, the
product `fwd (j) * turn (j + 1)` is the product `G(Z_j)` of the board of the border `j` of the mate
(`border_ends_idx`), which agrees with that of the matched source border modulo `f`
(`matched_G_small_sel`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  Finset PowerSeries

theorem fsmall_add {f : Lambda} (hf : Prime f) {x y : LambdaField} (hx : FSmall f x)
    (hy : FSmall f y) : FSmall f (x + y) := by
  have := FSmall.sub hf hx (FSmall.sub hf (FSmall.zero hf) hy)
  simpa using this

/-- **Every border of the second mate has a matched border of the first**, with explicit boards. -/
theorem mates_G_small_sel {f : Lambda} {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s)
    (D₁ D₂ : MateData f s) (hrel : Multiset.Rel (Border.Related f) D₁.borders D₂.borders) {j : ℕ}
    (hj : j ≤ D₂.r) :
    ∃ i ≤ D₁.r, ∃ m : ℕ, D₁.e i - D₁.a i = m ∧ D₂.e j - D₂.a j = m ∧
      ∃ (L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
        (C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁ ∧
        IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂ ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₁ ↔
          D₁.a i + x ∈ window D₁.Qc (D₁.a i) (D₁.e i + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₁ ↔
          D₁.a i + x ∈ window D₁.Qr (D₁.a i) (D₁.e i + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C₂ ↔
          D₂.a j + x ∈ window D₂.Qc (D₂.a j) (D₂.e j + 1)) ∧
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I₂ ↔
          D₂.a j + x ∈ window D₂.Qr (D₂.a j) (D₂.e j + 1)) ∧
        ∀ d, d < m → s < m - d →
          FSmall f (coeff d (gOf m jtSeries L₁) - coeff d (gOf m jtSeries L₂)) := by
  have hmem : D₂.border j ∈ D₂.borders :=
    Multiset.mem_map.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
  obtain ⟨t, ht, hr⟩ := rel_right_exists hrel hmem
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
  have hi' : i ≤ D₁.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have htop : D₁.top i = D₂.top j := hr.1
  have hm : D₁.e i - D₁.a i = D₂.e j - D₂.a j := by
    rw [← D₁.top_coe hi', ← D₂.top_coe hj, htop]
  obtain ⟨L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
    matched_G_small_sel hf hfs D₁ D₂ hi' hj hr rfl hm.symm
  exact ⟨i, hi', _, rfl, hm.symm, L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3, h4, h5, h6, h7⟩

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The source product and the intrinsic products of the children.** -/
def ChainSource : Prop :=
  ∃ P : PowerSeries LambdaField, (∀ n, FLoc f (coeff n P)) ∧
    (∀ i ≤ S.O₁.r, ∀ {m : ℕ}, S.O₁.mate.e i - S.O₁.mate.a i = m → p + s ≤ m →
      ∀ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (C I : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) L C I →
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔
          S.O₁.mate.a i + x ∈ window S.O₁.mate.Qc (S.O₁.mate.a i) (S.O₁.mate.e i + 1)) →
        (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔
          S.O₁.mate.a i + x ∈ window S.O₁.mate.Qr (S.O₁.mate.a i) (S.O₁.mate.e i + 1)) →
        ∀ n < p, FSmall f (coeff n (gOf m jtSeries L) - coeff n P)) ∧
    (∀ k < S.O₂.r, ∀ (L : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (C I : Finset (Fin (s + 1))), IsChildBoard S.O₂.mate k L C I →
        ∀ n < p, FSmall f (coeff n (gOf s jtSeries L) - coeff n P))

theorem grid_gap {x y : ℕ} (hx : (p : ℤ) ∣ (x : ℤ)) (hy : (p : ℤ) ∣ (y : ℤ)) (hxy : x < y) :
    x + p ≤ y := by
  have h := Int.le_of_dvd (by omega) (dvd_sub hy hx)
  omega

/-- The border `j` of the mate has length at least `p + s`. -/
theorem border_gap (hmatch : S.MatchingC) (hlast : p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1))
    {j : ℕ} (hj : j ≤ S.O₂.r) : p + s ≤ S.O₂.e j - S.O₂.a j := by
  rcases lt_or_eq_of_le hj with hlt | rfl
  · have h1 := S.O₂.e_eq j hlt
    have h2 := S.O₂.flags.a_lt (show j < j + 1 by omega) (by omega : j + 1 ≤ S.O₂.r)
    have h3 := grid_gap (p := p) (hmatch.2.2 j hj) (hmatch.2.2 (j + 1) (by omega)) h2
    omega
  · have hr := S.O₂.r_pos
    have h2 : S.O₂.r - 1 + 1 = S.O₂.r := by omega
    have h1 : S.O₂.e (S.O₂.r - 1) = S.O₂.a S.O₂.r + s := by
      have := S.O₂.e_eq (S.O₂.r - 1) (by omega)
      rwa [h2] at this
    have h3 : S.O₂.e S.O₂.r = Prof.span P₂ := S.O₂.flags.e_last
    have h4 : S.O₂.e (S.O₂.r - 1) < S.O₂.e S.O₂.r :=
      S.O₂.flags.e_lt (show S.O₂.r - 1 < S.O₂.r by omega) le_rfl
    omega

theorem exists_childBoard {k : ℕ} (hk : k < S.O₂.r) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard S.O₂.mate k LY CY IY := by
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₂.mate S.hs hk S.hd
    (S.O₂.mate_occ_eq hk)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- **The product of the end inputs of the border `j` of the mate is `G` of its board**, below `p`. -/
theorem prod_agree_border (hmatch : S.MatchingC) (hps : p ≤ s)
    (hlast : p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1)) {j : ℕ} (hj : j ≤ S.O₂.r) {m : ℕ}
    (hm : S.O₂.mate.e j - S.O₂.mate.a j = m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hC : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔
      S.O₂.mate.a j + x ∈ window S.O₂.mate.Qc (S.O₂.mate.a j) (S.O₂.mate.e j + 1))
    (hI : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔
      S.O₂.mate.a j + x ∈ window S.O₂.mate.Qr (S.O₂.mate.a j) (S.O₂.mate.e j + 1)) :
    AgreeBelow p (S.fwd j * S.turn (j + 1)) (gOf m jtSeries L) := by
  have hgap := S.border_gap hmatch hlast hj
  have hB : p ≤ min (m - s) (s + 1) := by
    have : S.O₂.e j - S.O₂.a j = m := hm
    omega
  obtain ⟨hF0, hFk, hTr, hTk⟩ := border_ends_idx S.O₂ S.hs S.hd (fun k hk => S.O₂.mate_occ_eq hk)
    hj hm hZ hC hI
  have hF : AgreeBelow p (S.fwd j) (unitU m L jtSeries) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · intro n hn
      rw [S.coeff_fwd_parent hn]
      exact hF0 rfl n (lt_of_lt_of_le hn hB)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨LY, CY, IY, hY, hag⟩ := hFk k rfl
      intro n hn
      rw [S.coeff_fwd_board (by omega) hn hY]
      exact hag n (lt_of_lt_of_le hn hB)
  have hT : AgreeBelow p (S.turn (j + 1)) (unitU m (antiT L) jtSeries) := by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · obtain ⟨LY, CY, IY, hY, hag⟩ := hTk hlt
      intro n hn
      rw [S.coeff_turn_board hlt hn hY]
      exact hag n (lt_of_lt_of_le hn hB)
    · intro n hn
      rw [S.coeff_turn_parent hn, Domino.unitU_rotate P₂]
      exact hTr rfl n (lt_of_lt_of_le hn hB)
  exact agreeBelow_G_of_factors hF hT

/-- **`ChainHypC`** from the source product, the matching, `p ≤ s` and the last gap. -/
theorem chainHypC_of_source (hmatch : S.MatchingC) (hps : p ≤ s)
    (hlast : p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1)) (hsrc : S.ChainSource) : S.ChainHypC := by
  obtain ⟨P, hPl, hsrcP, hchild⟩ := hsrc
  refine ⟨P, hPl, fun i hi1 hir n hn => ?_, fun i hi1 hir n hn => ?_⟩
  · obtain ⟨i', hi', m, hm₁, hm₂, L₁, L₂, C₁, I₁, C₂, I₂, h1, h2, h3, h4, h5, h6, h7⟩ :=
      mates_G_small_sel S.hf S.hfs S.O₁.mate S.O₂.mate hmatch.2.1 (j := i - 1)
        (show i - 1 ≤ S.O₂.r by omega)
    have hgap := S.border_gap hmatch hlast (show i - 1 ≤ S.O₂.r by omega)
    have hprod := S.prod_agree_border hmatch hps hlast (show i - 1 ≤ S.O₂.r by omega) hm₂ h2 h5 h6
    have hi'' : i - 1 + 1 = i := by omega
    rw [hi''] at hprod
    have hE : coeff n (S.fwd (i - 1) * S.turn i) = coeff n (gOf m jtSeries L₂) := hprod n hn
    have hmm : S.O₂.e (i - 1) - S.O₂.a (i - 1) = m := hm₂
    have hd : s < m - n := by omega
    have e1 := h7 n (by omega) hd
    have e2 := hsrcP i' hi' hm₁ (by omega) L₁ C₁ I₁ h1 h3 h4 n hn
    rw [map_sub, hE]
    have : coeff n (gOf m jtSeries L₂) - coeff n P =
        -(coeff n (gOf m jtSeries L₁) - coeff n (gOf m jtSeries L₂)) +
          (coeff n (gOf m jtSeries L₁) - coeff n P) := by ring
    rw [this]
    exact fsmall_add S.hf (by simpa using FSmall.sub S.hf (FSmall.zero S.hf) e1) e2
  · obtain ⟨LY, CY, IY, hY⟩ := S.exists_childBoard (k := i - 1) (by omega)
    have hF : AgreeBelow p (S.fwd i) (unitU s LY jtSeries) := by
      intro m hm
      have := S.coeff_fwd_board (k := i - 1) (by omega) hm hY
      rwa [show i - 1 + 1 = i by omega] at this
    have hT : AgreeBelow p (S.turn i) (unitU s (antiT LY) jtSeries) := by
      intro m hm
      have := S.coeff_turn_board (k := i - 1) (by omega) hm hY
      rwa [show i - 1 + 1 = i by omega] at this
    have hE : coeff n (S.fwd i * S.turn i) = coeff n (gOf s jtSeries LY) :=
      (agreeBelow_G_of_factors hF hT) n hn
    rw [map_sub, hE]
    exact hchild (i - 1) (by omega) LY CY IY hY n hn

end Setting

end SkewRestorationClock.Windows
