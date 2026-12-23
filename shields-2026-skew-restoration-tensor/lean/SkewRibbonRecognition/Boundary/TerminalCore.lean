-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TerminalCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TerminalCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TerminalCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.LiteralTerminal
import SkewRibbonRecognition.Boundary.LongWindow
import SkewRibbonRecognition.Boundary.HighHead
import SkewRibbonRecognition.Children.TerminalChildren
import SkewRibbonRecognition.BoundaryApp.EndpointMixed
import SkewRibbonRecognition.Boundary.CrossedMixed

/-!
# The signed terminal comparison at a terminal `G`-pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The signed terminal comparison"
(`app:boundary`, `ge:terminal-signed`), in the direct ordinary (a) terminal orientation of
`ph:active-dichotomy`: a terminal `G`-pair `G*_{j+ε} = c G_j` with `j ≥ r` and `ε = v - s - t ≥ 0`
on a positive type-(a) finer `J = μ.E`.

* `periodic_singleton`: a `g`-periodic word cannot carry a single comparison error with a second
  representative in the window.
* `carried_mixed_rows`, `carried_mixed_cols`: carried type-(d) children have equal `g`-periodic row
  words, carried type-(c) children equal `g`-periodic column words.
* `carried_mixed_excluded`: a carried mixed lower root is impossible (the singleton repeats at
  `s - g` or `t + g` when `g ≤ L`, and in the shared window when `g > L`).
* `CrossedMixedRoot`, `crossedMixedRoot`: the crossed mixed lower root of the paper's proof gives
  literal or rotational mates (`crossed_mixed_low` at `g ≤ L`, `crossed_mixed_high` at `g > L`).
* `terminal_core`: `J` is a translate of `J*`, or `J` has an actual proper legal chart whose period
  properly divides `r`, or `s = v` and `t = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### Periodic words and one error -/

/-- **A periodic word has no single error.** -/
theorem periodic_singleton {U : ℕ → ℤ} {g u V e : ℕ} {c : ℤ} (hg : 0 < g)
    (hper : ∀ x, x + g ≤ V + u → U (x + g) = U x)
    (hc : ∀ x ≤ V, U (x + u) - U x = if x = e then c else 0) (hc0 : c ≠ 0) (he : e ≤ V)
    (hrep : g ≤ e ∨ e + g ≤ V) : False := by
  rcases hrep with h | h
  · have e1 := hc e he
    have e2 := hc (e - g) (by omega)
    rw [if_pos rfl] at e1
    rw [if_neg (by omega)] at e2
    have p1 := hper (e - g) (by omega)
    have p2 := hper (e - g + u) (by omega)
    rw [show e - g + g = e by omega] at p1
    rw [show e - g + u + g = e + u by omega] at p2
    rw [p1, p2] at e1
    exact hc0 (by rw [← e1, e2])
  · have e1 := hc e he
    have e2 := hc (e + g) h
    rw [if_pos rfl] at e1
    rw [if_neg (by omega)] at e2
    have p1 := hper e (by omega)
    have p2 := hper (e + u) (by omega)
    rw [show e + g + u = e + u + g by omega, p2, p1] at e2
    exact hc0 (by rw [← e1, e2])

/-- Two words agreeing below `g` and `g`-periodic on `[0, H]` agree on `[0, H]`. -/
theorem eq_of_periodic {U U' : ℕ → ℤ} {g H : ℕ} (hg : 0 < g)
    (h1 : ∀ x, x + g ≤ H → U (x + g) = U x) (h2 : ∀ x, x + g ≤ H → U' (x + g) = U' x)
    (h0 : ∀ x < g, U' x = U x) : ∀ x ≤ H, U' x = U x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.lt_or_ge x g with hxg | hxg
    · exact h0 x hxg
    · have e1 := h1 (x - g) (by omega)
      have e2 := h2 (x - g) (by omega)
      rw [show x - g + g = x by omega] at e1 e2
      rw [e1, e2]; exact ih (x - g) (by omega) (by omega)

/-- The closed words of two charts through one inner agree on the first period. -/
theorem first_agree {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hgS : K.period.toNat ≤ span S) (hgT : K.period.toNat ≤ span T) :
    ∀ x < K.period.toNat, closedX T x = closedX S x ∧ closedY T x = closedY S x := by
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedX_zero, closedY_zero]
  · obtain ⟨a1, a2⟩ := chart_first_closed hχ hS hgS hx0 hx
    obtain ⟨a3, a4⟩ := chart_first_closed hχ' hT hgT hx0 hx
    exact ⟨a3.trans a1.symm, a4.trans a2.symm⟩

/-- **Carried type-(d) children have one periodic row word.** -/
theorem carried_mixed_rows {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hcd : K.case = .d) (hST : span S = span T) :
    K.period.toNat ≤ span S ∧ (∀ x, x + K.period.toNat ≤ span S →
      closedX S (x + K.period.toNat) = closedX S x) ∧ ∀ x ≤ span S, closedX T x = closedX S x := by
  obtain ⟨hN, hper⟩ := closedX_periodic_d hχ hcd hS
  obtain ⟨hN', hper'⟩ := closedX_periodic_d hχ' hcd hT
  have hm := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hgS : K.period.toNat ≤ span S := by rw [hN]; nlinarith
  have hg0 : 0 < K.period.toNat := by
    have hω : K.IsLegal := hχ.2.2.2
    have := hω.period_pos; have := hω.period_toNat_cast; omega
  refine ⟨hgS, hper, eq_of_periodic hg0 hper (fun x hx => hper' x (by rw [← hST]; exact hx))
    (fun x hx => (first_agree hχ hS hχ' hT hgS (by rw [← hST]; exact hgS) x hx).1)⟩

/-- **Carried type-(c) children have one periodic column word.** -/
theorem carried_mixed_cols {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hcc : K.case = .c) (hST : span S = span T) (hSc : IsConnectedSkew S)
    (hTc : IsConnectedSkew T) :
    K.period.toNat ≤ span S ∧ (∀ x, x + K.period.toNat ≤ span S →
      closedY S (x + K.period.toNat) = closedY S x) ∧ ∀ x ≤ span S, closedY T x = closedY S x := by
  obtain ⟨hN, hper⟩ := closedY_periodic_c hχ hcc hS hSc
  obtain ⟨hN', hper'⟩ := closedY_periodic_c hχ' hcc hT hTc
  have hm := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hgS : K.period.toNat ≤ span S := by rw [hN]; nlinarith
  have hg0 : 0 < K.period.toNat := by
    have hω : K.IsLegal := hχ.2.2.2
    have := hω.period_pos; have := hω.period_toNat_cast; omega
  refine ⟨hgS, hper, eq_of_periodic hg0 hper (fun x hx => hper' x (by rw [← hST]; exact hx))
    (fun x hx => (first_agree hχ hS hχ' hT hgS (by rw [← hST]; exact hgS) x hx).2)⟩

/-- **`ge:terminal-signed`, carried mixed lower roots.**  Carried mixed children of span
`H = m g + a`, `m ≥ 3`, satisfying the two signed comparisons, the first in either order, with
`L ≤ p`, `p + q ≤ V`, `L ≤ ℓ ≤ V`, `R ≤ j ≤ H`, do not exist: a type-(d) row singleton repeats at
`p - g`, a type-(c) column singleton at `q + g` when `g ≤ L`, and both repeat in the shared window
when `g > L`. -/
theorem carried_mixed_excluded {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hmix : K.case.IsMixed) (hST : span S = span T) (hSc : IsConnectedSkew S)
    (hTc : IsConnectedSkew T) (hm3 : 3 ≤ span A)
    {R V L D p q ℓ j : ℕ} (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hL0 : 0 < L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V) (hRj : R ≤ j)
    (hjH : j ≤ span S) {e₁ e₂ : ℕ} (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p))
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = e₁ then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0) : False := by
  set g := K.period.toNat with hgdef
  have hg0 : 0 < g := by
    have hω : K.IsLegal := hχ.2.2.2
    have := hω.period_pos; have := hω.period_toNat_cast; omega
  have hHV : span S = V + D := by omega
  rcases hmix with hcc | hcd
  · -- type (c): the column word
    have hN := (closedY_periodic_c hχ hcc hS hSc).1
    obtain ⟨-, hper, heqY⟩ := carried_mixed_cols hχ hS hχ' hT hcc hST hSc hTc
    have h3g : 3 * g ≤ span S := by rw [hN]; nlinarith
    rcases le_or_gt g L with hgL | hgL
    · refine periodic_singleton (U := closedY S) (u := D) (V := V) (e := e₂) (c := -1) hg0
        (fun x hx => hper x (by omega)) (fun x hx => ?_) (by norm_num)
        (by rcases hW₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
        (by rcases hW₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> [right; left] <;> omega)
      have h := (hW x hx).2
      rw [heqY _ (by omega)] at h
      rw [h]; split_ifs <;> norm_num
    · refine periodic_singleton (U := closedY S) (u := L) (V := span S - L) (e := j - L) (c := -1)
        hg0 (fun x hx => hper x (by omega)) (fun y hy => ?_) (by norm_num) (by omega) (by omega)
      have h := (hG (y + L) (by omega) (by omega)).2
      rw [show y + L - L = y by omega, heqY _ (by omega)] at h
      by_cases hy' : y = j - L
      · rw [if_pos hy', if_pos (by omega)] at *; linarith
      · rw [if_neg hy', if_neg (by omega)] at *; linarith
  · -- type (d): the row word
    have hN := (closedX_periodic_d hχ hcd hS).1
    obtain ⟨-, hper, heqX⟩ := carried_mixed_rows hχ hS hχ' hT hcd hST
    have h3g : 3 * g ≤ span S := by rw [hN]; nlinarith
    rcases le_or_gt g L with hgL | hgL
    · refine periodic_singleton (U := closedX S) (u := D) (V := V) (e := e₁) (c := 1) hg0
        (fun x hx => hper x (by omega)) (fun x hx => ?_) (by norm_num)
        (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
        (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [left; right] <;> omega)
      have h := (hW x hx).1
      rw [heqX _ (by omega)] at h
      exact h
    · refine periodic_singleton (U := closedX S) (u := L) (V := span S - L) (e := ℓ - L) (c := 1)
        hg0 (fun x hx => hper x (by omega)) (fun y hy => ?_) (by norm_num) (by omega) (by omega)
      have h := (hG (y + L) (by omega) (by omega)).1
      rw [show y + L - L = y by omega, heqX _ (by omega)] at h
      by_cases hy' : y = ℓ - L
      · rw [if_pos hy', if_pos (by omega)] at *; linarith
      · rw [if_neg hy', if_neg (by omega)] at *; linarith

/-! ### Crossed mixed lower roots -/

/-- **`ge:terminal-signed`, crossed mixed lower roots** (the paragraph "For a crossed pair normalize
`S` to type (d)").  Mixed children `S = A ∘_K K`, `T = B ∘_{K*} K*` of span `H`, with equal outer
functions and `m = N_A ≥ 3`, satisfying both signed comparisons in their normal order with the
parameters of `ge:eq:signed-parameters`, `0 < L ≤ p`, and the head identity
`ℓ + j + (V - p - q) = H + L`, are literal or rotational mates. -/
def CrossedMixedRoot : Prop :=
  ∀ (K : MarkedInner) (A B S T : Diagram) (R V L D p q ℓ j : ℕ),
    (Chart.mk A K).IsProperLegal → (Chart.mk A K).IsChartOf S →
    (Chart.mk B K.rotate).IsProperLegal → (Chart.mk B K.rotate).IsChartOf T →
    K.case.IsMixed → cellSchur A = cellSchur B → span S = span T → 3 ≤ span A →
    span S + L = R + V → D = R - L → 0 < D → 0 < L → L ≤ p → p + q ≤ V → L ≤ ℓ → ℓ ≤ V →
    R ≤ j → j ≤ span S → ℓ + j + (V - p - q) = span S + L →
    (∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = p then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = q then 1 else 0)) →
    (∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0) →
    (∃ u, T = SkewGluing.translate u S) ∨ ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)


/-- A chart's parent is connected. -/
theorem conn_of_chart {K : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A K).IsProperLegal)
    (hF : (Chart.mk A K).IsChartOf F) : IsConnectedSkew F := by
  obtain ⟨v, hv⟩ := hF
  rw [hv]; exact isConnectedSkew_translate v (hχ.2.2.2.isConnectedSkew_compose hχ.1)

/-- **`CrossedMixedRoot`.**  At `g ≤ L`, `crossed_mixed_low` gives `T = S*`; at `g > L`,
`crossed_mixed_high` makes the outer a line, whose mate is literal or rotational. -/
theorem crossedMixedRoot : CrossedMixedRoot := by
  intro K A B S T R V L D p q ℓ j hχ hS hχ' hT hmix hAB hST hm3 hRV hD hDpos hL0 hLp hpq hLℓ hℓV
    hRj hjH hbal hW hG
  have hSc := conn_of_chart hχ hS
  have hTc := conn_of_chart hχ' hT
  rcases le_or_gt K.period.toNat L with hgL | hLg
  · exact Or.inr (crossed_mixed_low hχ hS hχ' hT hmix hST hSc hTc hRV hD hDpos hgL hLp hpq hLℓ hℓV
      hRj hjH hbal hW hG)
  · exact mates_of_line hχ hS (Or.inr ⟨hχ', hT⟩) hAB
      (Or.inl (crossed_mixed_high hχ hS hχ' hT hmix hST hSc hTc hL0 hLg hG))

/-! ### The direct terminal orientation -/

/-- **`ge:terminal-signed`, the direct ordinary (a) terminal orientation.**  Let `μ` be a positive
legal type-(a) mark with phases `s`, `t` and `J = μ.E` of span `N = r + v`, and let a terminal
`G`-pair `G*_{j + ε} = c G_j` hold between the cofaces of `J` and `J*`, with `j ≥ r` and
`ε = v - s - t ≥ 0`.  If `Jlower` holds below `n > |J|`, then `J` is a translate of `J*`, or `J` has
an actual proper legal chart whose period properly divides `r`, or `s = v` and `t = 0` (the
endpoint of `ge:endpoint-splice`). -/
theorem terminal_core {μ : MarkedInner} (hl : μ.IsLegalNonempty)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t) (jk : Fin (cellProfile μ.E).1)
    {J₂ : Diagram} (hJ₂ : J₂ = μ.rotate.E) (jk' : Fin (cellProfile J₂).1) {c : ℚ}
    (heq : cofaceG (cellProfile J₂).2 jk' = (c : FractionRing Lambda) *
      cofaceG (cellProfile μ.E).2 jk)
    (hjr : μ.period ≤ properCols (cellProfile μ.E).2 jk)
    (hε : properCols (cellProfile J₂).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t))
    (hε0 : 0 ≤ (μ.width : ℤ) - s - t) {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n)
    (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  subst hJ₂
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hsN : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htN : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  obtain ⟨h, S, T, hc, hst, hSa, hTa, hjh, hkh, hhN⟩ :=
    terminal_children hJ jk jk' (J := μ.E) heq
  set jZ := properCols (cellProfile μ.E).2 jk with hjZ
  set j := jZ.toNat with hjdef
  set L := N - h with hLdef
  set ℓ := N - (properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat with hℓdef
  have hjj : (j : ℤ) = jZ := Int.toNat_of_nonneg (by omega)
  have hkk : ((properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat : ℤ) =
      jZ + ((v : ℤ) - s - t) := by
    rw [Int.toNat_of_nonneg (by change 0 ≤ properCols (cellProfile μ.rotate.E).2 jk'; omega)]
    exact hε
  change properCols (cellProfile μ.rotate.E).2 jk' ≤ (h : ℤ) at hkh
  have hkh' : ((properCols (cellProfile (SkewGluing.rotate μ.E)).2 jk').toNat : ℤ) ≤ h := by
    rw [Int.toNat_of_nonneg (by change 0 ≤ properCols (cellProfile μ.rotate.E).2 jk'; omega)]
    exact hkh
  have hjr' : r ≤ j := by omega
  have hjh' : j ≤ h := by omega
  have hrh : r ≤ h := by omega
  have hLv : L ≤ v := by omega
  have hℓv : ℓ ≤ v := by omega
  have hLℓ : L ≤ ℓ := by omega
  have hjN : j < N := by omega
  obtain ⟨hL1, hH1⟩ := signedCuts_heights hJ hc hjN hjh' hLℓ (by omega)
  have hLs : L ≤ s.toNat := terminal_L_le hl hca hph hL1 hLv hH1
  have hbal : ℓ + j + (v - s.toNat - t.toNat) = h + L := by omega
  -- the two comparisons, in their normal order
  have two := ord_two_copy hl hca hph
  have hW : ∀ x ≤ v, closedX T (x + (r - L)) - closedX S x = (if x = s.toNat then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = t.toNat then 1 else 0) :=
    fun x hx => hc.signed_W (r := r) (v := v) (by omega) (by omega) hvr hℓv hjr'
      (fun y hy => (two y hy).1) (fun y hy => (two y hy).2) hx
  have hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 :=
    fun x h1 h2 => hc.signed_G h1 h2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  -- the rotated children
  have rotExit : (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) →
      ∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E :=
    fun hrot => rotated_children hJ hc (by omega) (by omega) (by omega) hrot
  -- the literal children
  have litExit : (∃ u, T = SkewGluing.translate u S) →
      (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
        (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
          χ.period < μ.period) ∨ (s.toNat = μ.width ∧ t.toNat = 0) :=
    fun hlit => literal_terminal hl hca hph hc hlit hL1 hLs (by omega) hLℓ hH1
  by_cases hrm : RotationMates S T
  · rcases hrm with hlit | hrot
    · exact litExit hlit
    · exact Or.inl (rotExit hrot)
  -- lower FULL on `S`
  have hSn : S.card < n := lt_trans hSa hn
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJn hc.connS hSn).2.2 T ⟨hc.connT, hst.symm⟩ hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  have hχS' : (Chart.mk χ.D χ.ω).IsChartOf S := hχS
  have hχp' : (Chart.mk χ.D χ.ω).IsProperLegal := hχp
  have hTch : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ((Chart.mk A' χ.ω.rotate).IsProperLegal ∧ (Chart.mk A' χ.ω.rotate).IsChartOf T) := by
    rcases hF' with rfl | rfl
    · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
    · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [Chart.card_rotate]; exact hχp.2.2.1
  have hAB : cellSchur χ.D = cellSchur A' := hQ.symm
  -- a line outer
  have hline : ¬ (LineOuter χ.D ∨ LineOuter A') := fun hl' =>
    hrm (mates_of_line hχp' hχS' hTch hAB hl')
  have hm2 := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hm3 : 3 ≤ span χ.D := by
    by_contra h3
    exact hline (Or.inl (line_of_span_two hχp.1 (by omega)))
  have hSspan : span S = h := hc.spanS
  -- mixed lower roots
  by_cases hmix : χ.ω.case.IsMixed
  · exfalso
    rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
    · exact carried_mixed_excluded hχp' hχS' hχ' hT hmix hST hc.connS hc.connT hm3
        (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
        (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (Or.inl ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    · exact hrm (crossedMixedRoot χ.ω χ.D A' S T r v L (r - L) s.toNat t.toNat ℓ j hχp' hχS' hχ' hT hmix hAB
        hST hm3 (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (by omega) hW (fun x h1 h2 => hG x h1 (by omega)))
  -- ordinary and EMPTY lower roots: the long window
  rcases lt_or_ge L χ.ω.period.toNat with hLg | hgL
  · exfalso
    exact hrm (long_window hχp' hχS' hmix hTch hAB hST (by omega) hLg ⟨hLℓ, by omega⟩
      (fun x h1 h2 => (hG x h1 (by omega)).1))
  rcases terminal_root hJ (r := r) (V := v) (D := r - L) (p := s.toNat) (q := t.toNat)
      (e₁ := s.toNat) (e₂ := t.toNat) (α := ℓ) (β := j) hc (by omega) (by omega) (by omega)
      hLs (by omega) hLℓ hℓv hjr' hjh' (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW hG hχp' hχS'
      hTch hmix hgL with hrot | hlit | ⟨M, AJ, h1, h2, h3, h4, -, -⟩ | hend | ⟨hℓL, hjH, hgLd, hrow, -⟩
  · exact Or.inl hrot
  · exact litExit hlit
  · refine Or.inr (Or.inl ⟨Chart.mk AJ M, h1, h2, ?_, ?_⟩)
    · change M.period ∣ μ.period; rw [← hrZ]; exact h3
    · change M.period < μ.period; rw [← hrZ]; exact h4
  · exact Or.inr (Or.inr hend.2)
  -- the gcd-one shared cap test: the true missing row `X_J(s) = 0`
  exfalso
  have hsJ : closedX μ.E s.toNat = 0 := by
    rw [closedX_interior (by omega) (by omega)]; exact hw.capB
  have hXS := hc.cutXS s.toNat (by omega)
  rw [hsJ] at hXS
  set g := χ.ω.period.toNat with hgdef
  have hgs : s.toNat % g = 0 := by
    by_contra hne
    have := ((hrow rfl s.toNat (by omega)).1 hne).1
    omega
  have hsL : L < s.toNat := by
    rcases Nat.lt_or_ge L s.toNat with h' | h'
    · exact h'
    · exact absurd (show g ∣ L by rw [show L = s.toNat by omega]; exact Nat.dvd_of_mod_eq_zero hgs)
        hgLd
  have e := (hG s.toNat (by omega) (by omega)).1
  rw [hXS, if_neg (by omega)] at e
  have hmod : (s.toNat - L) % g ≠ 0 := by
    intro h0
    apply hgLd
    have h1 := Nat.dvd_of_mod_eq_zero hgs
    have h2 := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_sub h1 h2
    rwa [show s.toNat - (s.toNat - L) = L by omega] at this
  have := ((hrow rfl (s.toNat - L) (by omega)).1 hmod).2
  omega

/-- A chart of `J*` with a period properly dividing `r` rotates to one of `J`. -/
theorem chart_of_rotate_chart {E : Diagram} {r : ℤ} {χ : Chart} (hχ : χ.IsProperLegal)
    (hof : χ.IsChartOf (SkewGluing.rotate E)) (h1 : χ.period ∣ r) (h2 : χ.period < r) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf E ∧ χ'.period ∣ r ∧ χ'.period < r := by
  obtain ⟨u, hu⟩ := hof
  refine ⟨χ.rotate, hχ.rotate, ⟨-u, ?_⟩, h1, h2⟩
  rw [Chart.parent_rotate hχ, ← rotate_translate_eq, ← hu, SkewGluing.rotate_rotate]

/-- **`ge:terminal-signed` at a terminal `G`-pair of either sign.**  Both inputs `j`, `j + ε` at
least `r`; for `ε < 0` the two own fields are swapped (the pair is read on `J*`, whose rotation is
`J`, at the contacts `(v - t, v - s)`). -/
theorem terminal_core_any {μ : MarkedInner} (hl : μ.IsLegalNonempty)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t) (jk : Fin (cellProfile μ.E).1)
    (jk' : Fin (cellProfile μ.rotate.E).1) {c : ℚ}
    (heq : cofaceG (cellProfile μ.rotate.E).2 jk' = (c : FractionRing Lambda) *
      cofaceG (cellProfile μ.E).2 jk)
    (hjr : μ.period ≤ properCols (cellProfile μ.E).2 jk)
    (hjr' : μ.period ≤ properCols (cellProfile μ.rotate.E).2 jk')
    (hε : properCols (cellProfile μ.rotate.E).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t))
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  rcases le_or_gt 0 ((μ.width : ℤ) - s - t) with hε0 | hε0
  · exact terminal_core hl hca hph jk rfl jk' heq hjr hε hε0 hJn hn
  -- the own-field swap
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at heq
    exact cofaceG_ne_zero _ _ heq
  have hl' := MarkedInner.isLegal_rotate hl.1
  have hW' : μ.rotate.W.Nonempty := by
    obtain ⟨x, hx⟩ := hl.2
    refine ⟨-(x + μ.v), ?_⟩
    change -(x + μ.v) ∈ SkewGluing.rotate μ.upper
    simp only [SkewGluing.rotate, Finset.mem_image]
    exact ⟨x + μ.v, by simp [MarkedInner.upper, mem_translate, hx], rfl⟩
  have hca' : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hca]; rfl
  have hlR : μ.rotate.IsLegalNonempty := ⟨hl', hW'⟩
  have hphR := hl.isPhases_rotate hph
  have hwR : μ.rotate.width = μ.width := MarkedInner.width_rotate μ
  have hwZ : μ.widthZ = (μ.width : ℤ) := rfl
  rw [hwZ] at hphR
  have hcard : μ.rotate.E.card < n := by
    rw [MarkedInner.rotate_E, Chart.card_rotate]; exact hn
  have heq' : cofaceG (cellProfile μ.E).2 jk = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      cofaceG (cellProfile μ.rotate.E).2 jk' := by
    rw [heq, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hc0, Rat.cast_one, one_mul]
  have hs0 := hph.1; have ht0 := hph.2.2.1
  rcases terminal_core hlR hca' hphR jk' (J₂ := μ.E)
      (by rw [MarkedInner.rotate_rotate]) jk heq'
      (by rw [MarkedInner.period_rotate]; exact hjr')
      (by rw [hwR, hε]; ring) (by rw [hwR]; omega) hJn hcard with ⟨w, hw⟩ | ⟨χ, h1, h2, h3, h4⟩ |
      ⟨e1, e2⟩
  · left
    refine ⟨-w, ?_⟩
    have := congrArg SkewGluing.rotate hw
    rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate, rotate_translate_eq] at this
    rw [this, SkewGluing.rotate_rotate]
  · right; left
    rw [MarkedInner.period_rotate] at h3 h4
    rw [MarkedInner.rotate_E] at h2
    exact chart_of_rotate_chart h1 h2 h3 h4
  · right; right
    rw [hwR] at e1
    have hsv := hph.2.1; have htv := hph.2.2.2.1
    rw [hwZ] at hsv htv
    omega

/-! ### The terminal `P`-pair -/

/-- Antitransposition preserves closed heights. -/
theorem closedHeight_antitranspose {F : Diagram} (hF : IsConnectedSkew F) {k : ℕ}
    (hk : k ≤ span F) : closedHeight (antitranspose F) k = closedHeight F k := by
  unfold closedHeight
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ span F := by have := mem_range.mp hi; omega
  rw [closedX_antitranspose hF hi', closedY_antitranspose hF hi']; ring

/-- A rotation of `AT(J)` is a rotation of `J`. -/
theorem rotate_of_rotate_at {J : Diagram} {w : ℤ × ℤ}
    (h : SkewGluing.rotate (antitranspose J) = SkewGluing.translate w (antitranspose J)) :
    ∃ w', SkewGluing.rotate J = SkewGluing.translate w' J := by
  rw [rotate_antitranspose] at h
  have := congrArg antitranspose h
  rw [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose] at this
  exact ⟨_, this⟩

/-- A chart of `AT(J)` through an ordinary or EMPTY inner gives a chart of `J` of the same
period. -/
theorem chart_of_at_chart {J : Diagram} {M : MarkedInner} {AJ : Diagram}
    (h1 : (Chart.mk AJ M).IsProperLegal) (h2 : (Chart.mk AJ M).IsChartOf (antitranspose J))
    (hmix : ¬ M.case.IsMixed) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf J ∧ χ.period = M.period := by
  have hW : M.W.Nonempty ∨ M.W = ∅ := by
    rcases Finset.eq_empty_or_nonempty M.W with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨χ, k1, k2, k3, -⟩ := Chart.exists_root_of_at h1 h2 hmix hW
  exact ⟨χ, k1, k2, k3⟩

/-- **`ge:terminal-signed`, a terminal `P`-pair, in the direct orientation.**  A terminal `P`-pair
`P*_{i + ε} = c P_i` with `i ≥ r` and `ε = v - s - t ≥ 0` on a positive type-(a) finer: after the
whole antitranspose (`ph:transpose`), the children are the cut children of `AT(J)`, a finer of
type (b), whose first comparison is in its exchanged order (row error at `t`, column error at `s`).
The conclusion is that of `terminal_core`. -/
theorem terminal_P_core {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) {i i' : ℤ} (hi0 : 0 < i) (hne : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) {J₂ : Diagram} (hJ₂ : J₂ = μ.rotate.E) (hi0' : 0 < i')
    (hne' : ∀ x, (cellProfile J₂).2.xi x ≠ i') (hiN' : i' < (cellProfile J₂).2.xi 0) {c : ℚ}
    (heq : cofaceP (cellProfile J₂).2 i' = (c : FractionRing Lambda) *
      cofaceP (cellProfile μ.E).2 i)
    (hir : μ.period ≤ i) (hε : i' = i + ((μ.width : ℤ) - s - t))
    (hε0 : 0 ≤ (μ.width : ℤ) - s - t) {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n)
    (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  subst hJ₂
  have hJ : IsConnectedSkew μ.E := hl.isConnectedSkew_E
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
  have hv1 := hw.v_pos; have hvr := hw.v_lt; have ht := hw.t_lt; have hs2 := hw.s_le
  have hs1 := hw.s_pos
  have hNJ : span μ.E = μ.period.toNat + μ.width := span_E_nat hl
  have hrZ : ((μ.period.toNat : ℕ) : ℤ) = μ.period := hl.1.period_toNat_cast
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hsN : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htN : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set N := span μ.E with hNdef
  obtain ⟨h, S, T, hc, hst, hSa, hTa, hah, hah', hhN⟩ :=
    terminal_P_children hJ hi0 hne hiN hi0' hne' hiN' heq
  set J' := antitranspose μ.E with hJ'def
  have hJ' : IsConnectedSkew J' := isConnectedSkew_antitranspose hJ
  have hNJ' : span J' = N := span_antitranspose
  set j := i.toNat with hjdef
  set L := N - h with hLdef
  set ℓ := N - i'.toNat with hℓdef
  have hjj : (j : ℤ) = i := Int.toNat_of_nonneg (by omega)
  have hii : ((i'.toNat : ℕ) : ℤ) = i' := Int.toNat_of_nonneg (by omega)
  have hjr' : r ≤ j := by omega
  have hjh' : j ≤ h := by omega
  have hLv : L ≤ v := by omega
  have hℓv : ℓ ≤ v := by omega
  have hLℓ : L ≤ ℓ := by omega
  have hjN : j < span J' := by omega
  obtain ⟨hL1, hH1'⟩ := signedCuts_heights hJ' hc hjN hjh' hLℓ (by omega)
  have hH1 : closedHeight μ.E (L - 1) = 1 := by
    rw [← closedHeight_antitranspose hJ (by omega)]; exact hH1'
  have hLs : L ≤ s.toNat := terminal_L_le hl hca hph hL1 hLv hH1
  have hbal : ℓ + j + (v - s.toNat - t.toNat) = h + L := by omega
  -- the complements
  have cX : ∀ y ≤ N, closedX J' y = 1 - closedY μ.E y := fun y hy => closedX_antitranspose hJ hy
  have cY : ∀ y ≤ N, closedY J' y = 1 - closedX μ.E y := fun y hy => closedY_antitranspose hJ hy
  -- the two comparisons; the first in its exchanged order
  have two := ord_two_copy hl hca hph
  have two' : ∀ x ≤ v, closedX J' (x + r) - closedX J' x = (if x = t.toNat then 1 else 0) ∧
      closedY J' (x + r) - closedY J' x = -(if x = s.toNat then 1 else 0) := by
    intro x hx
    rw [cX _ (by omega), cX _ (by omega), cY _ (by omega), cY _ (by omega)]
    obtain ⟨e1, e2⟩ := two x hx
    constructor <;> linarith
  have hW : ∀ x ≤ v, closedX T (x + (r - L)) - closedX S x = (if x = t.toNat then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = s.toNat then 1 else 0) :=
    fun x hx => hc.signed_W (r := r) (v := v) (by omega) (by omega) hvr hℓv hjr'
      (fun y hy => (two' y hy).1) (fun y hy => (two' y hy).2) hx
  have hG : ∀ x, L ≤ x → x ≤ h → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 :=
    fun x h1 h2 => hc.signed_G h1 h2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  have rotExit : (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) →
      ∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E := fun hrot => by
    obtain ⟨w, hw'⟩ := rotated_children hJ' hc (by omega) (by omega) (by omega) hrot
    exact rotate_of_rotate_at hw'
  have litExit : (∃ u, T = SkewGluing.translate u S) →
      (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
        (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
          χ.period < μ.period) ∨ (s.toNat = μ.width ∧ t.toNat = 0) := by
    intro hlit
    have hlc := literal_children hc hlit
    refine literal_core hl hca hph hL1 hLs (by omega) hH1 (eX := j) (eY := ℓ - L)
      (fun x hx => ?_) (fun x hx => ?_)
    · have e := (hlc x (by omega)).2
      rw [cY _ (by omega), cY _ (by omega)] at e
      by_cases hx' : x = j
      · rw [if_pos hx'] at e ⊢; linarith
      · rw [if_neg hx'] at e ⊢; linarith
    · have e := (hlc x (by omega)).1
      rw [cX _ (by omega), cX _ (by omega)] at e
      by_cases hx' : x = ℓ - L
      · rw [if_pos (by omega)] at e; rw [if_pos hx']; linarith
      · rw [if_neg (by omega)] at e; rw [if_neg hx']; linarith
  by_cases hrm : RotationMates S T
  · rcases hrm with hlit | hrot
    · exact litExit hlit
    · exact Or.inl (rotExit hrot)
  have hSn : S.card < n := lt_trans hSa hn
  obtain ⟨χ, hmin, hTf⟩ := (lower_full_all hJn hc.connS hSn).2.2 T ⟨hc.connT, hst.symm⟩ hrm
  obtain ⟨hχp, hχS, -⟩ := hmin
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF'⟩, u, hu⟩ := hTf
  have hKl : χ.ω.IsLegal := hχp.2.2.2
  have hχS' : (Chart.mk χ.D χ.ω).IsChartOf S := hχS
  have hχp' : (Chart.mk χ.D χ.ω).IsProperLegal := hχp
  have hTch : ((Chart.mk A' χ.ω).IsProperLegal ∧ (Chart.mk A' χ.ω).IsChartOf T) ∨
      ((Chart.mk A' χ.ω.rotate).IsProperLegal ∧ (Chart.mk A' χ.ω.rotate).IsChartOf T) := by
    rcases hF' with rfl | rfl
    · exact Or.inl ⟨⟨hA', hA'2, hχp.2.2.1, hKl⟩, u, hu⟩
    · refine Or.inr ⟨⟨hA', hA'2, ?_, isLegal_rotate hKl⟩, u, hu⟩
      change 2 ≤ (SkewGluing.rotate χ.ω.E).card
      rw [Chart.card_rotate]; exact hχp.2.2.1
  have hAB : cellSchur χ.D = cellSchur A' := hQ.symm
  have hline : ¬ (LineOuter χ.D ∨ LineOuter A') := fun hl' =>
    hrm (mates_of_line hχp' hχS' hTch hAB hl')
  have hm2 := two_le_span_of_two_le_card hχp.1 hχp.2.1
  have hm3 : 3 ≤ span χ.D := by
    by_contra h3
    exact hline (Or.inl (line_of_span_two hχp.1 (by omega)))
  have hSspan : span S = h := hc.spanS
  by_cases hmix : χ.ω.case.IsMixed
  · exfalso
    rcases hTch with ⟨hχ', hT⟩ | ⟨hχ', hT⟩
    · exact carried_mixed_excluded hχp' hχS' hχ' hT hmix hST hc.connS hc.connT hm3
        (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
        (by omega) rfl (by omega) (by omega) hLs (by omega) hLℓ hℓv hjr' (by omega)
        (Or.inr ⟨rfl, rfl⟩) hW (fun x h1 h2 => hG x h1 (by omega))
    · rcases le_or_gt χ.ω.period.toNat L with hgL | hLg
      · exact hrm (Or.inr (crossed_mixed_exch hχp' hχS' hχ' hT hmix hST hc.connS hc.connT
          (R := r) (V := v) (L := L) (D := r - L) (p := s.toNat) (q := t.toNat) (ℓ := ℓ) (j := j)
          (by omega) rfl (by omega) hgL hLs (by omega) hLℓ hℓv hjr' (by omega) (by omega) hW
          (fun x h1 h2 => hG x h1 (by omega))))
      · exact hline (Or.inl (crossed_mixed_high hχp' hχS' hχ' hT hmix hST hc.connS hc.connT
          (by omega) hLg (fun x h1 h2 => hG x h1 (by omega))))
  rcases lt_or_ge L χ.ω.period.toNat with hLg | hgL
  · exfalso
    exact hrm (long_window hχp' hχS' hmix hTch hAB hST (by omega) hLg ⟨hLℓ, by omega⟩
      (fun x h1 h2 => (hG x h1 (by omega)).1))
  rcases terminal_root hJ' (r := r) (V := v) (D := r - L) (p := s.toNat) (q := t.toNat)
      (e₁ := t.toNat) (e₂ := s.toNat) (α := ℓ) (β := j) hc (by omega) (by omega) (by omega)
      hLs (by omega) hLℓ hℓv hjr' hjh' (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hW hG hχp' hχS'
      hTch hmix hgL with hrot | hlit | ⟨M, AJ, h1, h2, h3, h4, -, hMmix⟩ | hend |
      ⟨hℓL, hjH, hgLd, hrow, -⟩
  · obtain ⟨w, hw'⟩ := hrot; exact Or.inl (rotate_of_rotate_at hw')
  · exact litExit hlit
  · obtain ⟨χ', k1, k2, k3⟩ := chart_of_at_chart h1 h2 hMmix
    refine Or.inr (Or.inl ⟨χ', k1, k2, ?_, ?_⟩)
    · rw [k3]; rw [← hrZ]; exact h3
    · rw [k3]; rw [← hrZ]; exact h4
  · exact Or.inr (Or.inr hend.2)
  -- the gcd-one shared cap test, read through the antitranspose
  right; right
  set g := χ.ω.period.toNat with hgdef
  have hg0 : 0 < g := by have := hKl.period_pos; have := hKl.period_toNat_cast; omega
  obtain hrw := hrow rfl
  have dvdL : ∀ x y, x ≤ y → y - x = L → x % g = y % g → g ∣ L := fun x y hxy hyx hm => by
    have := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    rw [hyx] at this; exact Nat.dvd_of_mod_eq_zero this
  -- `t = 0`: otherwise `Y_J(r) = 1` puts `r` and `r - L` in the class of zero
  have ht0' : t.toNat = 0 := by
    by_contra htne
    have hYr : closedY μ.E r = 1 := by
      rw [closedY_interior (by omega) (by omega)]
      have := hw.A_r; rw [if_pos (by omega)] at this; exact this
    have h1 : r % g = 0 := by
      by_contra hne'
      have := ((hrw r (by omega)).1 hne').1
      rw [hc.cutXS r (by omega), cX r (by omega), hYr] at this; norm_num at this
    have h2 : (r - L) % g = 0 := by
      by_contra hne'
      have := ((hrw (r - L) (by omega)).1 hne').2
      rw [hc.cutXT _ (by omega), show r - L + L = r by omega, cX r (by omega), hYr,
        if_neg (by omega)] at this
      norm_num at this
    exact hgLd (dvdL (r - L) r (by omega) (by omega) (by rw [h1, h2]))
  -- `s = v`: otherwise `X_J(v) = 1` puts `v` and `v - L` in the class of the width
  have hsv : s.toNat = v := by
    by_contra hsne
    have hXv : closedX μ.E v = 1 := by
      rw [closedX_interior (by omega) (by omega)]
      have := hw.B_v; rw [if_pos (by omega)] at this; exact this
    have h1 : v % g = χ.ω.width := by
      by_contra hne'
      have := ((hrw v (by omega)).2 hne').1
      rw [hc.cutYS v (by omega), cY v (by omega), hXv, if_neg (by omega)] at this
      norm_num at this
    have h2 : (v - L) % g = χ.ω.width := by
      by_contra hne'
      have := ((hrw (v - L) (by omega)).2 hne').2
      rw [hc.cutYT _ (by omega), show v - L + L = v by omega, cY v (by omega), hXv] at this
      norm_num at this
    exact hgLd (dvdL (v - L) v (by omega) (by omega) (by rw [h1, h2]))
  exact ⟨hsv, ht0'⟩

/-- **Every coface `P_a` at an available row is nonzero.** -/
theorem cofaceP_ne_zero {n : ℕ} (P : Profile n) (a : ℤ) (ha0 : 0 < a) (hne : ∀ i, P.xi i ≠ a)
    (haN : a < P.xi 0) : cofaceP P a ≠ 0 := by
  obtain ⟨c, t, m, S, -, -, -, -, -, -, hS, -, -, -, -, -, -, hsk, hP⟩ :=
    coface_P_lists P a ha0 hne haN
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  rw [hP]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · exact (map_ne_zero_iff _ hinj).mpr (Plan.cellSchur_ne_zero_of_connected hS)
  · exact (map_ne_zero_iff _ hinj).mpr (Plan.MarkFacts.cellSchur_ne_zero hsk)

/-- **`ge:terminal-signed` at a terminal `P`-pair of either sign.** -/
theorem terminal_P_any {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) {i i' : ℤ} (hi0 : 0 < i) (hne : ∀ x, (cellProfile μ.E).2.xi x ≠ i)
    (hiN : i < (cellProfile μ.E).2.xi 0) (hi0' : 0 < i')
    (hne' : ∀ x, (cellProfile μ.rotate.E).2.xi x ≠ i')
    (hiN' : i' < (cellProfile μ.rotate.E).2.xi 0) {c : ℚ}
    (heq : cofaceP (cellProfile μ.rotate.E).2 i' = (c : FractionRing Lambda) *
      cofaceP (cellProfile μ.E).2 i)
    (hir : μ.period ≤ i) (hir' : μ.period ≤ i') (hε : i' = i + ((μ.width : ℤ) - s - t))
    {n : ℕ} (hJn : SkewRibbonPeriod.JointBelow n) (hn : μ.E.card < n) :
    (∃ w, SkewGluing.rotate μ.E = SkewGluing.translate w μ.E) ∨
      (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧ χ.period ∣ μ.period ∧
        χ.period < μ.period) ∨
      (s.toNat = μ.width ∧ t.toNat = 0) := by
  rcases le_or_gt 0 ((μ.width : ℤ) - s - t) with hε0 | hε0
  · exact terminal_P_core hl hca hph hi0 hne hiN rfl hi0' hne' hiN' heq hir hε hε0 hJn hn
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at heq
    exact cofaceP_ne_zero _ _ hi0' hne' hiN' heq
  have hl' := MarkedInner.isLegal_rotate hl.1
  have hW' : μ.rotate.W.Nonempty := by
    obtain ⟨x, hx⟩ := hl.2
    refine ⟨-(x + μ.v), ?_⟩
    change -(x + μ.v) ∈ SkewGluing.rotate μ.upper
    simp only [SkewGluing.rotate, Finset.mem_image]
    exact ⟨x + μ.v, by simp [MarkedInner.upper, mem_translate, hx], rfl⟩
  have hca' : μ.rotate.case = .a := by rw [MarkedInner.rotate_case, hca]; rfl
  have hlR : μ.rotate.IsLegalNonempty := ⟨hl', hW'⟩
  have hphR := hl.isPhases_rotate hph
  have hwR : μ.rotate.width = μ.width := MarkedInner.width_rotate μ
  have hwZ : μ.widthZ = (μ.width : ℤ) := rfl
  rw [hwZ] at hphR
  have hcard : μ.rotate.E.card < n := by
    rw [MarkedInner.rotate_E, Chart.card_rotate]; exact hn
  have heq' : cofaceP (cellProfile μ.E).2 i = ((c⁻¹ : ℚ) : FractionRing Lambda) *
      cofaceP (cellProfile μ.rotate.E).2 i' := by
    rw [heq, ← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hc0, Rat.cast_one, one_mul]
  have hs0 := hph.1; have ht0 := hph.2.2.1
  have hRR : μ.rotate.rotate.E = μ.E := by rw [MarkedInner.rotate_rotate]
  rcases terminal_P_core hlR hca' hphR hi0' hne' hiN' (J₂ := μ.E) hRR.symm hi0 hne hiN heq'
      (by rw [MarkedInner.period_rotate]; exact hir') (by rw [hwR, hε]; ring)
      (by rw [hwR]; omega) hJn hcard with ⟨w, hw⟩ | ⟨χ, h1, h2, h3, h4⟩ | ⟨e1, e2⟩
  · left
    refine ⟨-w, ?_⟩
    have := congrArg SkewGluing.rotate hw
    rw [MarkedInner.rotate_E, SkewGluing.rotate_rotate, rotate_translate_eq] at this
    rw [this, SkewGluing.rotate_rotate]
  · right; left
    rw [MarkedInner.period_rotate] at h3 h4
    rw [MarkedInner.rotate_E] at h2
    exact chart_of_rotate_chart h1 h2 h3 h4
  · right; right
    rw [hwR] at e1
    have hsv := hph.2.1; have htv := hph.2.2.2.1
    rw [hwZ] at hsv htv
    omega

end SkewRibbonRecognition
