-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CrossedMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CrossedMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CrossedMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.LongWindow
import SkewRibbonRecognition.BoundaryApp.EndpointMixed
import SkewRibbonRecognition.BoundaryApp.EndpointDvd

/-!
# Crossed mixed lower roots of the signed comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The signed terminal comparison"
(`app:boundary`, `ge:terminal-signed`), the paragraph "For a crossed pair normalize `S` to type
(d)", at `g ≤ L`.

Let `S = A ∘_K K` and `T = B ∘_{K*} K*` be proper legal mixed charts of span `H` satisfying both
signed comparisons in their normal order, with `g ≤ L ≤ p`.  Write `B` for the fixed native row
word of a type-(d) mark and `C` for its native column word with both ports filled one, so that
`|C| - |B| = 1` (`mixWords_sum`).

* `rot_read`: a chart through `ν*` is the rotation of a chart through `ν`, so its closed words are
  the reversed closed words of a parent through `ν`.
* `sum_reflect_tail`: `∑_{x<g} f((c - x) mod g) = ∑_{r<g} f(r)` for `c ≥ g - 1`.
* `crossed_mixed_low`: in type (d), the first full source period and the final full target period
  give `B(V - x) = C(x) - [x = q]` and `B(V - x) = C(x) - [x = V - p]` on `[0, g)`; the count forces
  `q < g`, hence `p + q = V`, and with the head identity `ℓ + j = H + L` both comparisons give
  `X_T(y) = Y_S(H - y)` on ranges covering `[0, H]`, while `Y_T(y) = X_S(H - y)` holds for the
  generic words: `T = S*`.  In type (c) the first source period has filled count `|C| - 2` against
  the full target count `|B|`, forcing `p < g`, contrary to `g ≤ L ≤ p`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- **A chart through `ν*` reads a parent through `ν` backwards.** -/
theorem rot_read {ν : MarkedInner} {E F : Diagram} (hν : ν.IsLegal) (hE : IsConnectedSkew E)
    (hE2 : 2 ≤ E.card) (hF : (Chart.mk E ν.rotate).IsChartOf F) :
    IsConnectedSkew (ν.compose (SkewGluing.rotate E)) ∧
      span F = span (ν.compose (SkewGluing.rotate E)) ∧
      ∀ y ≤ span F, closedX F y = closedY (ν.compose (SkewGluing.rotate E)) (span F - y) ∧
        closedY F y = closedX (ν.compose (SkewGluing.rotate E)) (span F - y) := by
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (ν.rotate.compose E) at hv
  have hrE : IsConnectedSkew (SkewGluing.rotate E) := isConnectedSkew_rotate hE
  have hC : IsConnectedSkew (ν.compose (SkewGluing.rotate E)) := hν.isConnectedSkew_compose hrE
  have heq : ν.rotate.compose E = SkewGluing.rotate (ν.compose (SkewGluing.rotate E)) := by
    have := rotate_compose (D := SkewGluing.rotate E) (hE.2.1.image _) ν
    rwa [SkewGluing.rotate_rotate] at this
  have hsp : span F = span (ν.compose (SkewGluing.rotate E)) := by
    rw [hv, span_translate, heq, span_rotate]
  have hpos : 0 < span (ν.compose (SkewGluing.rotate E)) := by
    have := span_pos hC; omega
  refine ⟨hC, hsp, fun y hy => ?_⟩
  have hRc := isConnectedSkew_rotate hC
  have hy' : y ≤ span (ν.compose (SkewGluing.rotate E)) := by rw [← hsp]; exact hy
  rw [hsp, hv, heq, closedX_translate hRc v (by rw [span_rotate]; exact hy'),
    closedY_translate hRc v (by rw [span_rotate]; exact hy'), closedX_rotate hC hpos hy',
    closedY_rotate hC hpos hy']
  exact ⟨rfl, rfl⟩

/-- Reversed residues of a full period sum to the full period. -/
theorem sum_reflect_tail {g c : ℕ} (hg : 0 < g) (hc : g - 1 ≤ c) (f : ℕ → ℤ) :
    ∑ x ∈ range g, f ((c - x) % g) = ∑ r ∈ range g, f r := by
  rw [← sum_range_reflect]
  have e : ∀ i ∈ range g, f ((c - (g - 1 - i)) % g) = f ((c + 1 - g + i) % g) := by
    intro i hi
    rw [mem_range] at hi
    congr 2; omega
  rw [sum_congr rfl e]
  exact block_sum_shift hg f (c + 1 - g)

/-- The closed column word of a mixed parent on its first period is the filled native word. -/
theorem first_col {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hF : (Chart.mk A ω).IsChartOf F) (hN : ω.period.toNat ≤ span F) {x : ℕ}
    (hx : x < ω.period.toNat) : closedY F x = mnA (wordA ω.E) x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedY_zero, mnA]
  · rw [(chart_first_closed hχ hF hN hx0 hx).2]; simp [mnA, hx0.ne']

/-- The closed row word of a type-(d) chart's parent is the native row word. -/
theorem row_native_d {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hF : (Chart.mk A ω).IsChartOf F) (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) :
    span F = span (ω.compose A) ∧
      ∀ x ≤ span F, closedX F x = mnB (wordB ω.E) (x % ω.period.toNat) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hl : ω.IsLegalNonempty := ⟨hω, nonempty_of_mixed' hω (Or.inr hcd)⟩
  have hA : IsConnectedSkew A := hχ.1
  have hA2 := two_le_span_of_two_le_card hA hχ.2.1
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (ω.compose A) at hv
  have hC : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have hsp : span F = span (ω.compose A) := by rw [hv, span_translate]
  refine ⟨hsp, fun x hx => ?_⟩
  rw [hv, closedX_translate hC v (by rw [← hsp]; exact hx)]
  exact native_row_compose hl hcd hph hA hA2 x (by rw [← hsp]; exact hx)

/-- A position in the last `g` places of `[0, m g + a]` with residue `r ≤ a` is `m g + r`. -/
theorem eq_of_mod_window {g m a z r : ℕ} (hr : r ≤ a) (ha : a < g)
    (h1 : m * g + a < z + g) (h2 : z ≤ m * g + a) (hz : z % g = r) : z = m * g + r := by
  have hd := Nat.div_add_mod z g
  rw [hz] at hd
  set k := z / g
  rcases lt_trichotomy k m with hk | hk | hk
  · have : g * k + g ≤ g * m := by
      have := Nat.mul_le_mul_left g (show k + 1 ≤ m by omega); rwa [Nat.mul_add, mul_one] at this
    nlinarith
  · subst hk; rw [mul_comm]; omega
  · have : g * m + g ≤ g * k := by
      have := Nat.mul_le_mul_left g (show m + 1 ≤ k by omega); rwa [Nat.mul_add, mul_one] at this
    nlinarith

/-- **`ge:terminal-signed`, crossed mixed lower roots at `g ≤ L`.** -/
theorem crossed_mixed_low {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K.rotate).IsProperLegal) (hT : (Chart.mk B K.rotate).IsChartOf T)
    (hmix : K.case.IsMixed) (hST : span S = span T) (hSc : IsConnectedSkew S)
    (hTc : IsConnectedSkew T)
    {R V L D p q ℓ j : ℕ} (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hgL : K.period.toNat ≤ L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V)
    (hRj : R ≤ j) (hjH : j ≤ span S) (hbal : ℓ + j + (V - p - q) = span S + L)
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = p then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = q then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0) :
    ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S) := by
  have hω : K.IsLegal := hχ.2.2.2
  set g := K.period.toNat with hgdef
  have hg2 : 2 ≤ g := by
    have hl : K.IsLegalNonempty := ⟨hω, nonempty_of_mixed' hω hmix⟩
    have := hl.width_lt_period; have := hl.width_pos; have := hω.period_toNat_cast
    have : K.widthZ = (K.width : ℤ) := rfl
    omega
  have hg0 : 0 < g := by omega
  set H := span S with hHdef
  have hHV : H = V + D := by omega
  have hgV : g ≤ V := by omega
  rcases hmix with hcc | hcd
  · -- type (c): `κ = K*` is of type (d)
    exfalso
    set κ := K.rotate with hκ
    have hκl : κ.IsLegal := isLegal_rotate hω
    have hκd : κ.case = .d := by rw [hκ, MarkedInner.rotate_case, hcc]; rfl
    have hκg : κ.period.toNat = g := by rw [hκ, MarkedInner.period_rotate]
    have hlκ : κ.IsLegalNonempty := ⟨hκl, nonempty_of_mixed' hκl (Or.inr hκd)⟩
    obtain ⟨σ, τ, hph⟩ := hlκ.exists_phases
    have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hlκ hκd hph
    obtain ⟨hTN, rowT⟩ := row_native_d hχ' hT hκd hph
    -- `S` through `κ*`
    have hSκ : (Chart.mk A κ.rotate).IsChartOf S := by
      rw [hκ, MarkedInner.rotate_rotate]; exact hS
    obtain ⟨hR, hRsp, readS⟩ := rot_read hκl hχ.1 hχ.2.1 hSκ
    set R' := κ.compose (SkewGluing.rotate A) with hR'
    have hrA : IsConnectedSkew (SkewGluing.rotate A) := isConnectedSkew_rotate hχ.1
    have hrA2 : 2 ≤ span (SkewGluing.rotate A) := by
      rw [span_rotate]; exact two_le_span_of_two_le_card hχ.1 hχ.2.1
    obtain ⟨hN, -, -⟩ := mixed_bridge_d hlκ hrA hκd hrA2
    rw [hκg] at hN
    obtain ⟨c1, c2, c3, c4⟩ := col_caps hlκ hκd hph hrA hrA2
    have hts := hw.t_lt; have hsv := hw.s_le; have hs1 := hw.s_pos; have hvr := hw.v_lt
    rw [hκg] at hvr c3 c4
    set m := span (SkewGluing.rotate A) with hm
    set a := κ.width with ha
    have hHm : H = m * g + a := hRsp.trans hN
    -- the filled column word of `R'` on its last `g` positions
    have hτσ : τ.toNat ≠ σ.toNat := by omega
    have hCτ : mnA (wordA κ.E) τ.toNat = 1 := by
      rcases Nat.eq_zero_or_pos τ.toNat with h0 | h0
      · rw [h0]; rfl
      · simp only [mnA, h0.ne', if_false]; exact mixWords_A_t hlκ hκd hph h0
    have hCσ : mnA (wordA κ.E) σ.toNat = 1 := by
      simp only [mnA, show σ.toNat ≠ 0 by omega, if_false]; exact mixWords_A_s hlκ hκd hph
    set f : ℕ → ℤ := fun r => mnA (wordA κ.E) r - (if r = τ.toNat then 1 else 0) -
      (if r = σ.toNat then 1 else 0) with hf
    have hag : a < g := by
      have := hlκ.width_lt_period; have := hκl.period_toNat_cast
      have : κ.widthZ = (a : ℤ) := rfl
      omega
    have hlast : ∀ x < g, closedX S x = f ((H - x) % g) := by
      intro x hx
      rw [(readS x (by omega)).1]
      have hz := hHm ▸ (show H - x ≤ span R' by omega)
      by_cases h1 : (H - x) % g = τ.toNat
      · have e := eq_of_mod_window (m := m) (by omega) hag (by omega) (by omega) h1
        rw [h1, e, hR', c3]; simp [hf, hCτ, hτσ]
      by_cases h2 : (H - x) % g = σ.toNat
      · have e := eq_of_mod_window (m := m) (by omega) hag (by omega) (by omega) h2
        rw [h2, e, hR', c4]; simp [hf, hCσ, hτσ.symm]
      have := native_col_compose hlκ hκd hph hrA hrA2 (H - x) (by omega)
        (by rw [hκg]; exact h1) (by rw [hκg]; exact h2)
      rw [hκg] at this
      rw [this]; simp [hf, h1, h2]
    have hsumS : ∑ x ∈ range g, closedX S x = ∑ r ∈ range g, mnA (wordA κ.E) r - 2 := by
      rw [sum_congr rfl fun x hx => hlast x (mem_range.mp hx), sum_reflect_tail hg0 (by omega) f]
      simp only [hf, sum_sub_distrib, sum_ite_eq', mem_range]
      rw [if_pos (by omega), if_pos (by omega)]; ring
    have hsumT : ∑ x ∈ range g, closedX S x = ∑ r ∈ range g, mnB (wordB κ.E) r := by
      rw [← block_sum_shift hg0 (mnB (wordB κ.E)) D]
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.mp hx
      have e := (hW x (by omega)).1
      rw [if_neg (by omega), rowT (x + D) (by omega), hκg] at e
      rw [add_comm D x]; linarith
    have hmw := mixWords_sum hlκ hκd hph
    rw [hκg] at hmw
    linarith
  · -- type (d)
    have hl : K.IsLegalNonempty := ⟨hω, nonempty_of_mixed' hω (Or.inr hcd)⟩
    obtain ⟨σ, τ, hph⟩ := hl.exists_phases
    obtain ⟨-, rowS⟩ := row_native_d hχ hS hcd hph
    obtain ⟨hR, hRsp, readT⟩ := rot_read hω hχ'.1 hχ'.2.1 hT
    set R' := K.compose (SkewGluing.rotate B) with hR'
    have hχR : (Chart.mk (SkewGluing.rotate B) K).IsProperLegal := by
      have := hχ'.rotate
      change (Chart.mk (SkewGluing.rotate B) K.rotate.rotate).IsProperLegal at this
      rwa [MarkedInner.rotate_rotate] at this
    have hRof : (Chart.mk (SkewGluing.rotate B) K).IsChartOf R' :=
      ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩
    obtain ⟨-, rowR⟩ := row_native_d hχR hRof hcd hph
    have hTH : span T = H := hST.symm
    have hRH : span R' = H := by rw [← hRsp, hTH]
    have hgS : g ≤ H := by omega
    set Bn := mnB (wordB K.E) with hBn
    set Cn := mnA (wordA K.E) with hCn
    have colS : ∀ x < g, closedY S x = Cn x := fun x hx => first_col hχ hS hgS hx
    have colR : ∀ x < g, closedY R' x = Cn x := fun x hx =>
      first_col hχR hRof (by rw [hRH]; exact hgS) hx
    have XT : ∀ y ≤ H, closedX T y = closedY R' (H - y) := fun y hy =>
      by rw [(readT y (by omega)).1, hTH]
    have YT : ∀ y ≤ H, closedY T y = Bn ((H - y) % g) := fun y hy => by
      rw [(readT y (by omega)).2, hTH, rowR (H - y) (by omega)]
    -- the two residue identities on `[0, g)`
    have i1 : ∀ x < g, Bn ((V - x) % g) - Cn x = -(if x = q then 1 else 0) := by
      intro x hx
      have e := (hW x (by omega)).2
      rw [YT _ (by omega), show H - (x + D) = V - x by omega, colS x hx] at e
      exact e
    have i2 : ∀ x < g, Cn x - Bn ((V - x) % g) = if x = V - p then 1 else 0 := by
      intro x hx
      have e := (hW (V - x) (by omega)).1
      rw [XT _ (by omega), show H - (V - x + D) = x by omega, colR x hx,
        rowS _ (by omega)] at e
      rw [e]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    have hsum := sum_congr rfl fun x hx => i1 x (mem_range.mp hx)
    rw [sum_sub_distrib, sum_reflect_tail hg0 (by omega) Bn, sum_neg_distrib, sum_ite_eq',
      mixWords_sum hl hcd hph] at hsum
    have hqg : q < g := by
      by_contra hq
      rw [if_neg (by simpa using hq)] at hsum
      linarith
    have hpq' : q = V - p := by
      have e1 := i1 q hqg
      have e2 := i2 q hqg
      rw [if_pos rfl] at e1
      by_contra hne
      rw [if_neg hne] at e2
      linarith
    have hℓj : ℓ + j = H + L := by omega
    -- `T = S*`
    have hSpos : 0 < H := by omega
    have key : ∀ y ≤ H, closedX T y = closedY S (H - y) := by
      intro y hy
      rcases Nat.lt_or_ge (H - L) y with hy1 | hy1
      · -- the first window, `D ≤ y`
        have e1 := (hW (y - D) (by omega)).1
        have e2 := (hW (H - y) (by omega)).2
        rw [YT _ (by omega), show H - (H - y + D) = y - D by omega,
          ← rowS _ (by omega)] at e2
        rw [show y - D + D = y by omega] at e1
        by_cases hy' : y - D = p
        · rw [if_pos hy'] at e1; rw [if_pos (by omega)] at e2; linarith
        · rw [if_neg hy'] at e1; rw [if_neg (by omega)] at e2; linarith
      · -- the shared window
        have e1 := (hG (y + L) (by omega) (by omega)).1
        have e2 := (hG (H - y) (by omega) (by omega)).2
        rw [show y + L - L = y by omega] at e1
        rw [YT _ (by omega), show H - (H - y - L) = y + L by omega, ← rowS _ (by omega)] at e2
        by_cases hy' : y + L = ℓ
        · rw [if_pos hy'] at e1; rw [if_pos (by omega)] at e2; linarith
        · rw [if_neg hy'] at e1; rw [if_neg (by omega)] at e2; linarith
    have hRS : IsConnectedSkew (SkewGluing.rotate S) := isConnectedSkew_rotate hSc
    refine eq_translate_of_bits hRS hTc (by rw [span_rotate]; exact hST) (fun k h1 h2 => ?_)
      (fun k h1 h2 => ?_)
    · change wordA (SkewGluing.rotate S) k = wordA T k
      rw [span_rotate] at h2
      rw [← closedY_interior (P := SkewGluing.rotate S) (by omega) (by rw [span_rotate]; exact h2),
        ← closedY_interior (P := T) (by omega) (by rw [hTH]; exact h2),
        closedY_rotate hSc hSpos h2.le, YT k h2.le, rowS _ (by omega)]
    · change wordB (SkewGluing.rotate S) k = wordB T k
      rw [span_rotate] at h2
      rw [← closedX_interior (P := SkewGluing.rotate S) (by omega) (by rw [span_rotate]; exact h2),
        ← closedX_interior (P := T) (by omega) (by rw [hTH]; exact h2),
        closedX_rotate hSc hSpos h2.le, key k h2.le]

/-! ### Crossed mixed roots at `g > L` -/

/-- **Both port strings of a mixed chart.**  Type (c): the row word of the parent reads `X_A(j)`
at `j g + s` and `1 - Y_A(j)` at `j g + t`; type (d): the column word reads `1 - X_A(j)` at
`j g + s` and `Y_A(j)` at `j g + t`. -/
theorem mixed_ports_both {ω : MarkedInner} {A F : Diagram} (hχ : (Chart.mk A ω).IsProperLegal)
    (hF : (Chart.mk A ω).IsChartOf F) {s t : ℤ} (hph : ω.IsPhases s t) {j : ℕ} (hj : j ≤ span A) :
    (ω.case = .c → closedX F (j * ω.period.toNat + s.toNat) = closedX A j ∧
        closedX F (j * ω.period.toNat + t.toNat) = 1 - closedY A j) ∧
      (ω.case = .d → closedY F (j * ω.period.toNat + s.toNat) = 1 - closedX A j ∧
        closedY F (j * ω.period.toNat + t.toNat) = closedY A j) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hW : ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hW
    have := width_pos_of_phases hph; rw [width_zero_of_empty hW] at this; omega
  have hPc : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have hgc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.period_toNat_cast
  have hN : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.width := span_compose hA hω
  have hwq : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hs1 := hph.1; have hs2 := hph.2.1; have ht0 := hph.2.2.1; have ht1 := hph.2.2.2.1
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have h0 : 0 ≤ ω.period := by have := hω.period_pos; omega
  have hjA : (j : ℤ) * ω.period ≤ (span A : ℤ) * ω.period :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0
  obtain ⟨v, rfl⟩ := hF
  have hports := hω.compose_ports (Or.inr ⟨hW, hph⟩) hA j (by positivity) (by exact_mod_cast hj)
  have hposs : j * ω.period.toNat + s.toNat ≤ span (ω.compose A) := by
    have : ((j * ω.period.toNat + s.toNat : ℕ) : ℤ) ≤ span (ω.compose A) := by
      push_cast; rw [hgc, hN, Int.toNat_of_nonneg (by omega)]; omega
    exact_mod_cast this
  have hpost : j * ω.period.toNat + t.toNat ≤ span (ω.compose A) := by
    have : ((j * ω.period.toNat + t.toNat : ℕ) : ℤ) ≤ span (ω.compose A) := by
      push_cast; rw [hgc, hN, Int.toNat_of_nonneg ht0]; omega
    exact_mod_cast this
  have es : ((j * ω.period.toNat + s.toNat : ℕ) : ℤ) = (j : ℤ) * ω.period + s := by
    push_cast; rw [hgc, Int.toNat_of_nonneg (by omega)]
  have et : ((j * ω.period.toNat + t.toNat : ℕ) : ℤ) = (j : ℤ) * ω.period + t := by
    push_cast; rw [hgc, Int.toNat_of_nonneg ht0]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hc] at hports
    simp only [portDecode, Prod.mk.injEq] at hports
    change closedX (SkewGluing.translate v (ω.compose A)) _ = _ ∧
      closedX (SkewGluing.translate v (ω.compose A)) _ = _
    rw [closedX_translate hPc v hposs, closedX_translate hPc v hpost, ← Xw_natCast,
      ← Xw_natCast, ← Xw_natCast, ← Yw_natCast, es, et]
    constructor
    · exact hports.1
    · linarith [hports.2]
  · rw [hc] at hports
    simp only [portDecode, Prod.mk.injEq] at hports
    change closedY (SkewGluing.translate v (ω.compose A)) _ = _ ∧
      closedY (SkewGluing.translate v (ω.compose A)) _ = _
    rw [closedY_translate hPc v hposs, closedY_translate hPc v hpost, ← Yw_natCast,
      ← Yw_natCast, ← Yw_natCast, ← Xw_natCast, es, et]
    constructor
    · linarith [hports.1]
    · exact hports.2

/-- Iterated periodicity. -/
theorem periodic_iter {U : ℕ → ℤ} {g H : ℕ} (hper : ∀ x, x + g ≤ H → U (x + g) = U x) :
    ∀ k x, x + k * g ≤ H → U (x + k * g) = U x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [Nat.add_mul, one_mul] at hx
    rw [show x + (k + 1) * g = x + k * g + g by ring, hper _ (by omega), ih x (by omega)]

/-- **One clean port string.**  If a word `U` agrees with a constant `c` at every port
`k g + φ`, `1 ≤ k < m`, except where `k g + φ = e`, then of two distinct phases `φ₁ ≠ φ₂ < g`
one string is fully constant. -/
theorem clean_string {g m φ₁ φ₂ e : ℕ} {U₁ U₂ : ℕ → ℤ} {c₁ c₂ : ℤ} (hφ₁ : φ₁ < g)
    (hφ₂ : φ₂ < g) (hne : φ₁ ≠ φ₂)
    (h₁ : ∀ k, 1 ≤ k → k < m → k * g + φ₁ ≠ e → U₁ k = c₁)
    (h₂ : ∀ k, 1 ≤ k → k < m → k * g + φ₂ ≠ e → U₂ k = c₂) :
    (∀ k, 1 ≤ k → k < m → U₁ k = c₁) ∨ (∀ k, 1 ≤ k → k < m → U₂ k = c₂) := by
  by_cases hφ : e % g = φ₁
  · right
    intro k h1 h2
    refine h₂ k h1 h2 fun h => hne ?_
    rw [← hφ, ← h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hφ₂]
  · left
    intro k h1 h2
    refine h₁ k h1 h2 fun h => hφ ?_
    rw [← h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hφ₁]

/-- **`ge:terminal-signed`, crossed mixed lower roots at `g > L`.**  The word of `T` matched by
the shared comparison is fully periodic; of the two port strings of `S` in that word, one avoids
the single shared error and is constant, so the outer of `S` is a line. -/
theorem crossed_mixed_high {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K.rotate).IsProperLegal) (hT : (Chart.mk B K.rotate).IsChartOf T)
    (hmix : K.case.IsMixed) (hST : span S = span T) (hSc : IsConnectedSkew S)
    (hTc : IsConnectedSkew T) {L α β : ℕ} (hL0 : 0 < L) (hLg : L < K.period.toNat)
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = β then 1 else 0) :
    LineOuter A := by
  have hω : K.IsLegal := hχ.2.2.2
  have hWn := nonempty_of_mixed' hω hmix
  obtain ⟨s, t, hph⟩ := (show K.IsLegalNonempty from ⟨hω, hWn⟩).exists_phases
  have hl : K.IsLegalNonempty := ⟨hω, hWn⟩
  have hlt := hl.phases_lt (by rcases hmix with h | h <;> [exact Or.inl h; exact Or.inr h]) hph
  have hs1 := hph.1; have hs2 := hph.2.1; have ht0 := hph.2.2.1
  have hwz : K.widthZ = (K.width : ℤ) := rfl
  set g := K.period.toNat with hgdef
  have hgc : ((g : ℕ) : ℤ) = K.period := hω.period_toNat_cast
  have hwg : K.width < g := by
    have : (K.width : ℤ) < g := by rw [hgc]; exact hω.2.2.1.2
    exact_mod_cast this
  set m := span A with hm
  set a := K.width with ha
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hNS : span S = m * g + a := by
    have := span_compose hχ.1 hω
    obtain ⟨v, hv⟩ := hS
    change S = SkewGluing.translate v (K.compose A) at hv
    have e : (span S : ℤ) = (m : ℤ) * K.period + K.widthZ := by
      rw [hv, span_translate]; exact this
    rw [← hgc, hwz] at e
    exact_mod_cast e
  have hsN : s.toNat ≤ a := by omega
  have hts : t.toNat < s.toNat := by omega
  have h2g : 2 * g ≤ m * g := Nat.mul_le_mul_right g hm2
  have hrange : ∀ k φ, 1 ≤ k → k < m → φ ≤ a → g ≤ k * g + φ ∧ k * g + φ + g ≤ m * g + a := by
    intro k φ h1 h2 hφ
    have e1 : 1 * g ≤ k * g := Nat.mul_le_mul_right g h1
    have e2 : (k + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
    rw [Nat.add_mul, one_mul] at e2
    omega
  rcases hmix with hcc | hcd
  · -- type (c): the row word of `T` is periodic
    have hcdT : K.rotate.case = .d := by rw [rotate_case, hcc]; rfl
    obtain ⟨-, perT⟩ := closedX_periodic_d hχ' hcdT hT
    rw [MarkedInner.period_rotate] at perT
    have perT' := periodic_iter (g := g) perT
    have port : ∀ k φ, 1 ≤ k → k < m → φ ≤ a → k * g + φ ≠ α →
        closedX S (k * g + φ) = closedX T (g + φ - L) := by
      intro k φ h1 h2 hφ hne
      obtain ⟨r1, r2⟩ := hrange k φ h1 h2 hφ
      have e := (hG (k * g + φ) (by omega) (by omega)).1
      rw [if_neg hne] at e
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e2 := perT' k' (g + φ - L) (by rw [← hST]; rw [Nat.add_mul, one_mul] at r2; omega)
      rw [show g + φ - L + k' * g = (k' + 1) * g + φ - L by rw [Nat.add_mul, one_mul]; omega]
        at e2
      linarith
    have hbin := closedX_binary hTc
    rcases clean_string (g := g) (m := m) (φ₁ := s.toNat) (φ₂ := t.toNat) (e := α) (U₁ := fun k => closedX A k)
        (U₂ := fun k => 1 - closedY A k) (c₁ := closedX T (g + s.toNat - L))
        (c₂ := closedX T (g + t.toNat - L)) (by omega) (by omega) (by omega)
        (fun k h1 h2 hne => by
          rw [← ((mixed_ports_both hχ hS hph (j := k) (by omega)).1 hcc).1]
          exact port k _ h1 h2 hsN hne)
        (fun k h1 h2 hne => by
          rw [← ((mixed_ports_both hχ hS hph (j := k) (by omega)).1 hcc).2]
          exact port k _ h1 h2 (by omega) hne) with h | h
    · exact line_of_const hχ.1 hm2 (hbin (g + s.toNat - L) (by omega)) (Or.inl fun k hk => by
        obtain ⟨h1, h2⟩ := mem_Ico.1 hk; exact h k h1 h2)
    · refine line_of_const hχ.1 hm2 (b := 1 - closedX T (g + t.toNat - L)) ?_
        (Or.inr fun k hk => by obtain ⟨h1, h2⟩ := mem_Ico.1 hk; have := h k h1 h2; linarith)
      rcases hbin (g + t.toNat - L) (by omega) with h0 | h0 <;> rw [h0] <;> norm_num
  · -- type (d): the column word of `T` is periodic
    have hccT : K.rotate.case = .c := by rw [rotate_case, hcd]; rfl
    obtain ⟨-, perT⟩ := closedY_periodic_c hχ' hccT hT hTc
    rw [MarkedInner.period_rotate] at perT
    have perT' := periodic_iter (g := g) perT
    have port : ∀ k φ, 1 ≤ k → k < m → φ ≤ a → k * g + φ ≠ β →
        closedY S (k * g + φ) = closedY T (g + φ - L) := by
      intro k φ h1 h2 hφ hne
      obtain ⟨r1, r2⟩ := hrange k φ h1 h2 hφ
      have e := (hG (k * g + φ) (by omega) (by omega)).2
      rw [if_neg hne] at e
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e2 := perT' k' (g + φ - L) (by rw [← hST]; rw [Nat.add_mul, one_mul] at r2; omega)
      rw [show g + φ - L + k' * g = (k' + 1) * g + φ - L by rw [Nat.add_mul, one_mul]; omega]
        at e2
      linarith
    have hbin := closedY_binary hTc
    rcases clean_string (g := g) (m := m) (φ₁ := s.toNat) (φ₂ := t.toNat) (e := β) (U₁ := fun k => 1 - closedX A k)
        (U₂ := fun k => closedY A k) (c₁ := closedY T (g + s.toNat - L))
        (c₂ := closedY T (g + t.toNat - L)) (by omega) (by omega) (by omega)
        (fun k h1 h2 hne => by
          rw [← ((mixed_ports_both hχ hS hph (j := k) (by omega)).2 hcd).1]
          exact port k _ h1 h2 hsN hne)
        (fun k h1 h2 hne => by
          rw [← ((mixed_ports_both hχ hS hph (j := k) (by omega)).2 hcd).2]
          exact port k _ h1 h2 (by omega) hne) with h | h
    · refine line_of_const hχ.1 hm2 (b := 1 - closedY T (g + s.toNat - L)) ?_
        (Or.inl fun k hk => by obtain ⟨h1, h2⟩ := mem_Ico.1 hk; have := h k h1 h2; linarith)
      rcases hbin (g + s.toNat - L) (by omega) with h0 | h0 <;> rw [h0] <;> norm_num
    · exact line_of_const hχ.1 hm2 (hbin (g + t.toNat - L) (by omega)) (Or.inr fun k hk => by
        obtain ⟨h1, h2⟩ := mem_Ico.1 hk; exact h k h1 h2)

/-- **`ge:terminal-signed`, crossed mixed lower roots at `g ≤ L`, exchanged first window.**  With
the first comparison in its exchanged order (`X` error at `q`, `Y` error at `p`): a type-(d) `S`
would force `p < g`, contrary to `g ≤ L ≤ p`; a type-(c) `S` forces `q < g`, then `p + q = V`, and
`T = S*`. -/
theorem crossed_mixed_exch {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K.rotate).IsProperLegal) (hT : (Chart.mk B K.rotate).IsChartOf T)
    (hmix : K.case.IsMixed) (hST : span S = span T) (hSc : IsConnectedSkew S)
    (hTc : IsConnectedSkew T)
    {R V L D p q ℓ j : ℕ} (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hgL : K.period.toNat ≤ L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V)
    (hRj : R ≤ j) (hjH : j ≤ span S) (hbal : ℓ + j + (V - p - q) = span S + L)
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = q then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = p then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0) :
    ∃ u, T = SkewGluing.translate u (SkewGluing.rotate S) := by
  have hω : K.IsLegal := hχ.2.2.2
  set g := K.period.toNat with hgdef
  have hg2 : 2 ≤ g := by
    have hl : K.IsLegalNonempty := ⟨hω, nonempty_of_mixed' hω hmix⟩
    have := hl.width_lt_period; have := hl.width_pos; have := hω.period_toNat_cast
    have : K.widthZ = (K.width : ℤ) := rfl
    omega
  have hg0 : 0 < g := by omega
  set H := span S with hHdef
  have hHV : H = V + D := by omega
  have hgV : g ≤ V := by omega
  have hTH : span T = H := hST.symm
  have hSpos : 0 < H := by omega
  rcases hmix with hcc | hcd
  · -- type (c): `T` is a type-(d) chart through `κ = K*`; `S` reads `R' = κ ∘ A*` backwards
    set κ := K.rotate with hκ
    have hκl : κ.IsLegal := isLegal_rotate hω
    have hκd : κ.case = .d := by rw [hκ, MarkedInner.rotate_case, hcc]; rfl
    have hκg : κ.period.toNat = g := by rw [hκ, MarkedInner.period_rotate]
    have hlκ : κ.IsLegalNonempty := ⟨hκl, nonempty_of_mixed' hκl (Or.inr hκd)⟩
    obtain ⟨σ, τ, hph⟩ := hlκ.exists_phases
    have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hlκ hκd hph
    obtain ⟨-, rowT⟩ := row_native_d hχ' hT hκd hph
    rw [hκg] at rowT
    have hSκ : (Chart.mk A κ.rotate).IsChartOf S := by
      rw [hκ, MarkedInner.rotate_rotate]; exact hS
    obtain ⟨hR, hRsp, readS⟩ := rot_read hκl hχ.1 hχ.2.1 hSκ
    set R' := κ.compose (SkewGluing.rotate A) with hR'
    have hrA : IsConnectedSkew (SkewGluing.rotate A) := isConnectedSkew_rotate hχ.1
    have hrA2 : 2 ≤ span (SkewGluing.rotate A) := by
      rw [span_rotate]; exact two_le_span_of_two_le_card hχ.1 hχ.2.1
    have hRof : (Chart.mk (SkewGluing.rotate A) κ).IsChartOf R' :=
      ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩
    have hχR : (Chart.mk (SkewGluing.rotate A) κ).IsProperLegal := by
      have := hχ.rotate
      change (Chart.mk (SkewGluing.rotate A) K.rotate).IsProperLegal at this
      exact this
    obtain ⟨-, rowR⟩ := row_native_d hχR hRof hκd hph
    rw [hκg] at rowR
    obtain ⟨hN, -, -⟩ := mixed_bridge_d hlκ hrA hκd hrA2
    rw [hκg] at hN
    obtain ⟨hNT, -, -⟩ := mixed_bridge_d hlκ hχ'.1 hκd (two_le_span_of_two_le_card hχ'.1 hχ'.2.1)
    rw [hκg] at hNT
    obtain ⟨c1, c2, c3, c4⟩ := col_caps hlκ hκd hph hrA hrA2
    obtain ⟨d1, d2, d3, d4⟩ := col_caps hlκ hκd hph hχ'.1
      (two_le_span_of_two_le_card hχ'.1 hχ'.2.1)
    have hvr := hw.v_lt
    rw [hκg] at hvr c3 c4 d3 d4
    have hts := hw.t_lt; have hsv := hw.s_le
    set m := span (SkewGluing.rotate A) with hm
    set a := κ.width with ha
    have hHm : H = m * g + a := hRsp.trans hN
    have hmm : span B = m := by
      have e1 : span T = span (κ.compose B) := by
        obtain ⟨v, hv⟩ := hT
        rw [hv, span_translate]; rfl
      have e2 : span B * g + a = m * g + a := by rw [← hNT, ← e1, hTH, hHm]
      exact Nat.eq_of_mul_eq_mul_right hg0 (Nat.add_right_cancel e2)
    have hag : a < g := by
      have := hlκ.width_lt_period; have := hκl.period_toNat_cast
      have : κ.widthZ = (a : ℤ) := rfl
      omega
    have hτσ : τ.toNat ≠ σ.toNat := by omega
    have hCτ : mnA (wordA κ.E) τ.toNat = 1 := by
      rcases Nat.eq_zero_or_pos τ.toNat with h0 | h0
      · rw [h0]; rfl
      · simp only [mnA, h0.ne', if_false]; exact mixWords_A_t hlκ hκd hph h0
    have hCσ : mnA (wordA κ.E) σ.toNat = 1 := by
      simp only [mnA, show σ.toNat ≠ 0 by omega, if_false]; exact mixWords_A_s hlκ hκd hph
    set f : ℕ → ℤ := fun r => mnA (wordA κ.E) r - (if r = τ.toNat then 1 else 0) -
      (if r = σ.toNat then 1 else 0) with hf
    -- a type-(d) parent through `κ` of span `H` has last column period `f`
    have lastCol : ∀ {P E : Diagram}, IsConnectedSkew E → 2 ≤ span E →
        span E = m → P = κ.compose E → ∀ z, H - g < z → z ≤ H → closedY P z = f (z % g) := by
      intro P E hE hE2 hEm hP z h1 h2
      obtain ⟨hNE, -, -⟩ := mixed_bridge_d hlκ hE hκd hE2
      obtain ⟨e1, e2, e3, e4⟩ := col_caps hlκ hκd hph hE hE2
      rw [hκg, hEm] at e3 e4
      rw [hκg, hEm] at hNE
      subst hP
      by_cases h1' : z % g = τ.toNat
      · have e := eq_of_mod_window (m := m) (by omega) hag (by omega) (by omega) h1'
        rw [h1', e, e3]; simp [hf, hCτ, hτσ]
      by_cases h2' : z % g = σ.toNat
      · have e := eq_of_mod_window (m := m) (by omega) hag (by omega) (by omega) h2'
        rw [h2', e, e4]; simp [hf, hCσ, hτσ.symm]
      have := native_col_compose hlκ hκd hph hE hE2 z (by omega)
        (by rw [hκg]; exact h1') (by rw [hκg]; exact h2')
      rw [hκg] at this
      rw [this]; simp [hf, h1', h2']
    have colR := lastCol hrA hrA2 rfl rfl
    have colT : ∀ z, H - g < z → z ≤ H → closedY T z = f (z % g) := by
      intro z h1 h2
      obtain ⟨v, hv⟩ := hT
      change T = SkewGluing.translate v (κ.compose B) at hv
      have hC : IsConnectedSkew (κ.compose B) := hκl.isConnectedSkew_compose hχ'.1
      rw [hv, closedY_translate hC v (by rw [hNT, hmm]; omega)]
      exact lastCol hχ'.1 (two_le_span_of_two_le_card hχ'.1 hχ'.2.1) hmm rfl z h1 h2
    have XS : ∀ x ≤ H, closedX S x = closedY R' (H - x) := fun x hx => (readS x hx).1
    have YS : ∀ x ≤ H, closedY S x = mnB (wordB κ.E) ((H - x) % g) := fun x hx => by
      rw [(readS x hx).2, rowR (H - x) (by rw [← hRsp]; omega)]
    set Bn := mnB (wordB κ.E) with hBn
    -- the two residue identities on `(H - g, H]`
    have i1 : ∀ z, H - g < z → z ≤ H → Bn ((H - z + D) % g) - f (z % g) =
        if z = H - q then 1 else 0 := by
      intro z h1 h2
      have e := (hW (H - z) (by omega)).1
      rw [rowT _ (by omega), XS _ (by omega), show H - (H - z) = z by omega,
        colR z h1 h2, show H - z + D = H - z + D from rfl] at e
      rw [e]
      by_cases hz : z = H - q
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by omega)]
    have i2 : ∀ z, H - g < z → z ≤ H → f (z % g) - Bn ((H - z + D) % g) =
        -(if z = p + D then 1 else 0) := by
      intro z h1 h2
      have e := (hW (z - D) (by omega)).2
      rw [show z - D + D = z by omega, colT z h1 h2, YS _ (by omega),
        show H - (z - D) = H - z + D by omega] at e
      rw [e]
      by_cases hz : z = p + D
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by omega)]
    -- the count forces `q < g`
    have hqg : q < g := by
      by_contra hq
      have hsum : ∑ x ∈ range g, (Bn ((x + D) % g) - f ((H - x) % g)) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx' := mem_range.mp hx
        have := i1 (H - x) (by omega) (by omega)
        rw [show H - (H - x) + D = x + D by omega, if_neg (by omega)] at this
        exact this
      rw [sum_sub_distrib, show ∑ x ∈ range g, Bn ((x + D) % g) = ∑ x ∈ range g, Bn ((D + x) % g)
        from sum_congr rfl fun x _ => by rw [Nat.add_comm], block_sum_shift hg0 Bn D,
        sum_reflect_tail hg0 (by omega) f] at hsum
      simp only [hf, sum_sub_distrib, sum_ite_eq', mem_range] at hsum
      rw [if_pos (by omega), if_pos (by omega)] at hsum
      have hmw := mixWords_sum hlκ hκd hph
      rw [hκg] at hmw
      linarith
    have hpqV : p + q = V := by
      have e1 := i1 (H - q) (by omega) (by omega)
      have e2 := i2 (H - q) (by omega) (by omega)
      rw [if_pos rfl] at e1
      by_contra hne
      rw [if_neg (by omega)] at e2
      linarith
    have hℓj : ℓ + j = H + L := by omega
    have key : ∀ y ≤ H, closedY T y = closedX S (H - y) := by
      intro y hy
      rcases Nat.lt_or_ge (H - L) y with hy1 | hy1
      · have e1 := (hW (y - D) (by omega)).2
        have e2 := (hW (H - y) (by omega)).1
        rw [show y - D + D = y by omega, YS _ (by omega)] at e1
        rw [rowT _ (by omega)] at e2
        rw [show H - (y - D) = H - y + D by omega] at e1
        by_cases hy' : y - D = p
        · rw [if_pos hy'] at e1; rw [if_pos (by omega)] at e2; linarith
        · rw [if_neg hy'] at e1; rw [if_neg (by omega)] at e2; linarith
      · have e1 := (hG (y + L) (by omega) (by omega)).2
        have e2 := (hG (H - y) (by omega) (by omega)).1
        rw [show y + L - L = y by omega, YS _ (by omega)] at e1
        rw [rowT _ (by omega)] at e2
        rw [show H - (y + L) = H - y - L by omega] at e1
        by_cases hy' : y + L = j
        · rw [if_pos hy'] at e1; rw [if_pos (by omega)] at e2; linarith
        · rw [if_neg hy'] at e1; rw [if_neg (by omega)] at e2; linarith
    have hRS : IsConnectedSkew (SkewGluing.rotate S) := isConnectedSkew_rotate hSc
    refine eq_translate_of_bits hRS hTc (by rw [span_rotate]; exact hST) (fun k h1 h2 => ?_)
      (fun k h1 h2 => ?_)
    · change wordA (SkewGluing.rotate S) k = wordA T k
      rw [span_rotate] at h2
      rw [← closedY_interior (P := SkewGluing.rotate S) (by omega) (by rw [span_rotate]; exact h2),
        ← closedY_interior (P := T) (by omega) (by rw [hTH]; exact h2),
        closedY_rotate hSc hSpos h2.le, key k h2.le]
    · change wordB (SkewGluing.rotate S) k = wordB T k
      rw [span_rotate] at h2
      rw [← closedX_interior (P := SkewGluing.rotate S) (by omega) (by rw [span_rotate]; exact h2),
        ← closedX_interior (P := T) (by omega) (by rw [hTH]; exact h2),
        closedX_rotate hSc hSpos h2.le, rowT k (by rw [hTH]; exact h2.le), YS _ (by omega),
        show H - (H - k) = k by omega]
  · -- type (d): the count forces `p < g`
    exfalso
    have hl : K.IsLegalNonempty := ⟨hω, nonempty_of_mixed' hω (Or.inr hcd)⟩
    obtain ⟨σ, τ, hph⟩ := hl.exists_phases
    obtain ⟨hR, hRsp, readT⟩ := rot_read hω hχ'.1 hχ'.2.1 hT
    set R' := K.compose (SkewGluing.rotate B) with hR'
    have hχR : (Chart.mk (SkewGluing.rotate B) K).IsProperLegal := by
      have := hχ'.rotate
      change (Chart.mk (SkewGluing.rotate B) K.rotate.rotate).IsProperLegal at this
      rwa [MarkedInner.rotate_rotate] at this
    have hRof : (Chart.mk (SkewGluing.rotate B) K).IsChartOf R' :=
      ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩
    obtain ⟨-, rowR⟩ := row_native_d hχR hRof hcd hph
    have hRH : span R' = H := by rw [← hRsp, hTH]
    have hgS : g ≤ H := by omega
    have i1 : ∀ x < g, mnB (wordB K.E) ((V - x) % g) - mnA (wordA K.E) x = 0 := by
      intro x hx
      have e := (hW x (by omega)).2
      rw [(readT (x + D) (by omega)).2, hTH, rowR _ (by omega), show H - (x + D) = V - x by omega,
        first_col hχ hS hgS hx, if_neg (by omega)] at e
      simpa using e
    have hsum := sum_congr rfl fun x hx => i1 x (mem_range.mp hx)
    rw [sum_sub_distrib, sum_reflect_tail hg0 (by omega) (mnB (wordB K.E)),
      mixWords_sum hl hcd hph, sum_const_zero] at hsum
    linarith

end SkewRibbonRecognition
