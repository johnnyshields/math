-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CarriedSigned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CarriedSigned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CarriedSigned.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.CrossedCover
import SkewRibbonRecognition.Boundary.TwoWindow
import SkewRibbonRecognition.Children.SignedCuts

/-!
# The carried signed comparison: a divisible shift

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" (`app:boundary`,
`ge:carried-signed`), the first assertion: for carried ordinary or EMPTY charts `S = A ∘_K K`,
`T = B ∘_K K` of span `H = m g + a` satisfying `ge:eq:signed-parameters`, `ge:eq:signed-W` and
`ge:eq:signed-G` in one of their physical orders, `S ≠ T` forces `g ∣ L` or `g ∣ D`
(`carried_signed_dvd`).

* `bridgePhases_unique`: the phases read by the chart bridge depend only on the full marked inner.
* `carried_eq_of_ports`: two carried children whose proper ports agree are equal.
* `no_two_fills`: a filled native word cannot be invariant under one unaligned shift with fill `c`
  and under another with a different fill `c'`; this is the identity
  `1 + [D + L ≡ 0] = [D ≡ 0] + [L ≡ 0]` of the paper, read at the phase.
* `carried_signed_dvd`: if neither shift is divisible by `g`, the two unaligned windows force every
  proper port to one value (when the fills agree, or when `D < g` and the first window alone
  covers), and the children are equal.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- The phases read by the chart bridge depend only on the full marked inner. -/
theorem bridgePhases_unique {ω : MarkedInner} {pX pY pX' pY' : ℕ} (hmix : ¬ ω.case.IsMixed)
    (h : BridgePhases ω pX pY) (h' : BridgePhases ω pX' pY') : pX = pX' ∧ pY = pY' := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨s, t, hph, ha, hb⟩
  · rcases h' with ⟨-, rfl, rfl⟩ | ⟨s', t', hph', -, -⟩
    · exact ⟨rfl, rfl⟩
    · have := width_pos_of_phases hph'; rw [width_zero_of_empty hW] at this; omega
  · rcases h' with ⟨hW, -, -⟩ | ⟨s', t', hph', ha', hb'⟩
    · have := width_pos_of_phases hph; rw [width_zero_of_empty hW] at this; omega
    obtain ⟨rfl, rfl⟩ := isPhases_unique hph hph'
    rcases (show ω.case = .a ∨ ω.case = .b by
        rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hmix ⊢) with
      hc | hc
    · obtain ⟨h1, h2⟩ := ha hc; obtain ⟨h3, h4⟩ := ha' hc; omega
    · obtain ⟨h1, h2⟩ := hb hc; obtain ⟨h3, h4⟩ := hb' hc; omega

/-- **Carried children with equal ports are equal.** -/
theorem carried_eq_of_ports {K : MarkedInner} {A B S T : Diagram}
    (hχS : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχT : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hST : span S = span T) {m a pX pY : ℕ} (hN : span S = m * K.period.toNat + a)
    (ha : a < K.period.toNat) (hm : 2 ≤ m)
    (cXS : PhaseCaps K.period.toNat m a pX (closedX S))
    (cYS : PhaseCaps K.period.toNat m a pY (fun k => 1 - closedY S k))
    (cXT : PhaseCaps K.period.toNat m a pX (closedX T))
    (cYT : PhaseCaps K.period.toNat m a pY (fun k => 1 - closedY T k))
    (hpX : ∀ k, 1 ≤ k → k < m →
      closedX S (k * K.period.toNat + pX) = closedX T (k * K.period.toNat + pX))
    (hpY : ∀ k, 1 ≤ k → k < m →
      closedY S (k * K.period.toNat + pY) = closedY T (k * K.period.toNat + pY)) :
    ∃ u, T = SkewGluing.translate u S := by
  have hω : K.IsLegal := hχS.2.2.2
  set g := K.period.toNat with hg
  have hf : 0 < g := by omega
  have hSc : IsConnectedSkew S := by
    obtain ⟨v, hv⟩ := hS
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχS.1)
  have hTc : IsConnectedSkew T := by
    obtain ⟨v, hv⟩ := hT
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχT.1)
  have hgN : g ≤ span S := by rw [hN]; nlinarith
  have first : ∀ x < g, closedX S x = closedX T x ∧ closedY S x = closedY T x := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [closedX_zero, closedY_zero]
    · obtain ⟨a1, a2⟩ := chart_first_closed hχS hS hgN hx0 hx
      obtain ⟨a3, a4⟩ := chart_first_closed hχT hT (by rw [← hST]; exact hgN) hx0 hx
      exact ⟨a1.trans a3.symm, a2.trans a4.symm⟩
  have hX : ∀ x ≤ m * g + a, closedX S x = closedX T x := by
    refine PhaseWord.eq_of_ports hf cXS.word cXT.word (fun x hx => (first x hx).1)
      (fun x hx hxp => ?_)
    obtain ⟨k, hk, rfl⟩ := exists_phase_index ha hx hxp
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [zero_mul, zero_add, cXS.low, cXT.low]
    rcases Nat.eq_or_lt_of_le hk with rfl | hkm
    · rw [cXS.top, cXT.top]
    exact hpX k hk0 hkm
  have hY : ∀ x ≤ m * g + a, (fun k => 1 - closedY S k) x = (fun k => 1 - closedY T k) x := by
    refine PhaseWord.eq_of_ports hf cYS.word cYT.word
      (fun x hx => by show 1 - closedY S x = 1 - closedY T x; rw [(first x hx).2])
      (fun x hx hxp => ?_)
    obtain ⟨k, hk, rfl⟩ := exists_phase_index ha hx hxp
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [zero_mul, zero_add]; exact cYS.low.trans cYT.low.symm
    rcases Nat.eq_or_lt_of_le hk with rfl | hkm
    · exact cYS.top.trans cYT.top.symm
    show 1 - closedY S _ = 1 - closedY T _
    rw [hpY k hk0 hkm]
  refine eq_translate_of_bits hSc hTc hST (fun k h1 h2 => ?_) (fun k h1 h2 => ?_)
  · change wordA S k = wordA T k
    rw [← closedY_interior (P := S) (by omega) h2,
      ← closedY_interior (P := T) (by omega) (by rw [← hST]; exact h2)]
    have := hY k (by omega)
    beta_reduce at this
    linarith
  · change wordB S k = wordB T k
    rw [← closedX_interior (P := S) (by omega) h2,
      ← closedX_interior (P := T) (by omega) (by rw [← hST]; exact h2)]
    exact hX k (by omega)

/-- `(p + L) mod g = p` only when `g ∣ L`. -/
theorem add_mod_ne_self_of_not_dvd {g p L : ℕ} (hp : p < g) (hL : ¬ g ∣ L) : (p + L) % g ≠ p := by
  intro h
  apply hL
  have h1 : (p + L) % g = (p + 0) % g := by rw [h, add_zero, Nat.mod_eq_of_lt hp]
  have h2 := Nat.ModEq.add_left_cancel' p h1
  exact (Nat.modEq_zero_iff_dvd).1 h2

/-- **No two fills.**  A filled native word invariant under the shift `D` with fill `c` and under
the shift `L` with fill `c' ≠ c`, neither shift divisible by `g`, does not exist. -/
theorem no_two_fills {g p D L : ℕ} {W : ℕ → ℤ} {c c' : ℤ} (hp : p < g) (hD : ¬ g ∣ D)
    (hL : ¬ g ∣ L) (hcc : c ≠ c')
    (h₁ : ∀ r < g, filledNative W p c ((r + D) % g) = filledNative W p c r)
    (h₂ : ∀ r < g, filledNative W p c' ((r + L) % g) = filledNative W p c' r) : False := by
  have hg : 0 < g := by omega
  set G := filledNative W p c with hG
  have hG' : ∀ r, filledNative W p c' r = G r + if r = p then c' - c else 0 := by
    intro r; simp only [hG, filledNative]; split_ifs <;> ring
  have hpL := add_mod_ne_self_of_not_dvd hp hL
  have hpD := add_mod_ne_self_of_not_dvd hp hD
  -- the phase under `L`
  have e1 := h₂ p hp
  rw [hG', hG', ite_eq_right hpL, ite_eq_left rfl, add_zero] at e1
  -- the phase moved by `D`, then by `L`
  set x := (p + D) % g with hx
  have hxg : x < g := Nat.mod_lt _ hg
  have e2 := h₂ x hxg
  rw [hG', hG', ite_eq_right hpD, add_zero] at e2
  have hy : (x + L) % g = ((p + L) % g + D) % g := by
    rw [hx, Nat.add_mod ((p + D) % g), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((p + L) % g), Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  have e3 := h₁ ((p + L) % g) (Nat.mod_lt _ hg)
  have e4 := h₁ p hp
  rw [hy, e3] at e2
  rw [← hx] at e4
  rw [e4] at e2
  have hne : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcc)
  split_ifs at e2 <;> [exact hne (by linarith); exact hne (by linarith)]

/-- **`ge:carried-signed`, the divisible shift.**  Carried ordinary or EMPTY children `S = A ∘_K K`
and `T = B ∘_K K` of span `H` satisfying `ge:eq:signed-parameters` and the two comparisons
`ge:eq:signed-W`, `ge:eq:signed-G` in one of their physical orders are equal, or the period `g` of
`K` divides `D` or `L`. -/
theorem carried_signed_dvd {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hχ' : (Chart.mk B K).IsProperLegal)
    (hmix : ¬ K.case.IsMixed) (hS : (Chart.mk A K).IsChartOf S)
    (hT : (Chart.mk B K).IsChartOf T) (hST : span S = span T)
    {R V L D p q ℓ j e₁ e₂ α β : ℕ} (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hgL : K.period.toNat ≤ L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V)
    (hRj : R ≤ j) (hjH : j ≤ span S)
    (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p))
    (hG₁ : (α = ℓ ∧ β = j) ∨ (α = j ∧ β = ℓ))
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = e₁ then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = β then 1 else 0) :
    (∃ u, T = SkewGluing.translate u S) ∨ K.period.toNat ∣ D ∨ K.period.toNat ∣ L := by
  have hω : K.IsLegal := hχ.2.2.2
  obtain ⟨hN, pX, pY, hrelS, cXS, cYS⟩ := chart_bridge_ordinary hχ hmix hS
  obtain ⟨hNT, pX', pY', hrelT, cXT, cYT⟩ := chart_bridge_ordinary hχ' hmix hT
  obtain ⟨rfl, rfl⟩ := bridgePhases_unique hmix hrelS hrelT
  set g := K.period.toNat with hgdef
  set a := K.width with hadef
  change span S = span A * g + a at hN
  change span T = span B * g + a at hNT
  have hg2 : 2 ≤ g := by
    have hc := hω.period_toNat_cast
    have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    by_cases hW : K.W = ∅
    · have h1 := (show K.IsLegalEmpty from ⟨hω, hW⟩).span_eq
      omega
    · have hl : K.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
      have := hl.width_lt_period
      have := hl.width_pos
      omega
  have hag : a < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have := hω.period_toNat_cast
    have : K.widthZ = (a : ℤ) := rfl
    omega
  have hmm : span B = span A := by
    rw [hN, hNT] at hST
    exact (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hST)).symm
  set m := span A with hmdef
  rw [hmm] at cXT cYT
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hpX := cXS.le
  have hpY := cYS.le
  have hHV : span S = V + D := by omega
  by_cases hTS : ∃ u, T = SkewGluing.translate u S
  · exact Or.inl hTS
  by_cases hgD : g ∣ D
  · exact Or.inr (Or.inl hgD)
  by_cases hgLd : g ∣ L
  · exact Or.inr (Or.inr hgLd)
  exfalso
  apply hTS
  have hSc : IsConnectedSkew S := by
    obtain ⟨v, hv⟩ := hS
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχ.1)
  have hgN : g ≤ span S := by rw [hN]; nlinarith
  have firstX : ∀ x < g, closedX S x = closedX T x := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [closedX_zero]
    · exact (chart_first_closed hχ hS hgN hx0 hx).1.trans
        (chart_first_closed hχ' hT (by rw [← hST]; exact hgN) hx0 hx).1.symm
  -- the first window
  obtain ⟨c, -, w1X, w1Y, w1X', w1Y', f1, -, -⟩ := window_ports cXS cYS cXT cYT hg2 hm2 hag hDpos
    (V := V) (eX := e₁) (eY := e₂) (by omega)
    (by rcases hW₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> omega)
    (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
    (by rcases hW₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
    (fun x hx => (hW x hx).1) (fun x hx => (hW x hx).2)
    (add_mod_ne_self_of_not_dvd (by omega) hgD) (add_mod_ne_self_of_not_dvd (by omega) hgD)
  have hsub : ∀ k, 1 ≤ k → k < m → g ≤ k * g ∧ k * g + g ≤ m * g := fun k h1 h2 =>
    ⟨Nat.le_mul_of_pos_left g h1, by
      have := Nat.mul_le_mul_right g (show k + 1 ≤ m from h2)
      rwa [Nat.add_mul, Nat.one_mul] at this⟩
  have mph : ∀ k r, r < g → (k * g + r) % g = r := fun k r h => mod_phase h
  have hHm : span S = m * g + a := hN
  by_cases hDg : D < g
  · -- the first window covers every proper port
    refine carried_eq_of_ports hχ hS hχ' hT hST hHm hag hm2 cXS cYS cXT cYT
      (fun k hk1 hkm => ?_) (fun k hk1 hkm => ?_)
    · obtain ⟨h1, h2⟩ := hsub k hk1 hkm
      rw [w1X _ (by omega) (mph k _ (by omega)) (by omega) (by omega),
        w1X' _ (by omega) (by omega) (mph k _ (by omega)) (by omega) (by omega)]
    · obtain ⟨h1, h2⟩ := hsub k hk1 hkm
      rw [w1Y _ (by omega) (mph k _ (by omega)) (by omega) (by omega),
        w1Y' _ (by omega) (by omega) (mph k _ (by omega)) (by omega) (by omega)]
  -- the second window, from `T` to `S` under the shift `L`
  have cX2 : ∀ x ≤ m * g + a - L,
      closedX S (x + L) - closedX T x = if x = α - L then 1 else 0 := by
    intro x hx
    have h := (hG (x + L) (by omega) (by omega)).1
    rw [show x + L - L = x by omega] at h
    by_cases h1 : x = α - L
    · rw [ite_eq_left h1, ite_eq_left (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)] at *
      linarith
    · rw [ite_eq_right h1, ite_eq_right (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)] at *
      linarith
  have cY2 : ∀ x ≤ m * g + a - L,
      closedY S (x + L) - closedY T x = -(if x = β - L then 1 else 0) := by
    intro x hx
    have h := (hG (x + L) (by omega) (by omega)).2
    rw [show x + L - L = x by omega] at h
    by_cases h1 : x = β - L
    · rw [ite_eq_left h1, ite_eq_left (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)] at *
      linarith
    · rw [ite_eq_right h1, ite_eq_right (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)] at *
      linarith
  obtain ⟨c', -, w2X, w2Y, w2X', w2Y', f2, -, -⟩ := window_ports cXT cYT cXS cYS hg2 hm2 hag
    (show 0 < L by omega) (V := m * g + a - L) (eX := α - L) (eY := β - L) (by omega)
    (by rcases hG₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [right; left] <;> omega)
    (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
    (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega) cX2 cY2
    (add_mod_ne_self_of_not_dvd (by omega) hgLd) (add_mod_ne_self_of_not_dvd (by omega) hgLd)
  by_cases hcc : c = c'
  · subst hcc
    refine carried_eq_of_ports hχ hS hχ' hT hST hHm hag hm2 cXS cYS cXT cYT
      (fun k hk1 hkm => ?_) (fun k hk1 hkm => ?_)
    · obtain ⟨h1, h2⟩ := hsub k hk1 hkm
      have mp := mph k pX (by omega)
      have e1 : closedX S (k * g + pX) = c := by
        by_cases hx : k * g + pX ≤ V
        · exact w1X _ hx mp (by omega) (by omega)
        · exact w2X' _ (by omega) (by omega) mp (by omega) (by omega)
      have e2 : closedX T (k * g + pX) = c := by
        by_cases hy : D ≤ k * g + pX
        · exact w1X' _ hy (by omega) mp (by omega) (by omega)
        · exact w2X _ (by omega) mp (by omega) (by omega)
      rw [e1, e2]
    · obtain ⟨h1, h2⟩ := hsub k hk1 hkm
      have mp := mph k pY (by omega)
      have e1 : closedY S (k * g + pY) = c := by
        by_cases hx : k * g + pY ≤ V
        · exact w1Y _ hx mp (by omega) (by omega)
        · exact w2Y' _ (by omega) (by omega) mp (by omega) (by omega)
      have e2 : closedY T (k * g + pY) = c := by
        by_cases hy : D ≤ k * g + pY
        · exact w1Y' _ hy (by omega) mp (by omega) (by omega)
        · exact w2Y _ (by omega) mp (by omega) (by omega)
      rw [e1, e2]
  · -- two different fills: the commuting translations
    have hfill : ∀ (c₀ : ℤ) (r : ℕ), r < g →
        filledNative (closedX T) pX c₀ r = filledNative (closedX S) pX c₀ r := by
      intro c₀ r hr; unfold filledNative; rw [firstX r hr]
    exfalso
    refine no_two_fills (W := closedX S) (p := pX) (by omega) hgD hgLd hcc (fun r hr => ?_)
      (fun r hr => ?_)
    · rw [← hfill c _ (Nat.mod_lt _ (by omega))]; exact f1 r hr
    · rw [f2 r hr, hfill c' r hr]

/-! ### Decoding the parent from the signed cuts -/

/-- **The signed cuts decode the parent** (`Recovery from the generic words` at the cuts
`ge:eq:signed-cuts`).  If both children carry proper charts through one full legal ordinary,
EMPTY or type-(d) marked inner `M` whose period divides `L`, and the deleted row `ℓ` lies in
`[L, H)` while the deleted column `j` lies at or above `L`, then `J` is a proper composition through
`M` itself, strictly larger than both factors. -/
theorem signed_decode {J S T : Diagram} {H L j ℓ : ℕ} (hJ : IsConnectedSkew J)
    (hc : SignedCuts J H L j ℓ S T) (hLℓ : L ≤ ℓ) (hℓH : ℓ < H) (hLj : L ≤ j)
    {M : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS M).IsProperLegal) (hSc : (Chart.mk DS M).IsChartOf S)
    (hχT : (Chart.mk DT M).IsProperLegal) (hTc : (Chart.mk DT M).IsChartOf T)
    (hcase : ¬ M.case.IsMixed ∨ M.case = .d) (hf : 2 ≤ M.period) (hfL : M.period.toNat ∣ L) :
    ∃ A : Diagram, (Chart.mk A M).IsProperLegal ∧ (Chart.mk A M).IsChartOf J ∧
      A.card < J.card ∧ M.E.card < J.card := by
  have hω : M.IsLegal := hχS.2.2.2
  set f := M.period.toNat with hfdef
  have hG : (f : ℤ) = M.period := period_toNat hω
  have hNS := hc.spanS
  have hNT := hc.spanT
  have hNP : span J = H + L := by have := hc.span_L; omega
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hNSz : (H : ℤ) = (span DS : ℕ) * M.period + M.widthZ := by
    obtain ⟨v, hv⟩ := hSc
    change S = SkewGluing.translate v (M.compose DS) at hv
    rw [← hNS, hv, span_translate]; exact span_compose hχS.1 hω
  obtain ⟨l, hl⟩ := hfL
  have hfpos : (0 : ℤ) < M.period := by omega
  have hmS : 2 ≤ span DS := two_le_span_of_two_le_card hχS.1 hχS.2.1
  have hNPz : (span J : ℤ) = ((span DS + l : ℕ) : ℤ) * M.period + M.widthZ := by
    rw [hNP]; push_cast; rw [hl]; push_cast; rw [hG]; unfold widthZ at hNSz ⊢; linarith
  have resL : ∀ n : ℕ, ((n + L : ℕ) : ℤ) % M.period = (n : ℤ) % M.period := by
    intro n
    rw [hl]; push_cast; rw [hG, show (n : ℤ) + M.period * l = n + M.period * l by ring,
      Int.add_mul_emod_self_left]
  have hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span J : ℤ) →
      (k % M.period ∉ holesB M.case s t →
        Xw J k = Xw M.E (natPos M.period (span DS + l : ℕ) k)) ∧
      (k % M.period ∉ holesA M.case s t →
        Yw J k = Yw M.E (natPos M.period (span DS + l : ℕ) k)) := by
    intro k hk0 hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    rw [Xw_natCast, Yw_natCast]
    have hnN : n ≤ H + L := by rw [← hNP]; exact_mod_cast hk
    have hb := natPos_bounds (f := M.period) (m := (span DS + l : ℕ)) (k := n) hfpos
      (show (0 : ℤ) ≤ M.width by positivity) (by unfold widthZ at hNPz; rw [← hNPz]; exact hk)
    have hm := natPos_mod (f := M.period) (m := (span DS + l : ℕ)) (show (0 : ℤ) ≤ n by positivity)
    have onT : L ≤ n → n - L ≤ H → ((n : ℤ) % M.period ∉ holesB M.case s t → n ≠ ℓ →
        closedX J n = Xw M.E (natPos M.period (span DS + l : ℕ) n)) ∧
        ((n : ℤ) % M.period ∉ holesA M.case s t →
          closedY J n = Yw M.E (natPos M.period (span DS + l : ℕ) n)) := by
      intro hnL hnH
      have hres : ((n - L : ℕ) : ℤ) % M.period = (n : ℤ) % M.period := by
        have := resL (n - L); rw [Nat.sub_add_cancel hnL] at this; exact this.symm
      have hTn := chart_native_at hχT hTc hcase hf hph (n := n - L) (by rw [hNT]; exact hnH)
        hb.1 hb.2 (by rw [hm, hres])
      have e1 := hc.cutXT (n - L) hnH
      have e2 := hc.cutYT (n - L) hnH
      rw [Nat.sub_add_cancel hnL] at e1 e2
      refine ⟨fun h hnℓ => ?_, fun h => ?_⟩
      · rw [ite_eq_right hnℓ, sub_zero] at e1
        rw [← e1]; exact hTn.1 (by rwa [hres])
      · rw [← e2]; exact hTn.2 (by rwa [hres])
    rcases Nat.lt_or_ge H n with hHn | hnH
    · obtain ⟨h1, h2⟩ := onT (by omega) (by omega)
      exact ⟨fun h => h1 h (by omega), h2⟩
    · have hSn := chart_native_at hχS hSc hcase hf hph (n := n) (by omega) hb.1 hb.2 hm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← hc.cutXS n hnH]; exact hSn.1 h
      · by_cases hnj : n = j
        · exact (onT (by omega) (by omega)).2 h
        · have := hc.cutYS n hnH
          rw [ite_eq_right hnj, sub_zero] at this
          rw [← this]; exact hSn.2 h
  obtain ⟨A, hA, hspA, ⟨u, hu⟩, -, -, hsz, -⟩ := decoder hω hf hph hJ (by omega) hNPz hnat
  obtain ⟨hA2, -, hAP, hEP⟩ := hsz (le_trans hmS (Nat.le_add_right _ _))
  exact ⟨A, ⟨hA, hA2, hχS.2.2.1, hω⟩, ⟨u, hu⟩, hAP, hEP⟩

end SkewRibbonRecognition
