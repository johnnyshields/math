-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CarriedFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CarriedFold.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CarriedFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.InnerFold
import SkewRibbonRecognition.BoundaryApp.EndpointNative

/-!
# The carried signed comparison: the fold

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" (`app:boundary`,
`ge:carried-signed`), the construction at `d ≥ 2`: one shift is divisible by the period `g` of `K`
and the other makes both completed native words constant on the classes modulo
`d = gcd(g, L, D)`; one physical fold of `K` (none when `d = g`) constructs a full legal marked root
of period `d` on `S`, `T` and on their actual parent `J`, whose cut words are those of
`ge:eq:signed-cuts`.

* `chart_untranslate`: a chart through a translated inner is a chart through the inner.
* `fold_of_periodic`: if the completed native words of a carried ordinary or EMPTY inner are
  `ρ`-periodic on `ℤ/gℤ`, with `d = gcd(ρ, g)`, `2 ≤ d < g` and `d ∣ L`, the ordinary or empty
  residue fold of `K`, lifted to both children, decodes `J` at period `d`.
* `caps_of_coprime`: the gcd-one cap test.  Filled native words periodic under a shift coprime to
  `g` are constant, and the constant fixes both phases at `0` or the top `a`.
* `carried_signed_fold`: the assembly.  With `S ≠ T`, the parent `J` has an actual proper legal
  chart of period `d` dividing `L` and `D`, or `d = 1` and the cap tests give `p = V`, `q = 0`
  (`g ∣ L`), or `ℓ = L`, `j = H` with constant native words (`g ∤ L`).

**Differs from the paper's route.**  The paper normalizes a type-(b) lower chart to type (a) by
antitransposing the whole comparison before this proposition.  Here the comparison is used in its
physical order for every ordinary type: only the residue fold of the inner needs type (a), and it
is applied to the antitransposed inner and transported back (`fold_inner_any`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- A chart through a translated inner is a chart through the inner. -/
theorem chart_untranslate {χ : Chart} {ω : MarkedInner} {u : ℤ × ℤ} {F : Diagram}
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) (hω : χ.ω = ω.translate u) :
    (Chart.mk χ.D ω).IsProperLegal ∧ (Chart.mk χ.D ω).IsChartOf F := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  rw [hω] at h3 h4
  refine ⟨⟨h1, h2, ?_, ?_⟩, ?_⟩
  · change 2 ≤ ω.E.card
    change 2 ≤ (SkewGluing.translate u ω.E).card at h3
    rwa [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective u)] at h3
  · have := isLegal_translate (-u) h4
    rwa [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at this
  · obtain ⟨v, hv⟩ := hF
    refine ⟨v + u, ?_⟩
    change F = SkewGluing.translate v (χ.ω.compose χ.D) at hv
    change F = SkewGluing.translate (v + u) (ω.compose χ.D)
    rw [hv, hω, MarkedInner.compose_translate, SkewGluing.translate_translate]

/-- The two closed words of a carried pair agree on the first period. -/
theorem carried_first {K : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hST : span S = span T) (hgN : K.period.toNat ≤ span S) :
    ∀ x < K.period.toNat, closedX T x = closedX S x ∧ closedY T x = closedY S x := by
  intro x hx
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [closedX_zero, closedY_zero]
  · obtain ⟨a1, a2⟩ := chart_first_closed hχ hS hgN hx0 hx
    obtain ⟨a3, a4⟩ := chart_first_closed hχ' hT (by rw [← hST]; exact hgN) hx0 hx
    exact ⟨a3.trans a1.symm, a4.trans a2.symm⟩

/-- **The fold, from periodic completed words.**  Let `S`, `T` carry proper charts through one
legal ordinary or EMPTY inner `K` of period `g`, cut from `J` as in
`ge:eq:signed-cuts`.  If the row word of `S` filled by `c` at its phase `pX` and the column word
filled by `c` at its phase `pY` are `ρ`-periodic on `ℤ/gℤ`, `d = gcd(ρ, g)`, `2 ≤ d < g`,
`d ∣ L`, then `J` has an actual proper legal chart of period `d` through an ordinary or EMPTY
inner. -/
theorem fold_of_periodic {K : MarkedInner} {A B S T J : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hS : (Chart.mk A K).IsChartOf S)
    (hχ' : (Chart.mk B K).IsProperLegal) (hT : (Chart.mk B K).IsChartOf T)
    (hmix : ¬ K.case.IsMixed) {pX pY : ℕ} (hrel : BridgePhases K pX pY)
    (hJ : IsConnectedSkew J) {H L j ℓ : ℕ} (hc : SignedCuts J H L j ℓ S T) (hLℓ : L ≤ ℓ)
    (hℓH : ℓ < H) (hLj : L ≤ j) {ρ : ℕ} {c : ℤ} (hc01 : c = 0 ∨ c = 1)
    (hX : ∀ r < K.period.toNat, filledNative (closedX S) pX c ((r + ρ) % K.period.toNat) =
      filledNative (closedX S) pX c r)
    (hY : ∀ r < K.period.toNat, filledNative (closedY S) pY c ((r + ρ) % K.period.toNat) =
      filledNative (closedY S) pY c r)
    (hd2 : 2 ≤ Nat.gcd ρ K.period.toNat) (hdg : Nat.gcd ρ K.period.toNat < K.period.toNat)
    (hdL : Nat.gcd ρ K.period.toNat ∣ L) :
    ∃ M : MarkedInner, ∃ AJ : Diagram, (Chart.mk AJ M).IsProperLegal ∧
      (Chart.mk AJ M).IsChartOf J ∧ M.period = Nat.gcd ρ K.period.toNat ∧ ¬ M.case.IsMixed := by
  have hω : K.IsLegal := hχ.2.2.2
  set g := K.period.toNat with hgdef
  set d := Nat.gcd ρ g with hddef
  have hg0 : 0 < g := by omega
  have hd0 : 0 < d := by omega
  have hdvd : d ∣ g := Nat.gcd_dvd_right _ _
  obtain ⟨hN, -⟩ := chart_bridge_ordinary hχ hmix hS
  change span S = span A * g + K.width at hN
  have hm2 := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hgN : g ≤ span S := by rw [hN]; nlinarith
  have hSc : IsConnectedSkew S := by
    obtain ⟨v, hv⟩ := hS
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχ.1)
  have firstS : ∀ z, 1 ≤ z → z < g → closedX S z = wordB K.E z ∧ closedY S z = wordA K.E z :=
    fun z h1 h2 => chart_first_closed hχ hS hgN h1 h2
  have binX := closedX_binary hSc
  have binY := closedY_binary hSc
  have cX := classConst_of_shift hg0 hX
  have cY := classConst_of_shift hg0 hY
  -- the fold of `K`
  have hfold : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf K.E ∧ ψ.period = d ∧
      ¬ ψ.ω.case.IsMixed := fold_inner_any hχ hS hmix hrel hc01 hX hY hd2 hdg
  obtain ⟨ψ, hψ, hψE, hψper, hψmix⟩ := hfold
  have hdvdZ : ψ.period ∣ (Chart.mk A K).period := by
    rw [hψper]
    change (d : ℤ) ∣ K.period
    rw [← hω.period_toNat_cast]
    exact_mod_cast hdvd
  obtain ⟨χS, -, -, uS, hχS, hSc', hωS, -, -, -, -, -⟩ := exists_lifted_chart hχ hψ hS hψE hdvdZ
  obtain ⟨χT, -, -, uT, hχT, hTc', hωT, -, -, -, -, -⟩ :=
    exists_lifted_chart (χ := Chart.mk B K) hχ' hψ hT hψE hdvdZ
  obtain ⟨hS1, hS2⟩ := chart_untranslate hχS hSc' hωS
  obtain ⟨hT1, hT2⟩ := chart_untranslate hχT hTc' hωT
  have hf2 : 2 ≤ ψ.ω.period := by
    change 2 ≤ ψ.period; rw [hψper]; exact_mod_cast hd2
  have hψd : ψ.ω.period.toNat = d := by
    change ψ.period.toNat = d; rw [hψper]; simp
  obtain ⟨AJ, h1, h2, -, -⟩ := signed_decode hJ hc hLℓ hℓH hLj hS1 hS2 hT1 hT2 (Or.inl hψmix) hf2
    (by rw [hψd]; exact hdL)
  exact ⟨ψ.ω, AJ, h1, h2, hψper, hψmix⟩

/-- Agreement of two filled words that coincide on the residues is periodicity of either. -/
theorem periodic_of_agree {g u p : ℕ} {U V : ℕ → ℤ} {c : ℤ} (hg : 0 < g)
    (hUV : ∀ r < g, U r = V r) (h : ShiftAgrees g u (filledNative U p c) (filledNative V p c)) :
    ∀ r < g, filledNative U p c ((r + u) % g) = filledNative U p c r := by
  intro r hr
  rw [← h r hr]
  unfold filledNative
  rw [hUV _ (Nat.mod_lt _ hg)]

theorem gcd_eq_of_dvd_left {g L D : ℕ} (h : g ∣ L) : Nat.gcd D g = Nat.gcd g (Nat.gcd L D) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans h) (Nat.gcd_dvd_left _ _))
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _)

theorem gcd_eq_of_dvd_right {g L D : ℕ} (h : g ∣ D) : Nat.gcd L g = Nat.gcd g (Nat.gcd L D) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans h))
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _)

/-- **The gcd-one cap test.**  Filled native words of a chart's parent that are periodic under a
shift coprime to `g` are constant; a constant row fill `0` puts the row phase at the top `a` and
the column phase at `0`, a constant fill `1` the reverse. -/
theorem caps_of_coprime {g m a pX pY ρ : ℕ} {X Y : ℕ → ℤ} (hg : 0 < g) (ha : a < g)
    (hpX : pX ≤ a) (hpY : pY ≤ a) (wX : PhaseWord g (m * g + a) pX X)
    (wY : PhaseWord g (m * g + a) pY (fun k => 1 - Y k)) (X0 : X 0 = 0) (Y0 : Y 0 = 1)
    (XH : X (m * g + a) = 1) (YH : Y (m * g + a) = 0) {c : ℤ}
    (hX : ∀ r < g, filledNative X pX c ((r + ρ) % g) = filledNative X pX c r)
    (hY : ∀ r < g, filledNative Y pY c ((r + ρ) % g) = filledNative Y pY c r)
    (hcop : Nat.gcd ρ g = 1) :
    (∀ r < g, filledNative X pX c r = c) ∧ (∀ r < g, filledNative Y pY c r = c) ∧
      (c = 0 → pX = a ∧ pY = 0) ∧ (c = 1 → pX = 0 ∧ pY = a) := by
  have cX := classConst_of_shift hg hX
  have cY := classConst_of_shift hg hY
  rw [hcop] at cX cY
  have fX : ∀ r < g, filledNative X pX c r = c := fun r hr => by
    rw [cX r pX hr (by omega) (by simp [Nat.mod_one])]; simp [filledNative]
  have fY : ∀ r < g, filledNative Y pY c r = c := fun r hr => by
    rw [cY r pY hr (by omega) (by simp [Nat.mod_one])]; simp [filledNative]
  have hHa : (m * g + a) % g = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have topX : a ≠ pX → X a = 1 := fun h => by
    rw [← XH]; exact (wX.native_eq (by omega) le_rfl (by rw [hHa, Nat.mod_eq_of_lt ha])
      (by rw [Nat.mod_eq_of_lt ha]; exact h))
  have topY : a ≠ pY → Y a = 0 := fun h => by
    have := wY.native_eq (x := a) (y := m * g + a) (by omega) le_rfl
      (by rw [hHa, Nat.mod_eq_of_lt ha]) (by rw [Nat.mod_eq_of_lt ha]; exact h)
    beta_reduce at this; linarith
  have vX : ∀ r < g, r ≠ pX → X r = c := fun r hr h => by
    have := fX r hr; simp only [filledNative, if_neg h] at this; exact this
  have vY : ∀ r < g, r ≠ pY → Y r = c := fun r hr h => by
    have := fY r hr; simp only [filledNative, if_neg h] at this; exact this
  refine ⟨fX, fY, fun hc => ⟨?_, ?_⟩, fun hc => ⟨?_, ?_⟩⟩
  · by_contra h; have := vX a ha (Ne.symm h); rw [topX (Ne.symm h)] at this; omega
  · by_contra h; have := vY 0 hg (Ne.symm h); omega
  · by_contra h; have := vX 0 hg (Ne.symm h); omega
  · by_contra h; have := vY a ha (Ne.symm h); rw [topY (Ne.symm h)] at this; omega

/-- The order facts of `ge:eq:signed-parameters` used by the cap tests. -/
theorem signed_order {H L R V D ℓ j : ℕ} (hRV : H + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V) (hRj : R ≤ j) : L < j ∧ L ≤ H := by omega

/-- The first-window cap equations at gcd one give `p = V`, `q = 0` in either physical order. -/
theorem cap_first {a pX pY V p q e₁ e₂ L : ℕ} {c : ℤ} (hc : c = 0 ∨ c = 1)
    (k0 : c = 0 → e₁ + a = V + pX ∧ e₂ = pY) (k1 : c = 1 → e₁ = pX ∧ e₂ + a = V + pY)
    (q0 : c = 0 → pX = a ∧ pY = 0) (q1 : c = 1 → pX = 0 ∧ pY = a)
    (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p)) (hL : 0 < L) (hLp : L ≤ p) :
    p = V ∧ q = 0 := by
  rcases hc with rfl | rfl
  · obtain ⟨e1, e2⟩ := k0 rfl; obtain ⟨e3, e4⟩ := q0 rfl
    rcases hW₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · obtain ⟨e1, e2⟩ := k1 rfl; obtain ⟨e3, e4⟩ := q1 rfl
    rcases hW₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The shared-window cap equations at gcd one give `ℓ = L`, `j = H`, with fill one exactly in
the normal order. -/
theorem cap_shared {a pX pY V H L ℓ j α β : ℕ} {c : ℤ} (hc : c = 0 ∨ c = 1)
    (k0 : c = 0 → α - L + a = V + pX ∧ β - L = pY) (k1 : c = 1 → α - L = pX ∧ β - L + a = V + pY)
    (q0 : c = 0 → pX = a ∧ pY = 0) (q1 : c = 1 → pX = 0 ∧ pY = a)
    (hG₁ : (α = ℓ ∧ β = j) ∨ (α = j ∧ β = ℓ)) (hV : V + L = H) (hLℓ : L ≤ ℓ) (hLj : L < j)
    (hjH : j ≤ H) (hℓH : ℓ < H) :
    ℓ = L ∧ j = H ∧ (α = ℓ → c = 1 ∧ pX = 0 ∧ pY = a) ∧ (α = j → c = 0 ∧ pY = 0) := by
  rcases hc with rfl | rfl
  · obtain ⟨e1, e2⟩ := k0 rfl; obtain ⟨e3, e4⟩ := q0 rfl
    rcases hG₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · obtain ⟨e1, e2⟩ := k1 rfl; obtain ⟨e3, e4⟩ := q1 rfl
    rcases hG₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A constant filled native word gives the constant at every native position of both carried
words. -/
theorem native_const {g H p : ℕ} {US UT : ℕ → ℤ} {c : ℤ} (hg : 0 < g)
    (wS : PhaseWord g H p US) (wT : PhaseWord g H p UT) (hST : ∀ r < g, UT r = US r)
    (hF : ∀ r < g, filledNative US p c r = c) {x : ℕ} (hx : x ≤ H) (hxp : x % g ≠ p) :
    US x = c ∧ UT x = c := by
  have hxg : x % g < g := Nat.mod_lt _ hg
  have v : US (x % g) = c := by
    have := hF _ hxg; simp only [filledNative, if_neg hxp] at this; exact this
  have hle : x % g ≤ H := (Nat.mod_le _ _).trans hx
  refine ⟨?_, ?_⟩
  · rw [wS.native_eq hx hle (by rw [Nat.mod_mod]) hxp, v]
  · rw [wT.native_eq hx hle (by rw [Nat.mod_mod]) hxp, hST _ hxg, v]

set_option maxHeartbeats 400000 in
/-- **`ge:carried-signed`.**  Let carried ordinary or EMPTY children `S = A ∘_K K`, `T = B ∘_K K`
of span `H` (type (a), type (b) or EMPTY), be the cut children
`ge:eq:signed-cuts` of a connected parent `J` and satisfy `ge:eq:signed-parameters` and the two
comparisons `ge:eq:signed-W`, `ge:eq:signed-G` in one of their physical orders.  Put
`d = gcd(g, L, D)`.  Then `S = T`, or `J` has an actual proper legal ordinary or EMPTY chart of
period `d ≥ 2` with `d ∣ L` and `d ∣ D` (by one fold of `K`, or by `K` itself when `d = g`), or
`d = 1` and the gcd-one cap tests hold: when `g ∣ L` the first-window caps give `p = V`, `q = 0`;
when `g ∤ L` the shared caps give `ℓ = L`, `j = H`, with every native row and column bit one in
the normal shared order and every native column bit zero in the exchanged one. -/
theorem carried_signed_fold {K : MarkedInner} {A B S T J : Diagram}
    (hχ : (Chart.mk A K).IsProperLegal) (hχ' : (Chart.mk B K).IsProperLegal)
    (hmix : ¬ K.case.IsMixed) (hS : (Chart.mk A K).IsChartOf S)
    (hT : (Chart.mk B K).IsChartOf T) (hJ : IsConnectedSkew J)
    {R V L D p q ℓ j e₁ e₂ α β : ℕ} (hc : SignedCuts J (span S) L j ℓ S T)
    (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hgL : K.period.toNat ≤ L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V)
    (hRj : R ≤ j) (hjH : j ≤ span S)
    (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p))
    (hG₁ : (α = ℓ ∧ β = j) ∨ (α = j ∧ β = ℓ))
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = e₁ then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = β then 1 else 0) :
    (∃ u, T = SkewGluing.translate u S) ∨
      (∃ (M : MarkedInner) (AJ : Diagram), (Chart.mk AJ M).IsProperLegal ∧
        (Chart.mk AJ M).IsChartOf J ∧ M.period = Nat.gcd K.period.toNat (Nat.gcd L D) ∧
        2 ≤ Nat.gcd K.period.toNat (Nat.gcd L D) ∧ ¬ M.case.IsMixed) ∨
      (K.period.toNat ∣ L ∧ p = V ∧ q = 0) ∨
      (ℓ = L ∧ j = span S ∧ ¬ K.period.toNat ∣ L ∧
        (α = ℓ → ∀ x ≤ span S, (x % K.period.toNat ≠ 0 → closedX S x = 1 ∧ closedX T x = 1) ∧
          (x % K.period.toNat ≠ K.width → closedY S x = 1 ∧ closedY T x = 1)) ∧
        (α = j → ∀ x ≤ span S, x % K.period.toNat ≠ 0 → closedY S x = 0 ∧ closedY T x = 0)) := by
  have hω : K.IsLegal := hχ.2.2.2
  have hST : span S = span T := by rw [hc.spanS, hc.spanT]
  rcases carried_signed_dvd hχ hχ' hmix hS hT hST hRV hD hDpos hgL hLp hpq hLℓ hℓV hRj hjH hW₁ hG₁
    hW hG with hTS | hgD | hgLd
  · exact Or.inl hTS
  all_goals
    obtain ⟨hN, pX, pY, hrelS, cXS, cYS⟩ := chart_bridge_ordinary hχ hmix hS
    obtain ⟨hNT, pX', pY', hrelT, cXT, cYT⟩ := chart_bridge_ordinary hχ' hmix hT
    obtain ⟨rfl, rfl⟩ := bridgePhases_unique hmix hrelS hrelT
  all_goals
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
    rw [hmm] at cXT cYT
    have hm2 : 2 ≤ span A := two_le_span_of_two_le_card hχ.1 hχ.2.1
    have hpX := cXS.le
    have hpY := cYS.le
    have hHV : span S = V + D := by omega
    have hgN : g ≤ span S := by rw [hN]; nlinarith
    have first := carried_first hχ hS hχ' hT hST hgN
    have hfX : ∀ r < g, closedX S r = closedX T r := fun r hr => (first r hr).1.symm
    have hfY : ∀ r < g, (fun k => 1 - closedY S k) r = (fun k => 1 - closedY T k) r :=
      fun r hr => by simp only; rw [(first r hr).2]
    have hf2 : 2 ≤ K.period := by have := hω.period_toNat_cast; omega
    have hLℓ' : ℓ < span S := by omega
    have hLj : L ≤ j := by omega
    have hN' : span S = span A * g + a := hN
  · -- `g ∣ D`
    have hDg : g ≤ D := Nat.le_of_dvd hDpos hgD
    by_cases hgLd : g ∣ L
    · -- `d = g`: the original mark, no fold
      have hd : Nat.gcd g (Nat.gcd L D) = g :=
        Nat.gcd_eq_left (Nat.dvd_gcd hgLd hgD)
      obtain ⟨AJ, h1, h2, -, -⟩ := signed_decode hJ hc hLℓ hLℓ' hLj hχ hS hχ' hT (Or.inl hmix) hf2
        hgLd
      exact Or.inr (Or.inl ⟨K, AJ, h1, h2, by rw [hd, hω.period_toNat_cast], by rw [hd]; exact hg2,
        hmix⟩)
    -- `g ∤ L`: the second window
    have cX2 : ∀ x ≤ span A * g + a - L,
        closedX S (x + L) - closedX T x = if x = α - L then 1 else 0 := by
      intro x hx
      have h := (hG (x + L) (by omega) (by omega)).1
      rw [show x + L - L = x by omega] at h
      by_cases h1 : x = α - L
      · rw [ite_eq_left h1, ite_eq_left (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)] at *
        linarith
      · rw [ite_eq_right h1, ite_eq_right (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)] at *
        linarith
    have cY2 : ∀ x ≤ span A * g + a - L,
        closedY S (x + L) - closedY T x = -(if x = β - L then 1 else 0) := by
      intro x hx
      have h := (hG (x + L) (by omega) (by omega)).2
      rw [show x + L - L = x by omega] at h
      by_cases h1 : x = β - L
      · rw [ite_eq_left h1, ite_eq_left (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)] at *
        linarith
      · rw [ite_eq_right h1, ite_eq_right (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)] at *
        linarith
    obtain ⟨c', hc01, -, -, -, -, f2, f2', k0', k1'⟩ := window_ports cXT cYT cXS cYS hg2 hm2 hag
      (show 0 < L by omega) (V := span A * g + a - L) (eX := α - L) (eY := β - L) (by omega)
      (by rcases hG₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [right; left] <;> omega)
      (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
      (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega) cX2 cY2
      (add_mod_ne_self_of_not_dvd (by omega) hgLd) (add_mod_ne_self_of_not_dvd (by omega) hgLd)
    have hX : ∀ r < g, filledNative (closedX S) pX c' ((r + L) % g) =
        filledNative (closedX S) pX c' r := by
      intro r hr
      rw [f2 r hr]; unfold filledNative; rw [hfX r hr]
    have hY : ∀ r < g, filledNative (closedY S) pY c' ((r + L) % g) =
        filledNative (closedY S) pY c' r := by
      intro r hr
      have e := f2' r hr
      rw [filledNative_compl, filledNative_compl] at e
      have e' : filledNative (closedY S) pY c' ((r + L) % g) =
          filledNative (closedY T) pY c' r := by
        linarith
      rw [e']; unfold filledNative; rw [(first r hr).2]
    have hdeq := gcd_eq_of_dvd_right (L := L) hgD
    by_cases hd1 : Nat.gcd L g = 1
    · have hg0 : 0 < g := lt_of_lt_of_le two_pos hg2
      have hS0 : 0 < span S := lt_of_lt_of_le hg0 hgN
      obtain ⟨hlj, hLH⟩ := signed_order hRV hD hDpos hLℓ hℓV hRj
      obtain ⟨hFX, hFY, q0, q1⟩ := caps_of_coprime (g := g) (m := span A) (a := a)
        (X := closedX S) (Y := closedY S) hg0 hag cXS.le cYS.le cXS.word cYS.word
        (closedX_zero S) (closedY_zero S) (by rw [← hN']; exact closedX_span hS0)
        (by rw [← hN']; exact closedY_span hS0) hX hY hd1
      obtain ⟨h1, h2, h3, h4⟩ := cap_shared hc01 k0' k1' q0 q1 hG₁ (H := span S)
        (by rw [← hN']; exact Nat.sub_add_cancel hLH) hLℓ hlj hjH hLℓ'
      refine Or.inr (Or.inr (Or.inr ⟨h1, h2, hgLd, fun hα x hx => ⟨fun hxg => ?_, fun hxg => ?_⟩,
        fun hα x hx hxg => ?_⟩))
      · obtain ⟨rfl, hp0, -⟩ := h3 hα
        exact native_const (x := x) hg0 cXS.word cXT.word (fun r hr => (hfX r hr).symm) hFX
          (by rw [← hN']; exact hx)
          (by rw [hp0]; exact hxg)
      · obtain ⟨rfl, -, hpa⟩ := h3 hα
        have hF' : ∀ r < g, filledNative (fun k => 1 - closedY S k) pY (1 - 1) r = 1 - 1 :=
          fun r hr => by rw [filledNative_compl, hFY r hr]
        obtain ⟨e1, e2⟩ := native_const (x := x) hg0 cYS.word cYT.word
          (fun r hr => show 1 - closedY T r = 1 - closedY S r by rw [(first r hr).2]) hF'
          (by rw [← hN']; exact hx)
          (by rw [hpa]; exact hxg)
        beta_reduce at e1 e2
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨rfl, hp0⟩ := h4 hα
        have hF' : ∀ r < g, filledNative (fun k => 1 - closedY S k) pY (1 - 0) r = 1 - 0 :=
          fun r hr => by rw [filledNative_compl, hFY r hr]
        obtain ⟨e1, e2⟩ := native_const (x := x) hg0 cYS.word cYT.word
          (fun r hr => show 1 - closedY T r = 1 - closedY S r by rw [(first r hr).2]) hF'
          (by rw [← hN']; exact hx)
          (by rw [hp0]; exact hxg)
        beta_reduce at e1 e2
        exact ⟨by linarith, by linarith⟩
    have hdlt : Nat.gcd L g < g := by
      rcases (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right L g)).lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ Nat.gcd_dvd_left L g) hgLd
    have hd0 : 0 < Nat.gcd L g := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨M, AJ, h1, h2, h3, h4⟩ := fold_of_periodic hχ hS hχ' hT hmix hrelS hJ hc hLℓ hLℓ' hLj
      hc01 hX hY (by change 2 ≤ Nat.gcd L g; omega) hdlt (Nat.gcd_dvd_left _ _)
    exact Or.inr (Or.inl ⟨M, AJ, h1, h2, by rw [h3, hdeq], by rw [← hdeq]; omega, h4⟩)
  · -- `g ∣ L`, `g ∤ D`: the first window
    by_cases hgD : g ∣ D
    · have hd : Nat.gcd g (Nat.gcd L D) = g := Nat.gcd_eq_left (Nat.dvd_gcd hgLd hgD)
      obtain ⟨AJ, h1, h2, -, -⟩ := signed_decode hJ hc hLℓ hLℓ' hLj hχ hS hχ' hT (Or.inl hmix) hf2
        hgLd
      exact Or.inr (Or.inl ⟨K, AJ, h1, h2, by rw [hd, hω.period_toNat_cast], by rw [hd]; exact hg2,
        hmix⟩)
    obtain ⟨c, hc01, -, -, -, -, f1, f1', k0, k1⟩ := window_ports cXS cYS cXT cYT hg2 hm2 hag hDpos
      (V := V) (eX := e₁) (eY := e₂) (by change V + D = span A * g + a; omega)
      (by rcases hW₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> omega)
      (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
      (by rcases hW₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
      (fun x hx => (hW x hx).1) (fun x hx => (hW x hx).2)
      (add_mod_ne_self_of_not_dvd (by omega) hgD) (add_mod_ne_self_of_not_dvd (by omega) hgD)
    have hX := periodic_of_agree (by omega) hfX f1
    have hY' := periodic_of_agree (by omega) hfY f1'
    have hY : ∀ r < g, filledNative (closedY S) pY c ((r + D) % g) =
        filledNative (closedY S) pY c r := by
      intro r hr
      have e := hY' r hr
      rw [filledNative_compl, filledNative_compl] at e
      linarith
    have hdeq := gcd_eq_of_dvd_left (D := D) hgLd
    by_cases hd1 : Nat.gcd D g = 1
    · have hg0 : 0 < g := lt_of_lt_of_le two_pos hg2
      have hS0 : 0 < span S := lt_of_lt_of_le hg0 hgN
      obtain ⟨-, -, q0, q1⟩ := caps_of_coprime (g := g) (m := span A) (a := a)
        (X := closedX S) (Y := closedY S) hg0 hag cXS.le cYS.le cXS.word cYS.word
        (closedX_zero S) (closedY_zero S) (by rw [← hN']; exact closedX_span hS0)
        (by rw [← hN']; exact closedY_span hS0) hX hY hd1
      exact Or.inr (Or.inr (Or.inl ⟨hgLd, cap_first hc01 k0 k1 q0 q1 hW₁
        (lt_of_lt_of_le hg0 hgL) hLp⟩))
    have hdlt : Nat.gcd D g < g := by
      rcases (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right D g)).lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ Nat.gcd_dvd_left D g) hgD
    have hd0 : 0 < Nat.gcd D g := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨M, AJ, h1, h2, h3, h4⟩ := fold_of_periodic hχ hS hχ' hT hmix hrelS hJ hc hLℓ hLℓ' hLj
      hc01 hX hY (by change 2 ≤ Nat.gcd D g; omega) hdlt ((Nat.gcd_dvd_right _ _).trans hgLd)
    exact Or.inr (Or.inl ⟨M, AJ, h1, h2, by rw [h3, hdeq], by rw [← hdeq]; omega, h4⟩)

end SkewRibbonRecognition
