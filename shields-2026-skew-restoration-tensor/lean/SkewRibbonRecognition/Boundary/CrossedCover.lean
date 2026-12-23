-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CrossedCover.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CrossedCover.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CrossedCover.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.CrossedAgree
import SkewRibbonRecognition.Boundary.TwoWindowMixed

/-!
# The crossed cover

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Signed cap routing" (`app:boundary`,
`ge:crossed-cover`).

Let `S = A ∘_κ K` and `T = B ∘_{κ*} K*` be proper legal crossed ordinary or EMPTY charts of span
`H = m g + a`, `m ≥ 2`, satisfying `ge:eq:signed-parameters` and the two signed comparisons
`ge:eq:signed-W`, `ge:eq:signed-G` in one of their physical orders.  Then the full marked inner is
self-rotational (the crossed mark becomes carried), or `T = S*` and `B = A*` up to translation
(`crossed_cover`).

* `crossed_words`: the phases of the four closed phase words.  If `X_S`, `1 - Y_S` have phases
  `pX`, `pY`, then `X_T`, `1 - Y_T` have phases `a - pY`, `a - pX`.
* `carried_of_agree`: aligned holes in a window give self-rotation (`CrossedAgree`).
* `window_ports`: an unaligned window gives one common value to every observed proper port of the
  four words (`ge:signed-cap`).
* `rotation_of_ports`: if every proper row port of `T` equals its reflected column port of `S` and
  vice versa, then `T = S*` and `B = A*`.  The generic bits reflect because both `T` and `S*` are
  charts through the same inner `κ*`.

No equality of outer functions and no minimum is used.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-! ### Phase words -/

/-- Two phase words of one phase that agree on the first period and at every phase position agree
everywhere. -/
theorem PhaseWord.eq_of_ports {g H p : ℕ} (hg : 0 < g) {U₁ U₂ : ℕ → ℤ} (h₁ : PhaseWord g H p U₁)
    (h₂ : PhaseWord g H p U₂) (hfirst : ∀ x < g, U₁ x = U₂ x)
    (hports : ∀ x ≤ H, x % g = p → U₁ x = U₂ x) : ∀ x ≤ H, U₁ x = U₂ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hxg : x < g
    · exact hfirst x hxg
    by_cases hxp : x % g = p
    · exact hports x hx hxp
    have e : x - g + g = x := by omega
    have hm : (x - g) % g ≠ p := by rw [← Nat.add_mod_right (x - g) g, e]; exact hxp
    rw [← e, h₁.periodic (x - g) (by omega) hm, h₂.periodic (x - g) (by omega) hm]
    exact ih (x - g) (by omega) (by omega)

/-- The phase of a capped phase word is unique. -/
theorem PhaseCaps.phase_unique {g m a p p' : ℕ} {U : ℕ → ℤ} (h : PhaseCaps g m a p U)
    (h' : PhaseCaps g m a p' U) (ha : a < g) : p = p' := by
  by_contra hne
  have hp := h.le
  have e := h'.word.add_mul_eq m p (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; exact hne)
  rw [Nat.add_comm, h.top, h.low] at e
  exact absurd e (by norm_num)

/-- A word position with residue `p ≤ a < g` in `[0, m g + a]` is `k g + p` with `k ≤ m`. -/
theorem exists_phase_index {g m a p x : ℕ} (ha : a < g) (hx : x ≤ m * g + a)
    (hxp : x % g = p) : ∃ k ≤ m, x = k * g + p := by
  refine ⟨x / g, ?_, ?_⟩
  · by_contra hk
    have h1 : (m + 1) * g ≤ x / g * g := Nat.mul_le_mul_right g (by omega)
    have h2 := Nat.div_add_mod x g
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm] at h2
    omega
  · have h2 := Nat.div_add_mod x g
    rw [hxp] at h2
    rw [Nat.mul_comm]; omega

/-! ### The four phase words -/

/-- The phases of the closed words of a chart through `ω`, as read by the chart bridge: both zero
for the EMPTY mark, `(s, t)` in case (a) and `(t, s)` in case (b). -/
def BridgePhases (ω : MarkedInner) (pX pY : ℕ) : Prop :=
  (ω.W = ∅ ∧ pX = 0 ∧ pY = 0) ∨ ∃ s t : ℤ, ω.IsPhases s t ∧
    (ω.case = .a → (pX : ℤ) = s ∧ (pY : ℤ) = t) ∧ (ω.case = .b → (pX : ℤ) = t ∧ (pY : ℤ) = s)

theorem not_mixed_rotate {ω : MarkedInner} (hmix : ¬ ω.case.IsMixed) :
    ¬ ω.rotate.case.IsMixed := by
  rcases hc : ω.case with _ | _ | _ | _ <;>
    simp [AttachCase.IsMixed, hc, AttachCase.rotate] at hmix ⊢

/-- **The four closed phase words of a crossed pair.** -/
theorem crossed_words {ω : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A ω).IsProperLegal) (hχ' : (Chart.mk B ω.rotate).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk A ω).IsChartOf S)
    (hT : (Chart.mk B ω.rotate).IsChartOf T) (hST : span S = span T) :
    span S = span A * ω.period.toNat + ω.width ∧ span B = span A ∧
    ∃ pX pY : ℕ, pX ≤ ω.width ∧ pY ≤ ω.width ∧
      BridgePhases ω pX pY ∧ BridgePhases ω.rotate (ω.width - pY) (ω.width - pX) ∧
      PhaseCaps ω.period.toNat (span A) ω.width pX (closedX S) ∧
      PhaseCaps ω.period.toNat (span A) ω.width pY (fun k => 1 - closedY S k) ∧
      PhaseCaps ω.period.toNat (span A) ω.width (ω.width - pY) (closedX T) ∧
      PhaseCaps ω.period.toNat (span A) ω.width (ω.width - pX) (fun k => 1 - closedY T k) := by
  have hω : ω.IsLegal := hχ.2.2.2
  obtain ⟨hNS, pX, pY, hrelS, capS, capS'⟩ := chart_bridge_ordinary hχ hmix hS
  obtain ⟨hNT, pX', pY', hrelT, capT, capT'⟩ := chart_bridge_ordinary hχ' (not_mixed_rotate hmix) hT
  rw [MarkedInner.width_rotate] at hNT capT capT'
  change PhaseCaps ω.period.toNat (span B) ω.width pX' (closedX T) at capT
  change PhaseCaps ω.period.toNat (span B) ω.width pY' (fun k => 1 - closedY T k) at capT'
  change span T = span B * ω.period.toNat + ω.width at hNT
  have hf : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have hmm : span B = span A := by
    rw [hNS, hNT] at hST
    exact (Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel hST)).symm
  rw [hmm] at capT capT'
  have hpX := capS.le
  have hpY := capS'.le
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  have key : pX' = ω.width - pY ∧ pY' = ω.width - pX := by
    rcases hrelS with ⟨hW, rfl, rfl⟩ | ⟨s, t, hph, ha, hb⟩
    · rcases hrelT with ⟨-, rfl, rfl⟩ | ⟨s', t', hph', -, -⟩
      · simp [width_zero_of_empty hW]
      · have h1 := width_pos_of_phases hph'
        rw [MarkedInner.width_rotate, width_zero_of_empty hW] at h1
        omega
    · have hW : ω.W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hW
        have := width_pos_of_phases hph
        rw [width_zero_of_empty hW] at this
        omega
      have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
      have hphR := hl.isPhases_rotate hph
      rcases hrelT with ⟨hW0, -, -⟩ | ⟨s', t', hph', ha', hb'⟩
      · exact absurd hW0 (Finset.nonempty_iff_ne_empty.1 (rotate_W_nonempty hW))
      obtain ⟨rfl, rfl⟩ := isPhases_unique hphR hph'
      rcases (show ω.case = .a ∨ ω.case = .b by
          rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hmix ⊢) with
        hc | hc
      · obtain ⟨h1, h2⟩ := ha hc
        obtain ⟨h3, h4⟩ := ha' (by simp [MarkedInner.rotate, hc, AttachCase.rotate])
        omega
      · obtain ⟨h1, h2⟩ := hb hc
        obtain ⟨h3, h4⟩ := hb' (by simp [MarkedInner.rotate, hc, AttachCase.rotate])
        omega
  obtain ⟨rfl, rfl⟩ := key
  exact ⟨hNS, hmm, pX, pY, hpX, hpY, hrelS, hrelT, capS, capS', capT, capT'⟩

/-! ### Aligned holes -/

/-- **Aligned holes identify the full mark.**  Agreement of the one-filled native row words of a
crossed pair under an aligned shift makes the full marked inner self-rotational. -/
theorem carried_of_agree {ω : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A ω).IsProperLegal) (hχ' : (Chart.mk B ω.rotate).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk A ω).IsChartOf S)
    (hT : (Chart.mk B ω.rotate).IsChartOf T) {pX pY u : ℕ} (hrel : BridgePhases ω pX pY)
    (hal : (pX + u) % ω.period.toNat = ω.width - pY)
    (hag : ShiftAgrees ω.period.toNat u (filledNative (closedX S) pX 1)
      (filledNative (closedX T) (ω.width - pY) 1)) :
    ω.rotate.EquivTranslate ω := by
  rcases hrel with ⟨hW, rfl, rfl⟩ | ⟨s, t, hph, ha, hb⟩
  · rw [width_zero_of_empty hW] at hal hag
    simp only [Nat.sub_zero, zero_add] at hal hag
    exact crossed_agree_empty hχ hχ' hW hS hT hal hag
  · have hW : ω.W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hW
      have := width_pos_of_phases hph
      rw [width_zero_of_empty hW] at this
      omega
    rcases (show ω.case = .a ∨ ω.case = .b by
        rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hmix ⊢) with
      hc | hc
    · obtain ⟨h1, h2⟩ := ha hc
      have e1 : s.toNat = pX := by omega
      have e2 : t.toNat = pY := by omega
      exact crossed_agree_a hχ hχ' hW hc hS hT hph (by rw [e1, e2]; exact hal)
        (by rw [e1, e2]; exact hag)
    · obtain ⟨h1, h2⟩ := hb hc
      have e1 : t.toNat = pX := by omega
      have e2 : s.toNat = pY := by omega
      exact crossed_agree_b hχ hχ' hW hc hS hT hph (by rw [e1, e2]; exact hal)
        (by rw [e1, e2]; exact hag)

/-- The alignment of the row holes and of the column holes are one condition. -/
theorem align_iff {g a pX pY u : ℕ} (hpX : pX ≤ a) (hpY : pY ≤ a) (ha : a < g) :
    (pX + u) % g = a - pY ↔ (pY + u) % g = a - pX := by
  have : NeZero g := ⟨by omega⟩
  have key : ∀ {x y : ℕ}, x ≤ a → y ≤ a → (x + u) % g = a - y → (y + u) % g = a - x := by
    intro x y hx hy h
    rw [← Nat.mod_eq_of_lt (show a - x < g by omega)]
    apply (ZMod.natCast_eq_natCast_iff' _ _ g).1
    have e := (ZMod.natCast_eq_natCast_iff' (x + u) (a - y) g).2
      (by rw [h, Nat.mod_eq_of_lt (by omega)])
    push_cast [hx, hy] at e ⊢
    linear_combination e
  exact ⟨key hpX hpY, key hpY hpX⟩

/-! ### Unaligned windows -/

/-- **One unaligned window.**  With the error positions on opposite sides of the cap thresholds,
every observed proper port of the four words takes one common value `c`, the row words filled by
`c` agree under the shift, and so do the complemented column words filled by `1 - c`; the error
positions satisfy the cap equations of `ge:signed-cap`. -/
theorem window_ports {g m a pX pY qX qY u V eX eY : ℕ} {XS YS XT YT : ℕ → ℤ}
    (capXS : PhaseCaps g m a pX XS) (capYS : PhaseCaps g m a pY (fun k => 1 - YS k))
    (capXT : PhaseCaps g m a qX XT) (capYT : PhaseCaps g m a qY (fun k => 1 - YT k))
    (hg : 2 ≤ g) (hm : 2 ≤ m) (ha : a < g) (hu : 0 < u) (hV : V + u = m * g + a)
    (hord : (g ≤ eX ∧ eY + g ≤ V) ∨ (eX + g ≤ V ∧ g ≤ eY)) (heX : eX ≤ V) (heY : eY ≤ V)
    (cX : ∀ x ≤ V, XT (x + u) - XS x = if x = eX then 1 else 0)
    (cY : ∀ x ≤ V, YT (x + u) - YS x = -(if x = eY then 1 else 0))
    (hal : (pX + u) % g ≠ qX) (hal' : (pY + u) % g ≠ qY) :
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ (∀ x ≤ V, x % g = pX → pX < x → x < m * g + pX → XS x = c) ∧
      (∀ x ≤ V, x % g = pY → pY < x → x < m * g + pY → YS x = c) ∧
      (∀ y, u ≤ y → y ≤ m * g + a → y % g = qX → qX < y → y < m * g + qX → XT y = c) ∧
      (∀ y, u ≤ y → y ≤ m * g + a → y % g = qY → qY < y → y < m * g + qY → YT y = c) ∧
      ShiftAgrees g u (filledNative XS pX c) (filledNative XT qX c) ∧
      ShiftAgrees g u (filledNative (fun k => 1 - YS k) pY (1 - c))
        (filledNative (fun k => 1 - YT k) qY (1 - c)) ∧
      (c = 0 → eX + a = V + qX ∧ eY = pY) ∧ (c = 1 → eX = pX ∧ eY + a = V + qY) := by
  have hVe : V = m * g + a - u := by omega
  have DX := SignedCapData.ofPhaseCaps capXS capXT hg hm ha hu (by omega) (e := eX)
    (by omega) (fun x hx => cX x (by omega))
  have DY := SignedCapData.ofPhaseCaps capYS capYT hg hm ha hu (by omega) (e := eY)
    (by omega) (fun x hx => by
      have := cY x (by omega)
      linarith)
  have hDV : DX.V = V := by simp only [SignedCapData.V]; omega
  have hDV' : DY.V = V := by simp only [SignedCapData.V]; omega
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨eX', fX, sX, tX⟩ := DX.signed_cap_high hal h1
    obtain ⟨eY', fY, sY, tY⟩ := DY.signed_cap_low hal' (by rw [hDV']; exact h2)
    refine ⟨0, Or.inl rfl, fun x hx a1 a2 a3 => sX x (by rw [hDV]; exact hx) a1 a2 a3,
      fun x hx a1 a2 a3 => ?_, tX, fun y a0 a1 a2 a3 a4 => ?_, fX, by norm_num; exact fY,
      fun _ => ⟨by rw [← hDV]; exact eX', eY'⟩, fun h => absurd h (by norm_num)⟩
    · have := sY x (by rw [hDV']; exact hx) a1 a2 a3; beta_reduce at this; linarith
    · have := tY y a0 a1 a2 a3 a4; beta_reduce at this; linarith
  · obtain ⟨eX', fX, sX, tX⟩ := DX.signed_cap_low hal (by rw [hDV]; exact h1)
    obtain ⟨eY', fY, sY, tY⟩ := DY.signed_cap_high hal' h2
    refine ⟨1, Or.inr rfl, fun x hx a1 a2 a3 => sX x (by rw [hDV]; exact hx) a1 a2 a3,
      fun x hx a1 a2 a3 => ?_, tX, fun y a0 a1 a2 a3 a4 => ?_, fX, by norm_num; exact fY,
      fun h => absurd h (by norm_num), fun _ => ⟨eX', by rw [← hDV']; exact eY'⟩⟩
    · have := sY x (by rw [hDV']; exact hx) a1 a2 a3; beta_reduce at this; linarith
    · have := tY y a0 a1 a2 a3 a4; beta_reduce at this; linarith

/-! ### Reflected ports -/

/-- The closed words of a chart's parent on the first period are those of the inner. -/
theorem chart_first_closed {ω : MarkedInner} {D P : Diagram} (hχ : (Chart.mk D ω).IsProperLegal)
    (hP : (Chart.mk D ω).IsChartOf P) (hN : ω.period.toNat ≤ span P) {z : ℕ} (hz1 : 1 ≤ z)
    (hz : z < ω.period.toNat) : closedX P z = wordB ω.E z ∧ closedY P z = wordA ω.E z := by
  have hω : ω.IsLegal := hχ.2.2.2
  obtain ⟨v, hv⟩ := hP
  change P = SkewGluing.translate v (ω.compose D) at hv
  have hPc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hχ.1
  have hsp : span P = span (ω.compose D) := by rw [hv, span_translate]
  have hc := hω.period_toNat_cast
  subst hv
  rw [closedX_translate hPc v (by omega), closedY_translate hPc v (by omega),
    closedX_interior (by omega) (by omega), closedY_interior (by omega) (by omega),
    hω.wordB_compose_first hχ.1 (by exact_mod_cast hz1) (by omega),
    hω.wordA_compose_first hχ.1 (by exact_mod_cast hz1) (by omega)]
  exact ⟨rfl, rfl⟩

/-- **Reflected ports give the rotation.**  If every proper row port of `T` equals the reflected
column port of `S`, and every proper column port of `T` the reflected row port of `S`, then
`T = S*` and `B = A*`, up to translation. -/
theorem rotation_of_ports {ω : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A ω).IsProperLegal) (hχ' : (Chart.mk B ω.rotate).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk A ω).IsChartOf S)
    (hT : (Chart.mk B ω.rotate).IsChartOf T) (hST : span S = span T) {pX pY : ℕ}
    (capX : PhaseCaps ω.period.toNat (span A) ω.width pX (closedX S))
    (capY : PhaseCaps ω.period.toNat (span A) ω.width pY (fun k => 1 - closedY S k))
    (hports : ∀ k, 1 ≤ k → k < span A →
      closedX T (k * ω.period.toNat + (ω.width - pY)) =
          closedY S ((span A - k) * ω.period.toNat + pY) ∧
        closedY T (k * ω.period.toNat + (ω.width - pX)) =
          closedX S ((span A - k) * ω.period.toNat + pX)) :
    (∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) ∧
      ∃ u, B = SkewGluing.translate u (SkewGluing.rotate A) := by
  have hω : ω.IsLegal := hχ.2.2.2
  have hA : IsConnectedSkew A := hχ.1
  have hAne : A.Nonempty := hA.2.1
  have hχR : (Chart.mk (SkewGluing.rotate A) ω.rotate).IsProperLegal := hχ.rotate
  have hR : (Chart.mk (SkewGluing.rotate A) ω.rotate).IsChartOf (SkewGluing.rotate S) := by
    obtain ⟨v, hv⟩ := hS
    refine ⟨-v, ?_⟩
    change SkewGluing.rotate S =
      SkewGluing.translate (-v) (ω.rotate.compose (SkewGluing.rotate A))
    rw [hv, rotate_translate_eq, MarkedInner.rotate_compose hAne]
    rfl
  have hSc : IsConnectedSkew S := by
    obtain ⟨v, hv⟩ := hS
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hA)
  have hTc : IsConnectedSkew T := by
    obtain ⟨v, hv⟩ := hT
    rw [hv]; exact isConnectedSkew_translate v ((isLegal_rotate hω).isConnectedSkew_compose hχ'.1)
  have hRc : IsConnectedSkew (SkewGluing.rotate S) := isConnectedSkew_rotate hSc
  have hspR : span (SkewGluing.rotate S) = span S := span_rotate
  obtain ⟨hN, hmm, pX1, pY1, -, -, -, -, cS1, cS1', capXT, capYT⟩ :=
    crossed_words hχ hχ' hmix hS hT hST
  obtain ⟨-, -, pX2, pY2, -, -, -, -, cS2, cS2', capXR, capYR⟩ :=
    crossed_words hχ hχR hmix hS hR hspR.symm
  set g := ω.period.toNat with hg
  set m := span A with hmdef
  set a := ω.width with hadef
  have hf : 0 < g := by have := hω.period_pos; omega
  have hag : a < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have := hω.period_toNat_cast
    have : ω.widthZ = (a : ℤ) := rfl
    omega
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hA hχ.2.1
  have e1 := capX.phase_unique cS1 hag
  have e2 := capY.phase_unique cS1' hag
  have e3 := capX.phase_unique cS2 hag
  have e4 := capY.phase_unique cS2' hag
  subst e1 e2 e3 e4
  have hpX := capX.le
  have hpY := capY.le
  have hgN : g ≤ span S := by rw [hN]; nlinarith
  -- the closed words of `T` and `S*` agree
  have hsub : ∀ k, k ≤ m → (m - k) * g + k * g = m * g := fun k hk => by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  have hXeq : ∀ x ≤ m * g + a, closedX T x = closedX (SkewGluing.rotate S) x := by
    refine PhaseWord.eq_of_ports hf capXT.word capXR.word (fun x hx => ?_) (fun x hx hxp => ?_)
    · rcases Nat.eq_zero_or_pos x with rfl | hx0
      · rw [closedX_zero, closedX_zero]
      · rw [(chart_first_closed hχ' hT (by rw [← hST]; exact hgN) hx0 hx).1,
          (chart_first_closed hχR hR (by rw [hspR]; exact hgN) hx0 hx).1]
    · obtain ⟨k, hk, rfl⟩ := exists_phase_index hag hx hxp
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [zero_mul, zero_add, capXT.low, capXR.low]
      rcases Nat.eq_or_lt_of_le hk with rfl | hkm
      · rw [capXT.top, capXR.top]
      rw [(hports k hk0 hkm).1, closedX_rotate hSc (by omega) (by omega)]
      congr 1
      have := hsub k hk
      omega
  have hYeq : ∀ x ≤ m * g + a,
      (fun k => 1 - closedY T k) x = (fun k => 1 - closedY (SkewGluing.rotate S) k) x := by
    refine PhaseWord.eq_of_ports hf capYT.word capYR.word (fun x hx => ?_) (fun x hx hxp => ?_)
    · rcases Nat.eq_zero_or_pos x with rfl | hx0
      · show 1 - closedY T 0 = 1 - closedY (SkewGluing.rotate S) 0
        rw [closedY_zero, closedY_zero]
      · show 1 - closedY T x = 1 - closedY (SkewGluing.rotate S) x
        rw [(chart_first_closed hχ' hT (by rw [← hST]; exact hgN) hx0 hx).2,
          (chart_first_closed hχR hR (by rw [hspR]; exact hgN) hx0 hx).2]
    · obtain ⟨k, hk, rfl⟩ := exists_phase_index hag hx hxp
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h1 := capYT.low; have h2 := capYR.low
        rw [zero_mul, zero_add]; exact h1.trans h2.symm
      rcases Nat.eq_or_lt_of_le hk with rfl | hkm
      · exact capYT.top.trans capYR.top.symm
      show 1 - closedY T _ = 1 - closedY (SkewGluing.rotate S) _
      rw [(hports k hk0 hkm).2, closedY_rotate hSc (by omega) (by omega)]
      congr 2
      have := hsub k hk
      omega
  have hTR : ∃ v, T = SkewGluing.translate v (SkewGluing.rotate S) := by
    refine eq_translate_of_bits hRc hTc (by rw [hspR, hST]) (fun k h1 h2 => ?_)
      (fun k h1 h2 => ?_)
    · change wordA (SkewGluing.rotate S) k = wordA T k
      rw [hspR] at h2
      rw [← closedY_interior (P := SkewGluing.rotate S) (by omega) (by rw [hspR]; exact h2),
        ← closedY_interior (P := T) (by omega) (by rw [← hST]; exact h2)]
      have := hYeq k (by omega)
      beta_reduce at this
      linarith
    · change wordB (SkewGluing.rotate S) k = wordB T k
      rw [hspR] at h2
      rw [← closedX_interior (P := SkewGluing.rotate S) (by omega) (by rw [hspR]; exact h2),
        ← closedX_interior (P := T) (by omega) (by rw [← hST]; exact h2)]
      exact (hXeq k (by omega)).symm
  refine ⟨hTR, ?_⟩
  -- the outers, by the uniqueness of the decoded outer
  obtain ⟨v, hv⟩ := hTR
  obtain ⟨vT, hvT⟩ := hT
  obtain ⟨vR, hvR⟩ := hR
  change T = SkewGluing.translate vT (ω.rotate.compose B) at hvT
  change SkewGluing.rotate S =
    SkewGluing.translate vR (ω.rotate.compose (SkewGluing.rotate A)) at hvR
  have hωR : ω.rotate.IsLegal := isLegal_rotate hω
  have hB : IsConnectedSkew B := hχ'.1
  have hP : ω.rotate.compose B = SkewGluing.translate (-vT) T := by
    rw [hvT, translate_neg_translate_cancel]
  have hf2 : 2 ≤ ω.rotate.period := by
    have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    by_cases hW : ω.W = ∅
    · have h1 := (show ω.IsLegalEmpty from ⟨hω, hW⟩).span_eq
      change 2 ≤ ω.period
      omega
    · have hl : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
      have := hl.width_lt_period
      have := hl.width_pos
      change 2 ≤ ω.period
      omega
  obtain ⟨s, t, hph⟩ := exists_hasPhases' hωR
  have hNP : (span (ω.rotate.compose B) : ℤ) = span B * ω.rotate.period + ω.rotate.widthZ := by
    rw [hP, span_translate, ← hST, hN, hmm, MarkedInner.period_rotate, MarkedInner.widthZ_rotate]
    have hc := hω.period_toNat_cast
    have : ω.widthZ = (a : ℤ) := rfl
    push_cast
    rw [hc, this]
  obtain ⟨A₀, -, -, -, huniq, -⟩ := decoder hωR hf2 hph (hωR.isConnectedSkew_compose hB)
    (m := span B) (by rw [hmm]; omega) hNP (hωR.compose_native hph hf2 hB)
  obtain ⟨w1, hw1⟩ := huniq B hB 0 (by rw [SkewGluing.translate_zero])
  obtain ⟨w2, hw2⟩ := huniq (SkewGluing.rotate A) (isConnectedSkew_rotate hA) (vR + v + -vT)
    (by rw [hP, hv, hvR, SkewGluing.translate_translate, SkewGluing.translate_translate]
        congr 1; abel)
  refine ⟨w1 + -w2, ?_⟩
  rw [hw1, hw2, SkewGluing.translate_translate]
  congr 1
  abel

/-! ### The assembly -/

theorem mod_phase {k g r : ℕ} (h : r < g) : (k * g + r) % g = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- **`ge:crossed-cover`.**  Let `S = A ∘_κ K`, `T = B ∘_{κ*} K*` be proper legal crossed ordinary
or EMPTY charts of span `H = m g + a`, with the parameters `ge:eq:signed-parameters`
(`H + L = R + V`, `D = R - L > 0`, `g ≤ L ≤ p`, `p + q ≤ V`, `L ≤ ℓ ≤ V`, `R ≤ j ≤ H`) and the two
comparisons `ge:eq:signed-W`, `ge:eq:signed-G` in one of the four physical orders: the first
window carries its row and column errors at `(p, q)` or `(q, p)`, the second at `(ℓ, j)` or
`(j, ℓ)`.  Then the crossed full mark is carried (`κ* ≃ κ`), or `T = S*` and `B = A*`. -/
theorem crossed_cover {κ : MarkedInner} {A B S T : Diagram}
    (hχ : (Chart.mk A κ).IsProperLegal) (hχ' : (Chart.mk B κ.rotate).IsProperLegal)
    (hmix : ¬ κ.case.IsMixed) (hS : (Chart.mk A κ).IsChartOf S)
    (hT : (Chart.mk B κ.rotate).IsChartOf T) (hST : span S = span T)
    {R V L D p q ℓ j e₁ e₂ α β : ℕ} (hRV : span S + L = R + V) (hD : D = R - L) (hDpos : 0 < D)
    (hgL : κ.period.toNat ≤ L) (hLp : L ≤ p) (hpq : p + q ≤ V) (hLℓ : L ≤ ℓ) (hℓV : ℓ ≤ V)
    (hRj : R ≤ j) (hjH : j ≤ span S)
    (hW₁ : (e₁ = p ∧ e₂ = q) ∨ (e₁ = q ∧ e₂ = p))
    (hG₁ : (α = ℓ ∧ β = j) ∨ (α = j ∧ β = ℓ))
    (hW : ∀ x ≤ V, closedX T (x + D) - closedX S x = (if x = e₁ then 1 else 0) ∧
      closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0))
    (hG : ∀ x, L ≤ x → x ≤ span S → closedX T (x - L) - closedX S x = -(if x = α then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = β then 1 else 0) :
    κ.rotate.EquivTranslate κ ∨
      ((∃ u, T = SkewGluing.translate u (SkewGluing.rotate S)) ∧
        ∃ u, B = SkewGluing.translate u (SkewGluing.rotate A)) := by
  have hω : κ.IsLegal := hχ.2.2.2
  obtain ⟨hN, hmm, pX, pY, hpX, hpY, hrelS, hrelT, cXS, cYS, cXT, cYT⟩ :=
    crossed_words hχ hχ' hmix hS hT hST
  set g := κ.period.toNat with hgdef
  set m := span A with hmdef
  set a := κ.width with hadef
  have hg2 : 2 ≤ g := by
    have hc := hω.period_toNat_cast
    have := two_le_span_of_two_le_card hω.1.1 hχ.2.2.1
    by_cases hW : κ.W = ∅
    · have h1 := (show κ.IsLegalEmpty from ⟨hω, hW⟩).span_eq
      omega
    · have hl : κ.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩
      have := hl.width_lt_period
      have := hl.width_pos
      omega
  have hag : a < g := by
    have := hω.2.2.1; unfold IsNarrow at this
    have := hω.period_toNat_cast
    have : κ.widthZ = (a : ℤ) := rfl
    omega
  have hm2 : 2 ≤ m := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hH : span S = m * g + a := hN
  have hHV : span S = V + D := by omega
  -- the first window, from `S` to `T` under the shift `D`
  have cX1 : ∀ x ≤ m * g + a - D, closedX T (x + D) - closedX S x = if x = e₁ then 1 else 0 :=
    fun x hx => (hW x (by omega)).1
  have cY1 : ∀ x ≤ V, closedY T (x + D) - closedY S x = -(if x = e₂ then 1 else 0) :=
    fun x hx => (hW x hx).2
  have hb1 : g ≤ e₁ ∨ e₁ + g ≤ m * g + a - D := by
    rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [left; right] <;> omega
  by_cases hal1 : (pX + D) % g = a - pY
  · left
    have DX := SignedCapData.ofPhaseCaps cXS cXT hg2 hm2 hag hDpos (by omega) (e := e₁)
      (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega) cX1
    exact carried_of_agree hχ hχ' hmix hS hT hrelS hal1 (DX.signed_cap_aligned hal1 hb1)
  have hal1' : (pY + D) % g ≠ a - pX := fun h => hal1 ((align_iff hpX hpY hag).2 h)
  obtain ⟨c, -, w1X, w1Y, w1X', w1Y', -, -, -⟩ := window_ports cXS cYS cXT cYT hg2 hm2 hag hDpos
    (V := V) (eX := e₁) (eY := e₂) (by omega)
    (by rcases hW₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> omega)
    (by rcases hW₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
    (by rcases hW₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)
    (fun x hx => (hW x hx).1) cY1 hal1 hal1'
  -- the second window, from `T` to `S` under the shift `L`, when `D > g`
  have second : g < D → κ.rotate.EquivTranslate κ ∨ ∃ c' : ℤ,
      (∀ x ≤ m * g + a - L, x % g = a - pY → a - pY < x → x < m * g + (a - pY) →
        closedX T x = c') ∧
      (∀ x ≤ m * g + a - L, x % g = a - pX → a - pX < x → x < m * g + (a - pX) →
        closedY T x = c') ∧
      (∀ y, L ≤ y → y ≤ m * g + a → y % g = pX → pX < y → y < m * g + pX → closedX S y = c') ∧
      (∀ y, L ≤ y → y ≤ m * g + a → y % g = pY → pY < y → y < m * g + pY →
        closedY S y = c') := by
    intro hDg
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
    have hb2 : g ≤ α - L ∨ α - L + g ≤ m * g + a - L := by
      rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> [right; left] <;> omega
    have hpX' : a - pY ≤ a := Nat.sub_le _ _
    have e1 : a - (a - pX) = pX := by omega
    have e2 : a - (a - pY) = pY := by omega
    have hiff := align_iff (u := L) (Nat.sub_le a pY) (Nat.sub_le a pX) hag
    rw [e1, e2] at hiff
    by_cases hal2 : (a - pY + L) % g = pX
    · left
      have DX := SignedCapData.ofPhaseCaps cXT cXS hg2 hm2 hag (by omega) (by omega)
        (e := α - L) (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega) cX2
      have hrelT' : BridgePhases κ.rotate (a - pY) (a - pX) := hrelT
      have hχR : (Chart.mk A κ.rotate.rotate).IsProperLegal := by
        rw [MarkedInner.rotate_rotate]; exact hχ
      have hSR : (Chart.mk A κ.rotate.rotate).IsChartOf S := by
        rw [MarkedInner.rotate_rotate]; exact hS
      have hal2' : (a - pY + L) % κ.rotate.period.toNat = κ.rotate.width - (a - pX) := by
        rw [MarkedInner.period_rotate, MarkedInner.width_rotate]; rw [e1]; exact hal2
      have hag2 := DX.signed_cap_aligned hal2 hb2
      have := carried_of_agree hχ' hχR (not_mixed_rotate hmix) hT hSR hrelT' hal2'
        (by rw [MarkedInner.period_rotate, MarkedInner.width_rotate,
          show κ.width - (a - pX) = pX by omega]; exact hag2)
      rw [MarkedInner.rotate_rotate] at this
      exact this.symm
    have hal2' : (a - pX + L) % g ≠ pY := fun h => hal2 (hiff.2 h)
    right
    obtain ⟨c', -, w2X, w2Y, w2X', w2Y', -, -, -⟩ := window_ports cXT cYT cXS cYS hg2 hm2 hag
      (show 0 < L by omega) (V := m * g + a - L) (eX := α - L) (eY := β - L) (by omega)
      (by rcases hG₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [right; left] <;> omega)
      (by rcases hG₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
      (by rcases hG₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega) cX2 cY2 hal2 hal2'
    exact ⟨c', w2X, w2Y, w2X', w2Y'⟩
  -- the reflected ports
  have hsub : ∀ k, k ≤ m → (m - k) * g + k * g = m * g := fun k hk => by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  have hkg : ∀ k, 1 ≤ k → k < m → g ≤ k * g ∧ k * g + g ≤ m * g := fun k h1 h2 =>
    ⟨Nat.le_mul_of_pos_left g h1, by
      have := Nat.mul_le_mul_right g (show k + 1 ≤ m from h2)
      rwa [Nat.add_mul, Nat.one_mul] at this⟩
  by_cases hcarried : κ.rotate.EquivTranslate κ
  · exact Or.inl hcarried
  have ports : ∀ k, 1 ≤ k → k < m →
      closedX T (k * g + (a - pY)) = closedY S ((m - k) * g + pY) ∧
        closedY T (k * g + (a - pX)) = closedX S ((m - k) * g + pX) := by
    intro k hk1 hkm
    obtain ⟨hk1', hk2'⟩ := hkg k hk1 hkm
    have hs := hsub k hkm.le
    have m1 : (k * g + (a - pY)) % g = a - pY := mod_phase (by omega)
    have m2 : (k * g + (a - pX)) % g = a - pX := mod_phase (by omega)
    have m3 : ((m - k) * g + pY) % g = pY := mod_phase (by omega)
    have m4 : ((m - k) * g + pX) % g = pX := mod_phase (by omega)
    have hL1 : L ≤ V := by omega
    generalize m * g = M at *
    generalize k * g = K at *
    generalize (m - k) * g = K' at *
    have hpa : pY ≤ a := hpY
    have hpb : pX ≤ a := hpX
    have hK' : K' + K = M := hs
    have hKM : K + g ≤ M := hk2'
    have hgK : g ≤ K := hk1'
    have hHM : V + D = M + a := by omega
    constructor
    · by_cases hDy : D ≤ K + (a - pY)
      · have a1 := w1X' (K + (a - pY)) (by omega) (by omega) m1 (by omega) (by omega)
        have a2 := w1Y (K' + pY) (by omega) m3 (by omega) (by omega)
        exact a1.trans a2.symm
      · rcases second (by omega) with hc | ⟨c', w2X, -, -, w2Y'⟩
        · exact absurd hc hcarried
        · have a1 := w2X (K + (a - pY)) (by omega) m1 (by omega) (by omega)
          have a2 := w2Y' (K' + pY) (by omega) (by omega) m3 (by omega) (by omega)
          exact a1.trans a2.symm
    · by_cases hDy : D ≤ K + (a - pX)
      · have a3 := w1Y' (K + (a - pX)) (by omega) (by omega) m2 (by omega) (by omega)
        have a4 := w1X (K' + pX) (by omega) m4 (by omega) (by omega)
        exact a3.trans a4.symm
      · rcases second (by omega) with hc | ⟨c', -, w2Y, w2X', -⟩
        · exact absurd hc hcarried
        · have a3 := w2Y (K + (a - pX)) (by omega) m2 (by omega) (by omega)
          have a4 := w2X' (K' + pX) (by omega) (by omega) m4 (by omega) (by omega)
          exact a3.trans a4.symm
  exact Or.inr (rotation_of_ports hχ hχ' hmix hS hT hST cXS cYS ports)

end SkewRibbonRecognition
