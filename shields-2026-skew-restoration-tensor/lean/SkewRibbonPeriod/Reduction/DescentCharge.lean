-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/DescentCharge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/DescentCharge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/DescentCharge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ZeroOffsetDescent
import SkewRibbonPeriod.Aligned.DerivativeStock

/-!
# The charge carried down a descent chain

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "An ordinary and a mixed displayed core cannot persist
together in a full class.  Their fresh lower factor would be ordinary, and its nonzero Hall
covariance and injectivity would preserve the nonzero and zero Hall responses of the two quotient
natives ... If `D₀` is the product stripped, then ... the other terminal width is `(w - u)/D₀`.
All lower offsets vanish, so the actual ordinary covariance gives `θ = ± D₀ θ_terminal`.  An
actual marked line has absolute offset equal to its width, proving `eq:coincident-charge`."

* `offset_eq_of_cellSchur`: the read-outer offset of a legal ordinary mark is read off the function
  of its inner and its period, so Schur-equal inners of one period carry one offset.
* `abs_offset_of_line`: a legal mark with a line inner is ordinary, has nonzero Hall response, and
  has absolute offset equal to its width.
* `xi_eq_zero_of_compose`: a zero Hall response of a composite inner over an ordinary lower factor
  descends to the upper mark (injectivity of the composition map).
* `descent_charge`: along a `DescentChain` whose first displayed native is ordinary of offset zero,
  the second displayed native has nonzero Hall response, hence is ordinary, and
  `|θ'| + u = w'` for the two widths `u`, `w'`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial SkewMarkedFactor

/-- **The offset is read off the inner function.** -/
theorem offset_eq_of_cellSchur {η η' : MarkedInner} (hη : η.IsLegal) (hη' : η'.IsLegal)
    (ho : η.IsOrdinary) (ho' : η'.IsOrdinary) (hp : η'.period = η.period)
    (hs : cellSchur η'.E = cellSchur η.E) : readoutOffset η' = readoutOffset η := by
  have h1 := (ordinary_covariance hη ho).2.2.1
  have h2 := (ordinary_covariance hη' ho').2.2.1
  have hx : xi η' = xi η := by unfold xi; rw [hp, hs]
  rw [hp, hs, h1, hx] at h2
  have hxi := xi_ne_zero hη.readoutLegal ho
  have h3 : (C ((readoutOffset η : ℤ) : ℚ) - C ((readoutOffset η' : ℤ) : ℚ)) * xi η = 0 := by
    rw [sub_mul, h2, sub_self]
  have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hxi)
  have h5 : ((readoutOffset η : ℤ) : ℚ) = ((readoutOffset η' : ℤ) : ℚ) := C_injective _ _ h4
  exact_mod_cast h5.symm

theorem isOrdinary_rotate {κ : MarkedInner} (h : κ.IsOrdinary) : κ.rotate.IsOrdinary := by
  unfold MarkedInner.IsOrdinary at *
  rw [MarkedInner.rotate_case]
  cases hc : κ.case <;> simp_all [AttachCase.rotate, AttachCase.IsMixed]

/-- A rotated lower factor keeps its offset. -/
theorem readoutOffset_rotate {κ : MarkedInner} (hκ : κ.IsLegal) (ho : κ.IsOrdinary) :
    readoutOffset κ.rotate = readoutOffset κ :=
  offset_eq_of_cellSchur hκ (MarkedInner.isLegal_rotate hκ) ho (isOrdinary_rotate ho) rfl
    (by rw [MarkedInner.rotate_E, cellSchur_rotate])

/-- A legal mark is ordinary as soon as its Hall response is nonzero. -/
theorem isOrdinary_of_xi_ne_zero {η : MarkedInner} (hη : η.IsLegal) (hx : xi η ≠ 0) :
    η.IsOrdinary := fun hm => hx (xi_eq_zero_of_mixed hη hm)

theorem schurInvolution_ne_zero {f : Lambda} (hf : f ≠ 0) : schurInvolution f ≠ 0 := by
  intro h
  apply hf
  have := congrArg schurInvolution h
  rwa [schurInvolution_involutive, map_zero] at this

/-- **An actual marked line**: nonzero Hall response, ordinary, and absolute offset equal to its
width. -/
theorem abs_offset_of_line {η : MarkedInner} (hη : η.IsLegal) (hl : IsLine η.E) :
    xi η ≠ 0 ∧ η.IsOrdinary ∧ |readoutOffset η| = η.width := by
  have hE := hη.1.1
  have hsp := hη.1.span_eq
  have hcs := card_eq_span_of_line hl
  have hp := hη.period_pos
  have hN : 0 < η.E.card := Finset.card_pos.mpr hE.2.1
  set p := η.period.toNat with hpdef
  have hpz : (p : ℤ) = η.period := Int.toNat_of_nonneg hp.le
  have hp0 : 0 < p := by omega
  have hNp : η.E.card = p + η.width := by
    have : (span η.E : ℤ) = η.period + η.width := by exact_mod_cast hsp
    omega
  have hle : p ≤ η.E.card := by omega
  have hd : pDeriv p (hPos η.E.card) = hPos η.width := by
    rw [pDeriv_hPos hp0, if_pos hle]; congr 1; omega
  have hh0 : hPos η.width ≠ 0 := by
    unfold hPos
    split_ifs
    · exact MvPolynomial.X_ne_zero _
    · exact one_ne_zero
  have hwd : wDeriv p (hPos η.E.card) = C (η.width : ℚ) * hPos η.width := by
    rw [wDeriv_hPos p hN]
    by_cases hlt : p < η.E.card
    · rw [if_pos hlt, hNp]
      congr 1
      · simp
      · congr 1; omega
    · have hw0 : η.width = 0 := by omega
      rw [if_neg hlt, hw0]; simp
  have hxi : xi η ≠ 0 := by
    unfold xi
    rw [← hpdef]
    rcases cellSchur_line hE hl with e | e
    · rw [e, hd]; exact hh0
    · rw [e, pDeriv_schurInvolution hp0, hd]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (schurInvolution_ne_zero hh0)
  have ho := isOrdinary_of_xi_ne_zero hη hxi
  refine ⟨hxi, ho, ?_⟩
  have hw := (ordinary_covariance hη ho).2.2.1
  rw [← hpdef] at hw
  unfold xi at hw
  rw [← hpdef] at hw
  have key : ∀ c : ℤ, C ((c : ℤ) : ℚ) * hPos η.width = C (η.width : ℚ) * hPos η.width →
      c = η.width := by
    intro c hc
    have h1 : (C ((c : ℤ) : ℚ) - C (η.width : ℚ)) * hPos η.width = 0 := by rw [sub_mul, hc, sub_self]
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hh0)
    have h3 : ((c : ℤ) : ℚ) = ((η.width : ℕ) : ℚ) := C_injective _ _ h2
    exact_mod_cast h3
  rcases cellSchur_line hE hl with e | e
  · rw [e, hd, hwd] at hw
    rw [key _ hw.symm]
    simp
  · have hC : ∀ a : ℚ, schurInvolution (C a) = C a := fun a => by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [e, wDeriv_schurInvolution, pDeriv_schurInvolution hp0, hd, hwd, map_mul, hC] at hw
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ] at hw
    have hu : schurInvolution (hPos η.width) ≠ 0 := schurInvolution_ne_zero hh0
    have h1 : ((-1 : Lambda) ^ m) * schurInvolution (hPos η.width) *
        (C (((-readoutOffset η : ℤ)) : ℚ) - C (η.width : ℚ)) = 0 := by
      push_cast
      rw [C_neg]
      linear_combination hw
    have h2 := (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu)
    have h3 : (((-readoutOffset η : ℤ)) : ℚ) = ((η.width : ℕ) : ℚ) :=
      C_injective _ _ (sub_eq_zero.mp h2)
    have h4 : -readoutOffset η = η.width := by exact_mod_cast h3
    rw [abs_eq_neg_self.mpr (by omega)]
    omega

theorem readoutMap_injective {η : MarkedInner} (hη : η.IsLegal) :
    Function.Injective (readoutMap η) := by
  unfold readoutMap
  split_ifs
  · exact (compositionMap_injective hη).comp schurInvolution_involutive.injective
  · exact compositionMap_injective hη

/-- **A zero Hall response descends to the upper mark.** -/
theorem xi_eq_zero_of_compose {κ ω₁ ω : MarkedInner} (hκ : κ.IsLegal) (hκo : κ.IsOrdinary)
    (hω₁ : ω₁.IsLegal) (hp : ω.period = ω₁.period * κ.period) {t : ℤ × ℤ}
    (hE : ω.E = translate t (κ.compose ω₁.E)) (h : xi ω = 0) : xi ω₁ = 0 := by
  have hE1 : IsConnectedSkew ω₁.E := hω₁.1.1
  have hP := toNat_period_mul hω₁ hκ hp
  have hp1 : 0 < ω₁.period.toNat := by have := hω₁.period_pos; omega
  obtain ⟨hNp, -⟩ := fullNormalizer_killed hκ hp1 ω₁.E
  have hN0 := fullNormalizer_ne_zero hκ ω₁.E
  have hRO := readoutMap_outer hκ hE1
  obtain ⟨hhall, -, -, -⟩ := ordinary_covariance hκ hκo
  have e := hhall _ hp1 (readoutOuter κ ω₁.E)
  rw [hRO, derivation_mul_of_killed _ hNp] at e
  unfold xi at h
  rw [hP, hE, cellSchur_translate] at h
  rw [h, mul_zero] at e
  have hxk := xi_ne_zero hκ.readoutLegal hκo
  have e2 : readoutMap κ (pDeriv ω₁.period.toNat (readoutOuter κ ω₁.E)) = 0 :=
    (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hxk)
  have e3 : pDeriv ω₁.period.toNat (readoutOuter κ ω₁.E) = 0 :=
    readoutMap_injective hκ (e2.trans (map_zero _).symm)
  unfold xi
  unfold readoutOuter at e3
  split_ifs at e3
  · rw [pDeriv_schurInvolution hp1] at e3
    have := (mul_eq_zero.mp e3).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    by_contra hc
    exact schurInvolution_ne_zero hc this
  · exact e3

/-- **`eq:coincident-charge` along a descent chain.**  If the first displayed native is ordinary of
offset zero, the second has nonzero Hall response (so it is ordinary) and `|θ'| + u = w'`. -/
theorem descent_charge {F H : Diagram} {χ χ' : Chart} {g : ℕ} (h : DescentChain F H χ χ' g)
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (ho : χ.ω.IsOrdinary)
    (h0 : readoutOffset χ.ω = 0) :
    xi χ'.ω ≠ 0 ∧ χ'.ω.IsOrdinary ∧
      |readoutOffset χ'.ω| + (χ.ω.width : ℤ) = χ'.ω.width := by
  induction h with
  | @terminal F H χ χ' _ _ _ _ _ hax =>
    have hl : IsLine χ.ω.E := by
      rcases hax with ⟨a, -⟩ | ⟨a, -⟩
      · exact Or.inl a
      · exact Or.inr a
    have hl' : IsLine χ'.ω.E := by
      rcases hax with ⟨-, a⟩ | ⟨-, a⟩
      · exact Or.inl a
      · exact Or.inr a
    have hw := width_eq_zero_of_line hχ.2.2.2 ho hl h0
    obtain ⟨a, b, c⟩ := abs_offset_of_line hχ'.2.2.2 hl'
    exact ⟨a, b, by rw [hw, c]; simp⟩
  | @step F H χ χ' χ₁ χ₁' κ κ' d g hs _ ih =>
    obtain ⟨tn, hnat⟩ := hs.native
    obtain ⟨tn', hnat'⟩ := hs.native'
    have hp : χ.ω.period = χ₁.ω.period * κ.period := hs.per.symm
    have hk' := hs.period_eq'
    have hp' : χ'.ω.period = χ₁'.ω.period * κ'.period := by rw [hk']; exact hs.per'.symm
    obtain ⟨hκo, h1o, hκ0, h10⟩ := composite_offset_zero hs.legal hs.proper.2.2.2 hχ.2.2.2 ho
      hp hnat h0
    obtain ⟨ix, -, ih3⟩ := ih hs.proper hs.proper' h1o h10
    have hκ'o : κ'.IsOrdinary := by
      rcases hs.rot with e | e
      · rw [e]; exact hκo
      · rw [e]; exact isOrdinary_rotate hκo
    have hκ'0 : readoutOffset κ' = 0 := by
      rcases hs.rot with e | e
      · rw [e]; exact hκ0
      · rw [e, readoutOffset_rotate hs.legal hκo]; exact hκ0
    have hx' : xi χ'.ω ≠ 0 := fun hz =>
      ix (xi_eq_zero_of_compose hs.legal' hκ'o hs.proper'.2.2.2 hp' hnat' hz)
    have ho' := isOrdinary_of_xi_ne_zero hχ'.2.2.2 hx'
    refine ⟨hx', ho', ?_⟩
    obtain ⟨-, -, ε, hε, hc⟩ := composite_covariance hs.legal' hs.proper'.2.2.2 hχ'.2.2.2 ho' hp'
      hnat'
    rw [hκ'0, zero_add] at hc
    have hw := hs.width
    have hw' := hs.width'
    have hkw : κ'.width = κ.width := by
      rcases hs.rot with e | e
      · rw [e]
      · rw [e, MarkedInner.width_rotate]
    rw [hkw, hk'] at hw'
    have hd : κ.period = (d : ℤ) := hs.period_eq
    rw [hk', hd] at hc
    rw [hd] at hw hw'
    have hd0 : (0 : ℤ) ≤ d := by positivity
    have habs : |readoutOffset χ'.ω| = d * |readoutOffset χ₁'.ω| := by
      rw [hc, abs_mul, abs_mul, abs_of_nonneg hd0]
      rcases hε with e | e <;> rw [e] <;> simp
    rw [habs, hw, hw', ← ih3]
    ring
  | @transport F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨hl, hχ₂, hω, -, -⟩ := ht
    have := ih hχ₂ hχ' (by rw [hω]; exact ho) (by rw [hω]; exact h0)
    rwa [hω] at this
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨hl, hχ₂, hω, -, -⟩ := ht
    have := ih hχ hχ₂ ho h0
    rwa [hω] at this

end SkewRibbonPeriod
