/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedBridge3.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SignedBridge2
import SkewRestorationClock.Domino.SignedAbs3

/-!
# `lem:signed`, the induction

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "The leading levels have the assertion by `lem:leading`.  Induct on
`τ = -h - b + 1, …, L₁ - b`, setting `v = τ + b`, `f = Z_v`, `g = (B₀)_{τ+h}`."

`LeadLists` is the output of `lem:leading` for the leading lists `Θ = Z_{-h}`, `β = (B₀)_{-b}`, and
the active shift `x`.  `signed_induction` proves, from `SignedInput`, `LeadLists` and the bound
`L`, the regularity of `Z_{τ+b}` and `(B₀)_{τ+h}` for `-h - b ≤ τ ≤ L - b`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p q w h b : ℕ} {Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}

/-- **The output of `lem:leading`** for the leading lists `Θ = Z_{-h}`, `β = (B₀)_{-b}`: `Θ` agrees
off the grid class with an odd `q`-periodic list `α` (`eq:split-leading`), `β` is `q`-periodic of
least period `q` with sum zero, the translate-reflection spans of `β` and `α` are disjoint, and a
positive active shift `x` with `θ_x ≠ 0` exists with the active shifts and `p` generating the lift
cycle. -/
structure LeadLists (p q w h b x : ℕ) (Z B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop where
  ex : ∃ A : ℤ → LambdaField,
    (∀ y, A (y + q) = A y) ∧ (∀ y, ¬ y ≡ (w : ℤ) [ZMOD q] → sZ p Z (-(h : ℤ)) y = A y) ∧
    (∀ y, A (2 * w - y) = -A y) ∧ (∀ y, sZ p B (-(b : ℤ)) (y + q) = sZ p B (-(b : ℤ)) y) ∧
    (∀ t : ℤ, (∀ y, sZ p B (-(b : ℤ)) (y + t) = sZ p B (-(b : ℤ)) y) → (q : ℤ) ∣ t) ∧
    ∑ d ∈ Finset.range q, sZ p B (-(b : ℤ)) d = 0 ∧ ∑ d ∈ Finset.range q, A d = 0 ∧
    Disjoint (reflSpan (sZ p B (-(b : ℤ)))) (reflSpan A)
  hx0 : 0 < x
  hxp : x < p
  hxq : q ∣ x
  hθ : sZ p Z (-(h : ℤ)) ((h : ℤ) + x) ≠ 0
  hgen : ∀ y : ℤ, (q : ℤ) ∣ y →
    y ∈ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ sZ p Z (-(h : ℤ)) ((h : ℤ) + n) ≠ 0 ∧ (q : ℤ) ∣ n})

theorem sZ_skew (hp : 0 < p) {w : ℕ} (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (hskew : LevelSkew p w P) {v : ℤ} (hv : v ≤ p) {c c' : ℤ} (hcc : c + c' ≡ (w : ℤ) - v [ZMOD p]) :
    sZ p P v c = - sZ p P v c' := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hnnc : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hnnc' : (((c' % (p : ℤ)).toNat : ℕ) : ℤ) = c' % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have := hskew v (c % (p : ℤ)).toNat (c' % (p : ℤ)).toNat hv (by
    rw [hnnc, hnnc']
    exact ((Int.mod_modEq c p).add (Int.mod_modEq c' p)).trans hcc)
  exact this

theorem signed_base (I : SignedInput p q w h b Z B) {x : ℕ} (Ld : LeadLists p q w h b x Z B) :
    RegularLevel q w Z (-(h : ℤ)) ∧ RegularLevel q w B (-(b : ℤ)) := by
  obtain ⟨A, hA, hΘ, hAodd, hβ, hβl, hβs, hAs, hd⟩ := Ld.ex
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast I.hqp
  refine ⟨fun i hi => ?_, fun i _ => ?_⟩
  · have hig : ¬ (i : ℤ) ≡ w [ZMOD q] := by
      intro h1; apply hi
      refine ⟨h1, ?_⟩
      have := (h1.sub I.hhw)
      have h2 : (i : ℤ) + -(h : ℤ) ≡ 0 [ZMOD q] := by simpa [sub_eq_add_neg] using this
      exact h2
    have e1 := hΘ i hig
    have hig' : ¬ ((i + q : ℕ) : ℤ) ≡ w [ZMOD q] := by
      push_cast
      exact fun h1 => hig ((Int.modEq_iff_dvd.mpr ⟨1, by ring⟩ : (i : ℤ) ≡ i + q [ZMOD q]).trans h1)
    have e2 := hΘ ((i + q : ℕ) : ℤ) hig'
    rw [sZ_nat I.hp] at e1 e2
    rw [e2, e1]
    push_cast; exact hA i
  · have := hβ i
    rw [← sZ_nat I.hp, ← sZ_nat I.hp]
    push_cast; exact this

theorem signed_step (I : SignedInput p q w h b Z B) {x : ℕ} (Ld : LeadLists p q w h b x Z B)
    {τ : ℤ} (hτ : -(h : ℤ) - b < τ) (hτb : τ + b ≤ p) (hτh : τ + h ≤ p)
    (hΛ : 2 * (q : ℤ) ≤ (p : ℤ) + w + 2 - τ) (hhΛ : (h : ℤ) + x ≤ (p : ℤ) + w + 1 - τ)
    (IH : ∀ τ' : ℤ, -(h : ℤ) - b ≤ τ' → τ' < τ →
      RegularLevel q w Z (τ' + b) ∧ RegularLevel q w B (τ' + h)) :
    RegularLevel q w Z (τ + b) ∧ RegularLevel q w B (τ + h) := by
  obtain ⟨A, hA, hΘ, hAodd, hβ, hβl, hβs, hAs, hd⟩ := Ld.ex
  obtain ⟨Rf, hRf⟩ := signedEnv_mid I hτ hτb hτh IH
  have hp := I.hp
  let E : SignedEnv LambdaField p q :=
    { f := sZ p Z (τ + b)
      g := sZ p B (τ + h)
      A := A
      β := sZ p B (-(b : ℤ))
      Θ := sZ p Z (-(h : ℤ))
      w := w
      s := (w : ℤ) - τ
      b := b
      hh := h
      Λ := (p : ℤ) + w + 1 - τ
      x := x
      Rf := Rf
      hq := I.hq
      hp := hp
      hqp := I.hqp
      hfp := fun y => sZ_add_p Z _ y
      hΘp := fun y => sZ_add_p Z _ y
      hgp := fun y => sZ_add_p B _ y
      hA := hA
      hβ := hβ
      hhh := I.hhw
      hΘ := hΘ
      hAodd := hAodd
      hβskew := fun y => by
        have := sZ_skew hp B I.skewB (v := -(b : ℤ)) (by omega) (c := y) (c' := (w : ℤ) + b - y)
          (by rw [show y + ((w : ℤ) + b - y) = (w : ℤ) - -(b : ℤ) by ring])
        linear_combination this
      hβleast := hβl
      hβsum := hβs
      hAsum := hAs
      hdisj := hd
      hfref := fun y => sZ_skew hp Z I.skewZ (v := τ + b) hτb (c := (w : ℤ) - τ - b - y) (c' := y)
        (by rw [show (w : ℤ) - τ - b - y + y = (w : ℤ) - (τ + b) by ring])
      hgref := fun y => sZ_skew hp B I.skewB (v := τ + h) hτh (c := (w : ℤ) - τ - h - y) (c' := y)
        (by rw [show (w : ℤ) - τ - h - y + y = (w : ℤ) - (τ + h) by ring])
      hΛ := by omega
      hE := hRf
      hxq := by exact_mod_cast Ld.hxq
      hx0 := by exact_mod_cast Ld.hx0
      hxp := by exact_mod_cast Ld.hxp
      hhΛ := ⟨by positivity, hhΛ⟩
      hθx := Ld.hθ
      hgen := Ld.hgen }
  have hpp : ∀ n : ℕ, ∀ P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, ∀ v : ℤ,
      sZ p P v (n : ℤ) = sLevel P v n := fun n P v => sZ_nat hp P v n
  constructor
  · intro i hi
    have := E.f_regular (i : ℤ) (by
      rintro ⟨h1, h2⟩
      apply hi
      refine ⟨h1, ?_⟩
      have h4 : (q : ℤ) ∣ 2 * (w : ℤ) + b - ((w : ℤ) - τ) := Int.modEq_iff_dvd.mp h2
      have h5 : (i : ℤ) + (τ + b) ≡ w + (τ + b) [ZMOD q] := h1.add_right _
      refine h5.trans ?_
      refine Int.modEq_iff_dvd.mpr ?_
      have : (0 : ℤ) - (w + (τ + b)) = -(2 * (w : ℤ) + b - ((w : ℤ) - τ)) := by ring
      rw [this]
      exact dvd_neg.mpr h4)
    have e : ((i + q : ℕ) : ℤ) = (i : ℤ) + q := by push_cast; ring
    have h1 := hpp (i + q) Z (τ + b)
    have h2 := hpp i Z (τ + b)
    rw [e] at h1
    change sLevel Z (τ + b) (i + q) = sLevel Z (τ + b) i
    rw [← h1, ← h2]; exact this
  · intro i hi
    have := E.g_regular (i : ℤ) (by
      rintro ⟨h1, h2⟩
      apply hi
      refine ⟨h1, ?_⟩
      have h4 : (q : ℤ) ∣ 3 * (w : ℤ) - ((w : ℤ) - τ) := Int.modEq_iff_dvd.mp h2
      have h5 : (i : ℤ) + (τ + h) ≡ w + (τ + h) [ZMOD q] := h1.add_right _
      refine h5.trans ?_
      refine Int.modEq_iff_dvd.mpr ?_
      have hh' : (q : ℤ) ∣ (w : ℤ) - h := Int.modEq_iff_dvd.mp I.hhw
      have : (0 : ℤ) - (w + (τ + h)) = -(3 * (w : ℤ) - ((w : ℤ) - τ)) + ((w : ℤ) - h) := by ring
      rw [this]
      exact dvd_add (dvd_neg.mpr h4) hh')
    have e : ((i + q : ℕ) : ℤ) = (i : ℤ) + q := by push_cast; ring
    have h1 := hpp (i + q) B (τ + h)
    have h2 := hpp i B (τ + h)
    rw [e] at h1
    change sLevel B (τ + h) (i + q) = sLevel B (τ + h) i
    rw [← h1, ← h2]; exact this

/-- **`lem:signed`, the induction.**  For `L ≤ L₁` (the four terms of `eq:depth`), the red level
`Z_v` is regular for `-h ≤ v ≤ L` and the blue level `(B₀)_u` for `-b ≤ u ≤ L - b + h`. -/
theorem signed_induction (I : SignedInput p q w h b Z B) {x : ℕ} (Ld : LeadLists p q w h b x Z B)
    {L : ℤ} (hL : L ≤ depthL1 p w q h b x) :
    ∀ τ : ℤ, -(h : ℤ) - b ≤ τ → τ + b ≤ L →
      RegularLevel q w Z (τ + b) ∧ RegularLevel q w B (τ + h) := by
  have hL' : L ≤ (p : ℤ) - 1 ∧ L ≤ (p : ℤ) - 1 - h + b ∧ L ≤ (p : ℤ) + w + 2 - 2 * q + b ∧
      L ≤ (p : ℤ) + w + 1 - (h + x) + b := by
    unfold depthL1 at hL
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  suffices H : ∀ n : ℕ, ∀ τ : ℤ, τ = -(h : ℤ) - b + n → τ + b ≤ L →
      RegularLevel q w Z (τ + b) ∧ RegularLevel q w B (τ + h) by
    intro τ hτ hτL
    exact H (τ + h + b).toNat τ (by omega) hτL
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ hτ hτL
    by_cases hn : n = 0
    · subst hn
      have hτ0 : τ = -(h : ℤ) - b := by simpa using hτ
      subst hτ0
      obtain ⟨h1, h2⟩ := signed_base I Ld
      refine ⟨?_, ?_⟩
      · rw [show -(h : ℤ) - b + b = -(h : ℤ) by ring]; exact h1
      · rw [show -(h : ℤ) - b + h = -(b : ℤ) by ring]; exact h2
    · refine signed_step I Ld (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      intro τ' hτ'0 hτ'
      exact ih (τ' + h + b).toNat (by omega) τ' (by omega) (by omega)

end SkewRestorationClock.Domino
