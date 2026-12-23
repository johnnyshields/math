/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.FaithfulResidue

/-!
# The pole order and the exact valuation of a difference of responses

For a literal connected context `K` with the last occurrence `Y` of whole `g`, the corner
determinant of `K` is `κ_K = g^m w` with `m = k + 1 ≥ 1` and `g ∤ w = u κ_W`, so `m = ν_g κ_K`.
The response `Ψ_K(B) = (-1)^{r(K)} s_{K⋆B} / (κ_K s_B)` of an allowed head has a pole of order at
most `m`, and the difference of the responses of two inequivalent allowed heads has exact
`g`-valuation `-m`, stated without a valuation: `g^m (Ψ_K(B_0) - Ψ_K(B_1)) = a / b` with
`a, b` in the ring of symmetric functions and neither divisible by `g`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial
open SkewCoframeRigidity.CapRecognition (WeakCap)

/-- The response `Ψ_K` of a head in the context `K`: `0` for absence, `(-1)^{r(K)} s_K / κ_K`
for a genuine unit, and `(-1)^{r(K)} s_{K⋆B} / (κ_K s_B)` for a positive head, with `r(K) = n + 1`
the number of rows of `K`. -/
noncomputable def contextResponse {n : ℕ} (K : BetaDiagram (n + 1)) (hK : IsNorm K) (κK : Lambda) :
    Faithful.Head Diagram → LamK
  | Faithful.Head.absent => 0
  | Faithful.Head.unit => (-1) ^ (n + 1) * iota K.schur / iota κK
  | Faithful.Head.pos B => (-1) ^ (n + 1) *
      iota (splice (profileBetaDiagram (cellProfile B).2) K (profileBetaDiagram_isNorm _) hK).schur /
        (iota κK * iota (cellProfile B).2.schur)

variable {u q wK : ℕ}

/-- **The pole order and the exact valuation.**  In the setting of `faithful_residue_context`, the
corner determinant of `K` is `g^{k+1} (u κ_W)` with `g ∤ u κ_W`, where `κ_U = g^k u`, so
`m = k + 1 = ν_g κ_K ≥ 1`.  For two inequivalent allowed heads the difference of the unreduced
responses has exact `g`-valuation `-m`: `g^m (Ψ_K(B_0) - Ψ_K(B_1)) = a / b`, `g ∤ a`, `g ∤ b`. -/
theorem faithful_residue_valuation {F : Type*} [Field F] (K : BetaDiagram (u + q + wK + 1 + 1))
    (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected) (hKc : K.Connected)
    {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1))
    (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hd : ((d : ℕ) : ℤ) = rowSeq K (u + q) - colSeq K (u + 1))
    (hlast : ∀ (comp : Multiset CapComponent) (uu : ℕ),
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK =
        (comp.map fun x => x.2.schur).prod →
      wK = (comp.map fun x => x.1 + 1).sum + uu → ∀ x ∈ comp, ¬ Associated g x.2.schur) :
    ∃ (k : ℕ) (uK : Lambda),
      DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u = g ^ k * uK ∧ ¬ g ∣ uK ∧
      DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) (u + q + wK + 1) =
        g ^ (k + 1) * (uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1))
          (fun k => k + (u + q + 2)) wK) ∧
      ¬ g ∣ uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1))
          (fun k => k + (u + q + 2)) wK ∧
      ∀ h h' : Faithful.Head Diagram,
        (∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
          ¬ g ∣ (cellProfile B).2.schur) →
        (∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
          ¬ g ∣ (cellProfile B).2.schur) →
        ¬ Faithful.HeadEquiv h h' →
        ∃ a b : Lambda, ¬ g ∣ a ∧ ¬ g ∣ b ∧
          iota g ^ (k + 1) * (contextResponse K hK (DD hh (rowSeq K) (colSeq K) (fun k => k)
              (fun k => k + 1) (u + q + wK + 1)) h -
            contextResponse K hK (DD hh (rowSeq K) (colSeq K) (fun k => k)
              (fun k => k + 1) (u + q + wK + 1)) h') = iota a / iota b := by
  classical
  set κW := DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK
    with hκW
  obtain ⟨k, uK, hk, hu⟩ := prefix_cofactor_exists K hK hKc hg
  have hκWg : ¬ g ∣ κW := suffix_not_dvd K hK hKc hg hlast
  have hκK : DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) (u + q + wK + 1) =
      g ^ (k + 1) * (uK * κW) := by
    have h3 := corner_three_blocks hh (rowSeq K) (colSeq K) u q wK
      (fun i j hi hj hj' => hh_of_neg (by have := hb1K i j hi hj hj'; omega))
      (fun i j hi hj hj' => hh_of_neg (by have := hb2K i j hi hj hj'; omega))
    rw [h3, hk, ← hgf]
    ring
  have hden : ¬ g ∣ uK * κW := fun hd0 => by
    rcases hg.dvd_or_dvd hd0 with h1 | h1
    · exact hu h1
    · exact hκWg h1
  refine ⟨k, uK, hk, hu, hκK, hden, fun h h' hA hA' hne => ?_⟩
  have hι : Function.Injective (iota : Lambda → LamK) := IsFractionRing.injective Lambda LamK
  have hg0 : iota g ≠ 0 := (map_ne_zero_iff _ hι).mpr hg.ne_zero
  have hw0 : iota (uK * κW) ≠ 0 := (map_ne_zero_iff _ hι).mpr (fun h0 => hden (h0 ▸ dvd_zero g))
  set κK := DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) (u + q + wK + 1) with hκKdef
  -- numerator and denominator of the cleared response of a head
  let num : Faithful.Head Diagram → Lambda
    | Faithful.Head.absent => 0
    | Faithful.Head.unit => (-1) ^ (u + q + wK + 1 + 1) * K.schur
    | Faithful.Head.pos B => (-1) ^ (u + q + wK + 1 + 1) *
        (splice (profileBetaDiagram (cellProfile B).2) K (profileBetaDiagram_isNorm _) hK).schur
  let den : Faithful.Head Diagram → Lambda
    | Faithful.Head.absent => 1
    | Faithful.Head.unit => uK * κW
    | Faithful.Head.pos B => uK * κW * (cellProfile B).2.schur
  have hden_ok : ∀ x : Faithful.Head Diagram,
      (∀ B, x = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
        ¬ g ∣ (cellProfile B).2.schur) → ¬ g ∣ den x := by
    intro x hx
    cases x with
    | absent => exact hg.not_dvd_one
    | unit => exact hden
    | pos B =>
      intro hd0
      rcases hg.dvd_or_dvd hd0 with h1 | h1
      · exact hden h1
      · exact (hx B rfl).2.2 h1
  have hresp : ∀ x : Faithful.Head Diagram,
      (∀ B, x = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
        ¬ g ∣ (cellProfile B).2.schur) →
      iota g ^ (k + 1) * contextResponse K hK κK x = iota (num x) / iota (den x) := by
    intro x hx
    have hs : ∀ B, x = Faithful.Head.pos B → iota (cellProfile B).2.schur ≠ 0 :=
      fun B hB => (map_ne_zero_iff _ hι).mpr (fun h0 => (hx B hB).2.2 (h0 ▸ dvd_zero g))
    cases x with
    | absent => simp [contextResponse, num, den]
    | unit =>
      simp only [contextResponse, num, den, hκK, map_mul, map_pow, map_neg, map_one]
      have : iota uK * iota κW ≠ 0 := by rw [← map_mul]; exact hw0
      field_simp
    | pos B =>
      have h1 := hs B rfl
      simp only [contextResponse, num, den, hκK, map_mul, map_pow, map_neg, map_one]
      have : iota uK * iota κW ≠ 0 := by rw [← map_mul]; exact hw0
      field_simp
  have hden' := hden_ok h hA
  have hden'' := hden_ok h' hA'
  have hnum : ¬ g ∣ num h * den h' - num h' * den h := by
    intro hdvd
    apply hne
    refine faithful_residue_context K hK hb1K hb2K hrc hQc hKc hg hgf res d hd hlast
      ((-1 : F) ^ (u + q + wK + 1 + 1)) (uK := uK) ⟨k, hk, hu⟩
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h h' hA hA' ?_
    have e := (res.ker _).mpr hdvd
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at e
    have hb1 : res.bar (den h) ≠ 0 := fun h0 => hden' ((res.ker _).mp h0)
    have hb2 : res.bar (den h') ≠ 0 := fun h0 => hden'' ((res.ker _).mp h0)
    have key : ∀ x : Faithful.Head Diagram,
        Faithful.clearedResponse res.bar ((-1 : F) ^ (u + q + wK + 1 + 1)) (uK * κW) K.schur
          (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
            (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) x =
        res.bar (num x) / res.bar (den x) := by
      intro x
      cases x <;> simp [Faithful.clearedResponse, num, den, map_mul, map_pow, mul_div_assoc]
    rw [key, key, div_eq_div_iff hb1 hb2]
    exact e
  refine ⟨num h * den h' - num h' * den h, den h * den h', hnum, ?_, ?_⟩
  · intro hd0
    rcases hg.dvd_or_dvd hd0 with h1 | h1
    · exact hden' h1
    · exact hden'' h1
  · rw [mul_sub, hresp h hA, hresp h' hA']
    have h1 : iota (den h) ≠ 0 := (map_ne_zero_iff _ hι).mpr (fun h0 => hden' (h0 ▸ dvd_zero g))
    have h2 : iota (den h') ≠ 0 := (map_ne_zero_iff _ hι).mpr (fun h0 => hden'' (h0 ▸ dvd_zero g))
    rw [map_sub, map_mul, map_mul, map_mul]
    field_simp

end Bridge

end SkewRestorationBash
