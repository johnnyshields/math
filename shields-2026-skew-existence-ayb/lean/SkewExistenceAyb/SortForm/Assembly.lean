/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.ReverseSort
import SkewExistenceAyb.SortForm.Opposed
import SkewExistenceAyb.SortForm.Static

/-!
# The static form of `eq:inverse-sort` on actual signals

`subsec:phase-coordinates` and `subsec:reverse-sort`.  On a common template of pitch `f`, with the
two selected slots at even phases, static donor slots at even phases and constant slots at odd
phases, every field of the bundle `StaticForm` is supplied by the signals of the words, except
`zero`, which is `eq:inverse-sort` itself (`exists_staticForm`).

* `P` is the first selected series on `A`, `F γ` the donor series divided by it, so that `P F γ`
  is the donor series on `A` below the horizon.
* `S` is the aligned ratio and `Q` the normalized opposed port series on `B^*`.
* `Φ v` is the opposed coordinate at the residue `v` on the second label.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- The selected series times a static series is the slot series below the horizon. -/
theorem slot_mul_static {A : Diagram} (hA : IsConnectedSkew A) {f M : ℕ} {l l₁ : Label}
    {r r₁ : ℕ} (M0 : 0 < M) (head : signal hA l₁ r₁ ≠ 0) :
    (X : HField⟦X⟧) ^ M ∣
      slotSeries hA f M l₁ r₁ * staticSlot hA f M l₁ r₁ l r - slotSeries hA f M l r := by
  set g := slotSeries hA f M l₁ r₁ with hg
  have g0 : constantCoeff g ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hg, slotSeries, coeff_mk, ite_eq_left M0,
      zero_mul, zero_add]
    exact head
  have near : (X : HField⟦X⟧) ^ M ∣
      staticSlot hA f M l₁ r₁ l r - slotSeries hA f M l r * g⁻¹ := by
    rw [X_pow_dvd_iff]
    intro a ha
    rw [map_sub, staticSlot, coeff_mk, ite_eq_left ha, ← hg, sub_self]
  have e : g * staticSlot hA f M l₁ r₁ l r - slotSeries hA f M l r
      = g * (staticSlot hA f M l₁ r₁ l r - slotSeries hA f M l r * g⁻¹) := by
    rw [mul_sub, mul_left_comm, PowerSeries.mul_inv_cancel _ g0, mul_one]
  rw [e]
  exact near.mul_left _

/-- **The static form of `eq:inverse-sort` from actual signals.**

`A → B` is coequal on a common template of pitch `f` with outers `D`, `E`; the selected slots `pY`,
`pX` sit at even phases, and the slots at odd phases are constant.  `P'` is the first period of
`B^*`.  The static donors `q γ` are distinct slots at even phases, not selected and occupied at
every age; `v γ`, `vs` are the residues of the opposed receivers, with `v γ₀` odd and
`V_{P'}[v γ₀] ≠ 0`.

Then there are the aligned ratio `S`, the opposed port series `Q` and the opposed coordinates `Φ`,
and the static form of `eq:inverse-sort` holds as soon as `eq:inverse-sort` itself does. -/
theorem exists_staticForm {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) {f w M : ℕ} (hf : f ≠ 0) (hw : w < f)
    (sA : span A = M * f + w) (sB : span B = M * f + w) (sD : span D = M) (sE : span E = M)
    (hco : cellSchur D = cellSchur E) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX) (evenY : Even pY.2) (evenX : Even pX.2)
    (portA : ∀ j ≤ M, bit A pY.1 (j * f + pY.2) = bit D .Y j ∧
      bit A pX.1 (j * f + pX.2) = bit D .X j)
    (portB : ∀ j ≤ M, bit B pY.1 (j * f + pY.2) = bit E .Y j ∧
      bit B pX.1 (j * f + pX.2) = bit E .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit A l k = c ∧ bit B l k = c)
    (fixed : ∀ l r, r < f → Odd r → FixedSlot A f l r)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate B) k ∧ wordY P' k = wordY (rotate B) k)
    (eX : ∀ j < f, wordX (rotate B) j = 1 → ∀ a, a * f + j < span (rotate B) →
      wordX (rotate B) (a * f + j) = 1)
    (eY : ∀ s < f, wordY (rotate B) s = 0 → ∀ a, a * f + s ≤ span (rotate B) →
      wordY (rotate B) (a * f + s) = 0)
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι} {γ₀ : ι} (mem : γ₀ ∈ Γ)
    (q : ι → Label × ℕ) (inj : Set.InjOn q Γ)
    (donor : ∀ γ ∈ Γ, 0 < (q γ).2 ∧ (q γ).2 < f ∧ Even (q γ).2 ∧ q γ ≠ pY ∧ q γ ≠ pX)
    (occ : ∀ c < M, bit A (q γ₀).1 (c * f + (q γ₀).2) = 1)
    (v : ι → Fin f) (vs : Fin f) (odd : Odd (v γ₀ : ℕ)) (ne : vA hP (v γ₀) ≠ 0)
    {ps : Label × ℕ} (hps : ps = pY ∨ ps = pX)
    (wA wB : ι → ℕ → ℤ) (h : ι → ℕ) (hn : h γ₀ + 1 ≤ M) (wAs wBs : ℕ → ℤ) (hs : ℕ) :
    ∃ (S Q : HField⟦X⟧) (Φ : Fin f → HField⟦X⟧),
      (∀ k ≤ M * f + w, uA hB k = coeff k (expand f hf S * mk (uA hA))) ∧
      (∀ j < M, coeff j Q = coeff j (stream (isConnectedSkew_rotate hB) f
        (pX.1.swap, w - pX.2))) ∧
      (∀ u : Fin f, (X : HField⟦X⟧) ^ M ∣ phase f (mk (vA (isConnectedSkew_rotate hB))) u
        - Φ u * phase f (mk (uA (isConnectedSkew_rotate hB))) 0) ∧
      (∀ u : Fin f, constantCoeff (Φ u) = vA hP u) ∧
      (∀ γ ∈ Γ, (X : HField⟦X⟧) ^ M ∣
        slotSeries hA f M pY.1 pY.2 * staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2
          - slotSeries hA f M (q γ).1 (q γ).2) ∧
      (inverseSum Γ S (slotSeries hA f M pY.1 pY.2) Q
          (fun γ => staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2) (fun γ => Φ (v γ)) (Φ vs)
          (slotSeries hA f M ps.1 ps.2) wA wB h wAs wBs hs = 0 →
        Nonempty (StaticForm Γ γ₀ S wA wB h wAs wBs hs)) := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  have fpos : 0 < f := Nat.pos_of_ne_zero hf
  have pY2 : pY.2 < f := by omega
  have pX2 : pX.2 < f := by omega
  have hL : M * f ≤ span A := by omega
  have fM : 1 * f ≤ M * f := Nat.mul_le_mul_right f M0
  have head : signal hA pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hA (by omega) ?_
    have h1 := (portA 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add] at h1
    rw [h1]
    exact bit_zero D .Y
  have hB' := isConnectedSkew_rotate hB
  have sB' : span (rotate B) = M * f + w := span_rotate.trans sB
  obtain ⟨S, Q, rel, Q0, Qs, dSQ⟩ := exists_selected_data hA hB hD hE co hf hw sA sB sD sE hco
    hpY hpX hne portA portB off
  obtain ⟨Seat⟩ := nonempty_seats hP
  obtain ⟨Φ, Φcong, Φval, Φret⟩ := exists_opposed_phases hA pY2 head M0 hP sP Seat hB'
    (by omega) pre eX eY
  obtain ⟨l, r, r0, rf, rodd, nej, occj, Φ0⟩ := exists_static_argument_second hA hL pY2 evenY
    head M0 fixed hP sP odd ne (Φval (v γ₀))
  obtain ⟨d0, df, -, dY, dX⟩ := donor γ₀ mem
  set δd := staticDir hA f M pY.1 pY.2 (q γ₀).1 (q γ₀).2 with hδd
  set δj := staticDir hA f M pY.1 pY.2 l r with hδj
  have specd := staticDir_spec hA hL d0 df pY2 dY occ head M0
  have specj := staticDir_spec hA hL r0 rf pY2 nej occj head M0
  have jX : (l, r) ≠ pX := fun c => by
    have : r = pX.2 := (Prod.ext_iff.1 c).2
    exact Nat.not_even_iff_odd.2 rodd (this ▸ evenX)
  -- the port signals are constants of both families
  have kill : ∀ (δ : ℕ → IntDeriv HField) (t : Label × ℕ),
      (∀ a l' r', r' < f → (l', r') ≠ t → ∀ n,
        δ a (coeff n (slotSeries hA f M l' r')) = 0) → pY ≠ t → pX ≠ t →
      ∀ a, ∀ p : Label × ℕ, p = pY ∨ p = pX → ∀ j < M,
        δ a (signal hA p.1 (j * f + p.2)) = 0 := by
    intro δ t spec nY nX a p hp j hj
    have pf : p.2 < f := by rcases hp with rfl | rfl <;> assumption
    have np : (p.1, p.2) ≠ t := by
      rcases hp with rfl | rfl
      exacts [nY, nX]
    have := spec a p.1 p.2 pf np j
    rwa [slotSeries, coeff_mk, ite_eq_left hj] at this
  have kd := fun a => dSQ (δd a) (kill δd (q γ₀) specd.1 dY.symm dX.symm a)
  have kj := fun a => dSQ (δj a) (kill δj (l, r) specj.1 nej.symm jX.symm a)
  obtain ⟨Φd, hΦd⟩ := Φret δd fun l' r' hr' => ⟨_, specd.2 l' r' hr'⟩
  obtain ⟨Φj, hΦj⟩ := Φret δj fun l' r' hr' => ⟨_, specj.2 l' r' hr'⟩
  have comm : ∀ b x, δd 0 (δj b x) = δj b (δd 0 x) := fun b x =>
    staticDir_comm hA hL d0 df r0 rf pY2 dY nej occ occj head M0 0 b x
  have mixed : ∀ u, Retimed M δj (Φd u) (PhaseCoords.D (δd 0) (Φj u)) := fun u =>
    retimed_mixed M0 comm (hΦd u) (hΦj u)
  have low : ∀ {δ : ℕ → IntDeriv HField} {φ ψ : HField⟦X⟧}, Retimed M δ φ ψ →
      Retimed (h γ₀ + 1) δ φ ψ := fun r a ha => r a (by omega)
  refine ⟨S, Q, Φ, rel, Qs, Φcong, Φval, fun γ _ => slot_mul_static hA M0 head, fun zero => ?_⟩
  have ps2 : ps.2 < f := by rcases hps with rfl | rfl <;> assumption
  have nd : (ps.1, ps.2) ≠ q γ₀ := by
    rcases hps with rfl | rfl
    exacts [dY.symm, dX.symm]
  have nj : (ps.1, ps.2) ≠ (l, r) := by
    rcases hps with rfl | rfl
    exacts [nej.symm, jX.symm]
  refine ⟨
    { P := slotSeries hA f M pY.1 pY.2
      Q := Q
      Φs := Φ vs
      Ps := slotSeries hA f M ps.1 ps.2
      Φs1 := Φd vs
      Φs2 := PhaseCoords.D (δd 0) (Φj vs)
      F := fun γ => staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2
      Φ := fun γ => Φ (v γ)
      Φ1 := fun γ => Φd (v γ)
      Φj := fun γ => Φj (v γ)
      Φ2 := fun γ => PhaseCoords.D (δd 0) (Φj (v γ))
      δd := δd
      δj := δj
      mem := mem
      zero := zero
      db := fun a i => (kd a).1 i
      jb := fun a i => (kj a).1 i
      dP := fun a i => specd.1 a pY.1 pY.2 pY2 dY.symm i
      jP := fun a i => specj.1 a pY.1 pY.2 pY2 nej.symm i
      dQ := fun a i => (kd a).2 i
      jQ := fun a i => (kj a).2 i
      dPs := fun a i => specd.1 a ps.1 ps.2 ps2 nd i
      jPs := fun a i => specj.1 a ps.1 ps.2 ps2 nj i
      dF := fun γ hγ => ?_
      jF := fun γ hγ => ?_
      dΦ := fun γ _ => low (hΦd (v γ))
      jΦ := fun γ _ => low (hΦj (v γ))
      jΦ1 := fun γ _ => low (mixed (v γ))
      dΦs := low (hΦd vs)
      jΦs1 := low (mixed vs)
      P0 := ?_
      Q0 := by rw [Q0]; exact one_ne_zero
      Φ0 := Φ0 _ (hΦj (v γ₀)) }⟩
  · have r := specd.2 (q γ).1 (q γ).2 (donor γ hγ).2.1
    have e : ((q γ).1, (q γ).2) = ((q γ₀).1, (q γ₀).2) ↔ γ = γ₀ :=
      ⟨fun c => inj hγ mem c, fun c => by rw [c]⟩
    simp only [e] at r
    exact low r
  · have r' := specj.2 (q γ).1 (q γ).2 (donor γ hγ).2.1
    have e : ((q γ).1, (q γ).2) ≠ (l, r) := fun c => by
      have : (q γ).2 = r := (Prod.ext_iff.1 c).2
      exact Nat.not_even_iff_odd.2 rodd (this ▸ (donor γ hγ).2.2.1)
    rw [ite_eq_right e] at r'
    exact low r'
  · rw [← coeff_zero_eq_constantCoeff_apply, slotSeries, coeff_mk, ite_eq_left M0, zero_mul,
      zero_add]
    exact head

end SkewExistenceAyb.PhaseCoords.SortForm
