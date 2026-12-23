/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/RepetitionDescent.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.RepetitionLayer

/-!
# The descent list of the repetition argument

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:repetition` (`prop:repetition`).

`Chain N F p ℓ T m` is the divisor chain `T_0 = ℓ < T_1 < ⋯ < T_{m+1}` of the proof, each `T_{j+1}`
the least translation by a multiple of `T_j` preserving the signs off `T_jℤ`, with the signs
`p`-periodic off `T_mℤ`.  `Valid F T j d L` records a list `L = (x_{j-1}, …, x_0)` descending
through the layers from the weight `d` (`build`).  For `D = E :: L` the two conditions of
`lem:propagation` hold for every test (`propHyp_of_valid`), and the list satisfies the shape
requirements of `lem:propagation` (`propList_of_valid`).
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

/-- The divisor chain of `prop:repetition` up to `T_{m+1}`, with the signs `p`-periodic off
`T_mℤ`. -/
structure Chain (N : ℕ) (F : Finset ℕ) (p ℓ : ℕ) (T : ℕ → ℕ) (m : ℕ) : Prop where
  zero : T 0 = ℓ
  pos : ∀ j, j ≤ m + 1 → 0 < T j
  dvd : ∀ j, j ≤ m → T j ∣ T (j + 1)
  lt : ∀ j, j ≤ m → T j < T (j + 1)
  dvd_p : ∀ j, j ≤ m + 1 → T j ∣ p
  per : ∀ j, j ≤ m → Per N F (T j) (T (j + 1))
  least : ∀ j, j ≤ m → ∀ t, T j ∣ t → Per N F (T j) t → T (j + 1) ∣ t
  base : Per N F (T m) p

namespace Chain

variable {N : ℕ} {F : Finset ℕ} {p ℓ : ℕ} {T : ℕ → ℕ} {m : ℕ}

theorem dvd_le (h : Chain N F p ℓ T m) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + 1) :
    T a ∣ T b := by
  induction b, hab using Nat.le_induction with
  | base => exact dvd_rfl
  | succ b hab ih => exact (ih (by omega)).trans (h.dvd b (by omega))

theorem ell_dvd (h : Chain N F p ℓ T m) {j : ℕ} (hj : j ≤ m + 1) : ℓ ∣ T j := by
  rw [← h.zero]
  exact h.dvd_le (Nat.zero_le j) hj

theorem two_le (h : Chain N F p ℓ T m) {j : ℕ} (hj : j ≤ m) : 2 * T j ≤ T (j + 1) := by
  obtain ⟨c, hc⟩ := h.dvd j hj
  have h1 := h.lt j hj
  have h2 := h.pos j (by omega)
  rcases c with _ | _ | c
  · rw [hc] at h1; simp at h1
  · rw [hc] at h1; simp at h1
  · rw [hc]; nlinarith

theorem dvd_N (h : Chain N F p ℓ T m) (hpN : p ∣ N) {j : ℕ} (hj : j ≤ m + 1) : T j ∣ N :=
  (h.dvd_p j hj).trans hpN

/-- A multiple of `T_{j+1}` translates the signs off `T_jℤ`. -/
theorem per_of_dvd (h : Chain N F p ℓ T m) (hpN : p ∣ N) {j : ℕ} (hj : j ≤ m) {t : ℕ}
    (ht : T (j + 1) ∣ t) : Per N F (T j) t :=
  (h.per j hj).of_dvd (h.dvd_N hpN (by omega)) (h.dvd j hj) ht

end Chain

/-- The state at layer `j` with weight `d`: `d ∈ T_jℤ ∖ T_{j+1}ℤ` and `T_{j+1} ≤ N - d`. -/
def St (N : ℕ) (T : ℕ → ℕ) (j d : ℕ) : Prop :=
  T j ∣ d ∧ ¬ T (j + 1) ∣ d ∧ T (j + 1) ≤ N - d

/-- The descent `L = (x_{j-1}, …, x_0)` from the weight `d`: the entry `x_c` lies in
`T_cℤ ∖ T_{c+1}ℤ` and `f_{x_c} ≠ f_{s + x_c}` with `s` the weight before it. -/
inductive Valid (F : Finset ℕ) (T : ℕ → ℕ) : ℕ → ℕ → List ℕ → Prop
  | nil (j d : ℕ) : Valid F T j d []
  | cons (j d x : ℕ) (L : List ℕ) : 0 < x → T j ∣ x → ¬ T (j + 1) ∣ x →
      sgn F x ≠ sgn F (d + x) → Valid F T j (d + x) L → Valid F T (j + 1) d (x :: L)

section Build

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ} {T : ℕ → ℕ} {m : ℕ}

theorem build (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) :
    ∀ j, j ≤ m → ∀ d, St N T j d → ∃ L, Valid F T j d L ∧ St N T 0 (d + L.sum) := by
  intro j
  induction j with
  | zero =>
    intro _ d hd
    exact ⟨[], Valid.nil 0 d, by simpa using hd⟩
  | succ j ih =>
    intro hj d hd
    obtain ⟨hBd, hCd, hCle⟩ := hd
    obtain ⟨x, hx0, h2x, hAx, hBx, hne, hAd', hBd', hle'⟩ :=
      layer_step hp (A := T j) (B := T (j + 1)) (C := T (j + 1 + 1)) (d := d)
        (hch.ell_dvd (by omega)) (hch.dvd j (by omega)) (hch.dvd (j + 1) hj)
        (hch.dvd_N hp.p_dvd (by omega)) (hch.dvd_p _ (by omega)) (hch.two_le hj)
        (hch.pos _ (by omega)) (hch.per j (by omega)) (hch.per (j + 1) hj)
        (hch.least (j + 1) hj) hBd hCd hCle
    obtain ⟨L, hV, hS⟩ := ih (by omega) (d + x) ⟨hAd', hBd', hle'⟩
    refine ⟨x :: L, Valid.cons j d x L hx0 hAx hBx hne hV, ?_⟩
    simpa [add_assoc] using hS

end Build

namespace Valid

variable {F : Finset ℕ} {T : ℕ → ℕ}

theorem layer {j d : ℕ} {L : List ℕ} (h : Valid F T j d L) :
    ∀ z ∈ L, ∃ c, c < j ∧ T c ∣ z ∧ ¬ T (c + 1) ∣ z := by
  induction h with
  | nil j d => intro z hz; simp at hz
  | cons j d x L hx0 hTx hnTx _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨j, by omega, hTx, hnTx⟩
    · obtain ⟨c, hc, h1, h2⟩ := ih z hz
      exact ⟨c, by omega, h1, h2⟩

theorem pos {j d : ℕ} {L : List ℕ} (h : Valid F T j d L) : ∀ z ∈ L, 0 < z := by
  induction h with
  | nil j d => intro z hz; simp at hz
  | cons j d x L hx0 _ _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx0
    · exact ih z hz

end Valid

section Conds

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ} {T : ℕ → ℕ} {m : ℕ}

theorem not_dvd_of_B0_ne (hp : Profile N F H p ℓ B0) {x : ℕ} (hB : B0 (x : ZMod p) ≠ 0) :
    ¬ p ∣ x := by
  intro h
  apply hB
  rw [(ZMod.natCast_eq_zero_iff x p).mpr h, hp.B0_zero]

theorem Valid.nodup (hch : Chain N F p ℓ T m) {j d : ℕ} {L : List ℕ} (h : Valid F T j d L)
    (hj : j ≤ m + 1) : L.Nodup := by
  induction h with
  | nil j d => exact List.nodup_nil
  | cons j d x L hx0 hTx hnTx _ hV ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (by omega)⟩
    intro hx
    obtain ⟨c, hc, h1, h2⟩ := hV.layer x hx
    exact h2 ((hch.dvd_le (by omega : c + 1 ≤ j) (by omega)).trans hTx)

/-- At a position of a later layer the translation by a multiple of `T_{c+2}` keeps the sign. -/
theorem sgn_later (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {c j d z : ℕ}
    (hcj : c + 2 ≤ j) (hj : j ≤ m + 1) (hd : T j ∣ d) (hz0 : 0 < z) (hdz : d + z < N)
    (hz2 : ¬ T (c + 1) ∣ z) :
    sgn F z = sgn H (d + z) := by
  have hTd : T (c + 2) ∣ d := (hch.dvd_le hcj hj).trans hd
  have hTd1 : T (c + 1) ∣ d := (hch.dvd_le (by omega) (by omega)).trans hTd
  have hnd : ¬ T (c + 1) ∣ d + z := fun h => hz2 ((Nat.dvd_add_right hTd1).mp h)
  have hnp : ¬ p ∣ d + z := fun h => hnd ((hch.dvd_p _ (by omega)).trans h)
  rw [← hp.agree (d + z) (by omega) hdz hnp]
  have hmod : z ≡ d + z [MOD T (c + 2)] := by
    have := ((Nat.modEq_zero_iff_dvd.mpr hTd).add_right z).symm
    simpa using this
  exact Per.eq_of_modEq (hch.dvd_N hp.p_dvd (by omega : c + 1 ≤ m + 1)) (hch.per (c + 1) (by omega))
    (hch.dvd (c + 1) (by omega)) hz0 (by omega) (by omega) hdz hz2 hmod

end Conds

end SkewRibbonClock
