/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Growth

/-!
# The descending comparison carried to the last grid

The part of the proofs of `lem:two-offsets` and `lem:two-caps` which starts from
`eq:shifted-upper`: the comparison at the least period `d` of the leading list, the growth of the
grid from `d` to `b` (`eq:reach-increment`), and the description of the differences left over
(`eq:shifted-isolated`).

`eq:shifted-upper` is a hypothesis here, at every start and shift private at `b`, on both
headings.  The case of positive reach `h` of the comparison (`H + c` in `lem:two-offsets`,
`η = c - a` in `lem:two-caps`) is treated.
-/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements

variable {d b M : ℕ} {K : Type*} [Field K] [CharZero K] {hdb : d ∣ b} {hbM : b ∣ M}
  {F : ℕ → ZMod b → K} {B : ZMod d → K} {c h U : ℕ} {Δ : ℕ → ZMod M → K}

/-- **Restricted growth** from `d` (`lem:two-caps`): the grids reached from `d` by steps `D → E`
in which `E` preserves the profiles of grades `0 < i < D` off the `D`-grid (`per`), and a
`D`-multiple preserving them there, and on the `D`-grid away from `i ≡ h - c`, is an `E`-multiple
(`grow`). -/
inductive RestrictedGrowth (F : ℕ → ZMod b → K) (c h d : ℕ) : ℕ → Prop
  | base : RestrictedGrowth F c h d d
  | step {D E : ℕ} (prev : RestrictedGrowth F c h d D) (hDE : D ∣ E) (hEb : E ∣ b)
      (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
        ZMod.castHom (hDE.trans hEb) (ZMod D) r ≠ 0 → F i (r + w) = F i r)
      (grow : ∀ y : ZMod b, ZMod.castHom (hDE.trans hEb) (ZMod D) y = 0 →
        (∀ i, 0 < i → i < D → ∀ z : ZMod b,
          (ZMod.castHom (hDE.trans hEb) (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) →
            F i (z + y) = F i z) →
        ZMod.castHom hEb (ZMod E) y = 0) :
      RestrictedGrowth F c h d E

omit [Field K] [CharZero K] in
theorem RestrictedGrowth.dvd {D : ℕ} (H : RestrictedGrowth F c h d D) : d ∣ D := by
  induction H with
  | base => exact dvd_rfl
  | step _ hDE _ _ _ ih => exact ih.trans hDE

/-- **The comparison along the growth** (`lem:two-offsets`, `lem:two-caps`): with
`eq:shifted-upper` at the `b`-private starts on both headings, every difference of reach larger
than `c` is compared at each grid `D ∣ b` reached by restricted growth. -/
theorem compared_of_growth [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h)
    (hbU : b ≤ U) {κ : ZMod M} (hκ : ZMod.castHom hbM (ZMod b) κ = c)
    (hO : OrderedAt (dvd_refl b) hbM F h U Δ)
    (hO' : OrderedAt (dvd_refl b) hbM F h U (turned κ Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    {D : ℕ} (G : RestrictedGrowth F c h d D) (hDb : D ∣ b) :
    ∀ T, c < T → Compared hDb hbM c Δ T := by
  have atGrid : ∀ (D : ℕ) (hDb : D ∣ b), res hDb hbM κ = c := fun D hDb => by
    unfold res
    rw [hκ, map_natCast]
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction G with
  | base =>
    intro T _
    exact compared L (hb0.trans_le hbU) (atGrid d hDb) (orderedAt_of_dvd hdb hDb hO)
      (orderedAt_of_dvd hdb hDb hO') hbig hexc T
  | @step D E prev hDE hEb per grow ih =>
    have hD : D ∣ b := hDE.trans hEb
    have : NeZero D := ⟨fun e => NeZero.ne b (Nat.eq_zero_of_zero_dvd (e ▸ hD))⟩
    have hDU : D ≤ U := (Nat.le_of_dvd hb0 hD).trans hbU
    exact compared_next hDE (orderedAt_of_dvd hD hD hO) (atGrid D hD) (atGrid E hEb)
      (orderedAt_of_dvd hD hD hO') L.h_pos hDU
      (fun i hi => refl i (hi.trans_le (Nat.le_of_dvd hb0 hD))) (ih hD) per grow hbig

/-- **`eq:shifted-isolated`** (`lem:two-offsets`; also the remainder in `lem:two-caps`): when the
restricted growth reaches `b`, a nonzero difference at reach `T` and start `x` either has both
ends on the `b`-grid, `b ∣ x` and `b ∣ x + T - c`, or is an interval `(x, x + c)` with `d ∣ x`. -/
theorem isolated [NeZero d] [NeZero b] [NeZero M] (L : Lists hdb B F c h)
    (hbU : b ≤ U) {κ : ZMod M} (hκ : ZMod.castHom hbM (ZMod b) κ = c)
    (hO : OrderedAt (dvd_refl b) hbM F h U Δ)
    (hO' : OrderedAt (dvd_refl b) hbM F h U (turned κ Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0)
    (hexc : B 0 = 0 ∨ d < b ∧ ∃ E : ℕ → ZMod M → K, ∀ T x, Δ T x = E T (x + b) - E T x)
    (G : RestrictedGrowth F c h d b) {T : ℕ} {x : ZMod M} (hne : Δ T x ≠ 0) :
    (res (dvd_refl b) hbM x = 0 ∧ res (dvd_refl b) hbM x + T = c)
      ∨ (res hdb hbM x = 0 ∧ T = c) := by
  have hκd : res hdb hbM κ = c := by
    unfold res
    rw [hκ, map_natCast]
  by_cases hT : c < T
  · exact Or.inl (compared_of_growth L hbU hκ hO hO' refl hbig hexc G (dvd_refl b) T hT x hne)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨h1, h2⟩ := compared L (hb0.trans_le hbU) hκd (orderedAt_of_dvd hdb hdb hO)
    (orderedAt_of_dvd hdb hdb hO') hbig hexc T x hne
  refine Or.inr ⟨h1, ?_⟩
  rw [h1, zero_add, ZMod.natCast_eq_natCast_iff] at h2
  exact h2.eq_of_lt_of_lt ((not_lt.1 hT).trans_lt L.c_lt) L.c_lt

end SkewExistenceAyb.Offsets
