/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.Shifted

/-!
# Advancing the upper comparison

The growth step `D → D'` of `lem:two-offsets` and `lem:two-caps` (`eq:reach-increment`), from
`eq:shifted-upper` at the starts private at `D`.  Here `D` is the current grid, `E` the next one,
`Δ T x` the individual difference.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

variable {D E b M : ℕ} {K : Type*} [Field K] [CharZero K] {hDb : D ∣ b} {hEb : E ∣ b}
  {hbM : b ∣ M} {F : ℕ → ZMod b → K} {c h U : ℕ} {Δ : ℕ → ZMod M → K}

/-- **`eq:reach-increment`.**  If the differences of reach larger than `T - i` lie on the `D`-grid
and those of reach larger than `T` on the `E`-grid, then a nonzero difference at reach `T` and
start `x` makes the profile at grade `i` invariant under `x` off the `D`-grid. -/
theorem reach_increment [NeZero b] (hDE : D ∣ E)
    (hO : OrderedAt hDb hbM F h U Δ) (hh : 0 < h) {T i : ℕ} {x : ZMod M} (hi0 : 0 < i) (hiD : i < D)
    (hiT : i < T) (hiU : i < U) (hx : res hDb hbM x = 0)
    (level : ∀ T' y, T - i ≤ T' → Δ T' y ≠ 0 → res hDb hbM y = 0)
    (higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res hEb hbM y = 0)
    (per : ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 → ZMod.castHom hDb (ZMod D) r ≠ 0 →
      F i (r + w) = F i r)
    (hne : Δ T x ≠ 0) (z : ZMod b) (hz : ZMod.castHom hDb (ZMod D) z ≠ 0) :
    F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := by
  classical
  set εD := ZMod.castHom hDb (ZMod D) with hεD
  set εE := ZMod.castHom hEb (ZMod E) with hεE
  set χ := ZMod.castHom hbM (ZMod b) x with hχ
  have comp : ∀ w, εE w = εE z → εD w = εD z := by
    intro w hw
    have e : (ZMod.castHom hDE (ZMod D)).comp εE = εD := RingHom.ext_zmod _ _
    rw [← e, RingHom.comp_apply, RingHom.comp_apply, hw]
  have hχD : εD χ = 0 := hx
  have iD : (i : ZMod D) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => absurd (Nat.le_of_dvd hi0 h') (not_le.2 hiD)
  have rx : res hDb hbM (x + (i : ZMod M)) = (i : ZMod D) := by
    rw [res_add, res_natCast, hx, zero_add]
  set S : Finset (ZMod b) := Finset.univ.filter (fun r => εE (r + i) = εE z) with hS
  have hmem : ∀ r, r ∈ S ↔ εE (r + i) = εE z := fun r => by simp [hS]
  have hSne : S.Nonempty := ⟨z - i, (hmem _).2 (by rw [sub_add_cancel])⟩
  have off : ∀ r ∈ S, εD r + (i : ZMod D) ≠ 0 := by
    intro r hr
    have := comp _ ((hmem r).1 hr)
    rw [map_add, map_natCast] at this
    rwa [this]
  have id : ∀ r ∈ S, ∑ u ∈ Finset.range U,
      (F u (χ + i + r) - F u (r + u)) * Δ (T - i + u) (x + i - u) = 0 := by
    intro r hr
    have h0 := hO (T - i) (x + i) r (by rw [rx]; exact iD)
      (by rw [rx, add_comm, ← hεD]; exact off r hr) (fun hc => by omega)
    rw [map_add, map_natCast, ← hχ] at h0
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) h0
    have z2 : Δ (T - i + u) (x + i + (shift h r : ZMod M)) = 0 := by
      by_contra hc
      have e := level _ _ (by omega) hc
      rw [res_add, rx, res_shift (hdb := hDb) (hbM := hbM) hh r, ← hεD, add_comm] at e
      exact off r hr e
    rw [z2, mul_zero, add_zero]
  have total := Finset.sum_eq_zero id
  rw [Finset.sum_comm, Finset.sum_eq_single i] at total
  rotate_left
  · intro u _ hu
    by_cases h0 : Δ (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, Finset.sum_const_zero]
    have hD := level _ _ (by omega) h0
    rw [res_sub, rx, res_natCast, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod D) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hE := higher _ _ (by omega) h0
    have hy : εE (χ + i - u) = 0 := by
      have : ZMod.castHom hbM (ZMod b) (x + i - u) = χ + i - u := by
        rw [map_sub, map_add, map_natCast, map_natCast]
      rw [← this]
      exact hE
    have perm : ∑ r ∈ S, F u (χ + i + r) = ∑ r ∈ S, F u (r + u) := by
      refine Finset.sum_equiv (Equiv.addRight (χ + i - u)) (fun r => ?_) (fun r _ => ?_)
      · rw [hmem, hmem, Equiv.coe_addRight,
          show r + (χ + i - u) + i = r + i + (χ + i - u) by ring, map_add εE (r + i), hy,
          add_zero]
      · rw [Equiv.coe_addRight]
        congr 1
        ring
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, perm, sub_self, zero_mul]
  · intro hc
    exact absurd (Finset.mem_range.2 hiU) hc
  have lead : ∀ r ∈ S, (F i (χ + i + r) - F i (r + i)) * Δ (T - i + i) (x + i - i)
      = (F i (z + χ) - F i z) * Δ T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    have hw : εE (r + i - z) = 0 := by rw [map_sub, hr', sub_self]
    have p1 := per _ z hw hz
    have p2 := per _ (z + χ) hw (by
      rw [map_add, hχD, add_zero]; exact hz)
    rw [show z + (r + i - z) = r + i by ring] at p1
    rw [show z + χ + (r + i - z) = χ + i + r by ring] at p2
    rw [p1, p2, Nat.sub_add_cancel hiT.le, add_sub_cancel_right]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- **The growth step `D → D'`** (`lem:two-offsets`, `lem:two-caps`): with the profiles below `D`
and their reflections, every difference of reach at least `D + c` lies on the next grid `E`.
`grow` is the rule defining `E`: a `D`-multiple preserving the profiles of grades `0 < i < D`,
on the `D`-grid classes only away from `i ≡ h - c`, is an `E`-multiple. -/
theorem growth_step [NeZero b] (hDE : D ∣ E) (hO : OrderedAt hDb hbM F h U Δ)
    (hh : 0 < h) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T y, c < T → Δ T y ≠ 0 → res hDb hbM y = 0)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ y : ZMod b, ZMod.castHom hDb (ZMod D) y = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + y) = F i z) →
      ZMod.castHom hEb (ZMod E) y = 0)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) :
    ∀ T x, D + c ≤ T → Δ T x ≠ 0 → res hEb hbM x = 0 := by
  obtain ⟨Tm, hTm⟩ := hbig
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro x hT hne
    by_cases hlarge : Tm < T
    · exact absurd (hTm T hlarge x) hne
    have higher : ∀ T' y, T < T' → Δ T' y ≠ 0 → res hEb hbM y = 0 := fun T' y h' hy =>
      IH (Tm + 1 - T') (by omega) T' rfl y (by omega) hy
    have hD0 : 0 < D := Nat.pos_of_ne_zero fun e => by
      subst e
      exact NeZero.ne b (Nat.eq_zero_of_zero_dvd hDb)
    have hx : res hDb hbM x = 0 := level T x (by omega) hne
    refine grow _ hx fun i hi0 hiD z hz => ?_
    have inc : ∀ z : ZMod b, ZMod.castHom hDb (ZMod D) z ≠ 0 →
        F i (z + ZMod.castHom hbM (ZMod b) x) = F i z := fun z hz =>
      reach_increment (hEb := hEb) hDE hO hh hi0 hiD (by omega) (by omega) hx
        (fun T' y h' hy => level T' y (by omega) hy) higher (per i hi0 hiD) hne z hz
    by_cases hz0 : ZMod.castHom hDb (ZMod D) z = 0
    swap
    · exact inc z hz0
    have hH := hz.resolve_left (fun c' => c' hz0)
    set χ := ZMod.castHom hbM (ZMod b) x with hχ
    set w : ZMod b := (c : ZMod b) - h + i - z - χ with hw
    have hwD : ZMod.castHom hDb (ZMod D) w ≠ 0 := by
      have hχD : ZMod.castHom hDb (ZMod D) χ = 0 := hx
      rw [hw, map_sub, map_sub, hz0, hχD, sub_zero, sub_zero, map_add, map_sub, map_natCast,
        map_natCast, map_natCast]
      intro e
      exact hH (by linear_combination e)
    have e1 := refl i hiD (z + χ)
    have e2 := refl i hiD z
    rw [show (c : ZMod b) - h + i - (z + χ) = w by rw [hw]; ring] at e1
    rw [show (c : ZMod b) - h + i - z = w + χ by rw [hw]; ring, inc w hwD, e1] at e2
    exact neg_injective e2

/-- **From `D` to `E` on both ends**: if every difference of reach larger than `c` is compared at
`D`, then every such difference is compared at `E`.  `κ` is the center of the turn. -/
theorem compared_next [NeZero b] (hDE : D ∣ E) (hO : OrderedAt hDb hbM F h U Δ)
    {κ : ZMod M} (hκD : res hDb hbM κ = c) (hκE : res hEb hbM κ = c)
    (hO' : OrderedAt hDb hbM F h U (turned κ Δ)) (hh : 0 < h) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) - h + i - w) = -F i w)
    (level : ∀ T, c < T → Compared hDb hbM c Δ T)
    (per : ∀ i, 0 < i → i < D → ∀ w r : ZMod b, ZMod.castHom hEb (ZMod E) w = 0 →
      ZMod.castHom hDb (ZMod D) r ≠ 0 → F i (r + w) = F i r)
    (grow : ∀ y : ZMod b, ZMod.castHom hDb (ZMod D) y = 0 →
      (∀ i, 0 < i → i < D → ∀ z : ZMod b,
        (ZMod.castHom hDb (ZMod D) z ≠ 0 ∨ (i : ZMod D) + c - h ≠ 0) → F i (z + y) = F i z) →
      ZMod.castHom hEb (ZMod E) y = 0)
    (hbig : ∃ Tm, ∀ T, Tm < T → ∀ x, Δ T x = 0) :
    ∀ T, c < T → Compared hEb hbM c Δ T := by
  intro T hT x hne
  have far : D + c ≤ T := by
    have e := (level T hT x hne).2
    rw [(level T hT x hne).1, zero_add, ZMod.natCast_eq_natCast_iff] at e
    have := (Nat.modEq_iff_dvd' hT.le).1 e.symm
    have := Nat.le_of_dvd (by omega) this
    omega
  have turn : ∀ (t : ℕ) (y : ZMod M), turned κ Δ t (κ - y - t) = Δ t y := fun t y => by
    unfold turned
    congr 1
    ring
  have h1 := growth_step (hEb := hEb) hDE hO hh hDU refl
    (fun T' y h' hy => (level T' h' y hy).1) per grow hbig T x far hne
  have h2 := growth_step (hEb := hEb) (Δ := turned κ Δ) hDE hO' hh hDU refl
    (fun T' y h' hy => by
      have e := (level T' h' _ hy).2
      rw [res_sub, res_sub, hκD, res_natCast] at e
      linear_combination -e) per grow
    (hbig.imp fun _ H t ht y => H t ht _) T (κ - x - T) far (by rwa [turn])
  rw [res_sub, res_sub, hκE, res_natCast] at h2
  exact ⟨h1, by linear_combination -h2⟩

omit [CharZero K] in
/-- `eq:shifted-upper` at the starts private at `D` gives it at those private at a divisor `d`. -/
theorem orderedAt_of_dvd {d : ℕ} (hdD : d ∣ D) (hdb : d ∣ b) (hO : OrderedAt hDb hbM F h U Δ) :
    OrderedAt hdb hbM F h U Δ := by
  have e : ∀ w : ZMod b, ZMod.castHom hdD (ZMod d) (ZMod.castHom hDb (ZMod D) w)
      = ZMod.castHom hdb (ZMod d) w := fun w => by
    have : (ZMod.castHom hdD (ZMod d)).comp (ZMod.castHom hDb (ZMod D))
        = ZMod.castHom hdb (ZMod d) := RingHom.ext_zmod _ _
    rw [← this, RingHom.comp_apply]
  intro T x r hx hr hex
  refine hO T x r (fun c => hx ?_) (fun c => hr ?_) hex
  · unfold res at c ⊢
    rw [← e, c, map_zero]
  · unfold res at c ⊢
    rw [← e, ← e, ← map_add, c, map_zero]

end SkewExistenceAyb.Placements
