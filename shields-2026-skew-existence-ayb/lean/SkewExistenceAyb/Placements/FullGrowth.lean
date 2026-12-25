/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullInduction

/-!
# The step `𝒫(δ) → 𝒫(δ')`

`subsec:full-read`: from the differences and contacts on the `δ`-grid to the next grid `δ'`,
defined by the growth rule of the lists.  `δ` is written `D'` and `δ'` is `D''` in the names of the
grids below.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

variable {d g M H δ δ' : ℕ} {K : Type*} [Field K] [CharZero K] {hgM : g ∣ M} {hδ : δ ∣ g}
  {hδ' : δ' ∣ g} {F : ℕ → ZMod g → K}

/-- The rule defining the next grid `δ'`: the lists below `δ` have period `δ'` off the `δ`-grid,
and a `δ`-multiple preserving them (on the `δ`-grid classes only for grades `i ≠ H`) is a
`δ'`-multiple. -/
structure NextGrid (hδ : δ ∣ g) (hδ' : δ' ∣ g) (F : ℕ → ZMod g → K) (H : ℕ) : Prop where
  dvd : δ ∣ δ'
  H_lt : H < δ
  refl : ∀ i < δ, ∀ w : ZMod g, F i ((i : ZMod g) - H - w) = -F i w
  per : ∀ i, 0 < i → i < δ → ∀ w r : ZMod g, ZMod.castHom hδ' (ZMod δ') w = 0 →
    ZMod.castHom hδ (ZMod δ) r ≠ 0 → F i (r + w) = F i r
  grow : ∀ y : ZMod g, ZMod.castHom hδ (ZMod δ) y = 0 →
    (∀ i, 0 < i → i < δ → ∀ z : ZMod g, (ZMod.castHom hδ (ZMod δ) z ≠ 0 ∨ i ≠ H) →
      F i (z + y) = F i z) →
    ZMod.castHom hδ' (ZMod δ') y = 0

omit [CharZero K] in
theorem cast_cast (h : δ ∣ δ') (w : ZMod g) :
    ZMod.castHom h (ZMod δ) (ZMod.castHom hδ' (ZMod δ') w) = ZMod.castHom hδ (ZMod δ) w := by
  have e : (ZMod.castHom h (ZMod δ)).comp (ZMod.castHom hδ' (ZMod δ'))
      = ZMod.castHom hδ (ZMod δ) := RingHom.ext_zmod _ _
  rw [← e, RingHom.comp_apply]

/-- `f_i(z + x) = f_i(z)`: a nonzero value at reach `T` and start `x` on the `δ`-grid makes the
list at grade `0 < i < δ` invariant under `x`, given the first family at reach `T - i`. -/
theorem full_increment [NeZero g] (N : NextGrid hδ hδ' F H) {A : ℕ → ZMod M → K} {T i : ℕ}
    {x : ZMod M} (hi0 : 0 < i) (hiδ : i < δ) (hiT : i < T) (hT : T ≤ g)
    (hx : ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0)
    (level : ∀ u y, T - i + u ≤ g → A (T - i + u) y ≠ 0 → y + ((T - i + u : ℕ) : ZMod M)
        = x + (T : ZMod M) →
      ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) y) = 0)
    (higher : ∀ u y, i < u → T - i + u ≤ g → A (T - i + u) y ≠ 0 → y + ((T - i + u : ℕ) : ZMod M)
        = x + (T : ZMod M) →
      ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) y) = 0)
    (id : ∀ r : ZMod g, ZMod.castHom hδ (ZMod δ) (r + i) ≠ 0 → r + (H : ZMod g) ≠ 0 →
      ∑ u ∈ Finset.range (g - (T - i) + 1),
        (F u (ZMod.castHom hgM (ZMod g) x + i + r) - F u (r + u))
          * A (T - i + u) (x + i - u) = 0)
    (hne : A T x ≠ 0) (z : ZMod g) (hz : ZMod.castHom hδ (ZMod δ) z ≠ 0)
    (hzH : ZMod.castHom hδ' (ZMod δ') z ≠ ZMod.castHom hδ' (ZMod δ') ((i : ZMod g) - H)) :
    F i (z + ZMod.castHom hgM (ZMod g) x) = F i z := by
  classical
  set εD := ZMod.castHom hδ (ZMod δ) with hεD
  set εE := ZMod.castHom hδ' (ZMod δ') with hεE
  set χ := ZMod.castHom hgM (ZMod g) x with hχ
  have comp : ∀ w, εE w = εE z → εD w = εD z := fun w hw => by
    rw [hεD, ← cast_cast (hδ := hδ) (hδ' := hδ') N.dvd w,
      ← cast_cast (hδ := hδ) (hδ' := hδ') N.dvd z, ← hεE, hw]
  set S : Finset (ZMod g) := Finset.univ.filter (fun r => εE (r + i) = εE z) with hS
  have hmem : ∀ r, r ∈ S ↔ εE (r + i) = εE z := fun r => by simp [hS]
  have hSne : S.Nonempty := ⟨z - i, (hmem _).2 (by rw [sub_add_cancel])⟩
  have total := Finset.sum_eq_zero fun r (hr : r ∈ S) => id r
    (by rw [comp _ ((hmem r).1 hr)]; exact hz)
    (fun c => hzH (by
      rw [← (hmem r).1 hr, show (i : ZMod g) - H = r + i by linear_combination -c]))
  rw [Finset.sum_comm, Finset.sum_eq_single i] at total
  rotate_left
  · intro u hu hui
    have hu' := Finset.mem_range.1 hu
    by_cases h0 : A (T - i + u) (x + i - u) = 0
    · simp only [h0, mul_zero, Finset.sum_const_zero]
    have pos : x + (i : ZMod M) - u + ((T - i + u : ℕ) : ZMod M) = x + (T : ZMod M) := by
      rw [Nat.cast_add, Nat.cast_sub hiT.le]
      ring
    have cst : ZMod.castHom hgM (ZMod g) (x + i - u) = χ + i - u := by
      rw [map_sub, map_add, map_natCast, map_natCast]
    have hD := level u _ (by omega) h0 pos
    rw [cst, map_sub, map_add, hx, zero_add, map_natCast, map_natCast, sub_eq_zero] at hD
    have hiu : i < u := by
      by_contra hc
      have : ((i - u : ℕ) : ZMod δ) = 0 := by rw [Nat.cast_sub (by omega), hD, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have hy := higher u _ hiu (by omega) h0 pos
    rw [cst] at hy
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
    exact absurd (Finset.mem_range.2 (by omega)) hc
  have lead : ∀ r ∈ S, (F i (χ + i + r) - F i (r + i)) * A (T - i + i) (x + i - i)
      = (F i (z + χ) - F i z) * A T x := by
    intro r hr
    have hr' := (hmem r).1 hr
    have hw : εE (r + i - z) = 0 := by rw [map_sub, hr', sub_self]
    have p1 := N.per i hi0 hiδ _ z hw hz
    have p2 := N.per i hi0 hiδ _ (z + χ) hw (by
      rw [← hεD, map_add, hx, add_zero]; exact hz)
    rw [show z + (r + i - z) = r + i by ring] at p1
    rw [show z + χ + (r + i - z) = χ + i + r by ring] at p2
    rw [p1, p2, Nat.sub_add_cancel hiT.le, add_sub_cancel_right]
  rw [Finset.sum_congr rfl lead, Finset.sum_const, nsmul_eq_mul] at total
  rcases mul_eq_zero.1 total with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hSne.card_pos.ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- The omitted class is restored by summation on its `δ`-class and the grid classes by
reflection: increments off `z ≡ i - H` give the start on the next grid. -/
theorem next_of_increment [NeZero g] (N : NextGrid hδ hδ' F H) {χ : ZMod g}
    (hχ : ZMod.castHom hδ (ZMod δ) χ = 0)
    (inc : ∀ i, 0 < i → i < δ → ∀ z : ZMod g, ZMod.castHom hδ (ZMod δ) z ≠ 0 →
      ZMod.castHom hδ' (ZMod δ') z ≠ ZMod.castHom hδ' (ZMod δ') ((i : ZMod g) - H) →
      F i (z + χ) = F i z) :
    ZMod.castHom hδ' (ZMod δ') χ = 0 := by
  classical
  set εD := ZMod.castHom hδ (ZMod δ) with hεD
  set εE := ZMod.castHom hδ' (ZMod δ') with hεE
  refine N.grow χ hχ fun i hi0 hiδ z hz => ?_
  have off : ∀ z : ZMod g, εD z ≠ 0 → F i (z + χ) = F i z := by
    intro z hz
    by_cases hc : εE z = εE ((i : ZMod g) - H)
    swap
    · exact inc i hi0 hiδ z hz hc
    set C : Finset (ZMod g) := Finset.univ.filter (fun w => εD w = εD z) with hC
    have hmem : ∀ w, w ∈ C ↔ εD w = εD z := fun w => by simp [hC]
    have perm : ∑ w ∈ C, (F i (w + χ) - F i w) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      refine Finset.sum_equiv (Equiv.addRight χ) (fun w => ?_) (fun w _ => rfl)
      rw [hmem, hmem, Equiv.coe_addRight, map_add, hχ, add_zero]
    have val : ∀ w ∈ C, F i (w + χ) - F i w
        = if εE w = εE z then F i (z + χ) - F i z else 0 := by
      intro w hw
      have hwz : εD w ≠ 0 := by rw [(hmem w).1 hw]; exact hz
      split_ifs with h
      · have h0 : εE (w - z) = 0 := by rw [map_sub, h, sub_self]
        have p1 := N.per i hi0 hiδ _ z h0 hz
        have p2 := N.per i hi0 hiδ _ (z + χ) h0 (by
          rw [← hεD, map_add, hχ, add_zero]; exact hz)
        rw [show z + (w - z) = w by ring] at p1
        rw [show z + χ + (w - z) = w + χ by ring] at p2
        rw [p1, p2]
      · exact sub_eq_zero.2 (inc i hi0 hiδ w hwz (fun e => h (e.trans hc.symm)))
    rw [Finset.sum_congr rfl val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at perm
    have ne : (C.filter fun w => εE w = εE z).Nonempty :=
      ⟨z, Finset.mem_filter.2 ⟨(hmem z).2 rfl, rfl⟩⟩
    exact sub_eq_zero.1 ((mul_eq_zero.1 perm).resolve_left (Nat.cast_ne_zero.2 ne.card_pos.ne'))
  by_cases hz0 : εD z = 0
  swap
  · exact off z hz0
  have hiH := hz.resolve_left (fun c => c hz0)
  set w : ZMod g := (i : ZMod g) - H - z - χ with hw
  have hwD : εD w ≠ 0 := by
    rw [hw, map_sub, map_sub, hz0, hχ, sub_zero, sub_zero, map_sub, map_natCast, map_natCast,
      Ne, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact fun e => hiH (Nat.ModEq.eq_of_lt_of_lt e hiδ N.H_lt)
  have e1 := N.refl i hiδ (z + χ)
  have e2 := N.refl i hiδ z
  rw [show (i : ZMod g) - H - (z + χ) = w by rw [hw]; ring] at e1
  rw [show (i : ZMod g) - H - z = w + χ by rw [hw]; ring, off w hwD, e1] at e2
  exact neg_injective e2

/-- **`𝒫(δ) → 𝒫(δ')` for the contacts.** -/
theorem grow_contact [NeZero g] (N : NextGrid hδ hδ' F H) {E : ℕ → ZMod M → K}
    (hE : Contact hgM F H E)
    (level : ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
      ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0) :
    ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
      ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) = 0 := by
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro x h1 hT hend hne
    have hx := level T x h1 hT hend hne
    have endcast : ∀ (y : ZMod M) (T' : ℕ), y + (T' : ZMod M) = x + (T : ZMod M) →
        ZMod.castHom hgM (ZMod g) y + T' = 0 := fun y T' e => by
      have := congrArg (ZMod.castHom hgM (ZMod g)) e
      simp only [map_add, map_natCast] at this
      rw [this, hend]
    have δT : δ ≤ T := by
      have := congrArg (ZMod.castHom hδ (ZMod δ)) hend
      rw [map_add, hx, zero_add, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
      exact Nat.le_of_dvd (by omega) this
    refine next_of_increment N hx fun i hi0 hiδ z hz hzH => ?_
    refine full_increment N hi0 hiδ (by omega) hT hx
      (fun u y hu hy e => level _ y (by omega) hu (endcast y _ e) hy)
      (fun u y hiu hu hy e => IH (g - (T - i + u)) (by omega) _ rfl y (by omega) hu
        (endcast y _ e) hy)
      (fun r hr hrH => ?_) hne z hz hzH
    have e : ZMod.castHom hgM (ZMod g) (x + i) = ZMod.castHom hgM (ZMod g) x + i := by
      rw [map_add, map_natCast]
    have key := hE (T - i) (x + i) r (by omega) (by omega)
      (by
        rw [e, Nat.cast_sub (by omega : i ≤ T)]
        linear_combination hend)
      (by
        rw [e]
        intro c
        refine hr ?_
        have := congrArg (ZMod.castHom hδ (ZMod δ)) c
        rwa [add_assoc, map_add, hx, zero_add, map_zero, add_comm] at this) hrH
    rwa [e] at key

/-- A nonzero difference of reach `1 ≤ T ≤ g` has both ends on the `δ`-grid. -/
def AtGrid (hδ : δ ∣ g) (hgM : g ∣ M) (A : ℕ → ZMod M → K) (T : ℕ) : Prop :=
  ∀ x, A T x ≠ 0 → ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0 ∧
    ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x + T) = 0

/-- The start of a difference moves to the next grid. -/
private theorem next_start [NeZero g] (N : NextGrid hδ hδ' F H) {A : ℕ → ZMod M → K}
    (hA : Transfer hgM F H A)
    (level : ∀ T, 1 ≤ T → T ≤ g → AtGrid hδ hgM A T)
    (closed : ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 →
      ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) ≠ 0 → A T x = 0)
    {T : ℕ} (h1 : 1 ≤ T) (hT : T ≤ g)
    (higher : ∀ T', T < T' → T' ≤ g → AtGrid hδ' hgM A T') {x : ZMod M} (hne : A T x ≠ 0) :
    ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) = 0 := by
  by_cases hend : ZMod.castHom hgM (ZMod g) x + T = 0
  · by_contra c
    exact hne (closed T x h1 hT hend c)
  obtain ⟨hx, hxT⟩ := level T h1 hT x hne
  have δT : δ ≤ T := by
    rw [map_add, hx, zero_add, map_natCast, ZMod.natCast_eq_zero_iff] at hxT
    exact Nat.le_of_dvd (by omega) hxT
  refine next_of_increment N hx fun i hi0 hiδ z hz hzH => ?_
  refine full_increment N hi0 hiδ (by omega) hT hx
    (fun u y hu hy _ => (level _ (by omega) hu y hy).1)
    (fun u y hiu hu hy _ => (higher _ (by omega) hu y hy).1)
    (fun r hr hrH => ?_) hne z hz hzH
  have e : ZMod.castHom hgM (ZMod g) (x + i) = ZMod.castHom hgM (ZMod g) x + i := by
    rw [map_add, map_natCast]
  have off : ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x + i + r) ≠ 0 := by
    rwa [add_assoc, map_add, hx, zero_add, add_comm]
  have key := hA (T - i) (x + i) r (by omega) (by omega)
    (by
      rw [e, Nat.cast_sub (by omega : i ≤ T), add_assoc, add_sub_cancel]
      exact hend)
    (by
      rw [e]
      intro c
      exact off (by rw [c, map_zero])) hrH
  refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_) key
  have hu' := Finset.mem_range.1 hu
  have second : A (T - i + u) (x + i + (step H r : ZMod M)) = 0 := by
    by_contra c
    have h := (level _ (by omega) (by omega) _ c).1
    have hs : ZMod.castHom hgM (ZMod g) ((step H r : ℤ) : ZMod M) = r := by
      rw [map_intCast]
      unfold step
      push_cast [ZMod.natCast_zmod_val]
      ring
    rw [map_add, e, hs] at h
    exact off h
  rw [second, mul_zero, add_zero, e]

/-- **`𝒫(δ) → 𝒫(δ')` for the differences.**  `κ` is the center of the turn, on the `δ'`-grid;
`closed` says that differences closing on a `g`-site vanish off the `δ'`-grid, as `grow_contact`
gives. -/
theorem grow_private [NeZero g] (N : NextGrid hδ hδ' F H) {D : ℕ → ZMod M → K} {κ : ZMod M}
    (hκ : ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) κ) = 0)
    (hD : Transfer hgM F H D) (hD' : Transfer hgM F H (turned κ D))
    (level : ∀ T, 1 ≤ T → T ≤ g → AtGrid hδ hgM D T)
    (closed : ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 →
      ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) ≠ 0 → D T x = 0)
    (closed' : ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 →
      ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) ≠ 0 → turned κ D T x = 0) :
    ∀ T, 1 ≤ T → T ≤ g → AtGrid hδ' hgM D T := by
  have turnD : ∀ (ε : ℕ) (hε : ε ∣ g),
      ZMod.castHom hε (ZMod ε) (ZMod.castHom hgM (ZMod g) κ) = 0 →
      ∀ T, AtGrid hε hgM D T → AtGrid hε hgM (turned κ D) T := by
    intro ε hε hκε T h y hy
    obtain ⟨a, b⟩ := h _ hy
    simp only [map_sub, map_add, map_natCast, hκε] at a b
    refine ⟨by linear_combination -b, ?_⟩
    rw [map_add, map_natCast]
    linear_combination -a
  have hκD : ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) κ) = 0 := by
    rw [← cast_cast (hδ := hδ) (hδ' := hδ') N.dvd, hκ, map_zero]
  intro T
  induction hn : g - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro h1 hT x hne
    have higher : ∀ T', T < T' → T' ≤ g → AtGrid hδ' hgM D T' := fun T' h h' =>
      IH (g - T') (by omega) T' rfl (by omega) h'
    have a := next_start N hD level closed h1 hT higher hne
    have turn : turned κ D T (κ - x - T) = D T x := by
      unfold turned
      congr 1
      ring
    have b := next_start (A := turned κ D) N hD'
      (fun T' h h' => turnD δ hδ hκD T' (level T' h h')) closed' h1 hT
      (fun T' h h' => turnD δ' hδ' hκ T' (higher T' h h')) (x := κ - x - T) (by rwa [turn])
    simp only [map_sub, map_natCast, hκ] at b
    refine ⟨a, ?_⟩
    rw [map_add, map_natCast]
    linear_combination -b

end SkewExistenceAyb.Placements
