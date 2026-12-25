/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.FullGrowth

/-!
# Reading up to the stable grid

`subsec:full-read`: the next grid exists for any lists with the reflections
(`exists_nextGrid`), and the reading `𝒫(d) → 𝒫(δ) → ...` stops at a grid `δ*` which the lists
below `δ*` determine themselves (`read_stable`).
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Columns

variable {d g M H δ : ℕ} {K : Type*} [Field K] [CharZero K] {hdg : d ∣ g} {hgM : g ∣ M}
  {B : ZMod d → K} {F : ℕ → ZMod g → K}

omit [CharZero K] in
/-- **The growth rule**: the least `δ`-multiple preserving the lists below `δ`. -/
theorem exists_nextGrid [NeZero g] (hδ : δ ∣ g) (hH : H < δ)
    (refl : ∀ i < δ, ∀ w : ZMod g, F i ((i : ZMod g) - H - w) = -F i w) :
    ∃ (δ' : ℕ) (hδ' : δ' ∣ g), NextGrid hδ hδ' F H := by
  classical
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set εD := ZMod.castHom hδ (ZMod δ) with hεD
  set P : ZMod g → Prop := fun y => εD y = 0 ∧ ∀ i, 0 < i → i < δ → ∀ z : ZMod g,
    (εD z ≠ 0 ∨ i ≠ H) → F i (z + y) = F i z with hP
  have zero : P 0 := ⟨map_zero _, fun i _ _ z _ => by rw [add_zero]⟩
  have add : ∀ a b, P a → P b → P (a + b) := by
    intro a b ha hb
    refine ⟨by rw [map_add, ha.1, hb.1, add_zero], fun i h1 h2 z hz => ?_⟩
    have hz' : εD (z + a) ≠ 0 ∨ i ≠ H := by rwa [map_add, ha.1, add_zero]
    rw [← add_assoc, hb.2 i h1 h2 _ hz', ha.2 i h1 h2 z hz]
  have nsmul : ∀ (n : ℕ) a, P a → P (n • a) := by
    intro n a ha
    induction n with
    | zero => rwa [zero_nsmul]
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih ha
  have neg : ∀ a, P a → P (-a) := by
    intro a ha
    have e : (g - 1) • a = -a := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel g0]
      simp
    exact e ▸ nsmul _ _ ha
  have ex : ∃ n : ℕ, 0 < n ∧ P (n : ZMod g) := ⟨g, g0, by rw [ZMod.natCast_self]; exact zero⟩
  set δ' := Nat.find ex with hδ'
  obtain ⟨d0, per⟩ := Nat.find_spec ex
  have dmin : ∀ m : ℕ, P (m : ZMod g) → δ' ∣ m := by
    intro m hm
    have pr : P ((m % δ' : ℕ) : ZMod g) := by
      have e : ((m % δ' : ℕ) : ZMod g) = m + -((m / δ') • (δ' : ZMod g)) := by
        have := congrArg (Nat.cast : ℕ → ZMod g) (Nat.mod_add_div m δ')
        push_cast [nsmul_eq_mul] at this ⊢
        linear_combination this
      rw [e]
      exact add _ _ hm (neg _ (nsmul _ _ per))
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra c
    exact Nat.find_min ex (Nat.mod_lt m d0) ⟨Nat.pos_of_ne_zero c, pr⟩
  have hdg' : δ' ∣ g := dmin g (by rw [ZMod.natCast_self]; exact zero)
  have : NeZero δ' := ⟨d0.ne'⟩
  have mem : ∀ y : ZMod g, ZMod.castHom hdg' (ZMod δ') y = 0 ↔ P y := by
    intro y
    have e : ZMod.castHom hdg' (ZMod δ') y = (y.val : ZMod δ') := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    rw [e, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      have : y = k • (δ' : ZMod g) := by
        have := congrArg (Nat.cast : ℕ → ZMod g) hk
        rw [ZMod.natCast_zmod_val] at this
        rw [this, nsmul_eq_mul]
        push_cast
        ring
      rw [this]
      exact nsmul _ _ per
    · exact fun h => dmin _ (by rwa [ZMod.natCast_zmod_val])
  have dvd : δ ∣ δ' := by
    have := per.1
    rwa [map_natCast, ZMod.natCast_eq_zero_iff] at this
  exact ⟨δ', hdg', dvd, hH, refl, fun i h1 h2 w r hw hr => ((mem w).1 hw).2 i h1 h2 r (Or.inl hr),
    fun y hy h => (mem y).2 ⟨hy, h⟩⟩

/-- **`𝒫` at the stable grid.**  From the identities for the differences `D`, their turns and the
contacts `E`, `E'` on the two headings, the reading reaches a grid `δ` which is its own successor,
with every difference of reach `1 ≤ T ≤ g` on it at both ends and every contact starting on it. -/
theorem read_stable [NeZero d] [NeZero g] (L : Leading hdg B F H)
    (refl : ∀ i < g, ∀ w : ZMod g, F i ((i : ZMod g) - H - w) = -F i w)
    {D E E' : ℕ → ZMod M → K} {κ s s' : ZMod M} (hκ : ZMod.castHom hgM (ZMod g) κ = 0)
    (hs : ZMod.castHom hgM (ZMod g) s = 0) (hs' : ZMod.castHom hgM (ZMod g) s' = 0)
    (hD : Transfer hgM F H D) (hD' : Transfer hgM F H (turned κ D))
    (hE : Contact hgM F H E) (hE' : Contact hgM F H E')
    (close : ∀ (T : ℕ) (x : ZMod M), ZMod.castHom hgM (ZMod g) x + T = 0 →
      D T x = E T x - E T (x + s))
    (close' : ∀ (T : ℕ) (x : ZMod M), ZMod.castHom hgM (ZMod g) x + T = 0 →
      turned κ D T x = E' T x - E' T (x + s'))
    (hz : ZeroShift hdg hgM B H D) (hz' : ZeroShift hdg hgM B H (turned κ D)) :
    ∃ (δ : ℕ) (hδ : δ ∣ g), d ∣ δ ∧ NextGrid hδ hδ F H ∧
      (∀ T, 1 ≤ T → T ≤ g → AtGrid hδ hgM D T) ∧
      (∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
        ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0) := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have closedD : Closed hdg hgM D := closed_of_contact L hE hs close
  have closedD' : Closed hdg hgM (turned κ D) := closed_of_contact L hE' hs' close'
  have hκd : res hdg hgM κ = 0 := by rw [res_eq, hκ, map_zero]
  have base : ∀ T, 1 ≤ T → T ≤ g → AtGrid hdg hgM D T := fun T h1 hT x hx => by
    obtain ⟨a, b⟩ := base_private L hκd hD hD' hz hz' closedD closedD' T h1 hT x hx
    refine ⟨a, ?_⟩
    rw [map_add, map_natCast]
    exact b
  -- climb the grids
  have climb : ∀ n δ (hδ : δ ∣ g), g - δ = n → d ∣ δ → H < δ →
      (∀ T, 1 ≤ T → T ≤ g → AtGrid hδ hgM D T) →
      (∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
        ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0) →
      (∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E' T x ≠ 0 →
        ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0) →
      ∃ (δ : ℕ) (hδ : δ ∣ g), d ∣ δ ∧ NextGrid hδ hδ F H ∧
        (∀ T, 1 ≤ T → T ≤ g → AtGrid hδ hgM D T) ∧
        (∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E T x ≠ 0 →
          ZMod.castHom hδ (ZMod δ) (ZMod.castHom hgM (ZMod g) x) = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro δ hδ hn hdδ hHδ P Q Q'
      obtain ⟨δ', hδ', N⟩ := exists_nextGrid (F := F) hδ hHδ
        (fun i hi => refl i (lt_of_lt_of_le hi (Nat.le_of_dvd g0 hδ)))
      rcases eq_or_ne δ' δ with rfl | ne
      · exact ⟨δ', hδ, hdδ, N, P, Q⟩
      have δ0 : 0 < δ' := Nat.pos_of_dvd_of_pos hδ' g0
      have lt : δ < δ' := lt_of_le_of_ne (Nat.le_of_dvd δ0 N.dvd) ne.symm
      have le : δ' ≤ g := Nat.le_of_dvd g0 hδ'
      have Q1 := grow_contact N hE Q
      have Q1' := grow_contact N hE' Q'
      have closed : ∀ (A E₀ : ℕ → ZMod M → K) (s₀ : ZMod M),
          ZMod.castHom hgM (ZMod g) s₀ = 0 →
          (∀ (T : ℕ) (x : ZMod M), ZMod.castHom hgM (ZMod g) x + T = 0 →
            A T x = E₀ T x - E₀ T (x + s₀)) →
          (∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 → E₀ T x ≠ 0 →
            ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) = 0) →
          ∀ T x, 1 ≤ T → T ≤ g → ZMod.castHom hgM (ZMod g) x + T = 0 →
            ZMod.castHom hδ' (ZMod δ') (ZMod.castHom hgM (ZMod g) x) ≠ 0 → A T x = 0 := by
        intro A E₀ s₀ hs₀ cl q T x h1 hT hend off
        have z1 : E₀ T x = 0 := by
          by_contra c
          exact off (q T x h1 hT hend c)
        have z2 : E₀ T (x + s₀) = 0 := by
          by_contra c
          have := q T (x + s₀) h1 hT (by rwa [map_add, hs₀, add_zero]) c
          rw [map_add, hs₀, add_zero] at this
          exact off this
        rw [cl T x hend, z1, z2, sub_zero]
      have P1 := grow_private N (κ := κ) (by rw [hκ, map_zero]) hD hD' P
        (closed D E s hs close Q1) (closed _ E' s' hs' close' Q1')
      exact IH (g - δ') (by omega) δ' hδ' rfl (hdδ.trans N.dvd) (lt_trans hHδ lt) P1 Q1 Q1'
  have hHd := L.H_lt
  refine climb _ d hdg rfl dvd_rfl hHd base (fun T x h1 hT hend hne => ?_)
    (fun T x h1 hT hend hne => ?_)
  · exact base_contact L hE T x h1 hT hend hne
  · exact base_contact L hE' T x h1 hT hend hne

end SkewExistenceAyb.Placements
