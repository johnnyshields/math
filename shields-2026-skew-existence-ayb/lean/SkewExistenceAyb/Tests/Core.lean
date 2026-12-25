/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Pass2
import SkewExistenceAyb.Tests.Pass1
import SkewExistenceAyb.Tests.Pass2
import SkewExistenceAyb.Tests.Pass1

/-!
# `prop:upper-chain` from the upper law summed over the grades `u < b`

The descent from the two end items, with the arms periodic of period `b` at the grades `u < b`
only, and the identity `eq:nested-upper-law` as a hypothesis, summed over `u < U` with `b <= U`.
At `U = b` this is the sum of the paper.
The confinement is stated at every reach `T > 0`; up to `c mod d` it is the comparison at `d`.

* `UpperLaw`, `chain_core`, `confinement_of_law`, `upper_chain_of_law`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

namespace Short

/-- **`eq:nested-upper-law`** at the starts with margins `b`: at a step `D` divisible by `d`, at
two starts off `D`, once the differences of higher reach lie on `D`; summed over `u < U`. -/
def UpperLaw (θ l b d U : ℕ) (F : ℕ → ZMod b → HField) (Γ : ℕ → ℕ → HField) : Prop :=
  ∀ {D : ℕ} (hDb : D ∣ b), d ∣ D → ∀ (T x : ℕ) (r : ZMod b), θ < T → Id l b 0 T x →
    (x : ZMod D) ≠ 0 → (x : ZMod D) + ZMod.castHom hDb (ZMod D) r ≠ 0 →
    (∀ R z : ℕ, T < R → (z : ZMod D) ≠ 0 → Γ R z = 0) →
    ∑ u ∈ range U,
      ((F u ((x : ZMod b) + r) - F u (r + u)) * Γ (T + u) (x - u)
        + (F u ((x : ZMod b) + T + u) + F u (r + u)) * Γ (T + u) (x + upShift r)) = 0

section

variable {U θ Tm : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  {F : ℕ → ZMod b → 𝕜} {Δ : ℕ → ℕ → 𝕜} {D E : ℕ}

/-- The growth step when the aligned differences have no representative. -/
theorem growth_aligned [NeZero b] {τ κ : ℕ} (s : UpperStep c F D E)
    (hO : Ordered θ s.dvd_left l 0 U F Δ) (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (hθ : θ ≤ τ) (hκ : κ ≤ τ) (hDU : D ≤ U)
    (refl : ∀ i < D, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (level : ∀ T y, τ < T → Δ T y ≠ 0 → (y : ZMod D) = 0)
    (big : ∀ T y, Δ T y ≠ 0 → T ≤ Tm) (rep : Represented2 κ l b c Tm Δ) :
    ∀ T y, D + τ ≤ T → Δ T y ≠ 0 → (y : ZMod E) = 0 := by
  intro T
  induction hn : Tm + 1 - T using Nat.strong_induction_on generalizing T with
  | _ n IH =>
    intro y hT hne
    have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
    have hTm := big T y hne
    have D0 : D ≠ 0 := fun e => by
      have h0 := s.dvd_left
      rw [e, zero_dvd_iff] at h0
      exact NeZero.ne b h0
    by_cases hal : (y : ZMod b) = 0 ∧ (T : ZMod b) = c
    · have k := cast_of_cast s.dvd_right (y := y) (z := 0) (by rw [hal.1, Nat.cast_zero])
      rw [k, Nat.cast_zero]
    obtain ⟨x, hcore, hxb, hxne⟩ := rep T y (by omega) hTm (supp _ _ hne) hne (not_and_or.1 hal)
    rw [← cast_of_cast s.dvd_right hxb]
    have higher : ∀ T' z, T < T' → Δ T' z ≠ 0 → (z : ZMod E) = 0 :=
      fun T' z h' h0 => by
        have := big T' z h0
        exact IH (Tm + 1 - T') (by omega) T' rfl z (by omega) h0
    have hx : (x : ZMod D) = 0 := level T x (by omega) hxne
    have hxD : ZMod.castHom s.dvd_left (ZMod D) (x : ZMod b) = 0 := by rw [map_natCast, hx]
    have key := s.grow (x : ZMod b) hxD fun i hi0 hiD z hz => ?_
    · rwa [map_natCast] at key
    have inc : ∀ z : ZMod b, ZMod.castHom s.dvd_left (ZMod D) z ≠ 0 →
        F i (z + (x : ZMod b)) = F i z := fun z hz =>
      reach_increment_short (hEb := s.dvd_right) s.dvd hO supp hi0 hiD (by omega) (by omega)
        hcore.id hx (fun T' y h' hy => level T' y (by omega) hy) higher
        (s.per i hi0 hiD) hxne z hz
    by_cases hz0 : ZMod.castHom s.dvd_left (ZMod D) z = 0
    swap
    · exact inc z hz0
    have hH := hz.resolve_left (fun c' => c' hz0)
    set χ : ZMod b := (x : ZMod b) with hχ
    set w : ZMod b := (c : ZMod b) + i - z - χ with hw
    have hwD : ZMod.castHom s.dvd_left (ZMod D) w ≠ 0 := by
      rw [hw, map_sub, map_sub, hz0, hxD, sub_zero, sub_zero, map_add, map_natCast, map_natCast]
      intro e
      exact hH (by linear_combination e)
    have e1 := refl i hiD (z + χ)
    have e2 := refl i hiD z
    rw [show (c : ZMod b) + i - (z + χ) = w by rw [hw]; ring] at e1
    rw [show (c : ZMod b) + i - z = w + χ by rw [hw]; ring, inc w hwD, e1] at e2
    exact neg_injective e2

theorem confined_aligned [NeZero b] {hdb : d ∣ b} (hbU : b ≤ U) (hlc : (l : ZMod b) = c)
    (supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y)
    (hO : ∀ {D : ℕ} (hDb : D ∣ b), d ∣ D → c % d ≤ c % D →
      (∀ T y, c % D < T → Δ T y ≠ 0 → (y : ZMod D) = 0 ∧ (T : ZMod D) = c) →
      Ordered (c % D) hDb l 0 U F Δ ∧ Ordered (c % D) hDb l 0 U F (flip l b Δ))
    (refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w)
    (base : ∀ T, c % d < T → CompAt d c Δ T)
    (big : ∀ T y, Δ T y ≠ 0 → T ≤ Tm) (rep : Represented2 (c % d) l b c Tm Δ)
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T y, c % d < T → Δ T y ≠ 0 →
      (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
        (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  induction hD with
  | base => exact fun T y hT hne => Or.inr ⟨hT, hdb, base T hT y hne⟩
  | @succ D E hD s ih =>
    obtain ⟨hdD, hDb⟩ := hD.dvd (hdb := hdb)
    have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb hb0
    have hE0 : 0 < E := Nat.pos_of_dvd_of_pos s.dvd_right hb0
    have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb
    set τ := c % D with hτ
    have hτc : ((τ : ℕ) : ZMod D) = c := by rw [hτ, ZMod.natCast_mod]
    have hdτ : c % d ≤ τ := by
      rw [hτ, ← Nat.mod_mod_of_dvd c hdD]
      exact Nat.mod_le _ _
    have above : ∀ T y, τ < T → Δ T y ≠ 0 → (y : ZMod D) = 0 ∧ (T : ZMod D) = c := by
      intro T y hT hne
      rcases ih T y (by omega) hne with ⟨D', -, -, hD'D, hTD', -⟩ | ⟨-, _, h⟩
      · have : c % D' ≤ τ := by
          rw [hτ, ← Nat.mod_mod_of_dvd c hD'D]
          exact Nat.mod_le _ _
        omega
      · exact h
    have far : ∀ T y, τ < T → Δ T y ≠ 0 → D + τ ≤ T := by
      intro T y hT hne
      have e := (above T y hT hne).2
      rw [← hτc, CharP.natCast_eq_natCast (ZMod D) D] at e
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hT.le).1 e.symm)
      omega
    obtain ⟨o1, o2⟩ := hO hDb hdD hdτ above
    have h1 := growth_aligned (τ := τ) (Tm := Tm) (κ := c % d) (c := c) s o1 supp le_rfl hdτ
      (by omega) (fun i hi w => refl i (by omega) w) (fun T y hT h0 => (above T y hT h0).1) big
      rep
    have h2 := growth_aligned (τ := τ) (Tm := Tm) (κ := c % d) (c := c) (Δ := flip l b Δ) s
      o2 (fun _ _ => flip_supp) le_rfl hdτ (by omega)
      (fun i hi w => refl i (by omega) w)
      (fun T y hT h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        obtain ⟨a1, a2⟩ := above T _ hT h0
        rw [cast_flip hDb hlc hy] at a1
        linear_combination -a1 - a2)
      (fun T y h0 => by
        have hy := flip_supp h0
        rw [flip_valid hy] at h0
        exact big T _ h0) (rep.flip hb0 hlc)
    intro T y hT hne
    by_cases hτT : τ < T
    swap
    · rcases ih T y hT hne with ⟨D', h, hg, hD'D, hrest⟩ | ⟨h, -⟩
      · exact Or.inl ⟨D', h, hg, hD'D.trans s.dvd, hrest⟩
      · exact absurd h hτT
    have hy := supp _ _ hne
    have x0 := h1 T y (far T y hτT hne) hne
    have xe := h2 T (l - b - T - y) (far T y hτT hne) (by rwa [flip_flip hy])
    rw [cast_flip s.dvd_right hlc hy, x0, sub_zero, sub_eq_zero] at xe
    by_cases hE : c % E < T
    · exact Or.inr ⟨hE, s.dvd_right, x0, xe.symm⟩
    · have hTE : T = c % E := by
        have e : (T : ZMod E) = ((c % E : ℕ) : ZMod E) := by rw [ZMod.natCast_mod, xe]
        rw [CharP.natCast_eq_natCast (ZMod E) E] at e
        have h1 := Nat.mod_lt c hE0
        unfold Nat.ModEq at e
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at e
      exact Or.inl ⟨E, s.dvd_right, hD.succ s, dvd_rfl, hTE, x0⟩

end

/-- **The descent from the end data**, at reaches above `θ`, given the upper law. -/
theorem chain_core [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    {θ : ℕ} (hθb : θ ≤ b + c)
    (copyA : ∀ y T : ℕ, θ < T → 0 < y → y < b → y + A + T ≤ l →
      cI h y (y + T) = cI h (y + A) (y + A + T))
    (copyA' : ∀ y T : ℕ, θ < T → 0 < y → y < b → y + A' + T ≤ l →
      cI h.rot y (y + T) = cI h.rot (y + A') (y + A' + T))
    {U : ℕ} (hbU : b ≤ U)
    (law₁ : UpperLaw θ l b d U F (diffZ h b))
    (law₂ : UpperLaw θ l b d U F (Short.flip l b (diffZ h b)))
    (low0₁ : Short.LowStarts (d := d) θ c l b U F (diffZ h b) (diffZ h b))
    (low0₂ : Short.LowStarts (d := d) θ c l b U F (diffZ h b) (Short.flip l b (diffZ h b))) :
    (∀ T, θ < T → CompAt d c (diffZ h b) T) ∧
      Short.Represented2 θ l b c l (diffZ h b) ∧
      (∀ {D : ℕ} (hDb : D ∣ b), d ∣ D → ∀ {θ' : ℕ}, θ ≤ θ' →
        (∀ R z : ℕ, θ' < R → (z : ZMod D) ≠ 0 → diffZ h b R z = 0) →
        (∀ R z : ℕ, θ' < R → (z : ZMod D) ≠ 0 → Short.flip l b (diffZ h b) R z = 0) →
        Short.Ordered θ' hDb l 0 U F (diffZ h b) ∧
          Short.Ordered θ' hDb l 0 U F (Short.flip l b (diffZ h b))) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y := fun T y => diffZ_supp h
  -- the cuts of the two end items, seen from both headings
  have cutQ : IsCut F₀ (l - A') := by
    have h1 := cutA'
    have h2 : 1 ≤ A' := by omega
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have h3 := h1.1
    rw [span_rotate, h.span_left] at h3
    have h4 := h1.2
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
    rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
  -- the identities, from the upper law
  have low₁ : Short.OrderedAt2 θ hdb l c U F Δ := fun T x r hT hx hp hq ih =>
    law₁ hdb dvd_rfl T x r hT hx hp hq fun R z hR hz => (ih R hR).zero z (Or.inl hz)
  have low₂ : Short.OrderedAt2 θ hdb l c U F (Short.flip l b Δ) := fun T x r hT hx hp hq ih =>
    law₂ hdb dvd_rfl T x r hT hx hp hq fun R z hR hz => (ih R hR).zero z (Or.inl hz)
  have step₁ : Short.OrderedAll θ hdb l 0 U B F Δ := fun T x r hT hx hp hq hvan _ =>
    law₁ hdb dvd_rfl T x r hT hx hp hq hvan
  have step₂ : Short.OrderedAll θ hdb l 0 U B F (Short.flip l b Δ) :=
    fun T x r hT hx hp hq hvan _ => law₂ hdb dvd_rfl T x r hT hx hp hq hvan
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have left : ∀ y T : ℕ, θ < T → 0 < y → y < b → y + A + T ≤ l →
      cI h y (y + T) = cI h (y + A) (y + A + T) := copyA
  have rightc : ∀ y T : ℕ, θ < T → y + T < l → l < y + T + b → T ≤ b + c →
      cI h y (y + T) = cI h (y - A') (y - A' + T) := by
    intro y T h1 h3 h4 h5
    have k := copyA' (l - y - T) T h1 (by omega) (by omega) (by omega)
    rw [Short.cI_rot h hreach (by omega), Short.cI_rot h hreach (by omega),
      show l - (l - y - T) - T = y by omega, show l - (l - y - T) = y + T by omega,
      show l - (l - y - T + A') - T = y - A' by omega,
      show l - (l - y - T + A') = y - A' + T by omega] at k
    exact k
  -- a private entry of reach at least `b` vanishes once the differences of its reach are compared
  have indiv : ∀ R : ℕ, b ≤ R → CompAt d c Δ R → ∀ z : ℕ,
      ((z : ZMod d) ≠ 0 ∨ (z : ZMod d) + R ≠ c) → cI h z (z + R) = 0 := by
    intro R hR hcomp z hp
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · exact row0 _
    by_cases h1 : l ≤ z + R
    · exact col0 _ _ h1
    by_cases hzc : z ≤ A - 1 ∧ A - 1 < z + R
    · exact cM_eq_zero_of_cut h.left h.span_left cutA hzc.1 hzc.2 (by omega)
    have zlow : z < b → z + R ≤ A - 1 := fun h => by
      by_contra h'
      exact hzc ⟨by omega, by omega⟩
    -- a translate crossing a cut: of the left item for a nonzero residue, of the right one else
    obtain ⟨y, hy0, hyR, hyz, hchain, zero⟩ : ∃ y : ℕ, 0 < y ∧ y + R < l ∧ y % b = z % b ∧
        (z : ZMod d) + 0 = z ∧ cI h y (y + R) = 0 := by
      by_cases hz : z % b = 0
      swap
      · set s := A - min R (A - 1) with hs
        have s1 : 0 < s := by omega
        have h3 := Nat.mod_lt z hb0
        have r := Nat.mod_lt (z % b + b - s % b) hb0
        have ym : (s + (z % b + b - s % b) % b) % b = z % b := by
          have h4 := Nat.mod_lt s hb0
          rw [Nat.add_mod, Nat.mod_mod]
          rcases le_or_gt (s % b) (z % b) with h5 | h5
          · rw [show z % b + b - s % b = (z % b - s % b) + b by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show z % b - s % b < b by omega),
              show s % b + (z % b - s % b) = z % b by omega, Nat.mod_eq_of_lt h3]
          · rw [Nat.mod_eq_of_lt (show z % b + b - s % b < b by omega),
              show s % b + (z % b + b - s % b) = z % b + b by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt h3]
        have ub : s + (z % b + b - s % b) % b ≤ A - 1 := by
          by_cases hsA : b ≤ A - s
          · omega
          have hs1 : s = 1 := by omega
          have hAb : A = b := by
            obtain ⟨k, hk⟩ := hA
            have : b * k < b * 2 := by omega
            have : k < 2 := Nat.lt_of_mul_lt_mul_left this
            interval_cases k <;> omega
          have : s + (z % b + b - s % b) % b ≠ b := by
            intro e
            rw [e, Nat.mod_self] at ym
            exact hz ym.symm
          omega
        refine ⟨s + (z % b + b - s % b) % b, by omega, ?_, ym, by simp, ?_⟩
        · by_cases hzb : b ≤ z
          · omega
          have := zlow (by omega)
          omega
        exact cM_eq_zero_of_cut h.left h.span_left cutA ub (by omega) (by omega)
      · set C := l - A' with hC
        have zb : b ∣ z := Nat.dvd_of_mod_eq_zero hz
        have zd : (z : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans zb)
        have zge : b ≤ z := Nat.le_of_dvd hz0 zb
        by_cases hRC : C ≤ R
        · refine ⟨b, hb0, by omega, by rw [Nat.mod_self, hz], by simp, ?_⟩
          exact cM_eq_zero_of_cut h.left h.span_left cutQ (by omega) (by omega) (by omega)
        set y := (C - R) / b * b + b with hy
        have dm := Nat.div_add_mod' (C - R) b
        have mm := Nat.mod_lt (C - R) hb0
        have yb : b ∣ y := Nat.dvd_add (Nat.dvd_mul_left _ _) dvd_rfl
        have yR : y + R < l := by
          have h1' : y + R ≤ l := by omega
          refine lt_of_le_of_ne h1' fun e => ?_
          have ec' : (R : ZMod d) = c := by
            have h6 : ((y + R : ℕ) : ZMod b) = c := by rw [e, hlc]
            have h7 := congrArg (ZMod.castHom hdb (ZMod d)) h6
            rw [map_natCast, map_natCast, Nat.cast_add,
              (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans yb), zero_add] at h7
            exact h7
          exact hp.elim (fun h => h zd) (fun h => h (by rw [zd, zero_add, ec']))
        refine ⟨y, by omega, yR, by rw [Nat.mod_eq_zero_of_dvd yb, hz], by simp, ?_⟩
        exact cM_eq_zero_of_cut h.left h.span_left cutQ (by omega) (by omega) (by omega)
    have same : ∀ k u : ℕ, 0 < u → u + k * b + R < l → ((u : ZMod d) = z) →
        cI h u (u + R) = cI h (u + k * b) (u + k * b + R) := by
      intro k
      induction k with
      | zero => intro u _ _ _; rw [Nat.zero_mul, Nat.add_zero]
      | succ k ih =>
        intro u hu hul hud
        rw [Nat.succ_mul] at hul ⊢
        have hv : Valid l b R u := by
          unfold Valid
          omega
        have z0 : Δ R u = 0 := hcomp.zero u (by rw [hud]; exact hp)
        rw [hΔ, diffZ_valid h hv] at z0
        rw [sub_eq_zero.1 z0, ih (u + b) (by omega) (by omega)
          (by rw [Nat.cast_add, bd, add_zero, hud]),
          show u + b + k * b = u + (k * b + b) by omega]
    have yd : (y : ZMod d) = z :=
      cast_of_cast hdb ((ZMod.natCast_eq_natCast_iff' _ _ _).2 hyz)
    rcases le_total y z with h3 | h3
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h3).1 hyz
      have e : y + k * b = z := by rw [mul_comm]; omega
      have := same k y hy0 (by omega) yd
      rw [e] at this
      rw [← this, zero]
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h3).1 hyz.symm
      have e : z + k * b = y := by rw [mul_comm]; omega
      have := same k z hz0 (by omega) rfl
      rw [e] at this
      rw [this, zero]
  -- above `b + c` the end strips vanish: one end copy suffices for the representatives
  have far : ∀ T y : ℕ, b + c < T → Valid l b T y → Δ T y ≠ 0 →
      ((y : ZMod b) ≠ 0 ∨ (T : ZMod b) ≠ c) →
      ∃ z, Short.Inner l b 0 T z ∧ (z : ZMod b) = y ∧ Δ T z ≠ 0 := by
    intro T y hbig hy hne' hal
    by_contra hno
    push Not at hno
    have hy' := hy
    unfold Valid at hy'
    set v : ℕ → HField := fun p => cI h p (p + T) with hv
    have low : ∀ p, 0 < p → p < b → v p = 0 := fun p h1 h2 => stripL p T h1 h2 hbig
    have top : ∀ p, l < p + T + b → v p = 0 := by
      intro p hp
      by_cases h1 : l ≤ p + T
      · exact col0 _ _ h1
      have k := stripR (l - p - T) T (by omega) (by omega) hbig
      rw [Short.cI_rot h hreach (by omega), show l - (l - p - T) - T = p by omega,
        show l - (l - p - T) = p + T by omega] at k
      exact k
    have val : ∀ w, Valid l b T w → Δ T w = v w - v (w + b) := fun w hw => diffZ_valid h hw
    -- the value is constant on the inner starts of the class
    have step : ∀ p : ℕ, b ≤ p → p + T + 2 * b ≤ l → (p : ZMod b) = y → v p = v (p + b) := by
      intro p h1 h2 h3
      have hI : Short.Inner l b 0 T p := by
        unfold Short.Inner
        omega
      have k := hno p hI h3
      rw [val p (hI.valid hb0)] at k
      exact sub_eq_zero.1 k
    have const : ∀ n p : ℕ, b ≤ p → p + n * b + T + b ≤ l → (p : ZMod b) = y →
        v (p + n * b) = v p := by
      intro n
      induction n with
      | zero => intro p _ _ _; rw [Nat.zero_mul, Nat.add_zero]
      | succ n ih =>
        intro p h1 h2 h3
        rw [Nat.succ_mul] at h2 ⊢
        have e : ((p + n * b : ℕ) : ZMod b) = y := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, h3]
        rw [← Nat.add_assoc, ← step (p + n * b) (by omega) (by omega) e, ih p h1 (by omega) h3]
    -- a nonzero inner value
    obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z, b ≤ z ∧ z + T + b ≤ l ∧ (z : ZMod b) = y ∧ v z ≠ 0 := by
      have nz : ∀ p, 0 < p → v p ≠ 0 → b ≤ p ∧ p + T + b ≤ l := by
        intro p p0 hp
        refine ⟨?_, ?_⟩
        · by_contra h1
          exact hp (low p p0 (by omega))
        · by_contra h1
          exact hp (top p (by omega))
      rw [val y hy] at hne'
      by_cases h1 : v y = 0
      · have h2 : v (y + b) ≠ 0 := fun h2 => hne' (by rw [h1, h2, sub_zero])
        obtain ⟨a1, a2⟩ := nz (y + b) (by omega) h2
        exact ⟨y + b, a1, a2, shiftb y, h2⟩
      · obtain ⟨a1, a2⟩ := nz y hy'.1 h1
        exact ⟨y, a1, a2, rfl, h1⟩
    -- the least and the greatest inner start of the class
    set r := y % b with hr
    have rb : r < b := Nat.mod_lt _ hb0
    have rcast : ∀ p : ℕ, p % b = r → (p : ZMod b) = y := fun p hp =>
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 hp
    have zr : z % b = r := (ZMod.natCast_eq_natCast_iff' _ _ _).1 z3
    have zdm := Nat.div_add_mod' z b
    have z1d : 1 ≤ z / b := (Nat.le_div_iff_mul_le hb0).2 (by omega)
    have bz : b ≤ z / b * b := Nat.le_mul_of_pos_left b z1d
    have pcast : ((r + b : ℕ) : ZMod b) = y := rcast _ (by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt rb])
    have V0 : v (r + b) ≠ 0 := by
      have e : r + b + (z / b - 1) * b = z := by
        rw [Nat.sub_one_mul]
        omega
      rw [← const (z / b - 1) (r + b) (by omega) (by omega) pcast, e]
      exact z4
    have same : ∀ p, b ≤ p → p + T + b ≤ l → p % b = r → v p = v (r + b) := by
      intro p h1 h2 h3
      have pdm := Nat.div_add_mod' p b
      have p1 : 1 ≤ p / b := (Nat.le_div_iff_mul_le hb0).2 (by omega)
      have e : r + b + (p / b - 1) * b = p := by
        rw [Nat.sub_one_mul]
        have := Nat.le_mul_of_pos_left b p1
        omega
      rw [← const (p / b - 1) (r + b) (by omega) (by omega) pcast, e]
    obtain ⟨kA, hkA⟩ := hA
    obtain ⟨kA', hkA'⟩ := hA'
    have Am : A % b = 0 := by rw [hkA, Nat.mul_mod_right]
    have Am' : A' % b = 0 := by rw [hkA', Nat.mul_mod_right]
    -- the greatest one crosses a cut unless a copy lands inside
    by_cases r0 : r = 0
    swap
    · have rpos : 0 < r := Nat.pos_of_ne_zero r0
      by_cases hin : r + A + T + b ≤ l
      · refine V0 ?_
        rw [← same (r + A) (by omega) hin (by rw [Nat.add_mod, Am, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt rb])]
        have k := copyA r T (lt_of_le_of_lt (by omega) hbig) rpos rb (by omega)
        change v r = v (r + A) at k
        rw [← k, low r rpos rb]
      -- a top inner start of the class
      set q := (l - b - T - r) / b * b + r with hq
      have qdm := Nat.div_add_mod' (l - b - T - r) b
      have qm := Nat.mod_lt (l - b - T - r) hb0
      have zl : z ≤ l - b - T := by omega
      have qr : q % b = r := by
        rw [hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rb]
      have qb : b ≤ q := by
        have : 1 ≤ (l - b - T - r) / b := (Nat.le_div_iff_mul_le hb0).2 (by omega)
        have := Nat.le_mul_of_pos_left b this
        omega
      have qA : q ≤ A - 1 := by
        have h1 : q < r + A := by omega
        have h2 : q % b = (r + A) % b := by
          rw [qr, Nat.add_mod, Am, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt rb]
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h1.le).1 h2
        have k0 : 0 < k := Nat.pos_of_ne_zero fun e => by
          rw [e, mul_zero] at hk
          omega
        have := Nat.le_mul_of_pos_right b k0
        omega
      refine V0 ?_
      rw [← same q qb (by omega) qr]
      exact cM_eq_zero_of_cut h.left h.span_left cutA qA (by omega) (by omega)
    have Tc : (T : ZMod b) ≠ c := by
      rcases hal with h1 | h1
      · refine absurd ?_ h1
        rw [← rcast 0 (by rw [Nat.zero_mod, r0])]
        exact Nat.cast_zero
      · exact h1
    have zmod : (y : ZMod b) = 0 := by
      rw [← rcast 0 (by rw [Nat.zero_mod, r0])]
      exact Nat.cast_zero
    -- the residue of the turned start is not zero
    set s := (l - T) % b with hs
    have sb : s < b := Nat.mod_lt _ hb0
    have s0 : 0 < s := by
      refine Nat.pos_of_ne_zero fun e => Tc ?_
      have h1 : ((l - T : ℕ) : ZMod b) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero e)
      rw [Nat.cast_sub (by omega), hlc, sub_eq_zero] at h1
      exact h1.symm
    have sdm := Nat.div_add_mod' (l - T) b
    by_cases hin : s + A' + T + b ≤ l
    · set p := l - T - s - A' with hp
      have pr : p % b = r := by
        have e : p = ((l - T) / b - kA') * b := by
          rw [hp, hkA', Nat.sub_mul, Nat.mul_comm kA']
          omega
        rw [e, Nat.mul_mod_left, r0]
      have pb : b ≤ p := by
        have h1 : 0 < p := by omega
        exact Nat.le_of_dvd h1 (Nat.dvd_of_mod_eq_zero (pr.trans r0))
      refine V0 ?_
      rw [← same p pb (by omega) pr]
      have k := copyA' s T (lt_of_le_of_lt (by omega) hbig) s0 sb (by omega)
      rw [Short.cI_rot h hreach (by omega), Short.cI_rot h hreach (by omega),
        show l - s - T = p + A' by omega, show l - s = p + A' + T by omega,
        show l - (s + A') - T = p by omega, show l - (s + A') = p + T by omega] at k
      change v (p + A') = v p at k
      rw [← k]
      exact top _ (by omega)
    -- the least inner start crosses the cut of the other item
    refine V0 ?_
    have rb0 : r + b = b := by omega
    have zl : z ≤ l - b - T := by omega
    have h1 : l - A' < b + T := by
      have h2 : z < l - T - s := by omega
      have h3 : l - T - s < A' + b := by omega
      have h4 : (l - T - s) % b = 0 := by
        have e : l - T - s = (l - T) / b * b := by omega
        rw [e, Nat.mul_mod_left]
      have h5 : b ≤ l - T - s := by omega
      have h6 : l - T - s ≤ A' := by
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h4
        have : b * m < b * (kA' + 1) := by
          rw [Nat.mul_add, mul_one, ← hm, ← hkA']
          exact h3
        have := Nat.lt_of_mul_lt_mul_left this
        have := Nat.mul_le_mul_left b (show m ≤ kA' by omega)
        omega
      omega
    rw [rb0]
    exact cM_eq_zero_of_cut h.left h.span_left cutQ (by omega) (by omega) (by omega)
  -- every nonzero difference is seen at an inner start: outside the core it is a sum of
  -- differences at starts `b` further in, and those outside the core vanish
  have rep : Represented2 θ l b c l Δ := by
    intro T z hT _ hz hne' hal
    by_cases hbig : b + c < T
    · exact far T z hbig hz hne' hal
    have hTm : T ≤ l - A - A' := by omega
    obtain ⟨kA, hkA⟩ := hA
    obtain ⟨kA', hkA'⟩ := hA'
    have inner : ∀ w, b ≤ w → w + T + 2 * b ≤ l → Inner l b 0 T w := by
      intro w h1 h2
      unfold Inner
      omega
    have val : ∀ w, Valid l b T w → Δ T w = cI h w (w + T) - cI h (w + b) (w + b + T) :=
      fun w hv => diffZ_valid h hv
    have tele : ∀ k w : ℕ, (∀ j < k, Valid l b T (w + j * b)) →
        cI h w (w + T) - cI h (w + k * b) (w + k * b + T) = ∑ j ∈ range k, Δ T (w + j * b) := by
      intro k w hv
      have e : ∀ j ∈ range k, Δ T (w + j * b)
          = cI h (w + j * b) (w + j * b + T)
            - cI h (w + (j + 1) * b) (w + (j + 1) * b + T) := by
        intro j hj
        rw [val _ (hv j (mem_range.1 hj)), show w + j * b + b = w + (j + 1) * b by
          rw [Nat.succ_mul]; omega]
      rw [sum_congr rfl e, sum_range_sub' (fun j => cI h (w + j * b) (w + j * b + T)),
        Nat.zero_mul, Nat.add_zero]
    have copyL : ∀ w, 0 < w → w < b → cI h w (w + T) = cI h (w + A) (w + A + T) :=
      fun w h1 h2 => left w T hT h1 h2 (by omega)
    have copyR : ∀ w, w + T < l → l < w + T + b →
        cI h w (w + T) = cI h (w - A') (w - A' + T) :=
      fun w h1 h2 => rightc w T hT h1 h2 (by omega)
    -- a position outside the core is far from the other end unless that margin is `b`
    have farR : ∀ w, b ≤ w → l < w + T + 2 * b → Valid l b T w → kA' = 1 → Δ T w = 0 := by
      intro w h1 h2 hv hk
      have eA : A' = b := by rw [hkA', hk, mul_one]
      have k := copyR (w + b) (by unfold Valid at hv; omega) (by omega)
      rw [eA, Nat.add_sub_cancel] at k
      rw [val w hv, k, sub_self]
    have farL : ∀ w, 0 < w → w < b → Valid l b T w → kA = 1 → Δ T w = 0 := by
      intro w h1 h2 hv hk
      have eA : A = b := by rw [hkA, hk, mul_one]
      rw [val w hv, copyL w h1 h2, eA, sub_self]
    have kA1 : 1 ≤ kA := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hkA
      omega
    have kA1' : 1 ≤ kA' := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hkA'
      omega
    have count : ∀ j m n : ℕ, j + 1 ≤ m → 1 ≤ n → b * (m + n - 3) < b * j → n = 1 := by
      intro j m n h1 h2 h3
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    have expand : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 2 ≤ m + n - 1 →
        b * (m + n - 3) + 2 * b + (if m + n = 2 then b else 0) = b * m + b * n
          - (if m + n = 2 then 0 else b) := by
      intro m n h1 h2 _
      by_cases h : m + n = 2
      · have : m = 1 := by omega
        have : n = 1 := by omega
        subst m n
        simp
        omega
      · rw [ite_eq_right h, ite_eq_right h, ← Nat.mul_add,
          show m + n = (m + n - 3) + 3 by omega, Nat.add_sub_cancel]
        rw [Nat.mul_add]
        omega
    have key : ∀ j m n : ℕ, j + 1 ≤ m → 1 ≤ n → b * m + b * n < b * j + 3 * b → n = 1 := by
      intro j m n h1 h2 h3
      rw [← Nat.mul_add, show b * j + 3 * b = b * (j + 3) by rw [Nat.mul_add]; omega] at h3
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    unfold Valid at hz
    have hsum : A + T + A' ≤ l := by omega
    by_cases h1 : z < b
    · have e1 : cI h z (z + T) - cI h (z + b) (z + b + T)
          = -∑ j ∈ range (kA - 1), Δ T (z + b + j * b) := by
        have eA : z + b + (kA - 1) * b = z + A := by
          rw [hkA, Nat.sub_one_mul, Nat.mul_comm b kA]
          have := Nat.le_mul_of_pos_left b kA1
          omega
        have t := tele (kA - 1) (z + b) fun j hj => by
          have : (j + 1) * b ≤ (kA - 1) * b := Nat.mul_le_mul_right b hj
          rw [Nat.succ_mul] at this
          unfold Valid
          omega
        rw [eA] at t
        rw [copyL z hz.1 h1, ← t]
        ring
      have hne'' : ∑ j ∈ range (kA - 1), Δ T (z + b + j * b) ≠ 0 := by
        intro e
        refine hne' ?_
        rw [val z hz, e1, e, neg_zero]
      obtain ⟨j, hj, hjne⟩ := exists_ne_zero_of_sum_ne_zero hne''
      have hj' := mem_range.1 hj
      have jb : (j + 1) * b ≤ (kA - 1) * b := Nat.mul_le_mul_right b hj'
      have eA' : (kA - 1) * b + b = A := by
        rw [hkA, Nat.sub_one_mul, Nat.mul_comm b kA]
        have := Nat.le_mul_of_pos_left b kA1
        omega
      rw [Nat.succ_mul] at jb
      refine ⟨z + b + j * b, inner _ (by omega) ?_,
        by rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          add_zero], hjne⟩
      by_contra hout
      have hv := supp _ _ hjne
      -- the position lies beyond the core only if the right margin is `b`
      have : kA' = 1 := by
        refine key (j + 1) kA kA' (by omega) kA1' ?_
        rw [← hkA, ← hkA', Nat.mul_comm b (j + 1), Nat.succ_mul]
        omega
      exact hjne (farR _ (by omega) (by omega) hv this)
    by_cases h2 : z + T + 2 * b ≤ l
    · exact ⟨z, inner z (by omega) h2, rfl, hne'⟩
    have eA' : (kA' - 1) * b + b = A' := by
      rw [hkA', Nat.sub_one_mul, Nat.mul_comm b kA']
      have := Nat.le_mul_of_pos_left b kA1'
      omega
    have big_z : (kA' - 1) * b < z := by omega
    set w0 := z - (kA' - 1) * b with hw0
    have e1 : cI h z (z + T) - cI h (z + b) (z + b + T)
        = -∑ j ∈ range (kA' - 1), Δ T (w0 + j * b) := by
      have ez : w0 + (kA' - 1) * b = z := by omega
      have t := tele (kA' - 1) w0 fun j hj => by
        have : (j + 1) * b ≤ (kA' - 1) * b := Nat.mul_le_mul_right b hj
        rw [Nat.succ_mul] at this
        unfold Valid
        omega
      rw [ez] at t
      have k := copyR (z + b) (by omega) (by omega)
      rw [show z + b - A' = w0 by omega] at k
      rw [k, ← t]
      ring
    have hne'' : ∑ j ∈ range (kA' - 1), Δ T (w0 + j * b) ≠ 0 := by
      intro e
      refine hne' ?_
      rw [val z hz, e1, e, neg_zero]
    obtain ⟨j, hj, hjne⟩ := exists_ne_zero_of_sum_ne_zero hne''
    have hj' := mem_range.1 hj
    have jb : (j + 1) * b ≤ (kA' - 1) * b := Nat.mul_le_mul_right b hj'
    rw [Nat.succ_mul] at jb
    have wcast : ((w0 + j * b : ℕ) : ZMod b) = z := by
      rw [show (z : ℕ) = w0 + (kA' - 1) * b by omega]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    refine ⟨w0 + j * b, inner _ ?_ (by omega), wcast, hjne⟩
    by_contra hout
    have hv := supp _ _ hjne
    have : kA = 1 := by
      refine key (kA' - 1 - j) kA' kA (by omega) kA1 ?_
      rw [← hkA, ← hkA']
      have e2 : b * (kA' - 1 - j) + j * b + b = A' := by
        rw [Nat.mul_comm b, Nat.sub_mul]
        omega
      omega
    unfold Valid at hv
    exact hjne (farL _ hv.1 (by omega) (supp _ _ hjne) this)
  -- the zero-shift line
  have hZ : LineAll θ c l b B Δ := by
    intro T x hT ih hxb hxl hp hend
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have xv : Valid l b T x := by
      unfold Valid
      omega
    set n := max 1 (b - T) with hn
    have ends : ∀ u < n, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
      intro u hu
      rw [yarm _ _ (by omega), yarm _ _ (by omega), periodic _ _ (by omega) (by omega) (by omega),
        periodic _ _ (by omega) (by omega) (by omega), show x + b + T + u = x + T + u + b by omega,
          shiftb]
    have starts : ∀ s < n, s ≤ x → s ≤ x + b →
        yI h x (x - s) = yI h (x + b) (x + b - s) := by
      intro s hs h1 h2
      have e1 := yarm (x - s) s (by omega)
      have e2 := yarm (x + b - s) s (by omega)
      rw [Nat.sub_add_cancel h1] at e1
      rw [Nat.sub_add_cancel h2] at e2
      rw [e1, e2, periodic _ _ (by omega) (by omega) (by omega), periodic _ _ (by omega) (by omega)
        (by omega),
        shiftb]
    have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
    have farC : ∀ s, n ≤ s → ∀ z : ℕ, (z : ZMod d) = x → cI h z (z + T + s) = 0 := by
      intro s hs z ez
      rw [Nat.add_assoc]
      exact indiv _ (by omega) (ih _ (by omega)) z (Or.inl (by rwa [ez]))
    have farO : ∀ s, n ≤ s → ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T →
        cI h (z - s) (z + T) = 0 := by
      intro s hs z ez
      by_cases hsz : s ≤ z
      swap
      · rw [show z - s = 0 by omega, row0]
      rw [show z + T = z - s + (T + s) by omega]
      refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
      have er : ((z - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
        rw [← ez, ← Nat.cast_add, show z - s + (T + s) = z + T by omega]
      rwa [er]
    have eC : ((x + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add]
    have eO : ((x + b + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add, xb]
    have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
      intro s hs
      by_cases hv : x + b + (T + s) < l
      · have z : Δ (T + s) x = 0 := (ih _ (by omega)).zero _ (Or.inl hp)
        rw [hΔ, diffZ_valid h ⟨by omega, hv⟩, ← Nat.add_assoc, ← Nat.add_assoc] at z
        exact sub_eq_zero.1 z
      rw [col0 (x + b) _ (by omega), Nat.add_assoc,
        indiv _ (by omega) (ih _ (by omega)) x (Or.inl hp)]
    have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · have e1 : cI h (x - s) (x + T) = 0 := by
          by_cases hsz : s ≤ x
          swap
          · rw [show x - s = 0 by omega, row0]
          rw [show x + T = x - s + (T + s) by omega]
          refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
          have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
            rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
          rwa [er]
        have e2 : cI h (x + b - s) (x + b + T) = 0 := by
          by_cases hsz : s ≤ x + b
          swap
          · rw [show x + b - s = 0 by omega, row0]
          rw [show x + b + T = x + b - s + (T + s) by omega]
          refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
          have er : ((x + b - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
            rw [← eO, ← Nat.cast_add, show x + b - s + (T + s) = x + b + T by omega]
          rwa [er]
        rw [e1, e2]
      have hv : Valid l b (T + s) (x - s) := by
        unfold Valid
        omega
      have z : Δ (T + s) (x - s) = 0 := by
        refine (ih _ (by omega)).zero _ (Or.inr ?_)
        have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
        rwa [er]
      rw [hΔ, diffZ_valid h hv, show x - s + (T + s) = x + T by omega,
        show x - s + b = x + b - s by omega,
        show x + b - s + (T + s) = x + b + T by omega] at z
      exact sub_eq_zero.1 z
    have key := zero_line_trunc h hreach (x := x) (x' := x + b) (n := n) T0 (by omega)
      (by omega) (by omega) ends starts longC longO (fun s hs => farC s hs x rfl)
      (fun s hs => farO s hs x eC)
    have d0 : yI h x x = B x := by
      have e := yarm x 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega) (by omega), L.leading, map_natCast]
    have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
      have e := yarm (x + T) 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega) (by omega), L.leading, map_natCast, Nat.cast_add,
        sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    rw [d0, dT] at key
    rw [hΔ, diffZ_valid h xv]
    linear_combination key
  -- the descent at `d`
  have base : ∀ T, θ < T → CompAt d c Δ T := by
    intro T hT
    refine Short.compared_two (U := U) L hdb' (by omega) hlc supp low₁ low₂ step₁ step₂
      hZ (Tm := l) rep
      (fun T hT' z hne' => ?high)
      (fun T y => cI h y (y + T)) (fun T y hv => Short.diffZ_valid h hv)
      low0₁ low0₂ (fun T h1 h2 h3 h4 h5 => ?twin) T hT
    case high =>
      have := supp _ _ hne'
      unfold Valid at this
      omega
    have hρ := Nat.mod_lt c hd0
    have ρc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
    have ρ0 : 0 < c % d := by omega
    have dleb : d + d ≤ b := by
      obtain ⟨m, hm⟩ := hdb
      have : 1 < m := by
        by_contra h
        have : d * m ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
        omega
      have : d * 2 ≤ d * m := Nat.mul_le_mul_left d this
      omega
    by_cases hbig : b + c < T
    swap
    · obtain ⟨k, hk⟩ := hA
      have k0 : 0 < k := Nat.pos_of_ne_zero fun e => by
        rw [e, mul_zero] at hk
        omega
      have ek : c % d + k * b = c % d + A := by rw [hk, Nat.mul_comm]
      refine ⟨c % d, k, k0, ρ0, by omega, ρc, ?_⟩
      rw [ek]
      exact left (c % d) T h1 ρ0 (by omega) (by omega)
    -- two vanishing entries, one in each end strip
    obtain ⟨y0, y00, y0b, y0d, y0s⟩ : ∃ y0 : ℕ, 0 < y0 ∧ y0 < b ∧ (y0 : ZMod d) = c ∧
        ((l - T : ℕ) : ZMod b) ≠ (y0 : ZMod b) := by
      by_cases h0 : ((l - T : ℕ) : ZMod b) ≠ ((c % d : ℕ) : ZMod b)
      · exact ⟨c % d, ρ0, by omega, ρc, h0⟩
      push Not at h0
      refine ⟨c % d + d, by omega, by omega,
        by rw [Nat.cast_add, ρc, ZMod.natCast_self, add_zero], ?_⟩
      rw [h0, Nat.cast_add]
      intro e
      have e' : ((d : ℕ) : ZMod b) = 0 := by linear_combination -e
      exact absurd (Nat.le_of_dvd hd0 ((ZMod.natCast_eq_zero_iff _ _).1 e')) (by omega)
    set q := (l - T + b - y0) % b with hq
    have qb : q < b := Nat.mod_lt _ hb0
    have q0 : 0 < q := by
      refine Nat.pos_of_ne_zero fun e => y0s ?_
      have h6 : ((l - T + b - y0 : ℕ) : ZMod b) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero e)
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, sub_eq_zero] at h6
      exact h6
    have qdm := Nat.div_add_mod' (l - T + b - y0) b
    set p2 := l - T - q with hp2
    have p2e : y0 + (p2 - y0) / b * b = p2 ∧ b ≤ p2 - y0 := by
      have m : p2 % b = y0 % b := by
        have e : (p2 : ZMod b) = y0 := by
          have eq : ((q : ℕ) : ZMod b) = ((l - T + b - y0 : ℕ) : ZMod b) := ZMod.natCast_mod _ _
          rw [hp2, Nat.cast_sub (by omega), eq, Nat.cast_sub (by omega : y0 ≤ l - T + b),
            Nat.cast_add, ZMod.natCast_self, add_zero]
          ring
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      have lt : y0 < p2 := by omega
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' lt.le).1 m.symm
      have k0 : 0 < k := Nat.pos_of_ne_zero fun e => by
        rw [e, mul_zero] at hk
        omega
      refine ⟨?_, by rw [hk]; exact Nat.le_mul_of_pos_right b k0⟩
      rw [hk, Nat.mul_div_cancel_left _ hb0, Nat.mul_comm]
      omega
    obtain ⟨e1, e2⟩ := p2e
    refine ⟨y0, (p2 - y0) / b, (Nat.le_div_iff_mul_le hb0).2 (by omega), y00, by omega, y0d, ?_⟩
    rw [e1, stripL y0 T y00 y0b hbig]
    have k := stripR (l - p2 - T) T (by omega) (by omega) hbig
    rw [Short.cI_rot h hreach (by omega), show l - (l - p2 - T) - T = p2 by omega,
      show l - (l - p2 - T) = p2 + T by omega] at k
    exact k.symm
  refine ⟨base, rep, fun {D} hDb hdD {θ'} hθ' level levelf => ?_⟩
  exact ⟨fun T x r hT hx hp hq =>
      law₁ hDb hdD T x r (hθ'.trans_lt hT) hx hp hq fun R z hR hz => level R z (by omega) hz,
    fun T x r hT hx hp hq =>
      law₂ hDb hdD T x r (hθ'.trans_lt hT) hx hp hq fun R z hR hz => levelf R z (by omega) hz⟩

/-- **The confinement from the upper law**, given at every threshold `θ >= c mod d` once the
entries at negative starts vanish there. -/
theorem confinement_of_law [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {U : ℕ} (hbU : b ≤ U)
    (law : ∀ θ : ℕ,
      (∀ T x u : ℕ, θ < T → b ≤ x → x < u → u < x + b →
        cI h (x + b - u) (x + b - u + (T + u)) = 0) →
      (∀ T x u : ℕ, θ < T → b ≤ x → x < u → u < x + b →
        cI h.rot (x + b - u) (x + b - u + (T + u)) = 0) →
      UpperLaw θ l b d U F (diffZ h b) ∧ UpperLaw θ l b d U F (Short.flip l b (diffZ h b)) ∧
        Short.LowStarts (d := d) θ c l b U F (diffZ h b) (diffZ h b) ∧
        Short.LowStarts (d := d) θ c l b U F (diffZ h b) (Short.flip l b (diffZ h b)))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : 0 < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have copy₁ : ∀ y T : ℕ, c < T → 0 < y → y < b → y + A + T ≤ l →
      cI h y (y + T) = cI h (y + A) (y + A + T) := by
    intro y T h1 h2 h3 h4
    have k := first_strip_copy_all h.left h.span_left hI hn hU hUt width (x := y) (T := T)
      h2 h3 (by omega) (by omega) (by omega)
    unfold cI
    rw [Nat.add_comm y A]
    exact k
  have copy₂ : ∀ y T : ℕ, c < T → 0 < y → y < b → y + A' + T ≤ l →
      cI h.rot y (y + T) = cI h.rot (y + A') (y + A' + T) := by
    intro y T h1 h2 h3 h4
    have k := first_strip_copy_all h.rot.left h.rot.span_left hI' hn' hU' hUt' width'
      (x := y) (T := T) h2 h3 (by omega) (by omega) (by omega)
    unfold cI
    rw [Nat.add_comm y A']
    exact k
  have stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0 :=
    fun y R h1 h2 h3 => strip_entry_eq_zero h.left h.span_left hI hn hU width h1 h2 h3
  have stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0 :=
    fun y R h1 h2 h3 =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' h1 h2 h3
  have supp : ∀ T y, diffZ h b T y ≠ 0 → Short.Valid l b T y := fun T y => diffZ_supp h
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i hi w
    set j := b + (w - (b : ZMod b)).val with hj
    have j1 : b ≤ j := Nat.le_add_right _ _
    have j2 : j < b + b := Nat.add_lt_add_left (ZMod.val_lt _) _
    have jw : (j : ZMod b) = w := by
      rw [hj, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [periodic _ _ (by omega) (by omega) (by omega), periodic _ _ (by omega) (by omega)
      (by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  -- the pass above `c`
  have neg1 : ∀ T x u : ℕ, c < T → b ≤ x → x < u → u < x + b →
      cI h (x + b - u) (x + b - u + (T + u)) = 0 :=
    fun T x u h1 h2 h3 h4 => stripL _ _ (by omega) (by omega) (by omega)
  have neg1' : ∀ T x u : ℕ, c < T → b ≤ x → x < u → u < x + b →
      cI h.rot (x + b - u) (x + b - u + (T + u)) = 0 :=
    fun T x u h1 h2 h3 h4 => stripR _ _ (by omega) (by omega) (by omega)
  obtain ⟨la, lb, lc, le⟩ := law c neg1 neg1'
  have core1 := chain_core L hdb' hcb h hreach hlc periodic hI.cut_left hI'.cut_left hA hA'
    hbA hbA' hsum stripL stripR (θ := c) (by omega) copy₁ copy₂
    hbU la lb lc le
  obtain ⟨base1, rep1, ord1⟩ := core1
  have grid1 : ∀ {D : ℕ}, Grid c d F D → ∀ R z : ℕ, c < R → diffZ h b R z ≠ 0 →
      (z : ZMod D) = 0 ∧ (R : ZMod D) = c := by
    intro D hD
    induction hD with
    | base => exact fun R z hR hne' => base1 R hR z hne'
    | @succ D E hD s ih =>
      obtain ⟨hdD, hDb'⟩ := hD.dvd (hdb := hdb)
      have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb' hb0
      have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb'
      have level : ∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 → diffZ h b R z = 0 := by
        intro R z hR hz
        by_contra h0
        exact hz (ih R z hR h0).1
      have levelf : ∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 →
          Short.flip l b (diffZ h b) R z = 0 := by
        intro R z hR hz
        by_contra h0
        have hy := Short.flip_supp h0
        rw [Short.flip_valid hy] at h0
        obtain ⟨a1, a2⟩ := ih R _ hR h0
        rw [Short.cast_flip hDb' hlc hy] at a1
        exact hz (by linear_combination -a1 - a2)
      obtain ⟨o1, o2⟩ := ord1 hDb' hdD le_rfl level levelf
      have far : ∀ R z : ℕ, c < R → diffZ h b R z ≠ 0 → D + c ≤ R := by
        intro R z hR hne'
        have e := (ih R z hR hne').2
        rw [CharP.natCast_eq_natCast (ZMod D) D] at e
        have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hR.le).1 e.symm)
        omega
      have bigl : ∀ R z : ℕ, diffZ h b R z ≠ 0 → R ≤ l := by
        intro R z h0
        have := supp _ _ h0
        unfold Short.Valid at this
        omega
      have g1 := Short.growth_aligned (τ := c) (θ := c) (κ := c) (c := c) (Tm := l) s o1 supp
        le_rfl le_rfl (by omega) (fun i hi w => refl i (by omega) w)
        (fun R z hR h0 => (ih R z hR h0).1) bigl rep1
      have g2 := Short.growth_aligned (τ := c) (θ := c) (κ := c) (c := c) (Tm := l)
        (Δ := Short.flip l b (diffZ h b)) s o2 (fun _ _ => Short.flip_supp) le_rfl le_rfl
        (by omega) (fun i hi w => refl i (by omega) w)
        (fun R z hR h0 => by
          have hy := Short.flip_supp h0
          rw [Short.flip_valid hy] at h0
          obtain ⟨a1, a2⟩ := ih R _ hR h0
          rw [Short.cast_flip hDb' hlc hy] at a1
          linear_combination -a1 - a2)
        (fun R z h0 => by
          have hy := Short.flip_supp h0
          rw [Short.flip_valid hy] at h0
          exact bigl R _ h0) (rep1.flip hb0 hlc)
      intro R z hR hne'
      have hz := supp _ _ hne'
      have x0 := g1 R z (far R z hR hne') hne'
      have xe := g2 R (l - b - R - z) (far R z hR hne') (by rwa [Short.flip_flip hz])
      rw [Short.cast_flip s.dvd_right hlc hz, x0, sub_zero, sub_eq_zero] at xe
      exact ⟨x0, xe.symm⟩
  -- the items of the end strips are shorter than `b`
  have compare : ∀ T y : ℕ, c < T → 0 < y → y + b + T < l →
      cI h y (y + T) ≠ cI h (y + b) (y + b + T) → (y : ZMod b) = 0 := by
    intro T y h1 h2 h3 h4
    refine (grid1 hDb T y h1 ?_).1
    rw [Short.diffZ_valid h ⟨h2, h3⟩]
    exact sub_ne_zero.2 h4
  have compare' : ∀ T y : ℕ, c < T → 0 < y → y + b + T < l →
      cI h.rot y (y + T) ≠ cI h.rot (y + b) (y + b + T) → (y : ZMod b) = 0 := by
    intro T y h1 h2 h3 h4
    rw [Short.cI_rot h hreach (by omega), Short.cI_rot h hreach (by omega)] at h4
    have k := compare T (l - b - T - y) h1 (by omega) (by omega)
      (by
        rw [show l - b - T - y + T = l - (y + b) by omega,
          show l - b - T - y + b = l - y - T by omega,
          show l - y - T + T = l - y by omega,
          show l - b - T - y = l - (y + b) - T by omega]
        exact h4.symm)
    have v : Short.Valid l b T y := by unfold Short.Valid; omega
    have k2 := (grid1 hDb T (l - b - T - y) h1 (by
      rw [Short.diffZ_valid h (show Short.Valid l b T (l - b - T - y) by
        unfold Short.Valid; omega)]
      refine sub_ne_zero.2 ?_
      rw [show l - b - T - y + T = l - (y + b) by omega,
        show l - b - T - y + b = l - y - T by omega,
        show l - y - T + T = l - y by omega,
        show l - b - T - y = l - (y + b) - T by omega]
      exact h4.symm)).2
    have e := Short.cast_flip (n := b) dvd_rfl hlc v
    rw [k, k2] at e
    linear_combination e
  have hsize : A + 2 * b + c ≤ l := by omega
  have hsize' : A' + 2 * b + c ≤ l := by omega
  have short := end_items_short h hcb compare hI hn hU width hA hbA hsize
  have short' := end_items_short h.rot hcb compare' hI' hn' hU' width' hA' hbA' hsize'
  have vanish : ∀ y R, 0 < y → y < b → b ≤ R → cI h y (y + R) = 0 := fun y R h1 h2 h3 =>
    strip_entry_eq_zero h.left h.span_left hI hn hU short h1 h2 (by omega)
  have vanish' : ∀ y R, 0 < y → y < b → b ≤ R → cI h.rot y (y + R) = 0 := fun y R h1 h2 h3 =>
    strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' short' h1 h2 (by omega)
  -- the pass at every reach above `c mod d`
  have neg2 : ∀ T x u : ℕ, 0 < T → b ≤ x → x < u → u < x + b →
      cI h (x + b - u) (x + b - u + (T + u)) = 0 :=
    fun T x u h1 h2 h3 h4 => vanish _ _ (by omega) (by omega) (by omega)
  have neg2' : ∀ T x u : ℕ, 0 < T → b ≤ x → x < u → u < x + b →
      cI h.rot (x + b - u) (x + b - u + (T + u)) = 0 :=
    fun T x u h1 h2 h3 h4 => vanish' _ _ (by omega) (by omega) (by omega)
  obtain ⟨ma, mb, mc, me⟩ := law 0 neg2 neg2'
  have core2 := chain_core L hdb' hcb h hreach hlc periodic hI.cut_left hI'.cut_left hA hA'
    hbA hbA' hsum stripL stripR (θ := 0) (by omega)
    (fun y T h1 h2 h3 h4 => by
      have k := end_copy_all_reaches h hcb compare hI hn hU hUt width hA hbA hsize (x := y)
        (T := T) h2 h3 (by omega) (by omega)
      rwa [Nat.add_comm y A])
    (fun y T h1 h2 h3 h4 => by
      have k := end_copy_all_reaches h.rot hcb compare' hI' hn' hU' hUt' width' hA' hbA' hsize'
        (x := y) (T := T) h2 h3 (by omega) (by omega)
      rwa [Nat.add_comm y A'])
    hbU ma mb mc me
  obtain ⟨base2, rep2, ord2⟩ := core2
  have bigl : ∀ R z : ℕ, diffZ h b R z ≠ 0 → R ≤ l := by
    intro R z h0
    have := supp _ _ h0
    unfold Short.Valid at this
    omega
  have hne' : diffZ h b T y ≠ 0 := by
    rw [Short.diffZ_valid h ⟨hy, hyl⟩]
    exact sub_ne_zero.2 hne
  -- the reaches up to `c mod d`
  by_cases hρ : c % d < T
  swap
  · obtain ⟨y0, T0⟩ := base2 T hT y hne'
    have e : (T : ZMod d) = ((c % d : ℕ) : ZMod d) := by rw [ZMod.natCast_mod, T0]
    rw [CharP.natCast_eq_natCast (ZMod d) d] at e
    have h1 := Nat.mod_lt c (Nat.pos_of_ne_zero (NeZero.ne d))
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_mod] at e
    exact Or.inl ⟨d, hdb, Grid.base, (hD.dvd (hdb := hdb)).1, e, y0⟩
  refine Short.confined_aligned (U := U) (Tm := l) (hdb := hdb) hbU hlc supp
    (fun {D} hDb' hdD' _ above => ?_) refl (fun T hT z h0 => base2 T (by omega) z h0) bigl
    (fun T y h1 => rep2 T y (by omega)) hD T y hρ hne'
  refine ord2 hDb' hdD' (θ' := c % D) (by omega)
    (fun R z hR hz => ?_) (fun R z hR hz => ?_)
  · by_contra h0
    exact hz (above R z hR h0).1
  · by_contra h0
    have hy := Short.flip_supp h0
    rw [Short.flip_valid hy] at h0
    obtain ⟨a1, a2⟩ := above R _ hR h0
    rw [Short.cast_flip hDb' hlc hy] at a1
    exact hz (by linear_combination -a1 - a2)

/-- **`prop:upper-chain`, the confinement**, for every `c < b`, with period `b` at the grades
`u < b` only, from `eq:nested-upper-law` summed over `u < b`. -/
theorem upper_chain_of_law [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < b → u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (law₁ : UpperLaw 0 l b d b F (diffZ h b))
    (law₂ : UpperLaw 0 l b d b F (Short.flip l b (diffZ h b)))
    (low0₁ : Short.LowStarts (d := d) 0 c l b b F (diffZ h b) (diffZ h b))
    (low0₂ : Short.LowStarts (d := d) 0 c l b b F (diffZ h b) (Short.flip l b (diffZ h b)))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : 0 < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) :=
  confinement_of_law L hdb' hcb h hreach hlc periodic (U := b) le_rfl
    (fun θ _ _ => ⟨
      fun hDb hdD T x r hT => law₁ hDb hdD T x r ((Nat.zero_le θ).trans_lt hT),
      fun hDb hdD T x r hT => law₂ hDb hdD T x r ((Nat.zero_le θ).trans_lt hT),
      fun T y hT => low0₁ T y ((Nat.zero_le θ).trans_lt hT),
      fun T y hT => low0₂ T y ((Nat.zero_le θ).trans_lt hT)⟩)
    hI hn hU hUt width hI' hn' hU' hUt' width' hA hA' hbA hbA' hsum hDb hD y T hy hyl hT hne

end Short

end SkewExistenceAyb.Tests
