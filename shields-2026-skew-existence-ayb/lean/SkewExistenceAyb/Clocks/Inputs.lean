/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Stopped
import SkewExistenceAyb.Clocks.Second

/-!
# The inputs of `prop:stopped-period` on actual words

The inputs of the two inductions at the step `E` for the tables of two connected coequal words.
The pair identity, the vanishing below the axes, the grid of the first list on the whole box, its
skew mirror on the cycle and the steps of the older partners are derived; what remains assumed is
the period of the current lists, the older grids and the data of "the two older sums".
-/

namespace SkewExistenceAyb

open Finset SkewGluing

variable {F G : Diagram} {N : ℕ}

/-- The substituted differences vanish on the two axes. -/
theorem substXY_ent_axis (h : Coequal F G N) (φ : PowerSeries HField) {i j : ℕ}
    (hij : i = 0 ∨ j = 0) : substXY φ (ent h.xM) i j = 0 := by
  have row : ∀ q, ent h.xM 0 q = 0 := by
    intro q
    unfold ent
    split_ifs
    · exact h.xM_zero_row _
    · rfl
  have col : ∀ p, ent h.xM p 0 = 0 := fun p => by rw [h.ent_skew, row, neg_zero]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [mem_range] at hp hq
  rcases hij with rfl | rfl
  · rw [show p = 0 by omega, row, mul_zero]
  · rw [show q = 0 by omega, col, mul_zero]

/-- A nonzero entry of a boxed table of actual words is a pair with positive exponents inside
the box. -/
theorem chronTab_box_proper (h : Coequal F G N) (φ : PowerSeries HField) {M₀ t : ℕ} {w : ℤ}
    (hw : chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ t w ≠ 0) :
    -(t : ℤ) < w ∧ w < M₀ ∧ w + t ≤ N := by
  unfold chronTab zent boxTab at hw
  split_ifs at hw with c d
  · have a1 : ((M₀ : ℤ) - w).toNat ≠ 0 := fun e => hw (substXY_ent_axis h φ (Or.inl e))
    have a2 : (w + (t : ℤ)).toNat ≠ 0 := fun e => hw (substXY_ent_axis h φ (Or.inr e))
    omega
  · exact absurd rfl hw
  · exact absurd rfl hw

/-- The list of grade `t` has the period `p` on the pairs with positive exponents in the box. -/
def PeriodProper (U : ℤ → ℤ → HField) (t M₀ N p : ℕ) : Prop :=
  ∀ w w' : ℤ, -(t : ℤ) < w → w < M₀ → w + t ≤ N → -(t : ℤ) < w' → w' < M₀ → w' + t ≤ N →
    (p : ℤ) ∣ w - w' → U t w = U t w'

/-- **The grid on the whole box** from the grid on the sites `(0, p]`, which is what
`stopped_period` concludes. -/
theorem grid_box (h : Coequal F G N) (φ : PowerSeries HField) {M₀ t v p E : ℕ}
    (hp : 0 < p) (hEp : E ∣ p) (fit : p < M₀) (fitN : p + t ≤ N)
    (period : PeriodProper (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) t M₀ N p)
    (grid : ∀ s : ℕ, 1 ≤ s → s ≤ p →
      chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ t s ≠ 0 → E ∣ s ∧ E ∣ v)
    {w : ℤ} (hw : chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ t w ≠ 0) :
    (E : ℤ) ∣ w ∧ E ∣ v := by
  have pr := chronTab_box_proper h φ hw
  have p0 : (0 : ℤ) < p := by exact_mod_cast hp
  set s : ℕ := ((w - 1) % p).toNat + 1 with hs
  have m0 := Int.emod_nonneg (w - 1) p0.ne'
  have m1 := Int.emod_lt_of_pos (w - 1) p0
  have s1 : (s : ℤ) = (w - 1) % p + 1 := by omega
  have d : (p : ℤ) ∣ w - s := by
    have := Int.emod_add_mul_ediv (w - 1) p
    exact ⟨(w - 1) / p, by omega⟩
  have e := period w s pr.1 pr.2.1 pr.2.2 (by omega) (by omega) (by omega) d
  have g := grid s (by omega) (by omega) (e ▸ hw)
  refine ⟨?_, g.2⟩
  have h1 : (E : ℤ) ∣ w - s := (Int.natCast_dvd_natCast.2 hEp).trans d
  have h2 : (E : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.2 g.1
  simpa using dvd_add h1 h2

/-- **The skew mirror on the cycle.**  With `p ∣ M₀` the reflection `s ↦ M₀ - t - s` of the grade
`t = γ + E k` is `x ↦ g - x - k` on the gridded sites. -/
theorem mirror_of_period (h : Coequal F G N) (φ : PowerSeries HField) {M₀ γ E q g k : ℕ}
    [NeZero q] (hE : 0 < E) (hγ : γ = E * g) (pM : E * q ∣ M₀)
    (fit : γ + E * k + 2 * (E * q) < M₀) (hM : M₀ ≤ N)
    (period : PeriodProper (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) (γ + E * k) M₀ N
      (E * q)) (x : ZMod q) :
    chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + E * k : ℕ)
        (siteRep E ((g : ZMod q) - x - (k : ZMod q) - (g : ZMod q)))
      = -chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + E * k : ℕ)
        (siteRep E (x - (g : ZMod q))) := by
  set U := chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ with hU
  have refl : ∀ u i, U u i = -U u (M₀ - u - i) :=
    chronTab_reflect (boxTab_skew (substXY_skew φ h.ent_skew) N) M₀
  set s := siteRep E (x - (g : ZMod q)) with hs
  set s' := siteRep E ((g : ZMod q) - x - (k : ZMod q) - (g : ZMod q)) with hs'
  have r := siteRep_bounds (M := q) (q := E) hE (x - (g : ZMod q))
  have r' := siteRep_bounds (M := q) (q := E) hE ((g : ZMod q) - x - (k : ZMod q) - (g : ZMod q))
  rw [← hs] at r
  rw [← hs'] at r'
  have d : ((E * q : ℕ) : ℤ) ∣ s' - ((M₀ : ℤ) - (γ + E * k : ℕ) - s) := by
    obtain ⟨tx, htx⟩ := ZMod.intCast_surjective (x - (g : ZMod q))
    have c1 := siteRep_intCast (M := q) (q := E) tx
    have c2 := siteRep_intCast (M := q) (q := E) (-tx - g - k)
    have e : ((-tx - g - k : ℤ) : ZMod q) = (g : ZMod q) - x - (k : ZMod q) - (g : ZMod q) := by
      push_cast
      rw [htx]
      ring
    rw [htx, ← hs] at c1
    rw [e, ← hs'] at c2
    have c3 : ((E * q : ℕ) : ℤ) ∣ (M₀ : ℤ) := Int.natCast_dvd_natCast.2 pM
    have := dvd_add (dvd_add (dvd_neg.2 c2) (dvd_neg.2 c1)) (dvd_neg.2 c3)
    convert this using 1
    subst hγ
    push_cast
    ring
  rw [refl ((γ + E * k : ℕ) : ℤ) s]
  have key : U (γ + E * k : ℕ) s' = U (γ + E * k : ℕ) ((M₀ : ℤ) - (γ + E * k : ℕ) - s) := by
    refine period _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d
  rw [neg_neg]
  exact key

/-- **The inputs of the two inductions on actual words.**  `U`, `V` are the boxed tables of the
two headings with least totals `M₀` and `mY`.  The older partners get their steps from "the two
older sums", and the grid on the box follows from the grid on `(0, p]`. -/
theorem terminalInput_of_words {p : ℕ} [NeZero p] (h : Coequal F G N) {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0) {M₀ mY γ a r b c q g T R h' P P' P₀ R₂ R₃ smax tmax
      q' : ℕ} {T₂ T₃ : Set ℤ}
    (hM₀ : M₀ ≤ N) (hmY : mY ≤ M₀)
    (lowX : ∀ i j, i + j < M₀ → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent h.turn.xM) i j = 0)
    (step_pos : 0 < b) (residue : r < b) (age_grid : γ = b * g) (base : b ∣ M₀)
    (prior : h' = b * c) (prior_base : h' ∣ M₀) (divides : c ∣ q) (hp : p = b * q)
    (fit_base : 2 * p < M₀) (fit_span : γ + a + (r + T * b) + 3 * p ≤ N)
    (fit_window : 3 * p + γ + a + (r + T * b) ≤ R)
    (grid : ∀ v ≤ r + T * b, ∀ s : ℕ, 1 ≤ s → s ≤ p →
      chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + v : ℕ) s ≠ 0 → b ∣ s ∧ b ∣ v)
    (new_period : ∀ v ≤ r + T * b,
      PeriodProper (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) (γ + v) M₀ N p)
    (period : ∀ s ≤ r + T * b, PeriodOffPairs
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀ (a + s : ℕ)) (a + s : ℕ) p b R)
    (older_first : OlderGrid (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) γ h')
    (older_second : OlderGrid (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) a h')
    (second : SecondPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) γ a p h' P R₂ smax T₂)
    (first : FirstPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) γ a p q' h' P' P₀ R₃
      tmax 0 T₃)
    (hs : γ + a + (r + T * b) ≤ smax) (hR₂ : R + (γ + a + (r + T * b)) ≤ R₂)
    (ht : γ + a + (r + T * b) + (M₀ - mY) ≤ tmax)
    (hR₃ : R + (γ + a + (r + T * b) + (M₀ - mY)) ≤ R₃) :
    TerminalInput (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N 0 ((M₀ - mY : ℕ) : ℤ)
      γ a r b c q g T R h' := by
  have p0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have pair := h.chronPair (M₀ := M₀) (mX := M₀) (mY := mY) hφ hM₀ lowX lowY
  rw [sub_self, show (M₀ : ℤ) - mY = ((M₀ - mY : ℕ) : ℤ) by omega] at pair
  have neg : ∀ (M : ℕ → ℕ → HField) (u w : ℤ), w + u < 0 → chronTab M M₀ u w = 0 :=
    fun M u w hw => zent_neg_right M hw
  refine
    { pair := pair
      age_first := by omega
      age_second := by omega
      step_pos := step_pos
      residue := residue
      age_grid := age_grid
      base := base
      prior := prior
      prior_base := prior_base
      divides := divides
      fit_base := by rw [← hp]; omega
      fit_span := by rw [← hp]; omega
      fit_window := by rw [← hp]; omega
      grid := fun v hv w _ _ hne => ?_
      period := by rw [← hp]; exact period
      older_first := older_first
      older_second := older_second
      partner_second := fun n hn u u0 u1 => ?_
      partner_first := fun n hn v v0 v1 => ?_
      neg_first := neg _
      neg_second := neg _ }
  · exact grid_box h φ (t := γ + v) p0 (hp ▸ Nat.dvd_mul_right b q) (by omega) (by omega)
      (new_period v hv) (grid v hv) hne
  · have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
    obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (γ + a + (r + n * b) : ℕ) - u by omega)
    rw [es, ← hp]
    exact second.periodReg (by omega) (by omega)
  · have hnb : n * b ≤ T * b := Nat.mul_le_mul_right _ hn
    obtain ⟨t, et⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (γ + a + (r + n * b) : ℕ) - v by omega)
    rw [et, ← hp]
    exact first.periodReg (by omega) (by omega)

end SkewExistenceAyb
