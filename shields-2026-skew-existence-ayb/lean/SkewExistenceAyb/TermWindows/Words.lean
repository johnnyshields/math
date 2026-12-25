/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.Band
import SkewExistenceAyb.FirstGrid.PostRows
import SkewExistenceAyb.Periods.FirstFull

/-!
# The band below the projected end, from two words

The post rows of `subsec:projected-grid` by the first and last powers of `subsec:first-grid`, and
the hypotheses of `eq:projected-band` for the changed differences of two coequal words.

* `postRows_of_rows` : the post rows from the rows below the lag and the post powers;
* `postRows_words` : the same for two coequal words;
* `band_words` : the bundle `Band` for two coequal words;
* `projected_band_words` : `eq:projected-band`, from the gridded positions.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.FirstGrid

section Rows

variable {K : Type*} [Field K] {Y : ℕ → ℕ → K} {n e d t : ℕ}

/-- **The post rows.**  If the rows below the lag `t` vanish, the grades through `e` are zero and
every range of zero grades `1, …, l` with `e ≤ l < d` clears the rows `t + 1, …, t + l`, then the
regular positions below `d - e` vanish at every cost. -/
theorem postRows_of_rows (skew : ∀ i j, Y i j = -Y j i) (dt : d ∣ t) (t0 : 0 < t)
    (ed : e < d) (below : ∀ x < t, ∀ q, Y x q = 0)
    (grades : ∀ g I J, 0 < g → g ≤ e → I + J = n + g → Y I J = 0)
    (powers : ∀ l, e ≤ l → l < d → (∀ g I J, 0 < g → g ≤ l → I + J = n + g → Y I J = 0) →
      ∀ j, 0 < j → j ≤ l → ∀ q ≤ n + e, Y (t + j) q = 0) :
    PostRows Y n e d t := by
  intro s se ih i off off' low
  have td : d ≤ t := Nat.le_of_dvd t0 dt
  unfold tabC zent
  split_ifs with c
  swap
  · rfl
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le c.2
  rw [hx, Int.toNat_natCast, skew, neg_eq_zero]
  have xt : x ≠ t := fun h => off' <| by
    rw [hx, h]
    exact Int.natCast_dvd_natCast.2 dt
  rcases lt_or_gt_of_ne xt with h | h
  · exact below x h _
  set l := max e (min (s - 1) (d - 1)) with hl
  have zero : ∀ g I J, 0 < g → g ≤ l → I + J = n + g → Y I J = 0 := by
    intro g I J g0 gl sum
    by_cases ge : g ≤ e
    · exact grades g I J g0 ge sum
    have gs : g < s := by omega
    have gd : g < d := by omega
    have gt : g ≤ t := by omega
    by_contra ne
    have h1 : tabC Y n g ((n : ℤ) - I) ≠ 0 := by
      unfold tabC zent
      rw [ite_eq_left (by omega), show ((n : ℤ) - (n - I)).toNat = I by omega,
        show ((n : ℤ) - I + g).toNat = J by omega]
      exact ne
    obtain ⟨a, b⟩ := (ih g gs).1 gt _ h1
    have h2 := b.sub a
    rw [add_sub_cancel_left] at h2
    have := Nat.le_of_dvd g0 (Int.natCast_dvd_natCast.1 h2)
    omega
  have := powers l (le_max_left _ _) (by omega) zero (x - t) (by omega) (by omega)
    ((n : ℤ) - i).toNat (by omega)
  rwa [show t + (x - t) = x by omega] at this

end Rows

variable {F G : Diagram} {n e : ℕ} {φ : PowerSeries HField}

/-- **The post rows of two words** (`subsec:first-grid`, "The first and last powers"), for the
comparison `Y' = substXY φ (ent h.turn.xM)` of lag `t` and lowest total `n`, whose leading
diagonal is on `d` and whose grades through `e` vanish. -/
theorem postRows_words (h : Coequal F G (n + e)) {d t : ℕ}
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : PowerSeries.constantCoeff φ = 0) (linear : PowerSeries.coeff 1 φ = 1)
    (dt : d ∣ t) (t0 : 0 < t) (tn : t ≤ n) (ed : e < d)
    (lowest : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    (leading : ∀ i j, i + j = n → substXY φ (ent h.turn.xM) i j ≠ 0 → d ∣ i)
    (grades : ∀ g i j, 0 < g → g ≤ e → i + j = n + g → substXY φ (ent h.turn.xM) i j = 0)
    (pivot : substXY φ (ent h.turn.xM) t (n - t) ≠ 0) :
    PostRows (substXY φ (ent h.turn.xM)) n e d t := by
  have td : d ≤ t := Nat.le_of_dvd t0 dt
  have step : ∀ l, e ≤ l → l < d →
      (∀ g i j, 0 < g → g ≤ l → i + j = n + g → substXY φ (ent h.turn.xM) i j = 0) →
      ShortStep h.turn φ t e d l := fun l el ld zero =>
    { lag_low := lag_low
      lag_ne := lag_ne
      constant := constant
      linear := linear
      e_le := el
      l_lt := ld
      b_le := td
      b_dvd := dt
      room := by omega
      below_lowest := fun i j c => lowest i j (by omega)
      leading := fun i j c => leading i j (by omega)
      grades := fun g i j g0 gl c => zero g i j g0 gl (by omega)
      pivot := by rwa [show n + e - (t + e) = n - t by omega] }
  refine postRows_of_rows (substXY_skew φ h.turn.ent_skew) dt t0 ed (fun x xt q => ?_) grades
    fun l el ld zero j j0 jl q qN => ((step l el ld zero).rows.2 j j0 jl).2 q qN
  exact (step e le_rfl ed grades).below xt q

/-- **The setting of `subsec:projected-grid` for two words.**  The older comparison is
`X' = substXY φ (ent h.xM)`.  Oddness of the pulse follows from skewness, its blank and its actual
values. -/
theorem band_words (h : Coequal F G (n + e)) {H δ d t : ℕ} {f : ZMod d → HField}
    (constant : PowerSeries.constantCoeff φ = 0)
    (lowX : ∀ i j, i + j < n - H → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    (δH : δ ≤ H) (dn : d ∣ n) (dt : d ∣ t) (n0 : 0 < n) (width : 2 * e + δ + 3 ≤ d)
    (blank : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ δ + e → f x = 0)
    (least : ∀ i : ℤ, (∀ x, f x = f (x - i)) → (d : ℤ) ∣ i)
    (actual : ∀ j : ℤ, 0 ≤ j → j ≤ n → ¬(d : ℤ) ∣ j →
      tabX (substXY φ (ent h.xM)) n δ 0 j = f j)
    (old : ∀ a b, substXY φ (ent h.xM) a b ≠ 0 → a + b < n - δ → d ∣ a ∧ d ∣ b) :
    Band (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) n e H δ d t f := by
  have : NeZero d := ⟨by omega⟩
  have dn' : d ≤ n := Nat.le_of_dvd n0 dn
  have nd : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).2 dn
  refine
    { X_skew := substXY_skew φ h.ent_skew
      Y_skew := substXY_skew φ h.turn.ent_skew
      X_low := lowX
      Y_low := lowY
      pol := fun α hα β hβ γ hγ => polarized_subst constant (ent h.xM) (ent h.turn.xM)
        (fun a ha b hb c hc => h.polarized ha hb hc) hα hβ hγ
      δ_le := δH
      d_n := dn
      d_t := dt
      width := width
      odd := fun x => ?_
      blank := blank
      least := least
      actual := actual
      old := old }
  -- oddness of the pulse
  obtain ⟨j, jd, rfl⟩ : ∃ j : ℕ, j < d ∧ (j : ZMod d) = x :=
    ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  have val : ∀ z : ℤ, -(e : ℤ) ≤ z → z ≤ δ + e → ∀ y : ZMod d, y = (z : ZMod d) → f y = 0 :=
    fun z a b y hy => hy ▸ blank z a b
  by_cases low : j ≤ δ + e
  · rw [val j (by omega) (by omega) j (by rw [Int.cast_natCast]), neg_zero]
    exact val ((δ : ℤ) - j) (by omega) (by omega) _ (by push_cast; ring)
  by_cases high : d ≤ j + e
  · rw [val ((j : ℤ) - d) (by omega) (by omega) j
      (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero]),
      neg_zero]
    exact val ((δ : ℤ) - j + d) (by omega) (by omega) _ (by
      rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_self, add_zero])
  set k : ℤ := (n : ℤ) + δ - j with hk
  have ck : (k : ZMod d) = δ - (j : ZMod d) := by
    rw [hk]
    push_cast
    rw [nd, zero_add]
  have offj : ¬(d : ℤ) ∣ (j : ℤ) := fun c => by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 c)
    omega
  have offk : ¬(d : ℤ) ∣ k := fun c => by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd k d).2 c
    rw [ck, sub_eq_zero] at h1
    have h2 := (ZMod.natCast_eq_natCast_iff' δ j d).1 h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt jd] at h2
    omega
  have mirror : tabX (substXY φ (ent h.xM)) n δ 0 k
      = -tabX (substXY φ (ent h.xM)) n δ 0 (j : ℤ) := by
    unfold tabX
    rw [zent_skew (substXY_skew φ h.ent_skew)]
    congr 2 <;> omega
  rw [actual k (by omega) (by omega) offk, actual j (by omega) (by omega) offj, ck,
    Int.cast_natCast] at mirror
  exact mirror

/-- **`eq:projected-band` for two words**, from the gridded positions.  The post rows are derived;
`GriddedVanishing` is assumed. -/
theorem projected_band_words (h : Coequal F G (n + e)) {H δ d t : ℕ} {f : ZMod d → HField}
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : PowerSeries.constantCoeff φ = 0) (linear : PowerSeries.coeff 1 φ = 1)
    (δH : δ ≤ H) (dn : d ∣ n) (dt : d ∣ t) (t0 : 0 < t) (tn : t ≤ n)
    (width : 2 * e + δ + 3 ≤ d)
    (lowX : ∀ i j, i + j < n - H → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < n → substXY φ (ent h.turn.xM) i j = 0)
    (leading : ∀ i j, i + j = n → substXY φ (ent h.turn.xM) i j ≠ 0 → d ∣ i)
    (grades : ∀ g i j, 0 < g → g ≤ e → i + j = n + g → substXY φ (ent h.turn.xM) i j = 0)
    (pivot : substXY φ (ent h.turn.xM) t (n - t) ≠ 0)
    (blank : ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ δ + e → f x = 0)
    (least : ∀ i : ℤ, (∀ x, f x = f (x - i)) → (d : ℤ) ∣ i)
    (actual : ∀ j : ℤ, 0 ≤ j → j ≤ n → ¬(d : ℤ) ∣ j →
      tabX (substXY φ (ent h.xM)) n δ 0 j = f j)
    (old : ∀ a b, substXY φ (ent h.xM) a b ≠ 0 → a + b < n - δ → d ∣ a ∧ d ∣ b)
    (gridded : GriddedVanishing (substXY φ (ent h.turn.xM)) n e d t) :
    (∀ s ≤ t, ∀ I J : ℕ, I + J = n + s → substXY φ (ent h.turn.xM) I J ≠ 0 → d ∣ I ∧ d ∣ J) ∧
      (∀ j, 0 < j → j ≤ e → ∀ I J : ℕ, I + J = n + t + j →
        substXY φ (ent h.turn.xM) I J ≠ 0 → I = t ∨ J = t) :=
  (band_words h constant lowX lowY δH dn dt (by omega) width blank least actual
      old).projected_band
    (postRows_words h lag_low lag_ne constant linear dt t0 tn (by omega) lowY leading grades
      pivot) gridded

end SkewExistenceAyb.TermWindows
