/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseClock
import SkewExistenceAyb.Top.Bridge
import SkewExistenceAyb.ReverseEnd.Post

/-!
# The induction through the reverse horizon

Formalizes, from `shields-2026-skew-existence-ayb.tex`, `subsec:reverse-clock`, the induction on
the grade: the rows below the lag and the rows `v + s` cleared by the post agreement of the
earlier grades give the next grade.  The lists of the opposite reading are read on a coequal pair
with first diagonal `v`, so the hypotheses `early` and `lag0` of `ReverseData`, with its support,
skewness and leading grid, are proved.
-/

namespace SkewExistenceAyb.ReverseEnd

open SkewGluing SkewRestorationClock.Words Finset SkewExistenceAyb.Top
open SkewExistenceAyb.AfterChange
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-- The substituted matrix of a coequal pair is skew. -/
theorem subst_skew (h : Coequal F G N) (φ : PowerSeries HField) (p q : ℕ) :
    substXY φ (ent h.xM) p q = -substXY φ (ent h.xM) q p := by
  unfold substXY
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [h.ent_skew a b]
  ring

/-- The inputs of `subsec:reverse-clock` which the induction does not supply.  `W` is
`xList h φ`, the list `W^r_i = Y'_{N-i,i+r}` of the opposite reading, whose first diagonal is at
`v`.  `identity`, `period` and `test` are as in `ReverseData`. -/
structure ReverseInputs (h : Coequal F G N) (v : ℕ) (φ : PowerSeries HField) (δ d P H : ℤ)
    (R : ℕ) (Z : ℕ → ℤ → HField) (f : ℤ → HField) : Prop where
  active : ActiveFirst h v
  zero : PowerSeries.constantCoeff φ = 0
  one : coeff 1 φ = 1
  horizon : R < v
  d_pos : 0 < d
  P_pos : 0 < P
  d_dvd_P : d ∣ P
  d_dvd_N : d ∣ (N : ℤ)
  d_dvd_H : d ∣ H
  d_dvd_v : d ∣ (v : ℤ)
  grid : ∀ i ≤ N, h.diagK i ≠ 0 → d ∣ (i : ℤ)
  δ_nonneg : 0 ≤ δ
  δ_lt : δ < d
  skewZ : ∀ (u : ℕ) a, Z u a + Z u (N + δ - u - a) = 0
  f_periodic : ∀ a b : ℤ, d ∣ a - b → f a = f b
  f_odd : ∀ a, f (δ - a) = -f a
  f_blank : ∀ a, 0 ≤ a → a ≤ δ → f a = 0
  f_least : ∀ s : ℤ, (∀ a, f (a + s) = f a) → d ∣ s
  z0 : ∀ a, (¬d ∣ a ∨ 0 < δ) → Z 0 a = f a
  identity : ∀ r : ℕ, 0 < r → r ≤ R → ∀ i j k : ℤ, i + j + k = N + δ - r →
    0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N →
    ¬Excluded P H i → ¬Excluded P H j → ¬Excluded P H k →
    ∑ s ∈ range (r + 1), (xList h φ s i * (Z (r - s) j + Z (r - s) k)
      + xList h φ s j * (Z (r - s) i + Z (r - s) k)
      + xList h φ s k * (Z (r - s) i + Z (r - s) j)) = 0
  period : ∀ r : ℕ, 0 < r → r ≤ R → ∀ a, 0 ≤ a → a + P ≤ N - r →
    (P ∣ H + r → ¬P ∣ a - H) → xList h φ r (a + P) = xList h φ r a
  test : ∃ i0, 0 ≤ i0 ∧ d ∣ i0 ∧ ¬P ∣ i0 - H ∧
    (i0 + 2 * P + 2 * R ≤ N ∨ 2 * P + 2 * R ≤ N ∧ 2 * i0 + P + R ≤ N + 1) ∧
    xList h φ 0 (i0 + P) ≠ 0 ∧
    (xList h φ 0 i0 = xList h φ 0 (i0 + P) ∨ (i0 = 0 ∧ xList h φ 0 0 = 0))

namespace ReverseInputs

variable {h : Coequal F G N} {v : ℕ} {φ : PowerSeries HField} {δ d P H : ℤ} {R : ℕ}
  {Z : ℕ → ℤ → HField} {f : ℤ → HField}

/-- The list is zero off its range. -/
theorem list_supp (s : ℕ) (i : ℤ) (hne : xList h φ s i ≠ 0) : 0 ≤ i ∧ i ≤ (N : ℤ) - s := by
  unfold xList at hne
  split_ifs at hne with c
  · omega
  · exact absurd rfl hne

/-- The reflection of the list. -/
theorem list_skew (s : ℕ) (i : ℤ) : xList h φ s i + xList h φ s (N - s - i) = 0 := by
  unfold xList
  by_cases c : 0 ≤ i ∧ i ≤ N ∧ i + s ≤ N
  · rw [ite_eq_left c, ite_eq_left (by omega),
      show ((N : ℤ) - (N - s - i)).toNat = (i + s).toNat by omega,
      show ((N : ℤ) - s - i + s).toNat = ((N : ℤ) - i).toNat by omega,
      subst_skew h φ (i + s).toNat, add_neg_cancel]
  · rw [ite_eq_right c, ite_eq_right (by omega), add_zero]

/-- The leading grade lies on the grid of the diagonal. -/
theorem list_grid (I : ReverseInputs h v φ δ d P H R Z f) (i : ℤ) (hne : xList h φ 0 i ≠ 0) :
    d ∣ i := by
  have hs := list_supp 0 i hne
  unfold xList at hne
  rw [ite_eq_left (by omega), Nat.cast_zero, add_zero] at hne
  rw [substXY_diag I.zero I.one (M := ent h.xM) (m := N)
    (fun a b hab => (Coequal.Lower.vanishesBelow I.active.lower) a b (by omega) (by omega) hab)
    (by omega)] at hne
  have e : h.diagK ((N : ℤ) - i).toNat = ent h.xM ((N : ℤ) - i).toNat i.toNat := by
    unfold Coequal.diagK
    rw [show N - ((N : ℤ) - i).toNat = i.toNat by omega]
  have := I.grid ((N : ℤ) - i).toNat (by omega) (e ▸ hne)
  rw [show ((((N : ℤ) - i).toNat : ℕ) : ℤ) = N - i by omega] at this
  have h2 := I.d_dvd_N.sub this
  rwa [sub_sub_cancel] at h2

/-- The bundle of `subsec:reverse-clock` at a horizon, once the two row statements are known. -/
theorem data_of (I : ReverseInputs h v φ δ d P H R Z f) {r : ℕ} (hr : r ≤ R)
    (early : ∀ t : ℕ, 0 < t → t ≤ r → ∀ i, i < d → ¬d ∣ i → ¬d ∣ i + t → xList h φ t i = 0)
    (lag0 : ∀ t : ℕ, 0 < t → t ≤ r → xList h φ t 0 = 0) :
    ReverseData (N : ℤ) δ d P H r (xList h φ) Z f where
  d_pos := I.d_pos
  P_pos := I.P_pos
  d_dvd_P := I.d_dvd_P
  d_dvd_N := I.d_dvd_N
  d_dvd_H := I.d_dvd_H
  δ_nonneg := I.δ_nonneg
  δ_lt := I.δ_lt
  supp := list_supp
  skewW := list_skew
  skewZ := I.skewZ
  grid0 := I.list_grid
  f_periodic := I.f_periodic
  f_odd := I.f_odd
  f_blank := I.f_blank
  f_least := I.f_least
  z0 := I.z0
  identity := fun t h0 ht => I.identity t h0 (ht.trans hr)
  early := early
  lag0 := lag0
  period := fun t h0 ht => I.period t h0 (ht.trans hr)
  test := by
    obtain ⟨i0, h1, h2, h3, h4, h5, h6⟩ := I.test
    exact ⟨i0, h1, h2, h3, by omega, h5, h6⟩

/-- Vanishing whole layers through `c < d` give the post agreement and the whole rows. -/
theorem post_of_layers (I : ReverseInputs h v φ δ d P H R Z f) {c : ℕ} (hc : (c : ℤ) < d)
    (hz : ∀ t : ℕ, 0 < t → t ≤ c → ∀ i, xList h φ t i = 0) :
    PostAgreement h v c φ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by have := I.d_pos; omega⟩
  refine post_agreement I.active (d := n) ?_ (fun i hi hk => ?_) (by omega) I.zero I.one
    fun a ha b hb hN hab => ?_
  · exact Int.natCast_dvd_natCast.1 (hn ▸ I.d_dvd_v)
  · exact Int.natCast_dvd_natCast.1 (hn ▸ I.grid i hi hk)
  · have e := hz (a + b - N) (by omega) (by omega) ((N : ℤ) - a)
    rwa [xList, ite_eq_left (by omega), show ((N : ℤ) - (N - a)).toNat = a by omega,
      show ((N : ℤ) - a + ((a + b - N : ℕ) : ℤ)).toNat = b by omega] at e

/-- **The induction of `subsec:reverse-clock` is closed**: the rows below the lag and the rows
already cleared hold at every grade through the horizon. -/
theorem data (I : ReverseInputs h v φ δ d P H R Z f) :
    ReverseData (N : ℤ) δ d P H R (xList h φ) Z f := by
  have hd := I.d_pos
  have hdv : d ≤ (v : ℤ) := by
    refine Int.le_of_dvd ?_ I.d_dvd_v
    exact_mod_cast I.active.pos
  suffices H' : ∀ r ≤ R, ReverseData (N : ℤ) δ d P H r (xList h φ) Z f from H' R le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    exact I.data_of (Nat.zero_le _) (fun t h0 ht => absurd ht (by omega))
      (fun t h0 ht => absurd ht (by omega))
  | succ r ih =>
    intro hr
    have D := ih (by omega)
    have hrv : r + 1 < v := lt_of_le_of_lt hr I.horizon
    refine I.data_of hr (fun t h0 ht i hid hi hit => ?_) (fun t h0 ht => ?_)
    · rcases Nat.lt_or_ge t (r + 1) with htr | htr
      · exact D.early t h0 (by omega) i hid hi hit
      have htr' : t = r + 1 := by omega
      by_contra hne
      have hs := list_supp t i hne
      have hsk := list_skew (h := h) (φ := φ) t i
      refine hne ?_
      have key : xList h φ t (N - t - i) = 0 := by
        rw [xList, ite_eq_left (by omega),
          show ((N : ℤ) - (N - t - i)).toNat = (i + t).toNat by omega]
        rcases lt_trichotomy (i + t) v with hlt | heq | hgt
        · exact low_row_subst I.active φ (by omega) _
        · exact absurd (heq ▸ I.d_dvd_v) hit
        · obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℤ) = i + t - v := ⟨(i + t - v).toNat, by omega⟩
          have P := I.post_of_layers (c := s) (by omega) fun u hu0 hus j => by
            by_contra hu
            have := Int.le_of_dvd (by omega)
              (D.support u hu0 (by omega) j hu).2
            have z := D.layer_zero_of_lt hu0 (by omega) (by omega) j
            exact hu z
          rw [show (i + (t : ℤ)).toNat = v + s by omega]
          exact P.row_subst s (by omega) le_rfl _
      rwa [key, add_zero] at hsk
    · rcases Nat.lt_or_ge t (r + 1) with htr | htr
      · exact D.lag0 t h0 (by omega)
      have hsk := list_skew (h := h) (φ := φ) t 0
      have key : xList h φ t (N - t - 0) = 0 := by
        by_cases c : (t : ℤ) ≤ N
        · rw [xList, ite_eq_left (by omega), show ((N : ℤ) - (N - t - 0)).toNat = t by omega]
          exact low_row_subst I.active φ (by omega) _
        · rw [xList, ite_eq_right (by omega)]
      rwa [key, add_zero] at hsk

/-- **The support through the reverse horizon** (`subsec:reverse-clock`). -/
theorem support (I : ReverseInputs h v φ δ d P H R Z f) : ReverseSupport d R (xList h φ) :=
  I.data.support

/-- At the grades `0 < r < d` within the horizon the whole layer vanishes. -/
theorem layer_zero (I : ReverseInputs h v φ δ d P H R Z f) {r : ℕ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hrd : (r : ℤ) < d) (i : ℤ) : xList h φ r i = 0 :=
  I.data.layer_zero_of_lt hr0 hrR hrd i

/-- **The induction input supplied by `subsec:reverse-clock`**: through every cost `c ≤ R` below
`d` the substitution is trivial, the post inputs agree on both headers and the whole rows `v + s`
vanish. -/
theorem post_agreement (I : ReverseInputs h v φ δ d P H R Z f) {c : ℕ} (hcR : c ≤ R)
    (hcd : (c : ℤ) < d) : PostAgreement h v c φ :=
  I.post_of_layers hcd fun t h0 ht i => I.layer_zero h0 (by omega) (by omega) i

end ReverseInputs

end SkewExistenceAyb.ReverseEnd
