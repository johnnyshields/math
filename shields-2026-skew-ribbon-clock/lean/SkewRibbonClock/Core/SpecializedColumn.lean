/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.RepetitionConds

/-!
# Leading coefficients of specialized derivative columns

The observation after `prop:repetition` in `sec:repetition`.  At a prefix of weight `s`,
differentiate in the next coordinate `a` **before** setting the coordinates outside the
prefix to zero.  The first nonzero coefficient is the prefix monomial, at `s + a`.

The derivative and the change on adjoining `a` satisfy the same recurrence up to that
weight.  The latter controls all lower coefficients for the next step, even those involving
repeated variables.  Only the local sign tests are needed, not `Consistent`.
-/

namespace SkewRibbonClock

open Finset MvPolynomial

noncomputable section

/-- Retain exactly the coordinates in `P`, leaving their values indeterminate. -/
def keepVars (P : Finset ℕ) : VRing →ₐ[ℤ] VRing :=
  aeval fun j => if j ∈ P then X j else 0

@[simp] theorem keepVars_X (P : Finset ℕ) (j : ℕ) :
    keepVars P (X j) = if j ∈ P then X j else 0 := by
  simp [keepVars]

/-- Coefficients of `1 + X`, so that a one-letter word uses the same rule as a longer one. -/
def zpWithHead (F H : Finset ℕ) (k : ℕ) : VRing := if k = 0 then 1 else zp F H k

variable {F H P : Finset ℕ} {s a : ℕ}

private theorem zp_sum {k : ℕ} (hk : 0 < k) :
    zp F H k = ∑ j ∈ Ioc 0 k,
      if sgn F j ≠ sgn H k then X j * zpWithHead F H (k - j) else 0 := by
  have hi : Ioc 0 k = insert k (Ioo 0 k) := by
    ext j; simp only [mem_Ioc, mem_insert, mem_Ioo]; omega
  rw [zp_rec F H hk, hi, sum_insert (by simp), Nat.sub_self,
    show zpWithHead F H 0 = 1 by simp [zpWithHead], mul_one]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_Ioo.mp hj
  simp [zpWithHead, show k - j ≠ 0 by omega]

/-- The derivative column and the change of restriction through the first affected degree. -/
structure ColumnStart (F H P : Finset ℕ) (s a : ℕ) : Prop where
  deriv : ∀ k ≤ s + a, keepVars P (pderiv a (zp F H k)) =
    if k = s + a then ∏ j ∈ P, X j else 0
  change : ∀ k ≤ s + a, keepVars (insert a P) (zp F H k) - keepVars P (zp F H k) =
    if k = s + a then X a * ∏ j ∈ P, X j else 0

/-- Least exponent, expressed coefficientwise as for `expSet`, but over the polynomial ring. -/
theorem ColumnStart.order (h : ColumnStart F H P s a) :
    (∀ k < s + a, keepVars P (pderiv a (zp F H k)) = 0) ∧
      keepVars P (pderiv a (zp F H (s + a))) ≠ 0 := by
  refine ⟨fun k hk => by rw [h.deriv k hk.le, ite_eq_right hk.ne], ?_⟩
  rw [h.deriv _ le_rfl, ite_eq_left rfl]
  exact prod_ne_zero_iff.mpr fun j _ => X_ne_zero j

/-- Until the first nonzero term, only the new letter can contribute to either operation. -/
private theorem first_term (D : VRing →+ VRing) (c : VRing) (h1 : D 1 = 0)
    (hX : ∀ (j : ℕ) (w : VRing), D w = 0 →
      D (X j * w) = if j = a then c * keepVars P w else 0)
    (ha : 0 < a) (hnext : sgn F a ≠ sgn H (s + a))
    (hblock : ∀ t < s, keepVars P (zpWithHead F H t) ≠ 0 → sgn F a = sgn H (t + a))
    (htop : keepVars P (zpWithHead F H s) = ∏ j ∈ P, X j) :
    ∀ k ≤ s + a, D (zp F H k) = if k = s + a then c * ∏ j ∈ P, X j else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain rfl | hk0 := Nat.eq_zero_or_pos k
    · simp [zp_zero, show 0 ≠ s + a by omega]
    have hprev (j : ℕ) (hj : j ∈ Ioc 0 k) : D (zpWithHead F H (k - j)) = 0 := by
      have := mem_Ioc.mp hj
      unfold zpWithHead
      split
      · exact h1
      · rw [ih (k - j) (by omega) (by omega), ite_eq_right (by omega)]
    rw [zp_sum hk0, map_sum]
    have hoff (j : ℕ) (hj : j ∈ Ioc 0 k) (hne : j ≠ a) :
        D (if sgn F j ≠ sgn H k then X j * zpWithHead F H (k - j) else 0) = 0 := by
      split
      · rw [hX _ _ (hprev j hj), ite_eq_right hne]
      · exact map_zero D
    by_cases hle : a ≤ k
    · have ham : a ∈ Ioc 0 k := mem_Ioc.mpr ⟨ha, hle⟩
      rw [sum_eq_single_of_mem a ham hoff]
      by_cases he : k = s + a
      · subst k
        rw [ite_eq_left hnext, hX _ _ (hprev a ham), ite_eq_left rfl, ite_eq_left rfl,
          Nat.add_sub_cancel, htop]
      rw [ite_eq_right he]
      split
      · rename_i hne
        have hz : keepVars P (zpWithHead F H (k - a)) = 0 := by
          by_contra hn
          exact hne (by simpa [Nat.sub_add_cancel hle] using hblock (k - a) (by omega) hn)
        rw [hX _ _ (hprev a ham), ite_eq_left rfl, hz, mul_zero]
      · exact map_zero D
    · rw [ite_eq_right (show k ≠ s + a by omega)]
      exact sum_eq_zero fun j hj => hoff j hj (by have := mem_Ioc.mp hj; omega)

/-- Prefix extension for arbitrary sign words.  The gate for `a` is closed at every earlier
weight visible after restriction, and opens at `s` on the prefix monomial. -/
theorem columnStart_of_gate (ha : 0 < a) (hnew : a ∉ P) (hnext : sgn F a ≠ sgn H (s + a))
    (hblock : ∀ t < s, keepVars P (zpWithHead F H t) ≠ 0 → sgn F a = sgn H (t + a))
    (htop : keepVars P (zpWithHead F H s) = ∏ j ∈ P, X j) : ColumnStart F H P s a := by
  let π := (keepVars P).toRingHom.toAddMonoidHom
  let π' := (keepVars (insert a P)).toRingHom.toAddMonoidHom
  constructor
  · let D := π.comp (pderiv (R := ℤ) a).toLinearMap.toAddMonoidHom
    have hX (j : ℕ) (w : VRing) (hw : D w = 0) :
        D (X j * w) = if j = a then 1 * keepVars P w else 0 := by
      change keepVars P (pderiv a w) = 0 at hw
      change keepVars P (pderiv a (X j * w)) = _
      rw [Derivation.leibniz]
      by_cases he : j = a
      · subst j; simp [hw]
      · simp [hw, he, pderiv_X_of_ne he]
    have h := first_term D 1 (by simp [D, π]) hX ha hnext hblock htop
    simp only [one_mul] at h
    exact h
  · refine first_term (π' - π) (X a) (by simp [π, π']) ?_ ha hnext hblock htop
    intro j w hw
    change keepVars (insert a P) w - keepVars P w = 0 at hw
    change keepVars (insert a P) (X j * w) - keepVars P (X j * w) = _
    rw [map_mul, map_mul, sub_eq_zero.mp hw, keepVars_X, keepVars_X]
    by_cases he : j = a
    · subst j; simp [hnew]
    · simp [he]

/-- A restriction to letters divisible by `M` has no other weights. -/
private theorem keep_dvd {M : ℕ} (hp : ∀ j ∈ P, M ∣ j) (F H : Finset ℕ) :
    ∀ k, ¬ M ∣ k → keepVars P (zpWithHead F H k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hnd
    have hk : k ≠ 0 := fun h => hnd (h ▸ dvd_zero M)
    rw [zpWithHead, ite_eq_right hk, zp_sum (Nat.pos_of_ne_zero hk), map_sum]
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ioc.mp hj
    split
    · rw [map_mul, keepVars_X]
      by_cases hjP : j ∈ P
      · have hn : ¬ M ∣ k - j := fun hd =>
          hnd (by simpa [Nat.sub_add_cancel this.2] using hd.add (hp j hjP))
        rw [ih (k - j) (by omega) hn, mul_zero]
      · rw [ite_eq_right hjP, zero_mul]
    · exact map_zero _

/-- The previous alphabet is on the `M`-grid and `a` is not.  Below the new weight its
restriction still suffices, and at the new weight the old alphabet contributes nothing. -/
private theorem advance {M : ℕ} (h : ColumnStart F H P s a) (ha : 0 < a)
    (hp : ∀ j ∈ P, M ∣ j) (hs : M ∣ s) (hna : ¬ M ∣ a) :
    keepVars (insert a P) (zpWithHead F H (s + a)) = ∏ j ∈ insert a P, X j ∧
    ∀ t < s + a, keepVars (insert a P) (zpWithHead F H t) ≠ 0 → M ∣ t := by
  have he (k : ℕ) (hk : k ≤ s + a) :
      keepVars (insert a P) (zpWithHead F H k) - keepVars P (zpWithHead F H k) =
        if k = s + a then X a * ∏ j ∈ P, X j else 0 := by
    by_cases hk0 : k = 0
    · subst k; simp [zpWithHead, show 0 ≠ s + a by omega]
    · simpa only [zpWithHead, ite_eq_right hk0] using h.change k hk
  constructor
  · have hn : ¬ M ∣ s + a := fun hd => hna ((Nat.dvd_add_right hs).mp hd)
    have e := he (s + a) le_rfl
    rw [keep_dvd hp F H _ hn, sub_zero, ite_eq_left rfl] at e
    rw [prod_insert (show a ∉ P from fun hmem => hna (hp _ hmem))]
    exact e
  · intro t ht hne
    by_contra hn
    have e := he t ht.le
    rw [keep_dvd hp F H _ hn, sub_zero, ite_eq_right ht.ne] at e
    exact hne e

/-- The coefficient formulas at every split of a list, starting with a retained set `P`
whose weight is `s`. -/
def PrefixColumns (F H P : Finset ℕ) (s : ℕ) (L : List ℕ) : Prop :=
  ∀ (Q : List ℕ) (a : ℕ) (R : List ℕ), L = Q ++ a :: R →
    ColumnStart F H (P ∪ Q.toFinset) (s + Q.sum) a

private theorem prefix_cons {L : List ℕ} (h : ColumnStart F H P s a)
    (ht : PrefixColumns F H (insert a P) (s + a) L) : PrefixColumns F H P s (a :: L) := by
  intro Q b R he
  cases Q with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    simpa using h
  | cons x Q =>
    obtain ⟨rfl, e⟩ := List.cons.inj he
    simpa [List.toFinset_cons, union_insert, add_assoc] using ht Q b R e

variable {N p ℓ m : ℕ} {B0 : ZMod p → ℤ} {T : ℕ → ℕ}

private theorem descent_columns (hp : Profile N F H p ℓ B0) (ch : Chain N F p ℓ T m)
    {u : ℕ} (hu : 0 < u) (hnu : ¬ ℓ ∣ u) {j : ℕ} {L : List ℕ} (hv : Valid F T j s L)
    (hj : j ≤ m + 1) (hs : T j ∣ s) (hP : ∀ b ∈ P, T j ∣ b)
    (hfit : s + L.sum + u < N) (hne : sgn F u ≠ sgn F (s + L.sum + u))
    (htop : keepVars P (zpWithHead F H s) = ∏ b ∈ P, X b)
    (hblock : ∀ t < s, keepVars P (zpWithHead F H t) ≠ 0 →
      ∀ z ∈ L ++ [u], sgn F z = sgn H (t + z)) : PrefixColumns F H P s (L ++ [u]) := by
  induction hv generalizing P with
  | nil j s =>
    simp only [List.sum_nil, add_zero] at hfit hne
    have hd := (ch.ell_dvd hj).trans hs
    have hn : ¬ p ∣ s + u := fun h => hnu ((Nat.dvd_add_right hd).mp (hp.ell_dvd.trans h))
    rw [hp.agree _ (by omega) hfit hn] at hne
    have hnew : u ∉ P := fun h => hnu ((ch.ell_dvd hj).trans (hP _ h))
    refine prefix_cons (columnStart_of_gate hu hnew hne (fun t ht nz =>
      hblock t ht nz u (by simp)) htop) ?_
    intro Q a R e
    simp at e
  | cons j s x L hx hxT hnx hmx hv ih =>
    simp only [List.sum_cons, ← add_assoc] at hfit hne
    have hn : ¬ p ∣ s + x := fun h => hnx ((Nat.dvd_add_right hs).mp ((ch.dvd_p _ hj).trans h))
    rw [hp.agree _ (by omega) (by omega) hn] at hmx
    have hnew : x ∉ P := fun h => hnx (hP _ h)
    have h := columnStart_of_gate hx hnew hmx (fun t ht nz => hblock t ht nz x (by simp)) htop
    obtain ⟨htop', hgrid⟩ := advance h hx hP hs hnx
    refine prefix_cons h (ih (by omega) (Dvd.dvd.add ((ch.dvd j (by omega)).trans hs) hxT)
      ?_ hfit hne htop' ?_)
    · intro b hb
      rcases mem_insert.mp hb with rfl | hmem
      · exact hxT
      · exact (ch.dvd j (by omega)).trans (hP b hmem)
    · intro t ht nz z hz
      have hd := hgrid t ht nz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨c, hc, -, hcz⟩ := hv.layer z hz
        have := List.le_sum_of_mem hz
        exact sgn_later hp ch (c := c) (by omega) hj hd (hv.pos z hz) (by omega) hcz
      · obtain rfl := List.mem_singleton.mp hz
        exact sgn_u_shift hp ch hu hnu ((ch.dvd_le (by omega) hj).trans hd) (by omega)

/-- For the descent list of `prop:repetition`, every proper prefix gives a specialized column
of order exactly the sum through the next entry, with the prefix monomial as coefficient.
No compatibility of the two boundary recurrences is assumed. -/
theorem specialized_column (hp : Profile N F H p ℓ B0) (ch : Chain N F p ℓ T m)
    {E u : ℕ} (hE : E ∈ switches N F H) {L : List ℕ} (hv : Valid F T (m + 1) E L)
    (hu : 0 < u) (hnu : ¬ ℓ ∣ u) (hfit : E + L.sum + u < N)
    (hne : sgn F u ≠ sgn F (E + L.sum + u))
    {Q R : List ℕ} {a : ℕ} (he : E :: (L ++ [u]) = Q ++ a :: R) :
    ColumnStart F H Q.toFinset Q.sum a := by
  obtain ⟨hmem, hsw⟩ := mem_filter.mp hE
  have hpos := (mem_Ioo.mp hmem).1
  have h : ColumnStart F H ∅ 0 E := columnStart_of_gate hpos (by simp) (by simpa using hsw)
    (by simp) (by simp [zpWithHead])
  obtain ⟨htop, hgrid⟩ := advance (M := 0) h hpos (by simp) (dvd_zero _) (by simpa using hpos.ne')
  simp only [zero_add, insert_empty_eq] at htop hgrid
  have hd := (ch.dvd_p _ le_rfl).trans (hp.p_dvd_switch E hE)
  have ht : PrefixColumns F H {E} E (L ++ [u]) := by
    refine descent_columns hp ch hu hnu hv le_rfl hd (by simpa) hfit hne htop ?_
    intro t ht nz z hz
    have ht0 := zero_dvd_iff.mp (hgrid t ht nz)
    subst t
    rw [zero_add]
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨c, hc, -, hcz⟩ := hv.layer z hz
      have := List.le_sum_of_mem hz
      exact hp.agree _ (hv.pos z hz) (by omega) (fun hz' => hcz ((ch.dvd_p _ hc).trans hz'))
    · obtain rfl := List.mem_singleton.mp hz
      exact hp.agree _ hu (by omega) (hp.not_dvd_p hnu)
  have hall := prefix_cons h (by simpa using ht : PrefixColumns F H (insert E ∅) (0 + E) (L ++ [u]))
  simpa using hall Q a R he

end

end SkewRibbonClock
