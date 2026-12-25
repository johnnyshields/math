/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains
import SkewExistenceAyb.Tests.Cuts

/-!
# The nested entries of two translated windows (`eq:nested-intervals`)

For one domain and two windows a multiple of `b` apart, at `e = 0`, the input of `DomainInputs`
on the entries further from the diagonal than the corner follows from `eq:nested-intervals`.

* `upperStep_of_isSucc`, `isSucc_of_upperStep`: with the skewness of the lists, the growth of
  `eq:nested-intervals` is the growth rule of `lem:positioned-row`.
* `NestedUpper`: the conclusion of `eq:nested-intervals`; `nestedUpper_of_head_cuts` supplies it
  from the two head cuts.
* `higher_of_translates`: the input.
* `base_of_translates`: the support on `d`, at every reach above `c mod d`.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewExistenceAyb.Columns
  SkewExistenceAyb.Tests SkewGluing SkewRestorationClock.Words Finset

variable {b d c D D' E : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField}

/-- The lists as functions of the position. -/
def atPos (Q : ℕ → ZMod b → HField) : ℕ → ZMod b → HField := fun u z => Q u (z - u)

theorem castHom_eq_zero_iff (h : D ∣ b) (r : ZMod b) :
    ZMod.castHom h (ZMod D) r = 0 ↔ r ∈ H b D := by
  have e : ZMod.castHom h (ZMod D) r = (r.val : ZMod D) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    rw [map_natCast]
  rw [e, ZMod.natCast_eq_zero_iff, ← mem_H_nat h, ZMod.natCast_zmod_val]

theorem upperStep_of_isSucc (hQ : SlabLists b d c 0 Q) (hD : d ∣ D) (Db : D ∣ b)
    (s : IsSucc c 0 Q D E) : UpperStep c (atPos Q) D E := by
  refine ⟨s.dvd, Db, s.dvd_b, fun i _ iD w r hw hr => ?_, fun y hy keep => ?_⟩
  · have wm := (castHom_eq_zero_iff s.dvd_b w).1 hw
    have P := Preserves.of_mem s.dvd s.preserves wm
    have off : ¬((D : ℤ) ∣ (c : ℤ) - (0 : ℕ) + i ∧
        r - i - (((c : ℤ) - (0 : ℕ) : ℤ) : ZMod b) ∈ H b D) := by
      rintro ⟨h1, h2⟩
      have m : (((c : ℤ) - (0 : ℕ) + i : ℤ) : ZMod b) ∈ H b D := (mem_H Db _).2 h1
      refine hr ((castHom_eq_zero_iff Db r).2 ?_)
      convert add_mem h2 m using 1
      push_cast
      ring
    have := P i iD (r - i) off
    unfold atPos
    rwa [show r + w - (i : ZMod b) = r - i + w by ring]
  · rw [castHom_eq_zero_iff] at hy ⊢
    refine s.least y hy fun u uD t off => ?_
    rcases Nat.eq_zero_or_pos u with rfl | u0
    · have : y ∈ H b d := H_mono hD hy
      exact hQ.lead_mem this t
    have k := keep u u0 uD (t + u) (by
      by_contra c'
      rw [not_or, not_not, not_not] at c'
      obtain ⟨c1, c2⟩ := c'
      have m1 := (castHom_eq_zero_iff Db _).1 c1
      have m2 : (D : ℤ) ∣ (c : ℤ) - (0 : ℕ) + u := by
        have : ((u + c : ℕ) : ZMod D) = 0 := by rw [Nat.cast_add]; exact c2
        rw [ZMod.natCast_eq_zero_iff] at this
        rw [show (c : ℤ) - (0 : ℕ) + u = ((u + c : ℕ) : ℤ) by push_cast; ring]
        exact Int.natCast_dvd_natCast.2 this
      refine off ⟨m2, ?_⟩
      convert sub_mem m1 ((mem_H Db _).2 m2) using 1
      push_cast
      ring)
    unfold atPos at k
    rwa [show t + (u : ZMod b) + y - u = t + y by ring, add_sub_cancel_right] at k

theorem isSucc_of_upperStep (hQ : SlabLists b d c 0 Q) (hD : d ∣ D)
    (s : UpperStep c (atPos Q) D E) : IsSucc c 0 Q D E := by
  have Db := s.dvd_left
  have Eb := s.dvd_right
  have Em : ((E : ℕ) : ZMod b) ∈ H b D :=
    (mem_H_nat Db E).2 s.dvd
  have Ez : ZMod.castHom Eb (ZMod E) (E : ZMod b) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  refine ⟨s.dvd, Eb, fun u uD t off => ?_, fun y hy pres => ?_⟩
  · rcases Nat.eq_zero_or_pos u with rfl | u0
    · exact hQ.lead_mem (H_mono hD Em) t
    by_cases z : ZMod.castHom Db (ZMod D) (t + u) = 0
    swap
    · have k := s.per u u0 uD (E : ZMod b) (t + u) Ez z
      unfold atPos at k
      rwa [show t + (u : ZMod b) + (E : ZMod b) - u = t + E by ring, add_sub_cancel_right] at k
    have zm := (castHom_eq_zero_iff Db _).1 z
    have cu : ¬(D : ℤ) ∣ (c : ℤ) - (0 : ℕ) + u := fun h => off ⟨h, by
      convert sub_mem zm ((mem_H Db _).2 h) using 1
      push_cast
      ring⟩
    -- the reflected position is off `D`
    set r : ZMod b := (c : ZMod b) + u - (t + u) - E with hr
    have rz : ZMod.castHom Db (ZMod D) r ≠ 0 := by
      intro h
      have m := (castHom_eq_zero_iff Db _).1 h
      refine cu ((mem_H Db _).1 ?_)
      convert add_mem (add_mem m zm) Em using 1
      rw [hr]
      push_cast
      ring
    have k := s.per u u0 uD (E : ZMod b) r Ez rz
    unfold atPos at k
    have ub : u < b := uD.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) Db)
    have refl : ∀ v : ZMod b, Q u ((c : ZMod b) - u - v) = -Q u v := by
      intro v
      have e : (((c : ℤ) - (0 : ℕ) : ℤ) : ZMod b) = c := by push_cast; ring
      rw [← e]
      refine hQ.skew u v u0 ub fun h => cu ?_
      exact (Int.natCast_dvd_natCast.2 Db).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h.1)
    have r1 := refl t
    have r2 := refl (t + E)
    rw [show r + (E : ZMod b) - u = c - u - t by rw [hr]; ring,
      show r - (u : ZMod b) = c - u - (t + E) by rw [hr]; ring, r1, r2] at k
    exact (neg_injective k).symm
  · refine (castHom_eq_zero_iff Eb y).1 (s.grow y ((castHom_eq_zero_iff Db y).2 hy)
      fun i i0 iD z hz => ?_)
    have off : ¬((D : ℤ) ∣ (c : ℤ) - (0 : ℕ) + i ∧
        z - i - (((c : ℤ) - (0 : ℕ) : ℤ) : ZMod b) ∈ H b D) := by
      rintro ⟨h1, h2⟩
      have m : (((c : ℤ) - (0 : ℕ) + i : ℤ) : ZMod b) ∈ H b D := (mem_H Db _).2 h1
      rcases hz with hz | hz
      · refine hz ((castHom_eq_zero_iff Db z).2 ?_)
        convert add_mem h2 m using 1
        push_cast
        ring
      · have h3 : (D : ℤ) ∣ ((i + c : ℕ) : ℤ) := by
          rw [show ((i + c : ℕ) : ℤ) = (c : ℤ) - (0 : ℕ) + i by push_cast; ring]
          exact h1
        exact hz (by
          rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
          exact Int.natCast_dvd_natCast.1 h3)
    have := pres i iD (z - i) off
    unfold atPos
    rwa [show z + y - (i : ZMod b) = z - i + y by ring]

theorem grid_of_slabStep (hQ : SlabLists b d c 0 Q) (hD : SlabStep b d c 0 Q D) :
    Grid c d (atPos Q) D := by
  induction hD with
  | base => exact .base
  | succ hD hs ih =>
    obtain ⟨dD, Db⟩ := hD.dvd hQ.d_dvd
    exact .succ ih (upperStep_of_isSucc hQ dD Db hs)

theorem slabStep_of_grid (hQ : SlabLists b d c 0 Q) (hD : Grid c d (atPos Q) D) :
    SlabStep b d c 0 Q D := by
  induction hD with
  | base => exact .base
  | succ _ s ih =>
    obtain ⟨dD, -⟩ := ih.dvd hQ.d_dvd
    exact .succ ih (isSucc_of_upperStep hQ dD s)

omit [NeZero b] in
theorem isSucc_unique [NeZero b] {e E' : ℕ} (s : IsSucc c e Q D E) (s' : IsSucc c e Q D E') :
    E = E' := by
  have key : ∀ {E E' : ℕ}, IsSucc c e Q D E → IsSucc c e Q D E' → E ∣ E' := by
    intro E E' s s'
    exact (mem_H_nat s.dvd_b E').1
      (s.least _ ((mem_H_nat (s'.dvd.trans s'.dvd_b) E').2 s'.dvd) s'.preserves)
  exact Nat.dvd_antisymm (key s s') (key s' s)

/-- **The steps form a chain**: a step dividing the successor of `D` is that successor or divides
`D`. -/
theorem step_chain {e : ℕ} (hD : SlabStep b d c e Q D) (s : IsSucc c e Q D D')
    (hE : SlabStep b d c e Q E) (ED : E ∣ D') : E = D' ∨ E ∣ D := by
  classical
  set f : ℕ → ℕ := fun x => if h : ∃ y, IsSucc c e Q x y then h.choose else x with hf
  have fs : ∀ {x y}, IsSucc c e Q x y → f x = y := by
    intro x y h
    have ex : ∃ y, IsSucc c e Q x y := ⟨y, h⟩
    simp only [hf, dite_eq_left ex]
    exact isSucc_unique ex.choose_spec h
  have up : ∀ x, x ∣ f x := by
    intro x
    simp only [hf]
    split_ifs with h
    exacts [h.choose_spec.dvd, dvd_rfl]
  have orbit : ∀ {x}, SlabStep b d c e Q x → ∃ n, f^[n] d = x := by
    intro x h
    induction h with
    | base => exact ⟨0, rfl⟩
    | succ _ s ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, fs s]⟩
  have mono : ∀ m n, m ≤ n → f^[m] d ∣ f^[n] d := by
    intro m n h
    induction h with
    | refl => exact dvd_rfl
    | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (up _)
  obtain ⟨m, hm⟩ := orbit hD
  obtain ⟨n, hn⟩ := orbit hE
  rcases le_or_gt n m with le | lt
  · exact Or.inr (hn ▸ hm ▸ mono n m le)
  refine Or.inl (Nat.dvd_antisymm ED ?_)
  have := mono (m + 1) n (by omega)
  rwa [Function.iterate_succ_apply', hm, fs s, hn] at this

/-! ## The input -/

variable {F₀ G : Diagram} {l : ℕ}

/-- **`eq:nested-intervals`** for one domain: a translation by `b` moves only the intervals of the
steps. -/
def NestedUpper (h : Coequal F₀ G l) (b c d : ℕ) (F : ℕ → ZMod b → HField) : Prop :=
  ∀ D, Grid c d F D → ∀ y T : ℕ, 0 < y → y + b + T < l → c % d < T →
    cI h y (y + T) ≠ cI h (y + b) (y + b + T) →
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c)

/-- `eq:nested-intervals` from the two head cuts. -/
theorem nestedUpper_of_head_cuts [NeZero d] {Tm q q' : ℕ} {F : ℕ → ZMod b → HField}
    {hdb : d ∣ b} {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b)
    (h : Coequal F₀ G l) (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 6 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    (cutL : IsCut F₀ (b - 1)) (cutR : IsCut F₀ (l - b))
    (long : ∀ y T : ℕ, b ≤ T → 0 < y → y + T < l → cI h y (y + T) ≠ 0 →
      (y : ZMod d) = 0 ∧ (T : ZMod d) = c)
    (hbTm : b ≤ Tm) (big : ∀ T y : ℕ, diffZ h b T y ≠ 0 → T ≤ Tm)
    (hq : b ∣ q) (hq' : b ∣ q') (hmq : b + (c - c % d) ≤ q) (hmq' : b + (c - c % d) ≤ q')
    (hlq : q + Tm + 2 * b + 2 * c ≤ l) (hlq' : q' + Tm + 2 * b + 2 * c ≤ l)
    (left : ∀ y T : ℕ, c % d < T → T ≤ Tm → 0 < y → y < b + (c - T) →
      cI h y (y + T) = cI h (y + q) (y + q + T))
    (right : ∀ y T : ℕ, c % d < T → T ≤ Tm → y + T < l → l < y + T + (b + (c - T)) →
      cI h y (y + T) = cI h (y - q') (y - q' + T))
    (cuts : 2 * (c % d) = d → ∃ A C : ℕ, IsCut F₀ A ∧ IsCut F₀ C ∧ (A : ZMod b) = 0 ∧
      (C : ZMod b) = c ∧ 2 * b ≤ A ∧ A + c < C ∧ C + 2 * b ≤ l)
    (twin : ∀ T : ℕ, c % d < T → T ≤ c → T < b → 2 * (c % d) = d → (T : ZMod d) = c →
      ∃ y k, 0 < k ∧ b + (c - T) ≤ y ∧ y + k * b + T + (b + (c - T)) ≤ l ∧ (y : ZMod d) = c ∧
        cI h y (y + T) = cI h (y + k * b) (y + k * b + T)) :
    NestedUpper h b c d F :=
  fun _ hD y T hy hyl hT hne => upper_chain_of_head_cuts L hdb' h hreach hlc hl periodic cutL cutR
    long hbTm big hq hq' hmq hmq' hlq hlq' left right cuts twin hD y T hy hyl hT hne

/-- The window differences of two translates, as individual entries. -/
theorem winDiff_translate (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0) {p p' y T : ℕ}
    {i j : ℤ} (hy : ((p : ℤ) + 1 + i) = y) (hT : j - i = T) {s : ℕ} (hp : p' = p + s)
    (le : y + s + T ≤ l) :
    winDiff h h hreach hreach p p' i j = cI h y (y + T) - cI h (y + s) (y + s + T) := by
  have ent : ∀ x z : ℕ, x ≤ l → z ≤ l → (h.board 0 hreach).ent x z = cI h x z := by
    intro x z _ zl
    change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((l : ℤ) - z) = _
    unfold cint cI
    rw [ite_eq_left (by omega), Int.toNat_natCast, show ((l : ℤ) - z).toNat = l - z by omega]
  unfold winDiff
  rw [show (p : ℤ) + 1 + j = ((y + T : ℕ) : ℤ) by omega,
    show (p' : ℤ) + 1 + i = ((y + s : ℕ) : ℤ) by omega,
    show (p' : ℤ) + 1 + j = ((y + s + T : ℕ) : ℤ) by omega, hy,
    ent _ _ (by omega) (by omega), ent _ _ (by omega) le]

/-- **The nested entries of two translates.** -/
theorem higher_of_translates (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hQ : SlabLists b d c 0 Q) (nested : NestedUpper h b c d (atPos Q)) {p n : ℕ}
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) {R : ℕ} (low : R ≤ p)
    (hD : SlabStep b d c 0 Q D) (s : IsSucc c 0 Q D D') :
    ∀ i j : ℤ, -(R : ℤ) ≤ i → (p : ℤ) + 1 + j + n * b + b < l → (c % D : ℕ) < j - i →
      j - i ≤ c →
      winDiff h h hreach hreach p (p + n * b) i j ≠ 0 →
        (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j := by
  intro i j lo room far near ne
  have nb : ((n * b : ℕ) : ℤ) = n * b := by push_cast; rfl
  have bb : (b : ℤ) ≥ 0 := Int.natCast_nonneg _
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (p : ℤ) + 1 + i = y := ⟨((p : ℤ) + 1 + i).toNat, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, j - i = T := ⟨(j - i).toNat, by omega⟩
  rw [winDiff_translate h hreach hy hT rfl (by omega), sub_ne_zero] at ne
  -- some single translation by `b` moves the entry
  obtain ⟨m, mn, step⟩ : ∃ m < n, cI h (y + m * b) (y + m * b + T)
      ≠ cI h (y + m * b + b) (y + m * b + b + T) := by
    by_contra c'
    push Not at c'
    have : ∀ m ≤ n, cI h y (y + T) = cI h (y + m * b) (y + m * b + T) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro le
        rw [ih (by omega), c' m (by omega), add_mul, one_mul, ← add_assoc]
    exact ne (this n le_rfl)
  have mb : m * b + b ≤ n * b := by
    have := Nat.mul_le_mul_right b (show m + 1 ≤ n by omega)
    rwa [add_mul, one_mul] at this
  have G' := grid_of_slabStep hQ (.succ hD s)
  have ρ : c % d ≤ c % D := by
    obtain ⟨dD, -⟩ := hD.dvd hQ.d_dvd
    rw [← Nat.mod_mod_of_dvd c dD]
    exact Nat.mod_le _ _
  have D'b : (D' : ℤ) ∣ b := Int.natCast_dvd_natCast.2 s.dvd_b
  have pD : (D' : ℤ) ∣ (p : ℤ) + 1 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).1 phase
    have := Int.natCast_dvd_natCast.2 (s.dvd_b.trans h1)
    rwa [Nat.cast_add, Nat.cast_one] at this
  -- membership of the start in `D'` and of the reach
  have finish : ((y + m * b : ℕ) : ZMod D') = 0 → (D' : ℤ) ∣ (c : ℤ) - T →
      (D' : ℤ) ∣ i ∧ (D' : ℤ) ∣ c - j := by
    intro y0 cT
    have y1 := Int.natCast_dvd_natCast.2 ((ZMod.natCast_eq_zero_iff _ _).1 y0)
    have Di : (D' : ℤ) ∣ i := by
      have e : i = ((y + m * b : ℕ) : ℤ) - ((p : ℤ) + 1) - (m : ℤ) * b := by
        push_cast
        omega
      rw [e]
      exact dvd_sub (dvd_sub y1 pD) (dvd_mul_of_dvd_right D'b _)
    refine ⟨Di, ?_⟩
    rw [show (c : ℤ) - j = (c - T) - i by omega]
    exact dvd_sub cT Di
  have modT : ∀ E : ℕ, T = c % E → (E : ℤ) ∣ (c : ℤ) - T := by
    intro E e
    rw [e, ← Nat.cast_sub (Nat.mod_le _ _)]
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_sub_mod c)
  rcases nested D' G' (y + m * b) T (by omega) (by omega) (by omega) step with
    ⟨E, -, GE, ED, e, y0⟩ | ⟨-, -, y0, t0⟩
  · rcases step_chain hD s (slabStep_of_grid hQ GE) ED with rfl | ED'
    · exact finish y0 (modT _ e)
    have : c % E ≤ c % D := by
      rw [← Nat.mod_mod_of_dvd c ED']
      exact Nat.mod_le _ _
    omega
  · refine finish y0 ?_
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((c : ℤ) - T) D').1 (by
      push_cast
      rw [t0, sub_self])
    exact this

omit [NeZero b] in
/-- **The support on `d`** of two translates, at reaches above `c mod d`. -/
theorem base_of_translates (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hQ : SlabLists b d c 0 Q) (nested : NestedUpper h b c d (atPos Q)) {p n R : ℕ}
    (phase : ((p + 1 : ℕ) : ZMod b) = 0) (low : R ≤ p) {i j : ℤ} (lo : -(R : ℤ) ≤ i)
    (room : (p : ℤ) + 1 + j + n * b + b < l) (far : (c % d : ℕ) < j - i)
    (ne : winDiff h h hreach hreach p (p + n * b) i j ≠ 0) :
    (d : ℤ) ∣ i ∧ (d : ℤ) ∣ c - j := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (p : ℤ) + 1 + i = y := ⟨((p : ℤ) + 1 + i).toNat, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, j - i = T := ⟨(j - i).toNat, by omega⟩
  have nb : ((n * b : ℕ) : ℤ) = n * b := by push_cast; rfl
  have bb : (b : ℤ) ≥ 0 := Int.natCast_nonneg _
  rw [winDiff_translate h hreach hy hT rfl (by omega), sub_ne_zero] at ne
  obtain ⟨m, mn, step⟩ : ∃ m < n, cI h (y + m * b) (y + m * b + T)
      ≠ cI h (y + m * b + b) (y + m * b + b + T) := by
    by_contra c'
    push Not at c'
    have : ∀ m ≤ n, cI h y (y + T) = cI h (y + m * b) (y + m * b + T) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro le
        rw [ih (by omega), c' m (by omega), add_mul, one_mul, ← add_assoc]
    exact ne (this n le_rfl)
  have mb : m * b + b ≤ n * b := by
    have := Nat.mul_le_mul_right b (show m + 1 ≤ n by omega)
    rwa [add_mul, one_mul] at this
  rcases nested d .base (y + m * b) T (by omega) (by omega) (by omega) step with
    ⟨E, -, GE, Ed, e, -⟩ | ⟨-, -, y0, t0⟩
  · have := Nat.dvd_antisymm Ed (GE.dvd (hdb := hQ.d_dvd)).1
    subst this
    omega
  have db : (d : ℤ) ∣ b := Int.natCast_dvd_natCast.2 hQ.d_dvd
  have pd : (d : ℤ) ∣ (p : ℤ) + 1 := by
    have := Int.natCast_dvd_natCast.2
      (hQ.d_dvd.trans ((ZMod.natCast_eq_zero_iff _ _).1 phase))
    rwa [Nat.cast_add, Nat.cast_one] at this
  have y1 := Int.natCast_dvd_natCast.2 ((ZMod.natCast_eq_zero_iff _ _).1 y0)
  have Di : (d : ℤ) ∣ i := by
    have e : i = ((y + m * b : ℕ) : ℤ) - ((p : ℤ) + 1) - (m : ℤ) * b := by
      push_cast
      omega
    rw [e]
    exact dvd_sub (dvd_sub y1 pd) (dvd_mul_of_dvd_right db _)
  have cT : (d : ℤ) ∣ (c : ℤ) - T :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((c : ℤ) - T) d).1 (by
      push_cast
      rw [t0, sub_self])
  refine ⟨Di, ?_⟩
  rw [show (c : ℤ) - j = (c - T) - i by omega]
  exact dvd_sub cT Di

end SkewExistenceAyb.ClosingInternal
