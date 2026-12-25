/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeAffine
import SkewExistenceAyb.Cases.NegativeSubst

/-!
# The change of variables of `eq:affine-lift`, and the induction without the `lift` premise

At a grade `w` whose layer of cost `r + w` does not vanish, the change of variable of order `r + w`
by minus the slope of `eq:affine-lift` divided by `p` makes `T^w` constant on `q ℤ`; the data and
the lower grades persist (`Data.exists_good`).
-/

namespace SkewExistenceAyb.Induction

open Finset Function SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Layers

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M d : ℕ} {W : ℤ → HField}

/-- The entries on the two edges vanish after any change of variable. -/
theorem subst_edge (D : Data X Y m n p q l r t M) (φ : PowerSeries HField) {a b : ℕ}
    (ab : a = 0 ∨ b = 0) : substXY φ X a b = 0 := by
  rcases ab with rfl | rfl
  · exact substXY_row_zero _ _ D.guard.rowX b
  · rw [substXY_skew _ _ D.guard.skX, substXY_row_zero _ _ D.guard.rowX, neg_zero]

/-- Below the order the lists `T^u` do not change. -/
theorem T_subst_lt (D : Data X Y m n p q l r t M) (θ : HField) {s u : ℕ} (us : r + u < s)
    (y : ℤ) : T (substXY (shift θ s) X) m n r u y = T X m n r u y := by
  have s1 : 1 ≤ s := by omega
  have nm := D.guard.nm
  unfold T
  by_cases e : ((n : ℤ) - y).toNat = 0 ∨ (((m - n : ℕ) : ℤ) + r + u + y).toNat = 0
  · rw [D.subst_edge _ e]
    rcases e with e | e
    · rw [e, D.guard.rowX]
    · rw [e, D.guard.skX, D.guard.rowX, neg_zero]
  · push Not at e
    rw [substXY_eq_of_lt θ s1 D.guard.belowX]
    omega

/-- **The change of variable at the grade `w`**: for `y` on the grid of `l`, `T^w(y)` moves by
`θ (m - n + y)` times the leading entry of `X` at `n - y`. -/
theorem T_subst_at (D : Data X Y m n p q l r t M) (θ : HField) {w : ℕ} (hw : ¬l ∣ r + w)
    (r0 : 0 < r) {y : ℤ} (ly : (l : ℤ) ∣ y) (yH : -((m - n : ℕ) : ℤ) ≤ y) (yn : y ≤ n) :
    T (substXY (shift θ (r + w)) X) m n r w y
      = T X m n r w y + θ * ((((m - n : ℕ) : ℤ) + y).toNat : HField)
        * X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have s1 : 1 ≤ r + w := by omega
  unfold T
  set i := ((n : ℤ) - y).toNat with hi
  set j := (((m - n : ℕ) : ℤ) + r + w + y).toNat with hj
  have ij : i + j = m + (r + w) := by omega
  rw [substXY_shift_at θ s1 D.guard.belowX ij]
  have t1 : (((i - (r + w) : ℕ)) : HField) * X (i - (r + w)) j = 0 := by
    rcases lt_or_ge i (r + w) with c | c
    · rw [Nat.sub_eq_zero_of_le c.le, Nat.cast_zero, zero_mul]
    · have : X (i - (r + w)) j = 0 := by
        rw [show j = m - (i - (r + w)) by omega]
        refine D.off fun dp => hw ?_
        have li : l ∣ i := by
          have : (l : ℤ) ∣ (i : ℤ) := by
            rw [hi, Int.toNat_of_nonneg (by omega)]
            exact dvd_sub (by exact_mod_cast ln) ly
          exact_mod_cast this
        have := Nat.dvd_sub li (lp.trans dp)
        rwa [Nat.sub_sub_self c] at this
      rw [this, mul_zero]
  have e2 : j - (r + w) = m - i := by omega
  have e3 : (((m - n : ℕ) : ℤ) + y).toNat = j - (r + w) := by omega
  rw [t1, zero_add, e3, e2]
  ring

/-- A settled grade stays settled after a change of variable of larger order. -/
theorem good_subst (D : Data X Y m n p q l r t M) (θ : HField) {s w : ℕ} (hs : r + w < s)
    (g : Good X Y m n q l r M w) :
    Good (substXY (shift θ s) X) (substXY (shift θ s) Y) m n q l r M w := by
  have s1 : 1 ≤ s := by omega
  have eF : ∀ u, r + u < s → ∀ g : ZMod (q / l),
      F (substXY (shift θ s) X) m n q l r u g = F X m n q l r u g := fun u us g => by
    unfold F
    exact D.T_subst_lt θ us _
  have eV : ∀ u c, u < s → V (substXY (shift θ s) Y) n u c = V Y n u c := fun u c us =>
    D.layer_subst θ s1 us
  obtain ⟨per, rows⟩ := g
  refine ⟨fun y ly yH yn yw => ?_, fun b bm lb s' s1' sw hne g' => ?_⟩
  · rw [D.T_subst_lt θ hs, eF w hs]
    exact per y ly yH yn yw
  · rw [eV s' b (by omega)] at hne
    have := rows b bm lb s' s1' sw hne g'
    simpa only [Inv, eF (w - s') (by omega)] using this

/-- **One grade of the induction, with its change of variables.**  The arrays are changed only at
the totals from `m + r + w` and `n + r + w`; the data persist and `T^w` is constant on `q ℤ`. -/
theorem step (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) (r0 : 0 < r) {w : ℕ}
    (wq : w < q) (hw : ¬l ∣ r + w) (IH : Below X Y m n q l r M w) :
    ∃ X' Y' : ℕ → ℕ → HField, Data X' Y' m n p q l r t M ∧
      (∀ i j, i + j < m + (r + w) → X' i j = X i j) ∧
      (∀ i j, i + j < n + (r + w) → Y' i j = Y i j) ∧
      (∀ X0 Y0 : ℕ → ℕ → HField, Changed X0 Y0 X Y → Changed X0 Y0 X' Y') ∧
      ((X' = X ∧ Y' = Y) ∨ ∃ θ : HField, X' = substXY (shift θ (r + w)) X ∧
        Y' = substXY (shift θ (r + w)) Y) ∧
      Good X' Y' m n q l r M w := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  have G := D.guard
  by_cases gone : ∀ d, V Y n (r + w) d = 0
  · exact ⟨X, Y, D, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ c => c,
      Or.inl ⟨rfl, rfl⟩, D.good_at wq hw IH fun y qy yH yq => D.q_constant wq hw IH gone qy yH yq⟩
  push Not at gone
  obtain ⟨d0, hd0⟩ := gone
  have qs : q ≤ r + w := by
    by_contra h
    exact hd0 (D.layer_gone (by omega) hw d0)
  obtain ⟨κ, hκ⟩ := D.affine_T P r0 wq hw IH
  have pne : (p : HField) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
  set θ : HField := -κ / p with hθ
  have s1 : 1 ≤ r + w := by omega
  have D' := D.subst θ (show r ≤ r + w by omega) qs
  have IH' : Below (substXY (shift θ (r + w)) X) (substXY (shift θ (r + w)) Y) m n q l r M w :=
    fun w' lt h => D.good_subst θ (by omega) (IH w' lt h)
  have lq'' : (l : ℤ) ∣ q := by exact_mod_cast lq
  have M0 : p * (m / p) = m := Nat.mul_div_cancel' G.p_dvd
  refine ⟨_, _, D', fun i j ij => substXY_eq_of_lt θ s1 G.belowX (by omega),
    fun i j ij => substXY_eq_of_lt θ s1 G.belowY (by omega),
    fun X0 Y0 c => Changed.step θ (r + w) s1 c, Or.inr ⟨θ, rfl, rfl⟩,
    D'.good_at wq hw IH' ?_⟩
  intro y qy yH yq
  have ly : (l : ℤ) ∣ y := lq''.trans qy
  have yn : y ≤ n := by
    have : (0 : ℤ) < q := by exact_mod_cast q0
    omega
  have z0 : X ((n : ℤ) - 0).toNat (m - ((n : ℤ) - 0).toNat) = 0 :=
    D.off_of_range (y := 0) (by omega) (by omega) (by omega)
  rw [D.T_subst_at θ hw r0 ly yH yn, D.T_subst_at θ hw r0 (dvd_zero _) (by omega) (by omega),
    z0, mul_zero, add_zero]
  by_cases hA : X ((n : ℤ) - y).toNat (m - ((n : ℤ) - y).toNat) = 0
  · rw [hA, mul_zero, add_zero]
    exact D.safe_sites P wq hw IH qy yH yq hA
  · set a := ((n : ℤ) - y).toNat with ha
    have am : a ≤ m := by omega
    obtain ⟨c, hc⟩ := G.supp a am hA
    have a0 : 0 < a := Nat.pos_of_ne_zero fun z => hA (by rw [z]; exact G.rowX _)
    have ap : p ≤ a := Nat.le_of_dvd a0 ⟨c, hc⟩
    have alt : a < m := by
      rcases lt_or_eq_of_le am with h | h
      · exact h
      · exact absurd (by rw [h, Nat.sub_self, G.skX, G.rowX, neg_zero]) hA
    obtain ⟨j, hj⟩ : p ∣ m - a := Nat.dvd_sub G.p_dvd ⟨c, hc⟩
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hj; omega
    have jM : j < m / p := by
      refine lt_of_lt_of_le (Nat.lt_succ_self j) ((Nat.le_div_iff_mul_le p0).2 ?_)
      rw [Nat.succ_mul, mul_comm j p]
      omega
    have aff := hκ j j0 jM
    have e1 : ((j * p : ℕ) : ℤ) - (m - n : ℕ) = y := by
      have : j * p = m - a := by rw [hj, mul_comm]
      omega
    have e2 : m - j * p = a := by rw [mul_comm, ← hj]; omega
    rw [e1, e2] at aff
    have e3 : (((m - n : ℕ) : ℤ) + y).toNat = j * p := by
      have : j * p = m - a := by rw [hj, mul_comm]
      omega
    rw [e3]
    have : T X m n r w y = T X m n r w 0 + κ * j * X a (m - a) := by
      linear_combination aff
    rw [this, hθ]
    push_cast
    field_simp
    ring

/-- The profile survives any array agreeing with `Y` on the diagonal of total `n`. -/
theorem _root_.SkewExistenceAyb.Induction.Profile.of_agree {Y Y' : ℕ → ℕ → HField}
    {m n p q t d : ℕ} {W : ℤ → HField} (P : Profile Y m n p q t d W)
    (h : ∀ i j, i + j = n → Y' i j = Y i j) : Profile Y' m n p q t d W :=
  { P with diag := fun j j0 jn => by rw [h j (n - j) (by omega)]; exact P.diag j j0 jn }

/-- **`subsec:negative-ages`, the induction on the grade without a lift premise.**  Further
common changes of variable of order at least `r` give arrays on which every grade `w < q` with
`l ∤ r + w` is settled: `T^w` has period `q` and the pairs of `Y` give periods of the lower lists
(`Good`).  The arrays agree with the given ones below the totals `m + r` and `n + r`. -/
theorem exists_good (D : Data X Y m n p q l r t M) (P : Profile Y m n p q t d W) (r0 : 0 < r) :
    ∃ X' Y' : ℕ → ℕ → HField, Data X' Y' m n p q l r t M ∧
      (∀ i j, i + j < m + r → X' i j = X i j) ∧ (∀ i j, i + j < n + r → Y' i j = Y i j) ∧
      (∀ X0 Y0 : ℕ → ℕ → HField, Changed X0 Y0 X Y → Changed X0 Y0 X' Y') ∧
      ∀ w < q, ¬l ∣ r + w → Good X' Y' m n q l r M w := by
  have main : ∀ N ≤ q, ∃ X' Y' : ℕ → ℕ → HField, Data X' Y' m n p q l r t M ∧
      (∀ i j, i + j < m + r → X' i j = X i j) ∧ (∀ i j, i + j < n + r → Y' i j = Y i j) ∧
      (∀ X0 Y0 : ℕ → ℕ → HField, Changed X0 Y0 X Y → Changed X0 Y0 X' Y') ∧
      Profile Y' m n p q t d W ∧ ∀ w < N, ¬l ∣ r + w → Good X' Y' m n q l r M w := by
    intro N
    induction N with
    | zero => exact fun _ => ⟨X, Y, D, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ c => c, P,
        fun w hw => absurd hw (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro Nq
      obtain ⟨X', Y', D', a1, a2, ch, P', good⟩ := ih (by omega)
      by_cases hN : l ∣ r + N
      · refine ⟨X', Y', D', a1, a2, ch, P', fun w hw hl => ?_⟩
        have : w ≠ N := fun e => hl (e ▸ hN)
        exact good w (by omega) hl
      · have IH : Below X' Y' m n q l r M N := fun w' lt h => good w' lt h
        obtain ⟨X'', Y'', D'', b1, b2, ch', alt, gN⟩ := D'.step P' r0 (by omega) hN IH
        refine ⟨X'', Y'', D'', fun i j ij => ?_, fun i j ij => ?_,
          fun X0 Y0 c => ch' _ _ (ch X0 Y0 c),
          P'.of_agree fun i j ij => ?_, fun w hw hl => ?_⟩
        · rw [b1 i j (by omega), a1 i j ij]
        · rw [b2 i j (by omega), a2 i j ij]
        · rw [b2 i j (by omega)]
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw) with c | c
          · have g := good w c hl
            rcases alt with ⟨rfl, rfl⟩ | ⟨θ, rfl, rfl⟩
            · exact g
            · exact D'.good_subst θ (by omega) g
          · subst c
            exact gN
  obtain ⟨X', Y', D', a1, a2, ch, -, good⟩ := main q le_rfl
  exact ⟨X', Y', D', a1, a2, ch, fun w wq hl => good w wq hl⟩

end Data

end SkewExistenceAyb.Induction
