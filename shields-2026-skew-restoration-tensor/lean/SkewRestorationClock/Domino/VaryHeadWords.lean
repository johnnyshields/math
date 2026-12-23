/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryHeadWords.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryWordsGap
import SkewRestorationClock.Domino.VaryHeadMat

/-!
# Words: the head bits sit below the initial head, and shifting by `p` lowers the supports

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "In a
head each `Y`-bit is at most its initial counterpart. ... Turning the board gives both inequalities
for `1 - X`."

For a profile `P` of span at least `2p` with the cut `H_B(p - 1) = 1`, a strip `S` of `P` (finite
signal and neutral lists those of `P`, head data `w`) whose individual operator `indOp S S₁ S₂`
has regular levels, and `a = w % q`:

* `strip_dict`: `Y(p + k) = 1 ↔ ¬ RowInPrev N k`, `X(p + k) = 1 ↔ ¬ ColInNext N k` and, for the
  initial window, `Y(k) = 1 ↔ ¬ RowInPrev Z k` (`k ≠ 0`), `X(k) = 1 ↔ ¬ ColInNext Z k`, with
  `N = constM (indOp S S₁ S₂)` and `Z = zeroRow0 N`;
* `words_up_of_strip`: for `i < 2p` with `i % q ≤ a`: `Y(i) = 1 → Y(i % q) = 1` and
  `X(i % q) = 1 → X(i) = 1`;
* `words_link_of_strip`: for `k < p`: `Y(p + k) = 1 → Y(k) = 1` and `X(k) = 1 → X(p + k) = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **The flag dictionary of a strip.** -/
theorem strip_dict {n : ℕ} (P : Profile n) {p : ℕ} (hp : 0 < p) (hm : 2 * p ≤ Prof.span P)
    (hcut : heightB P.cells (p - 1) = 1) {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p)) :
    (∀ k : Fin p, (wordY P.cells (p + k) = 1 ↔ ¬ RowInPrev (constM (indOp S S₁ S₂)) k) ∧
      (wordX P.cells (p + k) = 1 ↔ ¬ ColInNext (constM (indOp S S₁ S₂)) k)) ∧
    (∀ k : Fin p, ((k : ℕ) ≠ 0 → (wordY P.cells k = 1 ↔
        ¬ RowInPrev (zeroRow0 (constM (indOp S S₁ S₂))) k)) ∧
      (wordX P.cells k = 1 ↔ ¬ ColInNext (zeroRow0 (constM (indOp S S₁ S₂))) k)) := by
  obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by omega⟩
  have hcut' : heightB P.cells u = 1 := by simpa using hcut
  obtain ⟨hA, hB⟩ := indOp_const_gauges hp S S₁ S₂
  have hN := constM_indOp S S₁ S₂
  have hLc := IsPaddedInverse.constM hL
  have hMl : ∀ j c : Fin (u + 1), j < c → constM (phaseMat (u + 1) jtSeries) j c = 0 :=
    fun j c h => isLower_constM_phaseMat jtSeries j c h
  have hB₁ : LowerUnit (toep (u + 1) (normW S₁ S₂)⁻¹) := by
    refine ⟨fun a c h => isLower_toep _ a c h, fun a => ?_⟩
    rw [toep_diag, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (normW_const_ne hp S₁ S₂)
  have hNQ := constM_indOp_eq_cyc S S₁ S₂
  have hZ : zeroRow0 (constM (indOp S S₁ S₂)) =
      zeroRow0 (constM (cycProj S.L jtSeries S.û)) * toep (u + 1) (normW S₁ S₂)⁻¹ := by
    rw [hNQ, zeroRow0_mul]
  have hm' : 2 * (u + 1) ≤ Prof.span P := hm
  refine ⟨fun k => ⟨?_, ?_⟩, fun k => ?_⟩
  · have := mem_iff_not_rowInPrev hLc hMl hA hB k
    rw [← hN] at this
    simpa [neutralC] using this
  · have := mem_I_iff_not_colInNext hLc hMl hA hB k
    rw [← hN] at this
    simpa [neutralI] using this
  · obtain ⟨F31, F32⟩ := initial_flags P hm' hcut' S hSU k
    refine ⟨fun hk => ?_, ?_⟩
    · rw [F31 hk, hZ]
      have := rowInPrev_mul_iff (S := (1 : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField))
        (X := zeroRow0 (constM (cycProj S.L jtSeries S.û))) (T := toep (u + 1) (normW S₁ S₂)⁻¹)
        lowerUnit_one hB₁ k
      rw [Matrix.one_mul] at this
      exact not_iff_not.mpr this.symm
    · rw [F32, hZ]
      have := colInNext_mul_iff (S := (1 : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField))
        (X := zeroRow0 (constM (cycProj S.L jtSeries S.û))) (T := toep (u + 1) (normW S₁ S₂)⁻¹)
        lowerUnit_one hB₁ k
      rw [Matrix.one_mul] at this
      exact not_iff_not.mpr this.symm

variable {p q w : ℕ}

/-- The head structure of the positive rows of a regular individual operator. -/
theorem head_struct {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ)))
    (hcutN : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM M x y = 0) (j : ℕ)
    (hjn : q * j + q ≤ p) :
    (∀ x y, 1 ≤ x → x ≤ y → y ≤ w % q →
      ent (constM M) (q * j + x) (q * j + y) = ent (constM M) x y) ∧
    (∀ x y, 1 ≤ x → x ≤ w % q → q * j + w % q < y → y < p →
      ent (constM M) (q * j + x) y = 0) := by
  have hwq : w % q < q := Nat.mod_lt _ hq
  have hjq : j * q = q * j := Nat.mul_comm j q
  have hjq1 : (j + 1) * q = q * j + q := by ring
  constructor
  · intro x y hx1 hxy hya
    have hns : ¬ (y % q = w % q ∧ x % q = 0) := by
      rintro ⟨-, h⟩
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    have := ent_shift_iter hreg x y hxy hns j (by omega)
    rw [Nat.mul_comm q j, Nat.add_comm (j * q) x, Nat.add_comm (j * q) y]
    exact this
  · intro x y hx1 hxa hy hyp
    by_cases hband : y < q * j + q
    · refine ent_headcut hq hqp hw hreg hcutN (q * j + x) y ?_ ?_ ?_ hyp
      · rw [Nat.div_eq_of_lt_le (k := j) (by omega) (by omega),
          Nat.div_eq_of_lt_le (k := j) (by omega) (by omega)]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hxa
      · have e : y % q = y - q * j := by
          have h1 := Nat.mod_add_div y q
          have h2 : y / q = j := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [h2] at h1
          omega
        rw [e]; omega
    · have hge : q * j + q ≤ y := not_lt.mp hband
      have hxn : q * j + x < p := by omega
      rw [ent_mk _ hxn hyp]
      refine cross_zero_single hreg hqp hq ⟨q * j + x, hxn⟩ ⟨y, hyp⟩ (by simp only; omega) ?_ ?_
      · simp only
        have h1 := Nat.mod_add_div y q
        have h2 : q * (y / q) ≥ q * j + q := by
          have : j + 1 ≤ y / q := by
            rw [Nat.le_div_iff_mul_le hq]; omega
          have := Nat.mul_le_mul_left q this
          rw [Nat.mul_add, Nat.mul_one] at this
          exact this
        have h3 := Nat.mod_lt y hq
        omega
      · rintro ⟨-, h2⟩
        have := zmod_iff_mod.mp (show (((q * j + x : ℕ)) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD q] by
          simpa using h2)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
        omega


section Link

variable {K : Type*} [Field K] {n : ℕ}

theorem rowN_zeroRow0_up (X : Matrix (Fin n) (Fin n) K) {k : ℕ} (hk : k ≠ 0) :
    RowN (zeroRow0 X) k → RowN X k := by
  rintro ⟨c, hc⟩
  refine ⟨fun x => if x = 0 then 0 else c x, fun y hy hyn => ?_⟩
  have := hc y hy hyn
  rw [ent_zeroRow0, if_neg hk] at this
  rw [← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ent_zeroRow0]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

theorem colN_zeroRow0_down (X : Matrix (Fin n) (Fin n) K) {k : ℕ} :
    ColN X k → ColN (zeroRow0 X) k := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp [ent_zeroRow0]
  · have := hc x hx
    rw [ent_zeroRow0, if_neg hx0, ← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ent_zeroRow0, if_neg hx0]

end Link

section HeadFlags

variable {p q w : ℕ}

/-- **Head flags go down to the initial head**, for the individual operator `M`. -/
theorem head_flags {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ)))
    (hcutN : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM M x y = 0) (ρ i' : ℕ)
    (hρ1 : 1 ≤ ρ) (hρa : ρ ≤ w % q) (hρp : ρ < p) (hi' : i' < p) (hmod : i' % q = ρ) :
    (RowInPrev (zeroRow0 (constM M)) ⟨ρ, hρp⟩ → RowInPrev (constM M) ⟨i', hi'⟩) ∧
    (RowInPrev (zeroRow0 (constM M)) ⟨ρ, hρp⟩ → RowInPrev (zeroRow0 (constM M)) ⟨i', hi'⟩) ∧
    (ColInNext (constM M) ⟨i', hi'⟩ → ColInNext (zeroRow0 (constM M)) ⟨ρ, hρp⟩) ∧
    (ColInNext (zeroRow0 (constM M)) ⟨i', hi'⟩ → ColInNext (zeroRow0 (constM M)) ⟨ρ, hρp⟩) := by
  have hwq : w % q < q := Nat.mod_lt _ hq
  have hdm : q * (i' / q) + ρ = i' := by rw [← hmod]; exact Nat.div_add_mod i' q
  have hjn : q * (i' / q) + q ≤ p := band_end hq rfl hqp hi'
  obtain ⟨hloc, hzero⟩ := head_struct hq hqp hw hreg hcutN (i' / q) hjn
  have hbn : q * (i' / q) + w % q < p := by omega
  have hZ0 : ∀ y, ent (zeroRow0 (constM M)) 0 y = 0 := fun y => by rw [ent_zeroRow0]; simp
  have hlocN : ∀ x y, 1 ≤ x → x ≤ y → y ≤ w % q →
      ent (constM M) (q * (i' / q) + x) (q * (i' / q) + y) = ent (zeroRow0 (constM M)) x y := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, if_neg (by omega)]
    exact hloc x y h1 h2 h3
  have hzeroN : ∀ x y, 1 ≤ x → x ≤ w % q → q * (i' / q) + w % q < y →
      ent (constM M) (q * (i' / q) + x) y = 0 := by
    intro x y h1 h2 h3
    by_cases hyp : y < p
    · exact hzero x y h1 h2 h3 hyp
    · simp only [ent]
      rw [dif_neg (by omega)]
  have hlocZ : ∀ x y, 1 ≤ x → x ≤ y → y ≤ w % q →
      ent (zeroRow0 (constM M)) (q * (i' / q) + x) (q * (i' / q) + y) =
        ent (zeroRow0 (constM M)) x y := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, ent_zeroRow0, if_neg (by omega), if_neg (by omega)]
    exact hloc x y h1 h2 h3
  have hzeroZ : ∀ x y, 1 ≤ x → x ≤ w % q → q * (i' / q) + w % q < y →
      ent (zeroRow0 (constM M)) (q * (i' / q) + x) y = 0 := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, if_neg (by omega)]
    exact hzeroN x y h1 h2 h3
  have e : q * (i' / q) + ρ = i' := hdm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := rowN_head_up hρ1 hρa hZ0 hlocN hzeroN hbn ((rowInPrev_iff_rowN _ _).mp h)
    rw [e] at this
    exact (rowInPrev_iff_rowN _ _).mpr this
  · have := rowN_head_up hρ1 hρa hZ0 hlocZ hzeroZ hbn ((rowInPrev_iff_rowN _ _).mp h)
    rw [e] at this
    exact (rowInPrev_iff_rowN _ _).mpr this
  · have h' : ColN (constM M) i' := (colInNext_iff_colN _ _).mp h
    rw [← e] at h'
    exact (colInNext_iff_colN _ _).mpr (colN_head_up hρ1 hρa hZ0 hlocN hzeroN hbn h')
  · have h' : ColN (zeroRow0 (constM M)) i' := (colInNext_iff_colN _ _).mp h
    rw [← e] at h'
    exact (colInNext_iff_colN _ _).mpr (colN_head_up hρ1 hρa hZ0 hlocZ hzeroZ hbn h')

end HeadFlags


/-- The cut after `w` of the `t = 0` matrix of an individual operator of a strip with head data. -/
theorem indOp_cutN {p w : ℕ} {S S₁ S₂ : AnyStrip LambdaField p jtSeries} (hhead : HeadData w S) :
    ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM (indOp S S₁ S₂) x y = 0 := by
  have hN := constM_indOp S S₁ S₂
  intro x y hx hy
  rw [hN]
  exact cut_gauge (isLower_toep _) (by
    rw [← toep_mul]; exact isLower_toep _) (fun x y hx hy => L0_cut_zero hhead hx hy) x y hx hy

/-- **Head bits are below the initial bits.**  For `i < 2p` with `i % q ≤ a = w % q`:
`Y(i) = 1 → Y(i % q) = 1` and `X(i % q) = 1 → X(i) = 1`. -/
theorem words_up_of_strip {n : ℕ} (P : Profile n) {p q w : ℕ} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hm : 2 * p ≤ Prof.span P) (hcut : heightB P.cells (p - 1) = 1)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hhead : HeadData w S)
    (hreg : ∀ a, a < p → RegularLevel q w (indOp S S₁ S₂) (-(a : ℤ))) (i : ℕ) (hi : i < 2 * p)
    (hρ : i % q ≤ w % q) :
    (wordY P.cells i = 1 → wordY P.cells (i % q) = 1) ∧
      (wordX P.cells (i % q) = 1 → wordX P.cells i = 1) := by
  have hp : 0 < p := by omega
  obtain ⟨D1, D2⟩ := strip_dict P hp hm hcut hSU hL (S₁ := S₁) (S₂ := S₂)
  have hcutN := indOp_cutN (S₁ := S₁) (S₂ := S₂) hhead
  have hqp' : q ≤ p := Nat.le_of_dvd hp hqp
  have hρq : i % q < q := Nat.mod_lt _ hq
  have hρp : i % q < p := by omega
  by_cases hρ0 : i % q = 0
  · refine ⟨fun _ => by rw [hρ0, wordY_zero], fun h => ?_⟩
    rw [hρ0, wordX_zero] at h
    norm_num at h
  · have hρ1 : 1 ≤ i % q := by omega
    by_cases hlt : i < p
    · have hi0 : i ≠ 0 := by intro h0; rw [h0] at hρ0; simp at hρ0
      have hfl := head_flags hq hqp hw hreg hcutN (i % q) i hρ1 hρ hρp hlt rfl
      refine ⟨fun hy => ?_, fun hx => ?_⟩
      · have h1 := ((D2 ⟨i, hlt⟩).1 hi0).mp hy
        exact ((D2 ⟨i % q, hρp⟩).1 hρ0).mpr (fun hr => h1 (hfl.2.1 hr))
      · have h1 := (D2 ⟨i % q, hρp⟩).2.mp hx
        exact (D2 ⟨i, hlt⟩).2.mpr (fun hc => h1 (hfl.2.2.2 hc))
    · have hge : p ≤ i := not_lt.mp hlt
      obtain ⟨m, hm'⟩ := hqp
      have hi' : i - p < p := by omega
      have hmod : (i - p) % q = i % q := by
        have : i = q * m + (i - p) := by omega
        conv_rhs => rw [this, Nat.mul_add_mod]
      have hfl := head_flags hq ⟨m, hm'⟩ hw hreg hcutN (i % q) (i - p) hρ1 hρ hρp hi' hmod
      have ei : p + (i - p) = i := by omega
      refine ⟨fun hy => ?_, fun hx => ?_⟩
      · have hy' : wordY P.cells (p + ((⟨i - p, hi'⟩ : Fin p) : ℕ)) = 1 := by
          simp only; rw [ei]; exact hy
        have h1 := (D1 ⟨i - p, hi'⟩).1.mp hy'
        exact ((D2 ⟨i % q, hρp⟩).1 hρ0).mpr (fun hr => h1 (hfl.1 hr))
      · have h1 := (D2 ⟨i % q, hρp⟩).2.mp hx
        have := (D1 ⟨i - p, hi'⟩).2.mpr (fun hc => h1 (hfl.2.2.1 hc))
        simp only at this
        rw [ei] at this
        exact this

/-- **Shifting by `p` lowers the supports.**  For `k < p`: `Y(p + k) = 1 → Y(k) = 1` and
`X(k) = 1 → X(p + k) = 1`. -/
theorem words_link_of_strip {n : ℕ} (P : Profile n) {p : ℕ} (hp : 0 < p)
    (hm : 2 * p ≤ Prof.span P) (hcut : heightB P.cells (p - 1) = 1)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p)) (k : ℕ)
    (hk : k < p) :
    (wordY P.cells (p + k) = 1 → wordY P.cells k = 1) ∧
      (wordX P.cells k = 1 → wordX P.cells (p + k) = 1) := by
  obtain ⟨D1, D2⟩ := strip_dict P hp hm hcut hSU hL (S₁ := S₁) (S₂ := S₂)
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ => wordY_zero _, fun h => ?_⟩
    rw [wordX_zero] at h
    norm_num at h
  · refine ⟨fun hy => ?_, fun hx => ?_⟩
    · have h1 := (D1 ⟨k, hk⟩).1.mp hy
      exact ((D2 ⟨k, hk⟩).1 hk0).mpr (fun hr =>
        h1 ((rowInPrev_iff_rowN _ _).mpr (rowN_zeroRow0_up _ hk0 ((rowInPrev_iff_rowN _ _).mp hr))))
    · have h1 := (D2 ⟨k, hk⟩).2.mp hx
      exact (D1 ⟨k, hk⟩).2.mpr (fun hc =>
        h1 ((colInNext_iff_colN _ _).mpr (colN_zeroRow0_down _ ((colInNext_iff_colN _ _).mp hc))))

end SkewRestorationClock.Domino
