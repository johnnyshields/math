/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryWordsGap.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryInitial
import SkewRestorationClock.Domino.DominoOuter

/-!
# Gap bits of the words are constant on `[0, 2p)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`):
"Partition its actual interval `[0, 2p + w]` into heads `j q + [0, a]`, `a = w mod q`, and the
intervening gaps. ... The positive initial rows have the neutral upper triangle by `lem:period-sum` ...
All gap triangles agree. ... in a gap ... both flag sets repeat literally."

For a profile `P` of span at least `2p` with the cut `H_B(p - 1) = 1`, a strip `S` of `P` (finite
signal that of `P`, neutral lists those of `P`, head data `w`) whose individual operator
`indOp S S₁ S₂` has regular levels, the words satisfy on `[0, 2p)`, for positions `i`, `j` with
`i % q = j % q` and `w % q < i % q`:

`wordY P.cells i = wordY P.cells j` and `wordX P.cells i = wordX P.cells j`.

* `rowInPrev_zeroRow0_iff`, `colInNext_zeroRow0_iff`: zeroing row `0` does not change the gap flags;
* `words_gap_of_strip`: the statement above.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

section ZeroRow

variable {n : ℕ} {K : Type*} [Field K]

theorem ent_zeroRow0 (X : Matrix (Fin n) (Fin n) K) (x y : ℕ) :
    ent (zeroRow0 X) x y = if x = 0 then 0 else ent X x y := by
  unfold ent zeroRow0
  by_cases h : x < n ∧ y < n
  · simp [h]
  · simp [h]

theorem GapIsolated.zeroRow0 {q a : ℕ} {X : Matrix (Fin n) (Fin n) K} (h : GapIsolated q a X) :
    GapIsolated q a (zeroRow0 X) := by
  intro x y hxy hyn hg hne
  rw [ent_zeroRow0] at hne
  by_cases hx0 : x = 0
  · rw [if_pos hx0] at hne; exact absurd rfl hne
  · rw [if_neg hx0] at hne; exact h x y hxy hyn hg hne

theorem GapShift.zeroRow0 {q a : ℕ} {X : Matrix (Fin n) (Fin n) K} (h : GapShift q a X) :
    GapShift q a (zeroRow0 X) := by
  intro x y hxy hyq hb hgx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hgx
  rw [ent_zeroRow0, ent_zeroRow0, if_neg hx0, if_neg (by omega)]
  exact h x y hxy hyq hb hgx

/-- **Zeroing row `0` does not change the gap flags of the selected columns.** -/
theorem rowInPrev_zeroRow0_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n)
    {X : Matrix (Fin n) (Fin n) K} (hI : GapIsolated q a X) (i : Fin n)
    (hi : a < (i : ℕ) % q) : RowInPrev (zeroRow0 X) i ↔ RowInPrev X i := by
  rw [rowInPrev_iff_locRow hq hqn hI.zeroRow0 i hi, rowInPrev_iff_locRow hq hqn hI i hi]
  obtain ⟨s, hs⟩ : ∃ s, s = q * ((i : ℕ) / q) := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨hsi, hiq, hband⟩ := band_facts hq hs
  have hsq := band_end hq hs hqn i.2
  have hin := i.2
  have hyg : ∀ y, (i : ℕ) ≤ y → y < s + q → a < y % q := by
    intro y h1 h2
    have h3 := (hband y (by omega) h2).2
    have h4 := (hband i hsi hiq).2
    omega
  have hi0 : (i : ℕ) ≠ 0 := by intro h0; rw [h0] at hi; simp at hi
  have hent : ∀ x y, (i : ℕ) ≤ y → y < s + q → ent (zeroRow0 X) x y = ent X x y := by
    intro x y h1 h2
    rw [ent_zeroRow0]
    by_cases hx0 : x = 0
    · rw [if_pos hx0, hx0]
      by_contra hne
      have := (hI 0 y (by omega) (by omega) (Or.inr (hyg y h1 h2)) (Ne.symm hne)).2.1
      simp at this
    · rw [if_neg hx0]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun y h1 h2 => ?_⟩
    have := hc y h1 h2
    rw [hent i y h1 h2] at this
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by rw [hent x y h1 h2]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun y h1 h2 => ?_⟩
    have := hc y h1 h2
    rw [hent i y h1 h2, ← this]
    exact Finset.sum_congr rfl fun x _ => by rw [hent x y h1 h2]

/-- **Zeroing row `0` does not change the gap flags of the selected rows.** -/
theorem colInNext_zeroRow0_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n)
    {X : Matrix (Fin n) (Fin n) K} (hI : GapIsolated q a X) (i : Fin n)
    (hi : a < (i : ℕ) % q) : ColInNext (zeroRow0 X) i ↔ ColInNext X i := by
  rw [colInNext_iff_locCol hq hqn hI.zeroRow0 i hi, colInNext_iff_locCol hq hqn hI i hi]
  have hent : ∀ x y : ℕ, a < x % q → ent (zeroRow0 X) x y = ent X x y := by
    intro x y hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [ent_zeroRow0, if_neg hx0]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x h1 h2 h3 => ?_⟩
    have := hc x h1 h2 h3
    rw [← hent x i h3, ← this]
    exact Finset.sum_congr rfl fun y _ => by rw [hent x y h3]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x h1 h2 h3 => ?_⟩
    have := hc x h1 h2 h3
    rw [hent x i h3, ← this]
    exact Finset.sum_congr rfl fun y _ => by rw [hent x y h3]

end ZeroRow


theorem lowerUnit_one {n : ℕ} {K : Type*} [Field K] : LowerUnit (1 : Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun a c h => ?_, fun a => by simp⟩
  simp [Matrix.one_apply, h.ne]

/-- The `t = 0` matrix of the individual operator is that of the cyclic projection times the
common lower gauge `1 / W`. -/
theorem constM_indOp_eq_cyc {p : ℕ} (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    constM (indOp S S₁ S₂) = constM (cycProj S.L jtSeries S.û) * toep p (normW S₁ S₂)⁻¹ := by
  unfold indOp toep
  rw [constM_mul]

/-- **Gap bits of the words are constant on `[0, 2p)`.** -/
theorem words_gap_of_strip {n : ℕ} (P : Profile n) {p q w : ℕ} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hm : 2 * p ≤ Prof.span P) (hcut : heightB P.cells (p - 1) = 1)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hhead : HeadData w S)
    (hreg : ∀ a, a < p → RegularLevel q w (indOp S S₁ S₂) (-(a : ℤ))) (i j : ℕ)
    (hi : i < 2 * p) (hj : j < 2 * p) (hij : i % q = j % q) (hg : w % q < i % q) :
    wordY P.cells i = wordY P.cells j ∧ wordX P.cells i = wordX P.cells j := by
  obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by omega⟩
  have hcut' : heightB P.cells u = 1 := by simpa using hcut
  have hp : 0 < u + 1 := Nat.succ_pos u
  obtain ⟨hA, hB⟩ := indOp_const_gauges hp S S₁ S₂
  have hN := constM_indOp S S₁ S₂
  obtain ⟨hGI, hGS⟩ := indOp_gap_structure hq hqp hw hhead hreg
  have hLc := IsPaddedInverse.constM hL
  have hMl : ∀ j c : Fin (u + 1), j < c → constM (phaseMat (u + 1) jtSeries) j c = 0 :=
    fun j c h => isLower_constM_phaseMat jtSeries j c h
  have hB₁ : LowerUnit (toep (u + 1) (normW S₁ S₂)⁻¹) := by
    refine ⟨fun a c h => isLower_toep _ a c h, fun a => ?_⟩
    rw [toep_diag, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (normW_const_ne hp S₁ S₂)
  have hNQ := constM_indOp_eq_cyc S S₁ S₂
  -- the flags of the neutral lists
  have F1 : ∀ k : Fin (u + 1), k ∈ neutralC P (u + 1) ↔
      ¬ RowInPrev (constM (indOp S S₁ S₂)) k := by
    intro k
    rw [mem_iff_not_rowInPrev hLc hMl hA hB k, ← hN]
  have F2 : ∀ k : Fin (u + 1), k ∈ neutralI P (u + 1) ↔
      ¬ ColInNext (constM (indOp S S₁ S₂)) k := by
    intro k
    rw [mem_I_iff_not_colInNext hLc hMl hA hB k, ← hN]
  -- the flags of the initial window, in terms of the individual operator
  have hm' : 2 * (u + 1) ≤ Prof.span P := hm
  have F3 := fun k => initial_flags P hm' hcut' S hSU k
  have R : ∀ k : Fin (u + 1), w % q < (k : ℕ) % q →
      (RowInPrev (zeroRow0 (constM (cycProj S.L jtSeries S.û))) k ↔
        RowInPrev (constM (indOp S S₁ S₂)) k) := by
    intro k hk
    rw [← rowInPrev_zeroRow0_iff hq hqp hGI k hk, hNQ, zeroRow0_mul]
    have := rowInPrev_mul_iff (S := (1 : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField))
      (X := zeroRow0 (constM (cycProj S.L jtSeries S.û))) (T := toep (u + 1) (normW S₁ S₂)⁻¹)
      lowerUnit_one hB₁ k
    rw [Matrix.one_mul] at this
    exact this.symm
  have Cc : ∀ k : Fin (u + 1), w % q < (k : ℕ) % q →
      (ColInNext (zeroRow0 (constM (cycProj S.L jtSeries S.û))) k ↔
        ColInNext (constM (indOp S S₁ S₂)) k) := by
    intro k hk
    rw [← colInNext_zeroRow0_iff hq hqp hGI k hk, hNQ, zeroRow0_mul]
    have := colInNext_mul_iff (S := (1 : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField))
      (X := zeroRow0 (constM (cycProj S.L jtSeries S.û))) (T := toep (u + 1) (normW S₁ S₂)⁻¹)
      lowerUnit_one hB₁ k
    rw [Matrix.one_mul] at this
    exact this.symm
  -- neutral lists along a residue class
  have G2 : ∀ r : ℕ, w % q < r → r < q → ∀ hr : r < u + 1, ∀ t : ℕ, ∀ ht : t * q + r < u + 1,
      ((⟨t * q + r, ht⟩ : Fin (u + 1)) ∈ neutralC P (u + 1) ↔
        (⟨r, hr⟩ : Fin (u + 1)) ∈ neutralC P (u + 1)) ∧
      ((⟨t * q + r, ht⟩ : Fin (u + 1)) ∈ neutralI P (u + 1) ↔
        (⟨r, hr⟩ : Fin (u + 1)) ∈ neutralI P (u + 1)) := by
    intro r hgr hrq hr t
    induction t with
    | zero => intro ht; simp
    | succ t ih =>
      intro ht
      have hin : t * q + r + q < u + 1 := by
        have : (t + 1) * q = t * q + q := by ring
        omega
      have ht' : t * q + r < u + 1 := by omega
      have hmod : (t * q + r) % q = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq]
      have hgap : w % q < ((⟨t * q + r, ht'⟩ : Fin (u + 1)) : ℕ) % q := by
        simp only; rw [hmod]; exact hgr
      have key := neutral_gap_flags hq hqp hw hL hhead hreg ⟨t * q + r, ht'⟩ hgap hin
      have e : (⟨(t + 1) * q + r, ht⟩ : Fin (u + 1)) = ⟨t * q + r + q, hin⟩ :=
        Fin.ext (by simp only; ring)
      rw [e]
      exact ⟨key.1.symm.trans (ih ht').1, key.2.symm.trans (ih ht').2⟩
  have iff01 : ∀ {a b : ℤ}, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb h
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
  have hconn := P.isConnectedSkew_cells
  -- canonical value on a residue class
  have canon : ∀ r : ℕ, w % q < r → r < q → ∀ hr : r < u + 1, ∀ i : ℕ, i < 2 * (u + 1) →
      i % q = r →
      (wordY P.cells i = 1 ↔ (⟨r, hr⟩ : Fin (u + 1)) ∈ neutralC P (u + 1)) ∧
      (wordX P.cells i = 1 ↔ (⟨r, hr⟩ : Fin (u + 1)) ∈ neutralI P (u + 1)) := by
    intro r hgr hrq hr i hi' hir
    have hiq : i / q * q + r = i := by
      have := Nat.div_add_mod i q
      rw [hir] at this
      rw [mul_comm]; exact this
    by_cases hlt : i < u + 1
    · have hgi : w % q < ((⟨i, hlt⟩ : Fin (u + 1)) : ℕ) % q := by simp only; rw [hir]; exact hgr
      have hi0 : i ≠ 0 := by
        intro h0; rw [h0] at hir; omega
      have hik : i / q * q + r < u + 1 := by omega
      have g2 := G2 r hgr hrq hr (i / q) hik
      have e : (⟨i / q * q + r, hik⟩ : Fin (u + 1)) = ⟨i, hlt⟩ := Fin.ext (by simp only; omega)
      rw [e] at g2
      refine ⟨?_, ?_⟩
      · rw [← g2.1, F1, ← R _ hgi, ← (F3 ⟨i, hlt⟩).1 hi0]
      · rw [← g2.2, F2, ← Cc _ hgi, ← (F3 ⟨i, hlt⟩).2]
    · have hge : u + 1 ≤ i := not_lt.mp hlt
      obtain ⟨m, hm'⟩ := hqp
      have hi'' : i - (u + 1) < u + 1 := by omega
      have hmod : (i - (u + 1)) % q = r := by
        have : i = q * m + (i - (u + 1)) := by omega
        rw [this, Nat.mul_add_mod] at hir
        exact hir
      have hik : (i - (u + 1)) / q * q + r < u + 1 := by
        have := Nat.div_add_mod (i - (u + 1)) q
        rw [hmod, mul_comm] at this
        omega
      have g2 := G2 r hgr hrq hr ((i - (u + 1)) / q) hik
      have e : (⟨(i - (u + 1)) / q * q + r, hik⟩ : Fin (u + 1)) = ⟨i - (u + 1), hi''⟩ :=
        Fin.ext (by
          simp only
          have := Nat.div_add_mod (i - (u + 1)) q
          rw [hmod, mul_comm] at this
          exact this)
      rw [e] at g2
      have hy : wordY P.cells i = wordY P.cells (u + 1 + (i - (u + 1))) := by
        congr 1; omega
      have hx : wordX P.cells i = wordX P.cells (u + 1 + (i - (u + 1))) := by
        congr 1; omega
      refine ⟨?_, ?_⟩
      · rw [← g2.1, hy]
        simp [neutralC]
      · rw [← g2.2, hx]
        simp [neutralI]
  have hr : i % q < u + 1 := by
    have := Nat.mod_lt i hq
    have hqle : q ≤ u + 1 := Nat.le_of_dvd hp hqp
    omega
  obtain ⟨cy1, cx1⟩ := canon (i % q) hg (Nat.mod_lt i hq) hr i hi rfl
  obtain ⟨cy2, cx2⟩ := canon (i % q) hg (Nat.mod_lt i hq) hr j hj hij.symm
  exact ⟨iff01 (wordY_01 hconn i) (wordY_01 hconn j) (cy1.trans cy2.symm),
    iff01 (wordX_01 hconn i) (wordX_01 hconn j) (cx1.trans cx2.symm)⟩

end SkewRestorationClock.Domino
