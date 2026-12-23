/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedAvail.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead6

/-!
# The available shifts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»,
"The available shifts": every active shift `n > 0` satisfies `q ∣ n`, `h + n < p`; with `L₁` of
`eq:depth` either every active shift is at most `L₁` (the head case, and the private case with
no exceptional shift), or the one active shift `p - q` exceeds `L₁`, in which case `h = w < q`,
its reflection `q` is an active shift at most `L₁`, and `q` alone with `p` generates the lift cycle.

* `theta_refl`: the row list is skew, `θ_{(w - h - y) mod p} = -θ_y`.
* `private_le`: with no active shift meeting the head, every active `y` has `y + h + x ≤ p + w`.
* `availableShifts_of_pitch`: `AvailableShifts` from `ThmPitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem theta_refl (hp : 0 < p) {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {w h q : ℕ}
    (hSk : LevelSkew p w Z) (hqp : q ∣ p) (hhw : (h : ℤ) ≡ w [ZMOD q]) (y : ℕ) (hy : q ∣ y) :
    q ∣ (((w : ℤ) - h - y) % p).toNat ∧
      theta Z h q ((((w : ℤ) - h - y) % p).toNat) = - theta Z h q y := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hrc : ((((w : ℤ) - h - y) % p).toNat : ℤ) = ((w : ℤ) - h - y) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hrmod : ((((w : ℤ) - h - y) % p).toNat : ℤ) ≡ (w : ℤ) - h - y [ZMOD p] := by
    rw [hrc]; exact Int.mod_modEq _ _
  have hqZ : (q : ℤ) ∣ p := by exact_mod_cast hqp
  have hrq : ((((w : ℤ) - h - y) % p).toNat : ℤ) ≡ (w : ℤ) - h - y [ZMOD q] := hrmod.of_dvd hqZ
  have hdvd : q ∣ (((w : ℤ) - h - y) % p).toNat := by
    have h1 : (q : ℤ) ∣ y := by exact_mod_cast hy
    have h2 : (q : ℤ) ∣ (w : ℤ) - h := Int.modEq_iff_dvd.mp hhw
    have h3 : (q : ℤ) ∣ (w : ℤ) - h - y := dvd_sub h2 h1
    have h4 := Int.modEq_iff_dvd.mp hrq
    have h5 := dvd_sub h3 h4
    rw [show (w : ℤ) - h - y - ((w : ℤ) - h - y - ((((w : ℤ) - h - y) % p).toNat : ℤ)) =
      ((((w : ℤ) - h - y) % p).toNat : ℤ) by ring] at h5
    exact_mod_cast h5
  refine ⟨hdvd, ?_⟩
  unfold theta
  rw [if_pos hdvd, if_pos hy]
  apply hSk (-(h : ℤ)) _ _ (by omega)
  push_cast
  refine (((Int.ModEq.refl (h : ℤ)).add hrmod).add (Int.ModEq.refl _)).trans ?_
  rw [show (h : ℤ) + ((w : ℤ) - h - y) + (h + y) = (w : ℤ) - -(h : ℤ) by ring]

/-- The reflected shift is `w - h - y` if that is `≥ 0`, else `w - h - y + p`. -/
theorem refl_val (hp : 0 < p) {w h y : ℕ} (hw : w < p) (hhy : h + y < p) :
    ((h + y ≤ w) → ((((w : ℤ) - h - y) % p).toNat : ℤ) = (w : ℤ) - h - y) ∧
    (w < h + y → ((((w : ℤ) - h - y) % p).toNat : ℤ) = (w : ℤ) - h - y + p) := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hrc : ((((w : ℤ) - h - y) % p).toNat : ℤ) = ((w : ℤ) - h - y) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  constructor
  · intro h1
    rw [hrc]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · intro h1
    rw [hrc]
    refine Eq.trans ?_ (Int.emod_eq_of_lt (a := (w : ℤ) - h - y + p) (b := p) (by omega) (by omega))
    have := Int.add_mul_emod_self_left ((w : ℤ) - h - y) p 1
    rw [mul_one] at this
    exact this.symm

theorem private_le (hp : 0 < p) {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {w h q x : ℕ}
    (hSk : LevelSkew p w Z) (hqp : q ∣ p) (hhw : (h : ℤ) ≡ w [ZMOD q]) (hw : w < p)
    (hnh : ¬ ∃ n, h + n ≤ w ∧ theta Z h q n ≠ 0) (hxθ : theta Z h q x ≠ 0)
    (hmin : ∀ y, 0 < y → y < p → theta Z h q y ≠ 0 → x ≤ y)
    (hshift : ∀ y, 0 < y → y < p → theta Z h q y ≠ 0 → q ∣ y ∧ y + h < p)
    {y : ℕ} (hy0 : 0 < y) (hyp : y < p) (hθ : theta Z h q y ≠ 0) :
    y + h + x ≤ p + w := by
  obtain ⟨hyq, hyh⟩ := hshift y hy0 hyp hθ
  obtain ⟨hrd, hrθ⟩ := theta_refl hp hSk hqp hhw y hyq
  obtain ⟨c1, c2⟩ := refl_val hp hw (y := y) (h := h) (by omega)
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hrlt : (((w : ℤ) - h - y) % p).toNat < p := by
    have h1 : ((((w : ℤ) - h - y) % p).toNat : ℤ) = ((w : ℤ) - h - y) % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have h2 := Int.emod_lt_of_pos ((w : ℤ) - h - y) hpZ
    omega
  have hθr : theta Z h q (((w : ℤ) - h - y) % p).toNat ≠ 0 := by
    rw [hrθ]; exact neg_ne_zero.mpr hθ
  by_cases hcase : h + y ≤ w
  · exfalso
    have hv := c1 hcase
    by_cases hr0 : (((w : ℤ) - h - y) % p).toNat = 0
    · exact hnh ⟨0, by omega, by rw [← hr0]; exact hθr⟩
    · have := hmin _ (by omega) hrlt hθr
      exact hnh ⟨x, by omega, hxθ⟩
  · have hlt : w < h + y := by omega
    have hv := c2 hlt
    by_cases hr0 : (((w : ℤ) - h - y) % p).toNat = 0
    · exfalso; omega
    · have := hmin _ (by omega) hrlt hθr
      omega


theorem dvd_add_le {q p y : ℕ} (hqp : q ∣ p) (hyq : q ∣ y) (hyp : y < p) : y + q ≤ p := by
  obtain ⟨a, rfl⟩ := hyq
  obtain ⟨c, rfl⟩ := hqp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at hyp
  have : a < c := Nat.lt_of_mul_lt_mul_left hyp
  nlinarith

/-- An active shift above `T + L₁` is `p - q`. -/
theorem availableShifts_le (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (T y : ℕ) (hy0 : 0 < y) (hyp : y < p)
    (hθ : theta (redMat S₁ S₂ S₃) h q y ≠ 0) :
    (y : ℤ) ≤ T + depthL1 p w q h b x ∨ y + q = p := by
  classical
  have hset := ctx.setting
  have hp : 0 < p := by have := hset.hp; omega
  have hqp : q ∣ p := hset.hqd
  have hw : w < p := hset.hw
  have hqltp : q < p := hset.hqp
  have hbq := hset.hbq
  obtain ⟨hsZ, -⟩ := levelSkewHorizon_of hThm lastHeadGeometry p r w q h b x PF PH χ χ'
    S₁ S₂ S₃ S₄ ctx
  have hxact := hset.chosen.1
  have hxθ : theta (redMat S₁ S₂ S₃) h q x ≠ 0 := hxact.2.2
  have hxq : q ≤ x :=
    Nat.le_of_dvd hxact.1 (hset.shiftMult x hxact.1 hxact.2.1 hxact.2.2).1
  by_cases hyT : (y : ℤ) ≤ T + depthL1 p w q h b x
  · exact Or.inl hyT
  right
  have hyL : ¬ (y : ℤ) ≤ depthL1 p w q h b x := by
    have : (0 : ℤ) ≤ T := by positivity
    omega
  obtain ⟨hyq, hyh⟩ := hset.shiftMult y hy0 hyp hθ
  have hyq' : y + q ≤ p := dvd_add_le hqp hyq hyp
  have hD : depthL1 p w q h b x = min (min ((p : ℤ) - 1) ((p : ℤ) - 1 - h + b))
      (min ((p : ℤ) + w + 2 - 2 * q + b) ((p : ℤ) + w + 1 - (h + x) + b)) := rfl
  have hnh : ¬ HeadMeets (redMat S₁ S₂ S₃) h q w := by
    intro hm
    have hxw : h + x ≤ w := hset.chosen.2.1 hm
    rw [hD] at hyL
    simp only [not_le, min_lt_iff] at hyL
    omega
  have hmin := hset.chosen.2.2 hnh
  have hnh' : ¬ ∃ n, h + n ≤ w ∧ theta (redMat S₁ S₂ S₃) h q n ≠ 0 := hnh
  have hyle := private_le hp hsZ hqp hset.hhw hw hnh' hxθ
    (fun y' h0 hp' hθ' => hmin y' ⟨h0, hp', hθ'⟩) hset.shiftMult hy0 hyp hθ
  rw [hD] at hyL
  simp only [not_le, min_lt_iff] at hyL
  obtain ⟨a, ha⟩ := hyq
  obtain ⟨c, hc⟩ := hqp
  have hq0 : 0 < q := by omega
  by_contra hne
  have h2 : y + 2 * q ≤ p := by
    have : a + 1 < c := by
      have : a + 1 ≤ c := by
        by_contra hlt; push_neg at hlt; nlinarith
      by_contra hlt; apply hne; have : c = a + 1 := by omega
      rw [ha, hc, this]; ring
    nlinarith
  omega


/-- The active shifts at most `T + L₁` together with `p` generate `q ℤ/pℤ`. -/
theorem availableShifts_gen (hThm : ThmPitch) {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (T : ℕ) :
    (open Classical in
      (insert p ((Finset.Ioo 0 p).filter fun y : ℕ =>
        (y : ℤ) ≤ T + depthL1 p w q h b x ∧ theta (redMat S₁ S₂ S₃) h q y ≠ 0)).gcd id = q) := by
  classical
  have hset := ctx.setting
  have hp : 0 < p := by have := hset.hp; omega
  have hqp : q ∣ p := hset.hqd
  have hw : w < p := hset.hw
  have hqltp : q < p := hset.hqp
  have hbq := hset.hbq
  obtain ⟨hsZ, -⟩ := levelSkewHorizon_of hThm lastHeadGeometry p r w q h b x PF PH χ χ'
    S₁ S₂ S₃ S₄ ctx
  have hxact := hset.chosen.1
  have hxθ : theta (redMat S₁ S₂ S₃) h q x ≠ 0 := hxact.2.2
  have hxq : q ≤ x :=
    Nat.le_of_dvd hxact.1 (hset.shiftMult x hxact.1 hxact.2.1 hxact.2.2).1
  by_cases hall : ∀ y, 0 < y → y < p → theta (redMat S₁ S₂ S₃) h q y ≠ 0 →
      (y : ℤ) ≤ depthL1 p w q h b x
  · have hfil : ((Finset.Ioo 0 p).filter fun y : ℕ =>
        (y : ℤ) ≤ T + depthL1 p w q h b x ∧ theta (redMat S₁ S₂ S₃) h q y ≠ 0) =
        ((Finset.Ioo 0 p).filter fun y : ℕ => theta (redMat S₁ S₂ S₃) h q y ≠ 0) := by
      apply Finset.filter_congr
      intro y hy
      rw [Finset.mem_Ioo] at hy
      exact ⟨fun h' => h'.2, fun h' => ⟨by have := hall y hy.1 hy.2 h'; omega, h'⟩⟩
    rw [hfil]
    exact hset.gen
  · push_neg at hall
    obtain ⟨y, hy0, hyp, hθ, hyL⟩ := hall
    obtain ⟨hyq, hyh⟩ := hset.shiftMult y hy0 hyp hθ
    have hyq' : y + q ≤ p := dvd_add_le hqp hyq hyp
    have hD : depthL1 p w q h b x = min (min ((p : ℤ) - 1) ((p : ℤ) - 1 - h + b))
        (min ((p : ℤ) + w + 2 - 2 * q + b) ((p : ℤ) + w + 1 - (h + x) + b)) := rfl
    have hnh : ¬ HeadMeets (redMat S₁ S₂ S₃) h q w := by
      intro hm
      have hxw : h + x ≤ w := hset.chosen.2.1 hm
      rw [hD] at hyL
      simp only [min_lt_iff] at hyL
      omega
    have hmin := hset.chosen.2.2 hnh
    have hnh' : ¬ ∃ n, h + n ≤ w ∧ theta (redMat S₁ S₂ S₃) h q n ≠ 0 := hnh
    have hle := fun y' hy0' hyp' hθ' => private_le hp hsZ hqp hset.hhw hw hnh' hxθ
      (fun y'' h0 hp'' hθ'' => hmin y'' ⟨h0, hp'', hθ''⟩) hset.shiftMult (y := y') hy0' hyp' hθ'
    have hyle := hle y hy0 hyp hθ
    rw [hD] at hyL
    simp only [min_lt_iff] at hyL
    obtain ⟨a, ha⟩ := hyq
    obtain ⟨c, hc⟩ := hqp
    have hq0 : 0 < q := by omega
    have hyeq : y + q = p := by
      by_contra hne
      have h2 : y + 2 * q ≤ p := by
        have : a + 1 < c := by
          have : a + 1 ≤ c := by
            by_contra hlt; push_neg at hlt; nlinarith
          by_contra hlt; apply hne; have : c = a + 1 := by omega
          rw [ha, hc, this]; ring
        nlinarith
      omega
    have hwq : w + 2 + b < q := by omega
    have hhq : h < q := by omega
    have hhwe : h = w := by
      have h1 : (q : ℤ) ∣ (w : ℤ) - h := Int.modEq_iff_dvd.mp hset.hhw
      have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
      omega
    obtain ⟨hrd, hrθ⟩ := theta_refl hp hsZ ⟨c, hc⟩ hset.hhw y ⟨a, ha⟩
    obtain ⟨-, c2⟩ := refl_val hp hw (y := y) (h := h) (by omega)
    have hrq : ((((w : ℤ) - h - y) % p).toNat) = q := by
      have := c2 (by omega)
      omega
    rw [hrq] at hrθ
    have hθq : theta (redMat S₁ S₂ S₃) h q q ≠ 0 := by
      rw [hrθ]; exact neg_ne_zero.mpr hθ
    have hp3 : 3 * q ≤ p := by
      by_contra hlt
      push_neg at hlt
      have hc3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := q) (by rw [← hc]; omega)
      have hc1 : 1 < c := Nat.lt_of_mul_lt_mul_left (a := q) (by rw [← hc]; omega)
      have hca : c = a + 1 := Nat.eq_of_mul_eq_mul_left hq0 (by rw [← hc]; rw [mul_add]; omega)
      have hyq1 : y = q := by
        have : a = 1 := by omega
        rw [ha, this, mul_one]
      rw [hyq1] at hrθ
      apply hθq
      have h2 : (2 : LambdaField) * theta (redMat S₁ S₂ S₃) h q q = 0 := by
        linear_combination hrθ
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 two_ne_zero
      · exact h3
    have hqle := hle q hq0 hqltp hθq
    have hqmem : q ∈ (Finset.Ioo 0 p).filter fun y : ℕ =>
        (y : ℤ) ≤ T + depthL1 p w q h b x ∧ theta (redMat S₁ S₂ S₃) h q y ≠ 0 := by
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨hq0, hqltp⟩, ?_, hθq⟩
      have hqL : (q : ℤ) ≤ depthL1 p w q h b x := by
        rw [hD]
        simp only [le_min_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
      have hT : (0 : ℤ) ≤ T := by positivity
      omega
    apply Nat.dvd_antisymm
    · exact (Finset.gcd_dvd (Finset.mem_insert_of_mem hqmem))
    · apply Finset.dvd_gcd
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact ⟨c, hc⟩
      · rw [Finset.mem_filter, Finset.mem_Ioo] at hz
        exact (hset.shiftMult z hz.1.1 hz.1.2 hz.2.2).1

/-- **`AvailableShifts` from `thm:pitch`.** -/
theorem availableShifts_of_pitch (hThm : ThmPitch) : AvailableShifts := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx T
  exact ⟨fun y h0 hp hθ => availableShifts_le hThm ctx T y h0 hp hθ,
    availableShifts_gen hThm ctx T⟩

/-- **`OrderedStep` from `thm:pitch` and the abstract leading system.** -/
theorem orderedStep_of_pitch (hThm : ThmPitch) (hLead : LeadRegular)
    (hZero : ScalarTermReading) : OrderedStep :=
  orderedStep_of_lead hThm hLead (availableShifts_of_pitch hThm) hZero

end SkewRestorationClock.Domino
