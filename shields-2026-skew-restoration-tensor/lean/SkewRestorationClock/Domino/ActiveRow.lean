/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ActiveRow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LeadBridge8
import SkewRestorationClock.Domino.DominoMinimumFinal
import SkewRestorationClock.Domino.OrderedClassC

/-!
# Some positive row is active

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`): "Some positive row is active since the nonzero skew list cannot be supported at
zero alone."

`lemActiveRow_of`: in a `ShiftSetting`, suppose no positive row `x < p` has `θ_x ≠ 0`.  Then `θ`
vanishes on all rows (at row `0` by the skew relation), so the leading level `Θ = Z_{-h}` equals the
`q`-periodic list `A` of `lem:leading`, hence has period `q`; its transform is then supported at
frequencies of order dividing `q`, contradicting the red frequency of order `m₀ > q`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

theorem lemActiveRow_of : LemActiveRow := by
  intro p w q h b S₁ S₂ S₃ S₄ hset
  by_contra hno
  push Not at hno
  have hp2 := hset.hp
  have : NeZero p := ⟨by omega⟩
  have hp : 0 < p := by omega
  obtain ⟨K', iK, iA, ζ, hζ, hpK, h2, hqeq, hmax, hsk⟩ := hset.root
  have hbase := leadBase_domino_normalized_of hp2 hζ hpK h2 hsk
  obtain ⟨h', hh', hhne, hDr⟩ := exists_greatest_reach (L := K') _ hset.both.1
  obtain ⟨b', hb', hBne, hBr⟩ := exists_greatest_reach (L := K') _ hset.both.2
  have hLH := LeadHyp.mk hbase hDr hBr
  have hgZ := greatestReach_eq hh' hhne hDr
  have hgB := greatestReach_eq hb' hBne hBr
  have hhh : h = h' := by rw [hset.hh, hgZ]
  have hbb : b = b' := by rw [hset.hb, hgB]
  subst hhh hbb
  obtain ⟨x₀, hx₀, hxmax⟩ := hmax
  have hmaxc := hxmax
  rw [hgZ] at hx₀ hxmax
  rw [hgB] at hxmax
  have hm₀ : ∃ x ∈ levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h, addOrderOf x = addOrderOf x₀ ∧
      ∀ y ∈ levelSupport ζ (constMat (redMat S₁ S₂ S₃)) p h ∪
        levelSupport ζ (constMat (blueMat S₁ S₂ S₄)) p b, addOrderOf y ≤ addOrderOf x₀ :=
    ⟨x₀, hx₀, rfl, hxmax⟩
  have hq : blueOrder (colorDataOfLeadHyp (σ := ℕ+) hζ hpK hLH hh' hb' hBne) = q := by
    rw [hqeq]
    unfold blueQ blueOrder
    rw [hgB]
    rfl
  obtain ⟨A, hA1, hA2, hA3, -⟩ := leadLists_core hζ hpK h2 hLH hh' hb' hBne hm₀ hq
  have hlt := blueOrder_lt_of_leadHyp (σ := ℕ+) hζ hpK h2 hLH hh' hb' hBne hm₀
  rw [hq] at hlt
  have hq0 : 0 < q := by have := hset.hq; omega
  -- the skew relation of the row list
  have hskew := thetaSkew_of_skewLaw hp2 hζ hpK h2 hsk hset.both
    (by rw [← hqeq]; exact hset.hqd) (by rw [← hset.hh, ← hqeq]; exact hset.hhw)
  rw [← hset.hh, ← hqeq] at hskew
  -- no positive active row
  have hzero : ∀ n : ℕ, 0 < n → n < p → theta (redMat S₁ S₂ S₃) h q n = 0 := by
    intro n hn0 hnp
    by_contra hne
    exact hno n ⟨hn0, hnp, hne⟩
  have hθ0 : theta (redMat S₁ S₂ S₃) h q 0 = 0 := by
    have hk := hskew 0 hp
    by_cases hn2 : (((w : ℤ) - h - ((0 : ℕ) : ℤ)) % p).toNat = 0
    · rw [hn2] at hk
      have : (2 : LambdaField) * theta (redMat S₁ S₂ S₃) h q 0 = 0 := by linear_combination hk
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    · have hlt' : (((w : ℤ) - h - ((0 : ℕ) : ℤ)) % p).toNat < p := by
        have := Int.emod_lt_of_pos ((w : ℤ) - h - ((0 : ℕ) : ℤ)) (by exact_mod_cast hp : (0 : ℤ) < p)
        omega
      rw [hzero _ (Nat.pos_of_ne_zero hn2) hlt', neg_zero] at hk
      exact hk
  have hzeroall : ∀ n : ℕ, n < p → theta (redMat S₁ S₂ S₃) h q n = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hθ0
    · exact hzero n hn0 hn
  -- the level list
  have hfp : ∀ y : ℤ, sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) (y + p) =
      sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) y := fun y => by
    have := Lv_period (redMat S₁ S₂ S₃) (h : ℤ) y
    unfold Lv at this
    exact this
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hfw : ∀ y : ℤ, y ≡ (w : ℤ) [ZMOD q] → sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) y = 0 := by
    intro y hy
    have hyh : y ≡ (h : ℤ) [ZMOD q] := hy.trans hset.hhw.symm
    have hq0' : (q : ℤ) ∣ y - h := (Int.modEq_iff_dvd.mp hyh.symm)
    set m : ℕ := ((y - h) % p).toNat with hm
    have hmz : (m : ℤ) = (y - h) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hmp : m < p := by
      have := Int.emod_lt_of_pos (y - h) hpZ
      omega
    have hqm : q ∣ m := by
      have h1 : (y - h) % (p : ℤ) % (q : ℤ) = (y - h) % (q : ℤ) :=
        Int.emod_emod_of_dvd _ (by exact_mod_cast hset.hqd)
      have h2 : (y - h) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hq0'
      have h3 : (q : ℤ) ∣ (m : ℤ) := by
        rw [hmz]; exact Int.dvd_of_emod_eq_zero (by rw [h1, h2])
      exact_mod_cast h3
    have hcong : y ≡ ((h + m : ℕ) : ℤ) [ZMOD p] := by
      push_cast; rw [hmz]
      have := Int.mod_modEq (y - h) p
      have h4 : y ≡ h + (y - h) [ZMOD p] := by rw [add_sub_cancel]
      exact h4.trans ((Int.ModEq.refl (h : ℤ)).add this.symm)
    rw [sZ_congr _ _ hcong, sZ_nat hp]
    have hθ := hzeroall m hmp
    unfold theta at hθ
    rw [if_pos hqm] at hθ
    exact hθ
  have hper : ∀ y : ℤ, sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) (y + (q : ℤ)) =
      sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) y := by
    intro y
    have hyq : y + (q : ℤ) ≡ y [ZMOD q] := by simp [Int.ModEq]
    by_cases hy : y ≡ (w : ℤ) [ZMOD q]
    · rw [hfw y hy, hfw (y + q) (hyq.trans hy)]
    · rw [hA2 _ (fun h' => hy (hyq.symm.trans h')), hA2 y hy, hA1]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hu : ftz ζ (fun a : ZMod p => sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) ((a.val : ℕ) : ℤ)) x₀ ≠ 0 := by
    rw [ftz_levelList hζ (redMat S₁ S₂ S₃) hh']
    exact mul_ne_zero (pow_ne_zero _ hζ0) hx₀
  have hx := ftz_of_per hζ hfp (q : ℤ) hper x₀ hu
  have hdvd : addOrderOf x₀ ∣ q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    simpa [nsmul_eq_mul, mul_comm] using hx
  have := Nat.le_of_dvd hq0 hdvd
  omega

end SkewRestorationClock.Domino
