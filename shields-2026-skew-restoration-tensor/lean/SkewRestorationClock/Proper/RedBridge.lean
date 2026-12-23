/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedBridgeTriple
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Proper.RedLeadShift
import SkewRestorationClock.Domino.LeadBridge7

/-!
# `lem:red-supply` from its inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`).

`lemRedSupply_of_inputs`: `LemRedSupply` follows from
* `LiftHorizonS` (`lem:lift-horizon` for contexts without `eq:generate`: the reflection of `Z`, `B₀`
  through degree `p + w + 1` and `eq:triple`),

The rest is proved: `red_induction` on the lists `F_a = Z_{a-h}`, `G_c = (B₀)_{c-b}`, the leading
lists of `lem:leading` (`leadCore_of_shift`), the generation of `d_*` by the active shifts, and the
conversion between `sLevel` on `ℕ` and the lists on `ℤ`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

theorem BlueIncrementVanishes.congr {q A : ℕ} {w h : ℤ} {K : Type*} [Field K]
    {R R' G G' : ℕ → ℤ → K} {Priv : ℤ → Prop} (hR : ∀ a < A, R a = R' a)
    (hG : ∀ c ≤ A, G c = G' c) (h0 : BlueIncrementVanishes q A w h R G Priv) :
    BlueIncrementVanishes q A w h R' G' Priv := by
  intro i j hi hj
  refine Eq.trans ?_ (h0 i j hi hj)
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA := Finset.mem_range.1 ha
  rw [← hR a haA, ← hG (A - a) (by omega)]

theorem lemRedSupply_of_inputs (hLH : LiftHorizonS) : LemRedSupply := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx A hA
  classical
  have hset := ctx.setting
  have hsh := hset.shift
  have hp2 := hsh.hp
  have hq2 := hsh.hq
  haveI : NeZero q := ⟨by omega⟩
  have hp0 : 0 < p := by omega
  obtain ⟨hx0, hxp, hθx⟩ := hset.least.1
  have hqd : q ∣ dStar (redMat S₁ S₂ S₃) h q :=
    q_dvd_dStar hsh.hqd (fun y h1 h2 h3 => (hsh.shiftMult y h1 h2 h3).1)
  have hdx : dStar (redMat S₁ S₂ S₃) h q ≤ x := dStar_le_active hx0 hxp hθx
  have hdq := hset.hdq
  have hbq := hsh.hbq
  set d := dStar (redMat S₁ S₂ S₃) h q with hd
  have hd2 : 2 * q ≤ d := by
    obtain ⟨m, hm⟩ := hqd
    have : 2 ≤ m := by
      by_contra hlt
      have : m ≤ 1 := by omega
      interval_cases m <;> omega
    nlinarith
  have hL0 : (0 : ℤ) ≤ L0 p w b x := by unfold L0; omega
  set Lmax : ℕ := (L0 p w b x).toNat with hLmax
  have hLmaxZ : (Lmax : ℤ) = L0 p w b x := Int.toNat_of_nonneg hL0
  have hAL : A ≤ Lmax := by omega
  have hbx : b < x := by omega
  have hFle : ∀ a ≤ Lmax, (a : ℤ) - h ≤ (p : ℤ) + w + 1 := fun a ha => by
    have : (a : ℤ) ≤ L0 p w b x := by omega
    unfold L0 at this; omega
  have hGle : ∀ c ≤ Lmax, (c : ℤ) - b ≤ (p : ℤ) + w + 1 := fun c hc => by
    have : (c : ℤ) ≤ L0 p w b x := by omega
    unfold L0 at this; omega
  obtain ⟨-, -, -, -, hZskew, hBskew, -, hTrip⟩ :=
    hLH p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift
  obtain ⟨α, hα1, hα2, hα3, hβ, hβleast, hβsum, hαsum, hdisj⟩ := leadCore_of_shift hsh
  let F : ℕ → ℤ → LambdaField := fun a =>
    if a ≤ Lmax then sZ p (redMat S₁ S₂ S₃) ((a : ℤ) - h) else fun _ => 0
  let G : ℕ → ℤ → LambdaField := fun c =>
    if c ≤ Lmax then sZ p (blueMat S₁ S₂ S₄) ((c : ℤ) - b) else fun _ => 0
  have hF0eq : F 0 = sZ p (redMat S₁ S₂ S₃) (-(h : ℤ)) := by
    simp only [F, Nat.zero_le, if_true, Nat.cast_zero, zero_sub]
  have hG0eq : G 0 = sZ p (blueMat S₁ S₂ S₄) (-(b : ℤ)) := by
    simp only [G, Nat.zero_le, if_true, Nat.cast_zero, zero_sub]
  have hFp : ∀ a x, F a (x + p) = F a x := fun a x => by
    simp only [F]; split_ifs
    · exact sZ_add_p _ _ _
    · rfl
  have hGp : ∀ c x, G c (x + p) = G c x := fun c x => by
    simp only [G]; split_ifs
    · exact sZ_add_p _ _ _
    · rfl
  have hFs : ∀ a y, F a ((w : ℤ) + h - a - y) = -F a y := fun a y => by
    simp only [F]; split_ifs with ha
    · exact sZ_skewTo hp0 hZskew (hFle a ha) (by
        rw [show (w : ℤ) + h - a - y + y = (w : ℤ) - ((a : ℤ) - h) by ring])
    · simp
  have hGs : ∀ c y, G c ((w : ℤ) + b - c - y) = -G c y := fun c y => by
    simp only [G]; split_ifs with hc
    · exact sZ_skewTo hp0 hBskew (hGle c hc) (by
        rw [show (w : ℤ) + b - c - y + y = (w : ℤ) - ((c : ℤ) - b) by ring])
    · simp
  have hFeq : ∀ a ≤ Lmax, F a = sZ p (redMat S₁ S₂ S₃) ((a : ℤ) - h) := fun a ha => by
    simp only [F, if_pos ha]
  have hGeq : ∀ c ≤ Lmax, G c = sZ p (blueMat S₁ S₂ S₄) ((c : ℤ) - b) := fun c hc => by
    simp only [G, if_pos hc]
  have hβ' : ∀ x, G 0 (x + q) = G 0 x := fun x => by rw [hG0eq]; exact hβ x
  have hβleast' : ∀ t : ℤ, (∀ y, G 0 (y + t) = G 0 y) → (q : ℤ) ∣ t := fun t ht => by
    apply hβleast
    rw [← hG0eq]; exact ht
  have hqmod : ∀ x : ℤ, x + q ≡ x [ZMOD q] := fun x => modEq_add_self x q
  have hF0' : ∀ x, ¬ x ≡ (w : ℤ) [ZMOD q] → F 0 (x + q) = F 0 x := fun x hx => by
    rw [hF0eq, hα2 _ hx, hα2 _ (fun h' => hx ((hqmod x).symm.trans h'))]
    exact hα1 x
  have hmbar0 : ∀ i, mbar p q (F 0) i = α i := fun i =>
    mbar_eq_of_split (hq := by omega) hsh.hqd hp0 (c := (w : ℤ) + h) (hFp 0) (fun y => by
      simpa using hFs 0 y) hα1 hαsum (fun y hy => by rw [hF0eq]; exact hα2 y hy) i
  have horth0' : cv (zl q (mbar p q (F 0))) (zl q (G 0)) = 0 := by
    have h1 : zl q (mbar p q (F 0)) = zl q α := by
      funext r; unfold zl; exact hmbar0 _
    rw [h1]
    refine cv_zero_of_disjoint hα1 hβ' ?_
    rw [hG0eq]; exact hdisj.symm
  have hΛ' : ∀ A' ≤ Lmax, 2 * (q : ℤ) ≤ (p : ℤ) + w + 1 + h + b - A' + 1 := fun A' hA' => by
    have : (A' : ℤ) ≤ L0 p w b x := by omega
    unfold L0 at this
    omega
  have hact' : ∀ A' ≤ Lmax, ∀ i j k : ℤ, i + j + k ≡ ((w : ℤ) + h + b - A') [ZMOD p] →
      ¬ i ≡ (w : ℤ) [ZMOD q] → ¬ k ≡ (w : ℤ) [ZMOD q] →
      (LowRep p ((p : ℤ) + w + 1 + h + b - A') i ∨ LowRep p ((p : ℤ) + w + 1 + h + b - A') j ∨
        LowRep p ((p : ℤ) + w + 1 + h + b - A') k) →
      ∑ a ∈ Finset.range (A' + 1), ysymZ (F a) (G (A' - a)) i j k = 0 := by
    intro A' hA' i j k h1 _ _ h4
    have hAl : (A' : ℤ) ≤ L0 p w b x := by omega
    have := hact_of_triple hp0 (w := w) (h := h) (b := b)
      (Z := redMat S₁ S₂ S₃) (B := blueMat S₁ S₂ S₄) hTrip (A := A')
      (by have := hFle A' hA'; omega) (by have := hGle A' hA'; omega) i j k h1 h4
    rw [← this]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haA := Finset.mem_range.1 ha
    rw [hFeq a (by omega), hGeq (A' - a) (by omega)]
  have hαw : α (w : ℤ) = 0 := by
    have := hα3 (w : ℤ)
    rw [show 2 * (w : ℤ) - w = w by ring] at this
    have h2 : (2 : LambdaField) * α w = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hxlow' : ∀ A' ≤ Lmax, LowRep p ((p : ℤ) + w + 1 + h + b - A') ((h : ℤ) + x) := fun A' hA' =>
    ⟨(h : ℤ) + x, Int.ModEq.refl _, by positivity, by
      have : (A' : ℤ) ≤ L0 p w b x := by omega
      unfold L0 at this
      omega⟩
  have hxΛ' : ∀ A' ≤ Lmax, (x : ℤ) ≤ ((p : ℤ) + w + 1 + h + b - A') + 1 := fun A' hA' => by
    have : (A' : ℤ) ≤ L0 p w b x := by omega
    unfold L0 at this
    omega
  have hRne : ∀ n : ℕ, 0 < n → n < p → theta (redMat S₁ S₂ S₃) h q n ≠ 0 →
      F 0 ((h : ℤ) + n) - mbar p q (F 0) ((h : ℤ) + n) ≠ 0 := by
    intro n hn0 hnp hnθ
    have hnq : q ∣ n := by
      by_contra hn'
      exact hnθ (by unfold theta; simp [hn'])
    rw [hmbar0, hF0eq]
    have hnqZ : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hnq
    have hαh : α ((h : ℤ) + n) = 0 := by
      have h1 : α ((h : ℤ) + n) = α (w : ℤ) := by
        refine per_eq_of_modEq hα1 ?_
        have : (h : ℤ) + n ≡ h [ZMOD q] :=
          Int.modEq_iff_dvd.2 (by rw [show (h : ℤ) - (h + n) = -n by ring]; exact dvd_neg.2 hnqZ)
        exact this.trans hsh.hhw
      rw [h1, hαw]
    rw [hαh, sub_zero]
    have := sZ_nat hp0 (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n)
    push_cast at this
    rw [this]
    intro h0
    apply hnθ
    unfold theta
    rw [if_pos hnq]; exact h0
  have hgen' : (d : ℤ) ∈ AddSubgroup.closure
      (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧
        F 0 ((h : ℤ) + n) - mbar p q (F 0) ((h : ℤ) + n) ≠ 0 ∧ (d : ℤ) ∣ n}) := by
    have hS := gcd_mem_closure
      ((insert p ((Finset.Ioo 0 p).filter fun x => theta (redMat S₁ S₂ S₃) h q x ≠ 0)))
    have hle : AddSubgroup.closure (((↑) : ℕ → ℤ) '' (((insert p ((Finset.Ioo 0 p).filter fun x =>
        theta (redMat S₁ S₂ S₃) h q x ≠ 0)) : Finset ℕ) : Set ℕ)) ≤ AddSubgroup.closure
        (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧
          F 0 ((h : ℤ) + n) - mbar p q (F 0) ((h : ℤ) + n) ≠ 0 ∧ (d : ℤ) ∣ n}) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨n, hn, rfl⟩
      apply AddSubgroup.subset_closure
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ioo] at hn
      rcases hn with rfl | ⟨⟨hn0, hnp⟩, hnθ⟩
      · exact Or.inl rfl
      · right
        exact ⟨by exact_mod_cast hn0, by exact_mod_cast hnp, hRne n hn0 hnp hnθ,
          by exact_mod_cast dStar_dvd_active hn0 hnp hnθ⟩
    exact hle hS
  have hE := red_induction (K := LambdaField) (p := p) (q := q) (d := d) (w := (w : ℤ))
    (h := (h : ℤ)) (b := (b : ℤ)) (Lmax := Lmax)
    { F := F, G := G, hp0 := hp0, hqp := hsh.hqd, hqd := hqd, hhw := hsh.hhw, hFp := hFp,
      hGp := hGp, hFs := hFs, hGs := hGs, hβ := hβ', hβleast := hβleast', hF0 := hF0',
      horth0 := horth0', hΛ := hΛ', hact := hact', hdp := dStar_dvd_p, x := x, hx0 := hx0,
      hdx := dStar_dvd_active hx0 hxp hθx, hθx := hRne x hx0 hxp hθx, hxlow := hxlow',
      hxΛ := hxΛ', hgen := hgen' }
    A hAL
  obtain ⟨hReg, hPer, -⟩ := hE
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩
  · have this : F A ((i : ℤ) + q) = F A (i : ℤ) := hReg (i : ℤ) hi
    rw [hFeq A hAL] at this
    have e1 := sZ_nat hp0 (redMat S₁ S₂ S₃) ((A : ℤ) - h) i
    have e2 := sZ_nat hp0 (redMat S₁ S₂ S₃) ((A : ℤ) - h) (i + q)
    push_cast at e2
    rw [← e1, ← e2]
    exact this
  · have this : G A ((i : ℤ) + d) = G A (i : ℤ) := hPer (i : ℤ) ⟨h1, h2⟩
    rw [hGeq A hAL] at this
    have e1 := sZ_nat hp0 (blueMat S₁ S₂ S₄) ((A : ℤ) - b) i
    have e2 := sZ_nat hp0 (blueMat S₁ S₂ S₄) ((A : ℤ) - b) (i + d)
    push_cast at e2
    rw [← e1, ← e2]
    exact this

end SkewRestorationClock.Proper
