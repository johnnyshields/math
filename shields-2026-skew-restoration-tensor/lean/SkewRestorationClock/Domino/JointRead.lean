/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointRead.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointCore
import SkewRestorationClock.Domino.OrderedLead6
import SkewRestorationClock.Domino.CopyShift

/-!
# `lem:joint-transfer`: the `B₀` data from a `SubgroupContext`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:triple`, `eq:level-skew`).

`jointBlue_of_ctx` builds `JointBlue` for the lists `F a = Z_{a-h}`, `A a = (B₀)_{-T-a}` of a
`SubgroupContext`: periodicity, regularity of `F a` at `g` (`Lv_reg`), skewness through degree
`p + w + 1` (`SubgroupContext.levelSkew`), low zeros, the active shifts and `d_*`, the period `d_*`
of the higher blue levels from the induction hypothesis (the four individual lists), and the
coefficient identity `blue_equation`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

/-- Reflection of a level list, in the form `LevelSkewTo` through degree `N`. -/
theorem lv_refl_to {w : ℕ} (hp : 0 < p) {N : ℤ} {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hSkew : LevelSkewTo N p w Z) {s : ℤ} (hs : -s ≤ N) :
    ∀ a b : ℤ, a + b ≡ (w : ℤ) + s [ZMOD p] → Lv p Z s a = - Lv p Z s b := by
  intro a b hab
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  unfold Lv sZ
  apply hSkew (-s) _ _ hs
  have ha : (((a % (p : ℤ)).toNat : ℕ) : ℤ) = a % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hb : (((b % (p : ℤ)).toNat : ℕ) : ℤ) = b % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  rw [ha, hb]
  have h1 : a % (p : ℤ) + b % p ≡ a + b [ZMOD p] :=
    (Int.mod_modEq a p).add (Int.mod_modEq b p)
  refine h1.trans (hab.trans ?_)
  rw [show (w : ℤ) - -s = (w : ℤ) + s by ring]

/-- A period `D` of the natural-argument list outside the simultaneous `g`-ends gives the same for
`Lv`, for every integer argument, when `g ∣ p`. -/
theorem lv_period_of_sim {g D w : ℕ} (hp : 0 < p) (hgp : g ∣ p)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℤ}
    (h : PeriodOutsideSim g D w M (-t)) :
    ∀ y : ℤ, ¬ SimEnd g w t y → Lv p M t (y + D) = Lv p M t y := by
  intro y hy
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  set i : ℕ := (y % (p : ℤ)).toNat with hi
  have hiy : (i : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hyi : y ≡ (i : ℤ) [ZMOD p] := by rw [hiy]; exact (Int.mod_modEq y p).symm
  have hyig : y ≡ (i : ℤ) [ZMOD g] := hyi.of_dvd (by exact_mod_cast hgp)
  have h1 : Lv p M t y = sLevel M (-t) i := by
    unfold Lv; rw [sLevel_eq_sZ hp]; exact sZ_congr M _ hyi
  have h2 : Lv p M t (y + D) = sLevel M (-t) (i + D) := by
    unfold Lv; rw [sLevel_eq_sZ hp]
    exact sZ_congr M _ (by push_cast; exact hyi.add_right _)
  rw [h1, h2]
  refine h i ?_
  rintro ⟨h3, h4⟩
  apply hy
  refine ⟨hyig.trans h3, ?_⟩
  have := h4.add_right t
  rw [show (i : ℤ) + -t + t = i by ring, zero_add] at this
  exact hyig.trans this

/-- `JointBase` for the lists `F a = Z_{a-h}` of a `SubgroupContext`. -/
theorem jointBase_of_ctx (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    {g L : ℕ} (hqg : q ∣ g) (hgd : g ∣ dStar (redMat S₁ S₂ S₃) h q)
    (hL : (L : ℤ) ≤ (p : ℤ) + w + 1 + h)
    (hreg : ∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h))
    {T : ℤ} (hT : 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T)
    (hLT : max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T) :
    JointBase p q g (dStar (redMat S₁ S₂ S₃) h q) w h x T L (indU S₁ S₂ S₃ S₄)
      (fun a y => Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - a) y) := by
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hDp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  have hgp : g ∣ p := hgd.trans hDp
  obtain ⟨hxact, hxmin⟩ := hs.least
  obtain ⟨hqx, hxh⟩ := hsh.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  obtain ⟨hsZ, -⟩ := ctx.levelSkew hThm
  have hth : ∀ n : ℕ, theta (redMat S₁ S₂ S₃) h q n ≠ 0 ↔
      (q ∣ n ∧ Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - ((0 : ℕ) : ℤ)) ((h : ℤ) + n) ≠ 0) := by
    intro n
    rw [theta_eq_Lv hp]
    by_cases hd : q ∣ n
    · simp only [hd, if_true, true_and, Nat.cast_zero, sub_zero, Nat.cast_add]
    · simp [hd]
  refine ⟨hp, hsh.hq, hqg, hgd, hDp, hs.hdq, hsh.hw, hsh.hhw, hxact.1, hxh, hL, hT,
    le_trans (le_max_left _ _) hLT, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLT,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLT,
    fun a y => Lv_period _ _ y, ?_, ?_, fun a y hy => Lv_zero_below _ _ y hp hy, ?_, ?_, ?_, ?_⟩
  · intro a ha y hy
    have hreg' : RegularLevel g w (redMat S₁ S₂ S₃) (-(((h : ℤ) - a))) := by
      have := hreg a ha
      rwa [show -((h : ℤ) - a) = (a : ℤ) - h by ring]
    exact Lv_reg hp hgp hreg' y hy
  · intro a ha y z hyz
    exact lv_refl_to hp hsZ (s := (h : ℤ) - a) (by omega) y z hyz
  · exact ⟨hqx, ((hth x).mp hxact.2.2).2⟩
  · intro n hn hnx hqn
    by_contra hne
    have hact : ActiveShift (redMat S₁ S₂ S₃) h q n :=
      ⟨hn, by omega, (hth n).mpr ⟨hqn, hne⟩⟩
    have := hxmin n hact
    omega
  · intro n h0 hnp hqn hne
    exact (hsh.shiftMult n h0 hnp ((hth n).mpr ⟨hqn, hne⟩)).2
  · unfold dStar
    congr 2
    ext n
    simp only [Finset.mem_filter]
    rw [hth n]

/-- A level list read at an integer argument is the list at its residue. -/
theorem Lv_mod (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (t y : ℤ) :
    Lv p M t y = Lv p M t (((y % (p : ℤ)).toNat : ℕ) : ℤ) := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  unfold Lv
  refine sZ_congr M _ ?_
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]
  exact (Int.mod_modEq y p).symm

theorem sum_range_eq_of_zero {K : Type*} [AddCommMonoid K] (G : ℕ → K) (m n M : ℕ) (hm : M < m)
    (hn : M < n) (hG : ∀ a, M < a → G a = 0) :
    ∑ a ∈ Finset.range m, G a = ∑ a ∈ Finset.range n, G a := by
  have h1 : ∑ a ∈ Finset.range (M + 1), G a = ∑ a ∈ Finset.range m, G a :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun a ha hna => hG a (by
      simp only [Finset.mem_range] at ha hna; omega)
  have h2 : ∑ a ∈ Finset.range (M + 1), G a = ∑ a ∈ Finset.range n, G a :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun a ha hna => hG a (by
      simp only [Finset.mem_range] at ha hna; omega)
  rw [← h1, h2]

/-- **The `B₀` data of a `SubgroupContext`.** -/
theorem jointBlue_of_ctx (hThm : ThmPitch) {r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    {g L : ℕ} (hqg : q ∣ g) (hgd : g ∣ dStar (redMat S₁ S₂ S₃) h q)
    (hL : (L : ℤ) ≤ (p : ℤ) + w + 1 + h)
    (hreg : ∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h))
    {T : ℤ} (hT : 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T)
    (hLT : max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T)
    (hhigh : ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ T' : ℤ, T < T' →
      PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T')) :
    JointBlue p q g (dStar (redMat S₁ S₂ S₃) h q) w h x T L (indU S₁ S₂ S₃ S₄)
      (fun a y => Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - a) y)
      (fun a y => Lv p (blueMat S₁ S₂ S₄) (T + a) y) := by
  have base := jointBase_of_ctx hThm ctx hqg hgd hL hreg hT hLT
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hDp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  have hgp : g ∣ p := hgd.trans hDp
  obtain ⟨hxact, hxmin⟩ := hs.least
  obtain ⟨-, hsB⟩ := ctx.levelSkew hThm
  have hDle : dStar (redMat S₁ S₂ S₃) h q ≤ p := Nat.le_of_dvd hp hDp
  have hm1 : S₁ = S₁ ∨ S₁ = S₂ ∨ S₁ = S₃ ∨ S₁ = S₄ := Or.inl rfl
  have hm4 : S₄ = S₁ ∨ S₄ = S₂ ∨ S₄ = S₃ ∨ S₄ = S₄ := Or.inr (Or.inr (Or.inr rfl))
  have hM1 := mem_four_of hm1
  have hM4 := mem_four_of hm4
  have hblue : ∀ t y : ℤ, Lv p (blueMat S₁ S₂ S₄) t y =
      Lv p (indOp S₁ S₁ S₂) t y - Lv p (indOp S₄ S₁ S₂) t y := fun t y => by
    rw [Lv_ctp S₁ S₂ S₄ t y]; ring
  refine ⟨base, fun a y => Lv_period _ _ y, fun a y hy => Lv_zero_below _ _ y hp hy, ?_, ?_, ?_, ?_⟩
  · intro a ha y
    rw [hblue, Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM1 (by omega) y,
      Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM4 (by omega) y, sub_zero]
  · intro a y z hyz
    exact lv_refl_to hp hsB (s := T + a) (by omega) y z hyz
  · intro a ha1 haL y hy
    rw [hblue, hblue]
    have e1 := lv_period_of_sim (g := g) (D := dStar (redMat S₁ S₂ S₃) h q) (w := w) hp hgp
      (hhigh _ hM1 (T + a) (by omega)) y hy
    have e4 := lv_period_of_sim (g := g) (D := dStar (redMat S₁ S₂ S₃) h q) (w := w) hp hgp
      (hhigh _ hM4 (T + a) (by omega)) y hy
    rw [e1, e4]
  · intro i j k hi0 hiLT hip hsum
    lift i to ℕ using hi0
    set D := dStar (redMat S₁ S₂ S₃) h q with hD
    have hqD : q < D := hs.hdq
    have hq2 : 2 * q ≤ D := two_mul_le_of_dvd_lt (by have := hsh.hq; omega) hqD (hqg.trans hgd)
    have hDx : D ≤ x := dStar_le_active hxact.1 hxact.2.1 hxact.2.2
    have hxp := hxact.2.1
    have hDlt : D < p := by omega
    have hD0 : 0 < D := by omega
    have hD2 : 2 * D ≤ p := two_mul_le_of_dvd_lt hD0 hDlt hDp
    have hbq := hsh.hbq
    have hTb : (b : ℤ) - T ≤ (p : ℤ) + w + 1 + h := by omega
    have hT' : -T ≤ (p : ℤ) + w + 1 := by omega
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    set jn : ℕ := (j % (p : ℤ)).toNat with hjn
    set kn : ℕ := (k % (p : ℤ)).toNat with hkn
    have hjn' : (jn : ℤ) = j % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hkn' : (kn : ℤ) = k % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hsum' : (i : ℤ) + jn + kn ≡ (w : ℤ) + h + T [ZMOD p] := by
      refine Int.ModEq.trans ?_ hsum
      rw [hjn', hkn']
      exact ((Int.ModEq.refl _).add (Int.mod_modEq j p)).add (Int.mod_modEq k p)
    have key := blue_equation hThm ctx T i jn kn hsum' hTb hT'
      (Or.inl (by omega))
    -- the vanishing of the lists beyond `L` and beyond reach `b`
    have hLn : ∀ (a : ℕ) (n : ℕ), L < a → sLevel (blueMat S₁ S₂ S₄) (-(T : ℤ) - a) n = 0 := by
      intro a n ha
      have := Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM1 (t := T + a) (by omega) (n : ℤ)
      have h4 := Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM4 (t := T + a) (by omega) (n : ℤ)
      have e : Lv p (blueMat S₁ S₂ S₄) (T + a) (n : ℤ) = 0 := by rw [hblue, this, h4, sub_zero]
      unfold Lv at e
      rw [sZ_nat hp] at e
      rwa [show -(T + (a : ℤ)) = -(T : ℤ) - a by ring] at e
    have hBn : ∀ (a : ℕ) (n : ℕ), (b : ℤ) < T + a → sLevel (blueMat S₁ S₂ S₄) (-(T : ℤ) - a) n = 0 := by
      intro a n ha
      have := B_Lv_zeroS ctx.toShift ha (n : ℤ)
      unfold Lv at this
      rw [sZ_nat hp] at this
      rwa [show -(T + (a : ℤ)) = -(T : ℤ) - a by ring] at this
    have hterm : ∀ a : ℕ,
        ysymZ (fun y => Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - a) y)
          (fun y => Lv p (blueMat S₁ S₂ S₄) (T + a) y) (i : ℤ) j k =
        ysym (sLevel (redMat S₁ S₂ S₃) ((a : ℤ) - h)) (sLevel (blueMat S₁ S₂ S₄) (-(T : ℤ) - a))
          i jn kn := by
      intro a
      unfold ysymZ ysym
      beta_reduce
      rw [Lv_mod hp (redMat S₁ S₂ S₃) _ j, Lv_mod hp (redMat S₁ S₂ S₃) _ k,
        Lv_mod hp (blueMat S₁ S₂ S₄) _ j, Lv_mod hp (blueMat S₁ S₂ S₄) _ k]
      simp only [Lv, sZ_nat hp, ← hjn, ← hkn, neg_sub, show -(T + (a : ℤ)) = -(T : ℤ) - a by ring]
    simp only [hterm]
    by_cases hbT : 0 ≤ (b : ℤ) - T
    · have himg : Finset.Icc (-(h : ℤ)) (-(h : ℤ) - T + b) =
          (Finset.range (((b : ℤ) - T).toNat + 1)).image (fun a : ℕ => (a : ℤ) - h) := by
        ext v
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(v + h).toNat, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩
          constructor <;> omega
      rw [himg, Finset.sum_image (fun a _ b _ hab => by simpa using hab)] at key
      have hkey : ∀ a : ℕ,
          ysym (sLevel (redMat S₁ S₂ S₃) ((a : ℤ) - h))
            (sLevel (blueMat S₁ S₂ S₄) (-(h : ℤ) - T - ((a : ℤ) - h))) i jn kn =
          ysym (sLevel (redMat S₁ S₂ S₃) ((a : ℤ) - h))
            (sLevel (blueMat S₁ S₂ S₄) (-(T : ℤ) - a)) i jn kn := by
        intro a
        rw [show -(h : ℤ) - T - ((a : ℤ) - h) = -(T : ℤ) - a by ring]
      simp only [hkey] at key
      rw [← key]
      refine sum_range_eq_of_zero _ (L + 1) (((b : ℤ) - T).toNat + 1) (min L ((b : ℤ) - T).toNat)
        (by omega) (by omega) fun a ha => ?_
      unfold ysym
      by_cases haL : L < a
      · simp [hLn a _ haL]
      · have : (b : ℤ) < T + a := by omega
        simp [hBn a _ this]
    · refine Finset.sum_eq_zero fun a _ => ?_
      unfold ysym
      have : (b : ℤ) < T + a := by omega
      simp [hBn a _ this]

end SkewRestorationClock.Domino
