/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CostStep.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CostData

/-!
# The first-order sums of the real-space identity

With the data of `Comp2CostData`, `S1 c x b y E` is the first order of `eq:private-bracket` at the
columns `j = c + g x` (outputs of `Λ`) and `l = b + g y` (inputs of `P`):
`S1 = Σ_a R_a^c(x) (V_{E-a}^b(y) - V_{E-a}^b(y + x + s))`.

* `S1_lt`: below the current cost every retained coefficient preserves its level, so `S1 = 0`.
* `S1_cost`: at the current cost, `S1` is the first sum of the reduced bracket on the row
  `i = C + j + l`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

/-- The first order of the real-space identity, with the unmodified `R`. -/
noncomputable def S1 (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g n T b : ℕ) [NeZero n] (σ : ℤ)
    (c : Fin g) (x : ZMod n) (b' : Fin g) (y : ZMod n) (E : ℤ) : LambdaField :=
  ∑ a ∈ Finset.Icc (-((g * n : ℕ) : ℤ)) (b : ℤ),
    R0 P Q g n b c a x * (Vv P g n T σ b' (E - a) y - Vv P g n T σ b' (E - a) (y + x + sh g n c a))

theorem jj_lt {g n : ℕ} [NeZero n] (c : Fin g) (x : ZMod n) : jj g n c x < g * n := by
  unfold jj
  have h1 := c.2
  have h2 := ZMod.val_lt x
  nlinarith

/-- When `R_a^c(x) ≠ 0`, the output `k = j + a` is a multiple of `g` in `[0, b]`. -/
theorem R0_ne {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n b : ℕ} [NeZero n] {c : Fin g}
    {a : ℤ} {x : ZMod n} (h : R0 P Q g n b c a x ≠ 0) :
    (g : ℤ) ∣ ((c : ℕ) : ℤ) + a ∧ 0 ≤ (jj g n c x : ℤ) + a ∧ (jj g n c x : ℤ) + a ≤ b ∧
      R0 P Q g n b c a x = lamEnt P Q ((jj g n c x : ℤ) + a).toNat (jj g n c x) := by
  unfold R0 at h ⊢
  by_cases hc : (g : ℤ) ∣ ((c : ℕ) : ℤ) + a ∧ 0 ≤ (jj g n c x : ℤ) + a ∧
      (jj g n c x : ℤ) + a ≤ b
  · rw [if_pos hc]; exact ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
  · rw [if_neg hc] at h; exact absurd rfl h

theorem dvd_k {g n : ℕ} [NeZero n] (c : Fin g) (x : ZMod n) {a : ℤ}
    (h : (g : ℤ) ∣ ((c : ℕ) : ℤ) + a) : (g : ℤ) ∣ (jj g n c x : ℤ) + a := by
  unfold jj
  have h2 : (g : ℤ) ∣ (g : ℤ) * (x.val : ℤ) := dvd_mul_right _ _
  have := dvd_add h h2
  convert this using 1; push_cast; ring

/-- Below the current cost the first order vanishes. -/
theorem S1_lt (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b : ℕ} [NeZero n]
    (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) {C : ℤ}
    (hIH : CostIH P Q g (g * n) T b C) (c : Fin g) (x : ZMod n) (b' : Fin g) (y : ZMod n)
    {E : ℤ} (hE : E < C) : S1 P Q g n T b σ c x b' y E = 0 := by
  unfold S1
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hR : R0 P Q g n b c a x = 0
  · rw [hR, zero_mul]
  obtain ⟨hga, ha0, hab, hRe⟩ := R0_ne hR
  set k := ((jj g n c x : ℤ) + a).toNat with hk
  have hkz : (k : ℤ) = (jj g n c x : ℤ) + a := Int.toNat_of_nonneg ha0
  have hgk : g ∣ k := by
    have := dvd_k (n := n) c x hga
    rw [← hkz] at this
    exact_mod_cast this
  have ha : a = (k : ℤ) - jj g n c x := by omega
  have hbr := Vdiff hp hJ hσ c b' x y hgk (E - a)
  rw [← ha] at hbr
  rw [hbr]
  by_cases hcv : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((E - a) - σ) ∧ E - a ≤ T
  · rw [if_pos hcv]
    have hLP := hIH k (jj g n c x) (E - a) hgk (by omega) (jj_lt c x)
      (by rw [hRe] at hR; exact hR) hcv.2 (by omega)
    have := hLP (jj g n b' y) (by
      unfold jj; exact priv_of_cong hσ b' (E - a) hcv.1 y.val)
    rw [this, sub_self, mul_zero]
  · rw [if_neg hcv, mul_zero]

theorem cong_equiv {g : ℕ} (c b' : Fin g) {a : ℤ} (hga : (g : ℤ) ∣ ((c : ℕ) : ℤ) + a) (E σ : ℤ) :
    (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((E - a) - σ) ↔ (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + E - σ := by
  constructor
  · intro h
    have := dvd_add h hga
    convert this using 1; ring
  · intro h
    have := dvd_sub h hga
    convert this using 1; ring

/-- A congruence class that does not match kills the first order. -/
theorem S1_cong_fail (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b : ℕ}
    [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) (c : Fin g)
    (x : ZMod n) (b' : Fin g) (y : ZMod n) (E : ℤ)
    (hE : ¬ (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + E - σ) : S1 P Q g n T b σ c x b' y E = 0 := by
  unfold S1
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hR : R0 P Q g n b c a x = 0
  · rw [hR, zero_mul]
  obtain ⟨hga, ha0, hab, hRe⟩ := R0_ne hR
  set k := ((jj g n c x : ℤ) + a).toNat with hk
  have hkz : (k : ℤ) = (jj g n c x : ℤ) + a := Int.toNat_of_nonneg ha0
  have hgk : g ∣ k := by
    have := dvd_k (n := n) c x hga
    rw [← hkz] at this
    exact_mod_cast this
  have ha : a = (k : ℤ) - jj g n c x := by omega
  have hbr := Vdiff hp hJ hσ c b' x y hgk (E - a)
  rw [← ha] at hbr
  rw [hbr, if_neg (fun h => hE ((cong_equiv c b' hga E σ).1 h.1)), mul_zero]

/-- **The first order at the current cost** is the first sum of the reduced bracket on the row
`i = C + j + l`. -/
theorem S1_cost (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b : ℕ}
    [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) (c : Fin g)
    (x : ZMod n) (b' : Fin g) (y : ZMod n) {C : ℤ}
    (hσc : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + C - σ)
    (hi : 0 ≤ C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)) :
    S1 P Q g n T b σ c x b' y C =
      ∑ k ∈ (Finset.range (b + 1)).filter (fun k => g ∣ k),
        (if (jj g n c x : ℤ) + C ≤ k + T then
          lamEnt P Q k (jj g n c x) *
            brk P (C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat k (jj g n b' y) else 0) := by
  set iN := (C + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat with hiN
  have hiNz : (iN : ℤ) = C + (jj g n c x : ℤ) + (jj g n b' y : ℤ) := Int.toNat_of_nonneg hi
  have hgm : g ∣ g * n := dvd_mul_right _ _
  have hg0 : 0 < g := by have := c.2; omega
  have hmpos : 0 < g * n := Nat.mul_pos hg0 (Nat.pos_of_ne_zero (NeZero.ne n))
  -- the value of the term at the output `k`
  have term_val : ∀ k : ℕ, g ∣ k → k ≤ b →
      R0 P Q g n b c ((k : ℤ) - jj g n c x) x *
        (Vv P g n T σ b' (C - ((k : ℤ) - jj g n c x)) y -
          Vv P g n T σ b' (C - ((k : ℤ) - jj g n c x)) (y + x + sh g n c ((k : ℤ) - jj g n c x))) =
      (if (jj g n c x : ℤ) + C ≤ k + T then
        lamEnt P Q k (jj g n c x) * brk P iN k (jj g n b' y) else 0) := by
    intro k hgk hkb
    have hk0 : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((k : ℤ) - jj g n c x) := by
      unfold jj
      have hk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hgk
      have h2 : (g : ℤ) ∣ (g : ℤ) * (x.val : ℤ) := dvd_mul_right _ _
      have := dvd_sub hk' h2
      convert this using 1; push_cast; ring
    have hR : R0 P Q g n b c ((k : ℤ) - jj g n c x) x = lamEnt P Q k (jj g n c x) := by
      unfold R0
      rw [if_pos ⟨hk0, by omega, by omega⟩]
      congr 1
      omega
    rw [hR, Vdiff hp hJ hσ c b' x y hgk]
    have hcv : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((C - ((k : ℤ) - jj g n c x)) - σ) :=
      (cong_equiv c b' hk0 C σ).2 hσc
    have hv : (iN : ℤ) - k - (jj g n b' y : ℤ) = C - ((k : ℤ) - jj g n c x) := by omega
    by_cases hT : (jj g n c x : ℤ) + C ≤ k + T
    · rw [if_pos hT, if_pos ⟨hcv, by omega⟩, brk_eq_sLevel hp, hv]
    · rw [if_neg hT, if_neg (fun h => hT (by omega)), mul_zero]
  unfold S1
  have hjl := jj_lt (n := n) c x
  have hkdata : ∀ a : ℤ, R0 P Q g n b c a x ≠ 0 →
      g ∣ ((jj g n c x : ℤ) + a).toNat ∧ ((jj g n c x : ℤ) + a).toNat ≤ b ∧
        a = ((((jj g n c x : ℤ) + a).toNat : ℕ) : ℤ) - jj g n c x := by
    intro a hR
    obtain ⟨hga, ha0, hab, -⟩ := R0_ne hR
    have hkz : ((((jj g n c x : ℤ) + a).toNat : ℕ) : ℤ) = (jj g n c x : ℤ) + a :=
      Int.toNat_of_nonneg ha0
    refine ⟨?_, by omega, by omega⟩
    have := dvd_k (n := n) c x hga
    rw [← hkz] at this
    exact_mod_cast this
  refine Finset.sum_bij_ne_zero (fun a _ _ => ((jj g n c x : ℤ) + a).toNat) ?_ ?_ ?_ ?_
  · intro a _ hne
    have hR := left_ne_zero_of_mul hne
    obtain ⟨h1, h2, -⟩ := hkdata a hR
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1⟩
  · intro a1 _ h1 a2 _ h2 h12
    have hR1 := left_ne_zero_of_mul h1
    have hR2 := left_ne_zero_of_mul h2
    obtain ⟨-, -, e1⟩ := hkdata a1 hR1
    obtain ⟨-, -, e2⟩ := hkdata a2 hR2
    rw [e1, e2, h12]
  · intro k hk hne
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have hkb : k ≤ b := by have := Finset.mem_range.1 hk1; omega
    have hval := term_val k hk2 hkb
    refine ⟨(k : ℤ) - jj g n c x, ?_, ?_, ?_⟩
    · refine Finset.mem_Icc.2 ⟨?_, by omega⟩
      have : (0 : ℤ) ≤ k := by positivity
      have h3 : (jj g n c x : ℤ) < ((g * n : ℕ) : ℤ) := by exact_mod_cast hjl
      omega
    · rw [hval]; exact hne
    · omega
  · intro a _ hne
    have hR := left_ne_zero_of_mul hne
    obtain ⟨h1, h2, e1⟩ := hkdata a hR
    have := term_val _ h1 h2
    rw [← e1] at this
    exact this

theorem sLevel_neg_out (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (u : ℕ) (v : ℤ)
    (h : (u : ℤ) + v < 0) : sLevel P v u = 0 := by
  unfold sLevel
  rw [if_neg]
  have := Nat.mod_le u p
  omega

/-- A negative row kills the first order. -/
theorem S1_neg (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b : ℕ} [NeZero n]
    (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) (c : Fin g)
    (x : ZMod n) (b' : Fin g) (y : ZMod n) {C : ℤ}
    (hi : C + (jj g n c x : ℤ) + (jj g n b' y : ℤ) < 0) :
    S1 P Q g n T b σ c x b' y C = 0 := by
  unfold S1
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hR : R0 P Q g n b c a x = 0
  · rw [hR, zero_mul]
  obtain ⟨hga, ha0, hab, hRe⟩ := R0_ne hR
  set k := ((jj g n c x : ℤ) + a).toNat with hk
  have hkz : (k : ℤ) = (jj g n c x : ℤ) + a := Int.toNat_of_nonneg ha0
  have hgk : g ∣ k := by
    have := dvd_k (n := n) c x hga
    rw [← hkz] at this
    exact_mod_cast this
  have ha : a = (k : ℤ) - jj g n c x := by omega
  have hbr := Vdiff hp hJ hσ c b' x y hgk (C - a)
  rw [← ha] at hbr
  rw [hbr]
  by_cases hcv : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((C - a) - σ) ∧ C - a ≤ T
  · rw [if_pos hcv, sLevel_neg_out P _ _ (by omega), sLevel_neg_out P _ _ (by omega)]
    simp
  · rw [if_neg hcv, mul_zero]

theorem sum_S1 {g n T b : ℕ} [NeZero n] {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {σ : ℤ}
    (c b' : Fin g) (x y : ZMod n) (E : ℤ) :
    ∑ a ∈ Finset.Icc (-((g * n : ℕ) : ℤ)) (b : ℤ),
      (Rm P Q g n b c a x * (Vv P g n T σ b' (E - a) y - Vv P g n T σ b' (E - a) (y + x + sh g n c a)) +
        Rm P Q g n b b' a y * (Vv P g n T σ c (E - a) x - Vv P g n T σ c (E - a) (x + y + sh g n b' a))) =
      S1 P Q g n T b σ c x b' y E + S1 P Q g n T b σ b' y c x E := by
  unfold S1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ (c b' : Fin g) (x y : ZMod n),
      Rm P Q g n b c a x * (Vv P g n T σ b' (E - a) y - Vv P g n T σ b' (E - a) (y + x + sh g n c a)) =
      R0 P Q g n b c a x * (Vv P g n T σ b' (E - a) y - Vv P g n T σ b' (E - a) (y + x + sh g n c a)) := by
    intro c b' x y
    unfold Rm
    by_cases hx : x = -(sh g n c a)
    · have : y + x + sh g n c a = y := by rw [hx]; ring
      rw [this, sub_self, mul_zero, mul_zero]
    · rw [if_neg hx, sub_zero]
  rw [h1 c b' x y, h1 b' c y x]

/-- **The real-space identity** through the current cost, from the reduced bracket equations. -/
theorem hB_fourier (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n T b : ℕ}
    [NeZero n] (hJ : PrivJoint g (g * n) P (T : ℤ)) {σ : ℤ} (hσ : ¬ (g : ℤ) ∣ σ) {C : ℤ}
    (hIH : CostIH P Q g (g * n) T b C)
    (hrow : ∀ j l i : ℕ, j < g * n → l < g * n → (i : ℤ) = C + j + l → ¬ g ∣ i →
      ReducedRow P Q g b T C j l i)
    (x y : ZMod n) (c b' : Fin g) (E : ℤ) (hE : E ≤ C) :
    ∑ a ∈ Finset.Icc (-((g * n : ℕ) : ℤ)) (b : ℤ),
      (Rm P Q g n b c a x * (Vv P g n T σ b' (E - a) y - Vv P g n T σ b' (E - a) (y + x + sh g n c a)) +
        Rm P Q g n b b' a y * (Vv P g n T σ c (E - a) x - Vv P g n T σ c (E - a) (x + y + sh g n b' a))) =
      0 := by
  rw [sum_S1]
  rcases lt_or_eq_of_le hE with hlt | rfl
  · rw [S1_lt hp hJ hσ hIH c x b' y hlt, S1_lt hp hJ hσ hIH b' y c x hlt, add_zero]
  · by_cases hσc : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + E - σ
    · have hσc' : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((c : ℕ) : ℤ) + E - σ := by
        convert hσc using 1; ring
      by_cases hi : 0 ≤ E + (jj g n c x : ℤ) + (jj g n b' y : ℤ)
      · have hi' : 0 ≤ E + (jj g n b' y : ℤ) + (jj g n c x : ℤ) := by omega
        rw [S1_cost hp hJ hσ c x b' y hσc hi, S1_cost hp hJ hσ b' y c x hσc' hi',
          ← Finset.sum_add_distrib]
        have heq : (E + (jj g n b' y : ℤ) + (jj g n c x : ℤ)).toNat =
            (E + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat := by
          congr 1; ring
        rw [heq]
        set iN := (E + (jj g n c x : ℤ) + (jj g n b' y : ℤ)).toNat with hiN
        have hiNz : (iN : ℤ) = E + (jj g n c x : ℤ) + (jj g n b' y : ℤ) := Int.toNat_of_nonneg hi
        have hpriv : ¬ g ∣ iN := by
          intro h
          apply hσ
          have h1 : (g : ℤ) ∣ (iN : ℤ) := Int.natCast_dvd_natCast.2 h
          rw [hiNz] at h1
          have h2 : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((b' : ℕ) : ℤ) + E - σ := hσc
          have h3 : (g : ℤ) ∣ (g : ℤ) * ((x.val : ℤ) + y.val) := dvd_mul_right _ _
          have h4 := dvd_sub (dvd_sub h1 h2) h3
          convert h4 using 1
          unfold jj; push_cast; ring
        exact hrow (jj g n c x) (jj g n b' y) iN (jj_lt c x) (jj_lt b' y) hiNz hpriv
      · rw [S1_neg hp hJ hσ c x b' y (by omega), S1_neg hp hJ hσ b' y c x (by omega), add_zero]
    · have hσc' : ¬ (g : ℤ) ∣ ((b' : ℕ) : ℤ) + ((c : ℕ) : ℤ) + E - σ := by
        intro h; apply hσc; convert h using 1; ring
      rw [S1_cong_fail hp hJ hσ c x b' y E hσc, S1_cong_fail hp hJ hσ b' y c x E hσc', add_zero]

end SkewRestorationClock.Compensation
