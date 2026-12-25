/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.LagMarker
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The lag corner

The last assertion of `lem:lag-corner` of `shields-2026-skew-existence-ayb.tex`, from the two
head assertions before it: the first word has a cut after `m = D + ω`, `ω < D`, and on the
positions `[D, m]` the two words differ by one change (one added input or one dropped test).

**Differs from the paper's route.**  The balanced square and `lem:head-rank` are not used.  On
`[D, m]` the common tests have a one-dimensional homogeneous space on the union of the inputs, so
the difference of the two inputs is its value at `D` times a list in letters below `D`; hence so
is every log coefficient, and one derivative in `h_m` finishes.
-/

namespace SkewExistenceAyb.Coefficient

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X)

/-- At a cut `m` of a word, a list supported on its inputs in `[D, m]` and annihilated by its
tests there vanishes. -/
theorem window_unique {F : Diagram} (hF : IsConnectedSkew F) {D m : ℕ} (hD : 0 < D)
    (hm : IsCut F m) (v : ℕ → HField) (supp : ∀ k, v k ≠ 0 → D ≤ k ∧ k ≤ m ∧ k ∈ boundaryY F)
    (test : ∀ x ∈ boundaryX F, D ≤ x → x ≤ m → heat v x = 0) : ∀ k, v k = 0 := by
  obtain ⟨P, hP, hPs, hPw, -⟩ := exists_prefix hF hm
  have low : ∀ k < D, v k = 0 := fun k hk => by
    by_contra c
    exact absurd (supp k c).1 (by omega)
  have hin : IsInput P (fun i => uA hP i + v i) := by
    refine ⟨fun k hk => ?_, ?_, fun x hx hxs => ?_⟩
    · rw [(isInput_uA hP).support k hk, zero_add]
      by_contra c
      obtain ⟨-, hkm, hkY⟩ := supp k c
      apply hk
      simp only [boundaryY, mem_filter, mem_range] at hkY ⊢
      exact ⟨by omega, by rw [(hPw k hkm).2]; exact hkY.2⟩
    · simp only [uA_zero, low 0 hD, add_zero]
    · have hxm : x ≤ m := by
        have h1 := hx
        simp only [boundaryX, mem_filter, mem_range] at h1
        omega
      have e : heat (fun i => uA hP i + v i) x = heat (uA hP) x + heat v x := by
        simp only [heat, mul_add, sum_add_distrib]
      rw [e, (isInput_uA hP).test x hx hxs, zero_add]
      rcases Nat.lt_or_ge x D with h | h
      · refine sum_eq_zero fun y hy => ?_
        rw [low y (by have := mem_range.mp hy; omega), mul_zero]
      refine test x ?_ h hxm
      simp only [boundaryX, mem_filter, mem_range] at hx ⊢
      have hxF := hm.1
      exact ⟨by omega, by rw [← (hPw x hxm).1]; exact hx.2⟩
  intro k
  have := congrFun (eq_uA hP hin) k
  exact add_left_cancel (this.trans (add_zero _).symm)

theorem constantCoeff_uS_one {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (uS hA) = 1 := by
  rw [uS, PowerSeries.constantCoeff_mk, uA_zero]

/-- The number of changes on `[D, m]`: inputs of `G` which are not inputs of `F`, and tests of
`F` which are not tests of `G`. -/
noncomputable def changes (F G : Diagram) (D m : ℕ) : ℕ :=
  ((boundaryY G).filter (fun k => D ≤ k ∧ k ≤ m) \ (boundaryY F)).card
    + ((boundaryX F).filter (fun k => D ≤ k ∧ k ≤ m) \ (boundaryX G)).card

/-- With one change on `[D, m]` the difference of the two inputs there is its value at `D` times
a list in letters below `D`. -/
theorem union_line {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hspan : span F = span G) {D m : ℕ} (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (hm : IsCut F m) (low : ∀ i < D, uA hF i = uA hG i) (ne : uA hF D ≠ uA hG D)
    (one : changes F G D m = 1) :
    ∃ e : ℕ → HField, (∀ (a : ℕ+), D ≤ a → ∀ k, dh a (e k) = 0) ∧ e D = 1 ∧
      ∀ k ≤ m, uA hG k - uA hF k = (uA hG D - uA hF D) * e k := by
  classical
  have hmF := hm.1
  set SF := boundaryY F with hSF
  set SG := boundaryY G with hSG
  set QF := boundaryX F with hQF
  set QG := boundaryX G with hQG
  -- the space of homogeneous lists on the union
  let W : (ℕ → HField) → Prop := fun v =>
    (∀ k, v k ≠ 0 → D ≤ k ∧ k ≤ m ∧ (k ∈ SF ∨ k ∈ SG)) ∧
      ∀ x, x ∈ QF → x ∈ QG → D ≤ x → x ≤ m → heat v x = 0
  set Δ : ℕ → HField := fun k => if k ≤ m then uA hG k - uA hF k else 0 with hΔ
  have hΔD : Δ D ≠ 0 := by
    simp only [hΔ, ite_eq_left hDm]
    exact sub_ne_zero.mpr (Ne.symm ne)
  have hΔW : W Δ := by
    refine ⟨fun k hk => ?_, fun x hxF hxG hDx hxm => ?_⟩
    · simp only [hΔ] at hk
      split_ifs at hk with hkm
      swap
      · exact absurd rfl hk
      refine ⟨?_, hkm, ?_⟩
      · by_contra c
        exact hk (by rw [low k (by omega), sub_self])
      · by_contra c
        rw [not_or] at c
        exact hk (by rw [(isInput_uA hF).support k c.1, (isInput_uA hG).support k c.2, sub_self])
    · have e : heat Δ x = heat (uA hG) x - heat (uA hF) x := by
        unfold heat
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.mp hy
        simp only [hΔ, ite_eq_left (show y ≤ m by omega), mul_sub]
      rw [e, (isInput_uA hG).test x hxG (by omega), (isInput_uA hF).test x hxF (by omega),
        sub_self]
  -- the single coordinate which detects a member of `W`
  have key : ∀ v w : ℕ → HField, W v → W w → v D = 0 → w D ≠ 0 → ∀ k, v k = 0 := by
    intro v w hv hw hvD hwD
    obtain ⟨φ, φsub, φzero⟩ : ∃ φ : (ℕ → HField) → HField,
        (∀ a b : HField, ∀ v w : ℕ → HField,
          φ (fun k => a * v k - b * w k) = a * φ v - b * φ w) ∧
        ∀ u, W u → φ u = 0 → ∀ k, u k = 0 := by
      have uniq : ∀ u, W u → (∀ k, u k ≠ 0 → k ∈ SF) →
          (∀ x ∈ QF, D ≤ x → x ≤ m → heat u x = 0) → ∀ k, u k = 0 := by
        intro u hu s t
        exact window_unique hF hD hm u (fun k hk => ⟨(hu.1 k hk).1, (hu.1 k hk).2.1, s k hk⟩) t
      unfold changes at one
      rcases Nat.add_eq_one_iff.mp one with ⟨a0, a1⟩ | ⟨a1, a0⟩
      · obtain ⟨q, hq⟩ := card_eq_one.mp a1
        refine ⟨fun u => heat u q, fun a b v w => ?_, fun u hu h0 => ?_⟩
        · simp only [heat, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        refine uniq u hu (fun k hk => ?_) fun x hx hDx hxm => ?_
        · obtain ⟨h1, h3, h4 | h4⟩ := hu.1 k hk
          · exact h4
          by_contra c
          have : k ∈ (SG.filter fun k => D ≤ k ∧ k ≤ m) \ SF :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨h4, h1, h3⟩, c⟩
          rw [card_eq_zero.mp a0] at this
          exact absurd this (notMem_empty k)
        by_cases hxG : x ∈ QG
        · exact hu.2 x hx hxG hDx hxm
        have : x ∈ (QF.filter fun k => D ≤ k ∧ k ≤ m) \ QG :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, hDx, hxm⟩, hxG⟩
        rw [hq, mem_singleton] at this
        rw [this]; exact h0
      · obtain ⟨s, hs⟩ := card_eq_one.mp a1
        refine ⟨fun u => u s, fun a b v w => rfl, fun u hu h0 => ?_⟩
        refine uniq u hu (fun k hk => ?_) fun x hx hDx hxm => ?_
        · obtain ⟨h1, h3, h4 | h4⟩ := hu.1 k hk
          · exact h4
          by_contra c
          have : k ∈ (SG.filter fun k => D ≤ k ∧ k ≤ m) \ SF :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨h4, h1, h3⟩, c⟩
          rw [hs, mem_singleton] at this
          exact hk (this ▸ h0)
        by_cases hxG : x ∈ QG
        · exact hu.2 x hx hxG hDx hxm
        have : x ∈ (QF.filter fun k => D ≤ k ∧ k ≤ m) \ QG :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, hDx, hxm⟩, hxG⟩
        rw [card_eq_zero.mp a0] at this
        exact absurd this (notMem_empty x)
    have comb : W (fun k => φ v * w k - φ w * v k) := by
      refine ⟨fun k hk => ?_, fun x h1 h2 h3 h4 => ?_⟩
      · by_cases c : w k = 0
        · refine hv.1 k fun c' => hk ?_
          simp [c, c']
        · exact hw.1 k c
      · have e : heat (fun k => φ v * w k - φ w * v k) x
            = φ v * heat w x - φ w * heat v x := by
          simp only [heat, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        rw [e, hw.2 x h1 h2 h3 h4, hv.2 x h1 h2 h3 h4, mul_zero, mul_zero, sub_zero]
    have z := φzero _ comb (by rw [φsub]; ring)
    have hφv : φ v = 0 := by
      have := z D
      rw [hvD, mul_zero, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hwD
    exact φzero v hv hφv
  set e : ℕ → HField := fun k => Δ k / Δ D with he
  have heD : e D = 1 := div_self hΔD
  have elow : ∀ k < D, e k = 0 := fun k hk => by
    simp only [he, hΔ, ite_eq_left (show k ≤ m by omega), low k hk, sub_self, zero_div]
  have eW : ∀ x, x ∈ QF → x ∈ QG → D ≤ x → x ≤ m → heat e x = 0 := by
    intro x h1 h2' h3 h4
    have : heat e x = heat Δ x / Δ D := by
      simp only [heat, he, sum_div, mul_div_assoc]
    rw [this, hΔW.2 x h1 h2' h3 h4, zero_div]
  refine ⟨e, fun a ha k => ?_, heD, fun k hk => ?_⟩
  · have dW : W (fun k => dh a (e k)) := by
      refine ⟨fun k hk => hΔW.1 k fun c => hk ?_, fun x h1 h2' h3 h4 => ?_⟩
      · simp only [he, c, zero_div, dh_zero]
      · have d0 := congrArg (dh a) (eW x h1 h2' h3 h4)
        rw [heat, dh_sum, dh_zero] at d0
        rw [heat, ← d0]
        refine sum_congr rfl fun y hy => ?_
        rw [dh_mul, dh_hK]
        have h0 : (if x - y = a then (1 : HField) else 0) * e y = 0 := by
          split_ifs with c
          · have : y < D := by
              have := mem_range.mp hy
              have := a.pos
              omega
            rw [elow y this, mul_zero]
          · rw [zero_mul]
        rw [h0, zero_add]
    have dD : dh a (e D) = 0 := by
      rw [heD]
      simpa using dh_algebraMap a 1
    exact key _ Δ dW hΔW dD hΔD k
  · have hD' : Δ D = uA hG D - uA hF D := by simp only [hΔ, ite_eq_left hDm]
    have hk' : Δ k = uA hG k - uA hF k := by simp only [hΔ, ite_eq_left hk]
    rw [← hD', ← hk']
    simp only [he]
    rw [mul_div_cancel₀ _ hΔD]

/-- `eq:log-row` for a log row known as `c_i`. -/
theorem dh_row {F G : Diagram} {N : ℕ} (h : Coequal F G N) (a : ℕ+) (ha : (a : ℕ) ≤ N) {i : ℕ}
    (hi : i ≤ N) (hi0 : 0 < i) {c : HField}
    (e : coeff i (zlog h.right) - coeff i (zlog h.left) = i * c) :
    dh a c = ∑ b ∈ range (N - a + 1), ent h.xM i b * coeff (N - a - b) (wS h.left) := by
  have hi' : (i : HField) ≠ 0 := Nat.cast_ne_zero.mpr hi0.ne'
  have nat : dh a (i : HField) = 0 := by simpa using dh_algebraMap a (i : Lambda)
  have d := congrArg (dh a) e
  rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, dh_mul, nat, zero_mul, zero_add, ← mul_sub] at d
  rw [← mul_left_cancel₀ hi' d]
  exact h.log_row a ha hi

/-- `log R = R - 1` through order `2 D - 1`, for `R = U_G / U_F` of lag `D`. -/
theorem zlog_sub {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D : ℕ} (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) :
    ∀ i < 2 * D, coeff i (zlog h.right) - coeff i (zlog h.left)
      = i * coeff i (uS h.right * (uS h.left)⁻¹) := by
  classical
  set UF := uS h.left with hUF
  set UG := uS h.right with hUG
  set R := UG * UF⁻¹ with hR
  have hF0 : PowerSeries.constantCoeff UF ≠ 0 := by
    rw [hUF]; exact constantCoeff_uS _
  have hG0 : PowerSeries.constantCoeff UG ≠ 0 := by
    rw [hUG]; exact constantCoeff_uS _
  have Δdvd : (X : PowerSeries HField) ^ D ∣ UG - UF :=
    PowerSeries.X_pow_dvd_iff.mpr fun k hk => by
      simp only [hUF, hUG, uS, map_sub, PowerSeries.coeff_mk, low k hk, sub_self]
  have Rdvd : (X : PowerSeries HField) ^ D ∣ R - 1 := by
    have : R - 1 = (UG - UF) * UF⁻¹ := by
      rw [hR, sub_mul, PowerSeries.mul_inv_cancel UF hF0]
    exact this ▸ Δdvd.mul_right _
  intro i hi
  have hUGR : UG = R * UF := by
    rw [hR, mul_assoc, PowerSeries.inv_mul_cancel UF hF0, mul_one]
  have hR0 : PowerSeries.constantCoeff R ≠ 0 := by
    rw [hR, map_mul, PowerSeries.constantCoeff_inv, hUG, hUF, constantCoeff_uS_one,
      constantCoeff_uS_one, inv_one, mul_one]
    exact one_ne_zero
  have e1 : zlog h.right - zlog h.left = X * PowerSeries.derivative R * R⁻¹ := by
    have a1 : zlog h.right * UG = X * PowerSeries.derivative UG := by
      rw [zlog, ← hUG, mul_assoc, PowerSeries.inv_mul_cancel UG hG0, mul_one]
    have a2 : zlog h.left * UF = X * PowerSeries.derivative UF := by
      rw [zlog, ← hUF, mul_assoc, PowerSeries.inv_mul_cancel UF hF0, mul_one]
    have d : PowerSeries.derivative UG
        = R * PowerSeries.derivative UF + UF * PowerSeries.derivative R := by
      rw [hUGR, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have key : (zlog h.right - zlog h.left) * (R * UF)
        = X * PowerSeries.derivative R * UF := by
      rw [sub_mul, ← hUGR, a1, d, hUGR]
      linear_combination (-R) * a2
    have hRF : R * UF ≠ 0 := by
      rw [← hUGR]
      exact fun c => hG0 (by rw [c, map_zero])
    have hUF0 : UF ≠ 0 := fun c => hF0 (by rw [c, map_zero])
    have key2 : (zlog h.right - zlog h.left) * R = X * PowerSeries.derivative R := by
      refine mul_right_cancel₀ hUF0 ?_
      rw [mul_assoc]; exact key
    rw [← key2, mul_assoc, PowerSeries.mul_inv_cancel R hR0, mul_one]
  have tail : (X : PowerSeries HField) ^ (2 * D) ∣
      X * PowerSeries.derivative R * R⁻¹ - X * PowerSeries.derivative R := by
    have a1 : (X : PowerSeries HField) ^ D ∣ X * PowerSeries.derivative R := by
      refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
      rcases k with _ | k
      · simp
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have := PowerSeries.X_pow_dvd_iff.mp Rdvd (k + 1) hk
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero] at this
      rw [this, zero_mul]
    have a2 : (X : PowerSeries HField) ^ D ∣ R⁻¹ - 1 := by
      have : R⁻¹ - 1 = -(R - 1) * R⁻¹ := by
        rw [neg_sub, sub_mul, one_mul, PowerSeries.mul_inv_cancel R hR0]
      rw [this]
      exact (dvd_neg.mpr Rdvd).mul_right _
    rw [two_mul, pow_add]
    have := mul_dvd_mul a1 a2
    rwa [mul_sub, mul_one] at this
  have c0 := PowerSeries.X_pow_dvd_iff.mp tail i hi
  rw [← map_sub, e1]
  rw [map_sub, sub_eq_zero] at c0
  rw [c0]
  cases i with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- The log rows on `[D, m]` factor through the row `D`: with `R = U_G / U_F`, `c_i = R[i]` for
`i < 2 D`, and `R[i] = R[D] λ_i` with `λ_i` in letters below `D`. -/
theorem log_factor {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (hm : IsCut F m) (one : changes F G D m = 1) :
    ∃ c : ℕ → HField,
      (∀ i < 2 * D, coeff i (zlog h.right) - coeff i (zlog h.left) = i * c i) ∧
      ∀ i ≤ m, D ≤ i → ∃ lam : HField, c i = c D * lam ∧ ∀ a : ℕ+, D ≤ a → dh a lam = 0 := by
  classical
  have hmN : m < N := h.span_left ▸ hm.1
  have hspan : span F = span G := h.span_left.trans h.span_right.symm
  obtain ⟨-, cut, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
  obtain ⟨e, efree, eD, line⟩ :=
    union_line h.left h.right hspan hD hDm h2 hm low ne one
  -- the ratio and its coefficients
  set UF := uS h.left with hUF
  set UG := uS h.right with hUG
  set R := UG * UF⁻¹ with hR
  have hF0 : PowerSeries.constantCoeff UF ≠ 0 := by
    rw [hUF]; exact constantCoeff_uS _
  have hG0 : PowerSeries.constantCoeff UG ≠ 0 := by
    rw [hUG]; exact constantCoeff_uS _
  have hRm : R - 1 = (UG - UF) * UF⁻¹ := by
    rw [hR, sub_mul, PowerSeries.mul_inv_cancel UF hF0]
  have Δc : ∀ k, coeff k (UG - UF) = uA h.right k - uA h.left k := fun k => by
    simp only [hUF, hUG, uS, map_sub, PowerSeries.coeff_mk]
  have Δlow : ∀ k < D, coeff k (UG - UF) = 0 := fun k hk => by rw [Δc, low k hk, sub_self]
  have Δdvd : (X : PowerSeries HField) ^ D ∣ UG - UF :=
    PowerSeries.X_pow_dvd_iff.mpr Δlow
  have Rdvd : (X : PowerSeries HField) ^ D ∣ R - 1 := hRm ▸ Δdvd.mul_right _
  have zl := zlog_sub h hD low
  -- the inverse of the first input below `D` uses letters below `D`
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix h.left cut
  have inv_free : ∀ (a : ℕ+), D ≤ a → ∀ t < D, dh a (coeff t UF⁻¹) = 0 := by
    intro a ha t ht
    set UP := uS hP with hUP
    have hP0 : PowerSeries.constantCoeff UP ≠ 0 := by
      rw [hUP]; exact constantCoeff_uS _
    have agree : (X : PowerSeries HField) ^ D ∣ UF - UP := by
      refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
      simp only [hUF, hUP, uS, map_sub, PowerSeries.coeff_mk,
        hPu k (show k ≤ D - 1 by omega), sub_self]
    have agree' : (X : PowerSeries HField) ^ D ∣ UF⁻¹ - UP⁻¹ := by
      have : UF⁻¹ - UP⁻¹ = -(UF - UP) * (UF⁻¹ * UP⁻¹) := by
        have x1 := PowerSeries.mul_inv_cancel UF hF0
        have x2 := PowerSeries.mul_inv_cancel UP hP0
        linear_combination (-(UF⁻¹)) * x2 + UP⁻¹ * x1
      rw [this]
      exact (dvd_neg.mpr agree).mul_right _
    have e1 : coeff t UF⁻¹ = coeff t UP⁻¹ := by
      have := PowerSeries.X_pow_dvd_iff.mp agree' t ht
      rwa [map_sub, sub_eq_zero] at this
    have d0 : dS a UP = 0 := dS_uS_eq_zero hP (by omega)
    have d1 : dS a UP⁻¹ = 0 := by
      have h1 : dS a (UP * UP⁻¹) = 0 := by
        rw [PowerSeries.mul_inv_cancel UP hP0]
        ext n
        simp only [dS, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
        split_ifs
        · simpa using dh_algebraMap a 1
        · exact dh_zero a
      rw [dS_mul, d0, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left fun c => hP0 (by rw [c, map_zero])
    have := congrArg (coeff t) d1
    rw [e1]
    simpa only [dS, PowerSeries.coeff_mk, map_zero] using this
  set cD := coeff D R with hcD
  have Rcoeff : ∀ i ≤ m, D ≤ i → ∃ lam : HField, coeff i R = cD * lam ∧
      ∀ a : ℕ+, D ≤ a → dh a lam = 0 := by
    have expand : ∀ i ≤ m, D ≤ i → coeff i R
        = (uA h.right D - uA h.left D) * ∑ k ∈ range (i + 1), e k * coeff (i - k) UF⁻¹ := by
      intro i him hDi
      have e1 : coeff i R = coeff i ((UG - UF) * UF⁻¹) := by
        rw [← hRm, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
      rw [e1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      change coeff k (UG - UF) * coeff (i - k) UF⁻¹ = _
      rw [Δc, line k (by omega), mul_assoc]
    have value : cD = uA h.right D - uA h.left D := by
      rw [hcD, expand D hDm le_rfl]
      rw [sum_eq_single D]
      · rw [eD, one_mul, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_inv, hUF, constantCoeff_uS_one, inv_one, mul_one]
      · intro k hk hne
        have hkD : k < D := by have := mem_range.mp hk; omega
        have : e k = 0 := by
          have := line k (by omega)
          rw [low k hkD, sub_self] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr (Ne.symm ne))
        rw [this, zero_mul]
      · intro c
        exact absurd (mem_range.mpr (Nat.lt_succ_self D)) c
    intro i him hDi
    refine ⟨∑ k ∈ range (i + 1), e k * coeff (i - k) UF⁻¹, by rw [value, expand i him hDi],
      fun a ha => ?_⟩
    rw [dh_sum]
    refine sum_eq_zero fun k hk => ?_
    have := mem_range.mp hk
    rw [dh_mul, efree a ha k, zero_mul, zero_add]
    rcases Nat.lt_or_ge k D with c | c
    · have : e k = 0 := by
        have := line k (by omega)
        rw [low k c, sub_self] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr (Ne.symm ne))
      rw [this, zero_mul]
    · rw [inv_free a ha (i - k) (by omega), mul_zero]
  exact ⟨fun i => coeff i R, zl, Rcoeff⟩

/-- **`lem:lag-corner`.**  An ordinary coequal arrow of lag `D` with `m = D + ω < 2 D`.  Suppose
the visible difference vanishes on the rows `D < i ≤ m`, the row `D` has its last input at `m`,
the first word has a cut after `m`, and there is one change on `[D, m]`.  Then the entire rows
`D < i ≤ m` vanish. -/
theorem lag_corner {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (h2 : m < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (hm : IsCut F m) (one : changes F G D m = 1)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) :
    ∀ i, D < i → i ≤ m → ∀ a ≤ N, ent h.xM i a = 0 := by
  classical
  have hmN : m < N := h.span_left ▸ hm.1
  obtain ⟨c, zl, factor⟩ := log_factor h hD hDm h2 low ne hm one
  set cD := c D with hcD
  -- derivative in `h_m`
  set a : ℕ+ := ⟨m, by omega⟩ with ha
  have haD : D ≤ a := hDm
  have deriv : ∀ i ≤ N, i < 2 * D → 0 < i → dh a (c i)
      = ∑ b ∈ range (N - m + 1), ent h.xM i b * coeff (N - m - b) (wS h.left) :=
    fun i hiN hi hi0 => dh_row h a (show m ≤ N by omega) hiN hi0 (zl i hi)
  have dD : dh a cD ≠ 0 := by
    rw [hcD, deriv D (by omega) (by omega) hD, sum_eq_single (N - m)]
    · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
        mul_one]
      exact input
    · intro b hb hne
      rw [last b (by have := mem_range.mp hb; omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  intro i hDi him
  have iN : i ≤ N := by omega
  refine (h.row_eq_zero_iff iN (by omega)).2 (sub_eq_zero.1 ?_)
  rw [zl i (by omega)]
  obtain ⟨lam, el, lfree⟩ := factor i him hDi.le
  have d0 : dh a (c i) = 0 := by
    rw [deriv i iN (by omega) (by omega)]
    refine sum_eq_zero fun b hb => ?_
    have := mem_range.mp hb
    have v := visible i (N - b) hDi him (by omega) (by omega)
    rw [show N - (N - b) = b by omega] at v
    rw [v, zero_mul]
  rw [el, dh_mul, lfree a haD, mul_zero, add_zero] at d0
  rw [el, (mul_eq_zero.mp d0).resolve_left dD, mul_zero, mul_zero]

/-- **`lem:lag-marker` below twice the lag.**  Let the row `D` have its last input at
`D + J₀`, let the first word have a cut after `e < 2 D` with one change on `[D, e]`, and let the
row `D + δ ≤ e`, `J₀ ≤ δ`, vanish on its visible columns and at the input `D + J₀`.  Then the
whole row vanishes. -/
theorem lag_marker_window {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D e J₀ δ : ℕ}
    (hD : 0 < D) (h2 : e < 2 * D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D) (hm : IsCut F e) (one : changes F G D e = 1)
    (hJ : J₀ ≤ δ) (hδ : D + δ ≤ e)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    (visible : ∀ a ≤ N - (D + δ), ent h.xM (D + δ) a = 0)
    (marker : ent h.xM (D + δ) (N - (D + J₀)) = 0) :
    ∀ a ≤ N, ent h.xM (D + δ) a = 0 := by
  classical
  have heN : e < N := h.span_left ▸ hm.1
  obtain ⟨c, zl, factor⟩ := log_factor h hD (by omega : D ≤ e) h2 low ne hm one
  obtain ⟨lam, el, lfree⟩ := factor (D + δ) hδ (by omega)
  have logc : ∀ i < 2 * D, 0 < i → h.logCoeff i = c i := by
    intro i hi hi0
    unfold Coequal.logCoeff
    rw [zl i hi, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr hi0.ne'
  set W := wS h.left with hW
  -- the marker direction on the row `D`
  have atD : h.markerDirection D J₀ δ (c D) = ent h.xM D (N - (D + J₀)) := by
    unfold Coequal.markerDirection
    rw [sum_eq_single 0]
    · have hℓ : (((D + J₀ + 0).toPNat' : ℕ+) : ℕ) = D + J₀ := by
        rw [Nat.toPNat'_coe, ite_eq_left (by omega), Nat.add_zero]
      rw [dh_row h _ (by rw [hℓ]; omega) (by omega) hD (zl D (by omega)), hℓ,
        sum_eq_single (N - (D + J₀))]
      · rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, wS,
          map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero,
          uA_zero, mul_one, inv_one, one_mul, mul_one]
      · intro b hb hne
        rw [last b (by have := mem_range.mp hb; omega), zero_mul]
      · intro c
        exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
    · intro k hk hk0
      have := mem_range.mp hk
      have hℓ : (((D + J₀ + k).toPNat' : ℕ+) : ℕ) = D + J₀ + k := by
        rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
      rw [dh_row h _ (by rw [hℓ]; omega) (by omega) hD (zl D (by omega)), hℓ,
        sum_eq_zero, mul_zero]
      intro b hb
      have := mem_range.mp hb
      rw [last b (by omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (Nat.succ_pos _)) c
  have split : h.markerDirection D J₀ δ (c (D + δ))
      = h.markerDirection D J₀ δ (c D) * lam := by
    unfold Coequal.markerDirection
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have hℓ : D ≤ (((D + J₀ + k).toPNat' : ℕ+) : ℕ) := by
      rw [Nat.toPNat'_coe, ite_eq_left (by omega)]; omega
    rw [el, dh_mul, lfree _ hℓ, mul_zero, add_zero, mul_assoc]
  have zero : h.markerDirection D J₀ δ (c (D + δ)) = 0 := by
    rw [← logc (D + δ) (by omega) (by omega),
      h.markerDirection_logCoeff hD (by omega) (by omega) visible, marker]
  rw [split, atD] at zero
  have l0 : lam = 0 := (mul_eq_zero.mp zero).resolve_left input
  refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_)
  rw [zl (D + δ) (by omega), el, l0, mul_zero, mul_zero]

end SkewExistenceAyb.Coefficient
