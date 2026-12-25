/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Signal2.Reverse
import SkewExistenceAyb.Signal2.Units

/-!
# The two weighted pole equations and the closing derivatives

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: there is no odd offset through
`c = N - m`.  The slopes in `h_{a+c}` of the two signals on the exposed item `[a, a + c]` are, up
to the reciprocal monic of a full item, free of `h_c`.  On the direct order at `a = Q` and on the
reversed order at `a = m - Q` they satisfy two equations whose elimination with the weights
`m - Q`, `Q` is impossible for Gauss units.  At the offset `c` itself the letter `h_{a+c}` is the
closing letter: on both orders the difference of the slopes is `0` or `-1`, which the two
diagonals cannot both satisfy.

**Differs from the paper's route.**  The two words are treated through the extreme entry of the
item, which vanishes exactly when the word has a cut inside it.
-/

namespace SkewExistenceAyb.Signal2

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Signal Function
open PowerSeries (coeff X)

variable {F B : Diagram} {N m n Q t q₀ s : ℕ} {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField}
  {ε : HField} {φ : PowerSeries HField}

/-! ## A response free of a letter -/

/-- Free of the letter `h_c`, and zero or a Gauss unit. -/
def Free (c : ℕ+) (x : HField) : Prop := dh c x = 0 ∧ (x ≠ 0 → GaussUnit x)

theorem free_zero (c : ℕ+) : Free c 0 := ⟨dh_zero c, fun h => absurd rfl h⟩

private theorem free_neg_div {c : ℕ+} {p χ : HField} (p0 : dh c p = 0) (χ0 : dh c χ = 0)
    (up : p ≠ 0 → GaussUnit p) (uχ : GaussUnit χ) : Free c (-(p / χ)) := by
  refine ⟨?_, fun ne => ?_⟩
  · rw [dh_neg, dh_quot c uχ.ne_zero, p0, χ0, zero_mul, mul_zero, sub_zero, zero_div, neg_zero]
  · exact (gaussUnit_div (up fun z => ne (by rw [z, zero_div, neg_zero])) uχ).neg

/-! ## The item ending at a closing -/

/-- The word has on `[a, a + c]` a single item, with extreme `e` and monic `-e⁻¹`. -/
private def Full (W : Diagram) (hW : IsConnectedSkew W) (a c : ℕ) (J : ℕ+) (e : HField) :
    Prop :=
  e ≠ 0 ∧ ∃ (D : Diagram) (hD : IsConnectedSkew D), span D = c ∧ chi hD = -e⁻¹ ∧
    ∀ j < c, dh J (uA hW (a + j)) = -(uA hD j / chi hD) ∧
      dh J (vA hW (a + j)) = -(vA hD j / chi hD)

/-- The word has a cut inside `[a, a + c]`, and its slopes are free of `h_c`. -/
private def Short (W : Diagram) (hW : IsConnectedSkew W) (a c : ℕ) (ℓ J : ℕ+) (e : HField) :
    Prop :=
  e = 0 ∧ ∀ j < c, Free ℓ (dh J (uA hW (a + j))) ∧ Free ℓ (dh J (vA hW (a + j)))

/-- The slopes vanish before a cut. -/
private theorem low_dh {W : Diagram} (hW : IsConnectedSkew W) {a : ℕ} (a1 : 1 ≤ a)
    (cut : IsCut W (a - 1)) {J : ℕ+} (aJ : a ≤ (J : ℕ)) {y : ℕ} (ya : y < a) :
    dh J (uA hW y) = 0 ∧ dh J (vA hW y) = 0 := by
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hW cut
  have low : ∀ z < a, dh J (uA hW z) = 0 := fun z za => by
    rw [← hPu z (by omega)]
    exact dh_uA hP (by omega) z
  refine ⟨low y ya, ?_⟩
  rw [vA, heat, dh_sum]
  refine sum_eq_zero fun z hz => ?_
  have := mem_range.mp hz
  rw [dh_mul, low z (by omega), mul_zero, add_zero, dh_hK, ite_eq_right (by omega), zero_mul]

private theorem of_item {W D : Diagram} (hW : IsConnectedSkew W) (sW : span W = N) {a c : ℕ}
    (hD : ItemOf W a c D) (J : ℕ+) (hJ : (J : ℕ) = a + c) :
    Full W hW a c J (ent (cM hW sW) a (N - (a + c))) := by
  have e := hD.extreme hW sW
  refine ⟨hD.extreme_ne_zero hW sW, D, hD.connected, hD.span_eq, ?_, fun j jc =>
    ⟨slope_uA_item hW hD J hJ jc.le, slope_vA_item hW hD J hJ jc⟩⟩
  rw [e, inv_neg, inv_inv, neg_neg]

/-- **The last item ending at a closing**: either it is the whole interval, or the word has a cut
inside it. -/
private theorem dichotomy {W : Diagram} (hW : IsConnectedSkew W) (sW : span W = N) {a c : ℕ}
    (a1 : 1 ≤ a) (c0 : 0 < c) (acN : a + c < N) (left : IsCut W (a - 1))
    (right : IsCut W (a + c)) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = c) (J : ℕ+) (hJ : (J : ℕ) = a + c) :
    Full W hW a c J (ent (cM hW sW) a (N - (a + c))) ∨
      Short W hW a c ℓ J (ent (cM hW sW) a (N - (a + c))) := by
  classical
  have hcw := closedWord_wordX_wordY hW
  by_cases inner : ∃ x, a ≤ x ∧ x < a + c ∧ IsCut W x
  swap
  · left
    obtain ⟨b, e, bu, ve, it, eW⟩ := exists_covering_item hW (u := a) (v := a + c) a1
      (by omega) (by omega) fun x x1 x2 q => inner ⟨x, x1, x2, q⟩
    have ba : b = a := by
      by_contra q
      have := it.above (a - 1) (by omega) (by omega)
      have l : wordHeight (wordX W) (wordY W) (a - 1) = 1 := left.2
      omega
    have ea : e = a + c := by
      by_contra q
      have := it.above (a + c) (by omega) (by omega)
      have r : wordHeight (wordX W) (wordY W) (a + c) = 1 := right.2
      omega
    subst ba ea
    obtain ⟨D, hD⟩ := exists_itemOf hW it eW
    rw [show b + c - b = c by omega] at hD
    exact of_item hW sW hD J hJ
  right
  obtain ⟨x, x1, x2, xc⟩ := inner
  refine ⟨cM_eq_zero_of_cut hW sW xc x1 x2 (by omega), ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = Nat.findGreatest (IsCut W) (a + c - 1) := ⟨_, rfl⟩
  have zc : IsCut W z :=
    hz ▸ Nat.findGreatest_spec (P := IsCut W) (m := x) (by omega) xc
  have zle : z ≤ a + c - 1 := hz ▸ Nat.findGreatest_le _
  have xz : x ≤ z := hz ▸ Nat.le_findGreatest (P := IsCut W) (by omega) xc
  have nocut : ∀ y, z < y → y < a + c → ¬ IsCut W y := by
    intro y y1 y2 q
    have : y ≤ z := hz ▸ Nat.le_findGreatest (P := IsCut W) (by omega) q
    omega
  intro j jc
  by_cases single : z = a + c - 1
  · -- a singleton at the closing
    have cut : IsCut W (a + c - 1) := single ▸ zc
    have v := low_dh hW (a := a + c) (by omega) cut (J := J) (by omega)
      (y := a + j) (by omega)
    rw [v.1, v.2]
    exact ⟨free_zero ℓ, free_zero ℓ⟩
  obtain ⟨b, e, bu, ve, it, eW⟩ := exists_covering_item hW (u := z + 1) (v := a + c)
    (by omega) (by omega) (by omega) fun y y1 y2 => nocut y (by omega) y2
  have bz : b = z + 1 := by
    by_contra q
    have := it.above z (by omega) (by omega)
    have l : wordHeight (wordX W) (wordY W) z = 1 := zc.2
    omega
  have ea : e = a + c := by
    by_contra q
    have := it.above (a + c) (by omega) (by omega)
    have r : wordHeight (wordX W) (wordY W) (a + c) = 1 := right.2
    omega
  subst bz ea
  obtain ⟨D, hD⟩ := exists_itemOf hW it eW
  have hDs := hD.span_eq
  have hDc := hD.connected
  have lt : span D < c := by omega
  have Jv : (J : ℕ) = z + 1 + (a + c - (z + 1)) := by omega
  by_cases before : a + j < z + 1
  · have v := low_dh hW (a := z + 1) (by omega) (by rwa [Nat.add_sub_cancel]) (J := J)
      (by omega) before
    rw [v.1, v.2]
    exact ⟨free_zero ℓ, free_zero ℓ⟩
  obtain ⟨r, hr⟩ : ∃ r, a + j = z + 1 + r := ⟨a + j - (z + 1), by omega⟩
  rw [hr, slope_uA_item hW hD J Jv (by omega), slope_vA_item hW hD J Jv (by omega)]
  have χ0 : dh ℓ (chi hDc) = 0 := by
    rw [dh_chi hDc (by omega), ite_eq_right (by omega)]
  exact ⟨free_neg_div (dh_uA hDc (by omega) r) χ0 (gaussUnit_uA hDc) (gaussUnit_chi hDc),
    free_neg_div (dh_vA_below hDc (by omega) (by omega)) χ0 (gaussUnit_vA hDc)
      (gaussUnit_chi hDc)⟩

/-! ## The difference of the two slopes -/

open private coeff_inv_odd from SkewExistenceAyb.Cases.Alternating

private theorem coeff_first {P A : PowerSeries HField} (A0 : PowerSeries.constantCoeff A = 1)
    {a j : ℕ} (low : ∀ y < a, coeff y P = 0) (odd : ∀ r < j, Odd r → coeff (a + r) P = 0)
    (even : ∀ r ≤ j, Odd r → coeff r A = 0) (oj : Odd j) :
    coeff (a + j) (P * A⁻¹) = coeff (a + j) P := by
  have inv := coeff_inv_odd A0 (t := j + 1) fun r rj or => even r (by omega) or
  rw [PowerSeries.coeff_mul, sum_eq_single (a + j, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, A0,
      inv_one, mul_one]
  · rintro ⟨i, k⟩ hik ne
    rw [HasAntidiagonal.mem_antidiagonal] at hik
    have k0 : k ≠ 0 := fun c => ne (Prod.ext (by dsimp only; omega) c)
    rcases Nat.lt_or_ge i a with c | c
    · rw [low i c, zero_mul]
    obtain ⟨r, rfl⟩ : ∃ r, i = a + r := ⟨i - a, by omega⟩
    have rk : r + k = j := by omega
    rcases Nat.even_or_odd r with er | or
    · have ok : Odd k := by
        rw [← rk] at oj
        exact (Nat.odd_add'.mp oj).mpr er
      rw [inv k (by omega) ok, mul_zero]
    · rw [odd r (by omega) or, zero_mul]
  · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.mpr (by omega)) c

/-- **The difference of the two slopes** at `a + j`, read from the row `a + j` of `[X]`, when the
slopes vanish below `a` and at the earlier odd offsets, for dates up to the letter itself. -/
private theorem slope_row {F G : Diagram} (h : Coequal F G N) {a j : ℕ} (J : ℕ+)
    (tJ : a + j ≤ (J : ℕ)) (JN : (J : ℕ) ≤ N) (oj : Odd j)
    (small : ∀ r ≤ j, Odd r → vA h.left r = 0 ∧ uA h.right r = 0)
    (low : ∀ y < a, dh J (vA h.left y) = 0 ∧ dh J (uA h.right y) = 0)
    (earlier : ∀ r < j, Odd r → dh J (vA h.left (a + r)) = 0 ∧ dh J (uA h.right (a + r)) = 0) :
    dh J (uA h.right (a + j)) - dh J (vA h.left (a + j))
      = ∑ b ∈ range (N - J + 1), ent h.xM (a + j) b * coeff (N - J - b) (wS h.left)
        - if a + j = (J : ℕ) then 1 else 0 := by
  have row := h.log_row J JN (i := a + j) (by omega)
  have H0 : PowerSeries.constantCoeff (hS : PowerSeries HField) = 1 := by
    rw [hS, PowerSeries.constantCoeff_mk]
    simp [hK]
  have U0 : ∀ {A : Diagram} (hA : IsConnectedSkew A),
      PowerSeries.constantCoeff (uS hA) = 1 := fun hA => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have cU : ∀ {A : Diagram} (hA : IsConnectedSkew A) (y : ℕ),
      coeff y (dS J (uS hA)) = dh J (uA hA y) := fun hA y => by
    rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
  set V := hS * uS h.left with hV
  have cV : ∀ y, coeff y (dS J V) = dh J (vA h.left y) := fun y => by
    rw [dS, PowerSeries.coeff_mk, hV, coeff_hS_mul_uS]
  have V0 : PowerSeries.constantCoeff V = 1 := by rw [hV, map_mul, H0, U0, mul_one]
  -- the output and the input have one logarithmic slope, up to the term of `h_J`
  set top : PowerSeries HField := if a + j = (J : ℕ) then PowerSeries.X ^ (J : ℕ) else 0
    with htop
  have ctop : ∀ k ≤ a + j, coeff k top = if k = (J : ℕ) then 1 else 0 := by
    intro k hk
    rw [htop]
    split_ifs with p q q
    · rw [q, PowerSeries.coeff_X_pow_self]
    · rw [PowerSeries.coeff_X_pow, ite_eq_right q]
    · exact absurd (show a + j = (J : ℕ) by omega) p
    · rw [map_zero]
  have agree : Agree (a + j) (hS * dS J (uS h.left) + top) (dS J V) := by
    intro k hk
    rw [cV, vA, heat, dh_sum, map_add, ctop k hk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
    have split : ∀ y ∈ range (k + 1), dh J (hK (k - y) * uA h.left y)
        = hK (k - y) * dh J (uA h.left y)
          + if y = 0 then (if k = (J : ℕ) then 1 else 0) else 0 := by
      intro y hy
      have := mem_range.mp hy
      rw [dh_mul, dh_hK, add_comm]
      congr 1
      by_cases y0 : y = 0
      · subst y0
        rw [ite_eq_left rfl, uA_zero, mul_one, Nat.sub_zero]
      · rw [ite_eq_right y0, ite_eq_right (show ¬ k - y = (J : ℕ) by omega), zero_mul]
    rw [sum_congr rfl split, sum_add_distrib, sum_ite_eq' (range (k + 1)) 0,
      ite_eq_left (mem_range.mpr (Nat.succ_pos k))]
    refine congrArg (· + _) (sum_congr rfl fun y hy => ?_)
    have := mem_range.mp hy
    rw [cU, hS, PowerSeries.coeff_mk, show k + 1 - 1 - y = k - y by omega,
      show k - (k - y) = y by omega]
  have corner : coeff (a + j) (top * V⁻¹) = if a + j = (J : ℕ) then 1 else 0 := by
    rw [htop]
    split_ifs with p
    · rw [p, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, V0, inv_one]
    · rw [zero_mul, map_zero]
  have qL : coeff (a + j) (qS h.left J)
      = dh J (vA h.left (a + j)) - if a + j = (J : ℕ) then 1 else 0 := by
    have e : qS h.left J = hS * dS J (uS h.left) * V⁻¹ := by
      rw [qS, hV, PowerSeries.mul_inv_rev]
      have := PowerSeries.mul_inv_cancel (hS : PowerSeries HField) (by rw [H0]; exact one_ne_zero)
      linear_combination (-(dS J (uS h.left) * (uS h.left)⁻¹)) * this
    have eq := Agree.mul agree (show Agree (a + j) V⁻¹ V⁻¹ from fun _ _ => rfl)
    have whole := eq (a + j) le_rfl
    rw [add_mul, map_add, corner, coeff_first (P := dS J V) V0
      (fun y ya => by rw [cV, (low y ya).1])
      (fun r rj or => by rw [cV, (earlier r rj or).1])
      (fun r rj or => by rw [hV, coeff_hS_mul_uS]; exact (small r rj or).1) oj, cV] at whole
    rw [e, ← whole, add_sub_cancel_right]
  have qR : coeff (a + j) (qS h.right J) = dh J (uA h.right (a + j)) := by
    rw [qS, coeff_first (U0 _) (fun y ya => by rw [cU, (low y ya).2])
      (fun r rj or => by rw [cU, (earlier r rj or).2])
      (fun r rj or => by rw [uS, PowerSeries.coeff_mk]; exact (small r rj or).2) oj, cU]
  rw [qL, qR] at row
  rw [← row]
  ring

/-! ## Separating the poles -/

private theorem sep_one {ℓ : ℕ+} {A B χ : HField} (A0 : dh ℓ A = 0) (B0 : dh ℓ B = 0)
    (χ1 : dh ℓ χ = 1) (e : A = B * χ) : A = 0 ∧ B = 0 := by
  have d := congrArg (dh ℓ) e
  rw [dh_mul, A0, B0, zero_mul, zero_add, χ1, mul_one] at d
  exact ⟨by rw [e, ← d, zero_mul], d.symm⟩

private theorem sep_two {ℓ : ℕ+} {A B χ χ' : HField} (A0 : dh ℓ A = 0) (B0 : dh ℓ B = 0)
    (χ1 : dh ℓ χ = 1) (χ1' : dh ℓ χ' = 1) (ne : χ ≠ χ') (e : A * χ' = B * χ) :
    A = 0 ∧ B = 0 := by
  have d := congrArg (dh ℓ) e
  rw [dh_mul, dh_mul, A0, B0, zero_mul, zero_mul, zero_add, zero_add, χ1, χ1', mul_one,
    mul_one] at d
  have z : A * (χ' - χ) = 0 := by rw [mul_sub, e, d, sub_self]
  have A00 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne.symm)
  exact ⟨A00, d ▸ A00⟩

variable {W V W' V' : Diagram} {hW : IsConnectedSkew W} {hV : IsConnectedSkew V}
  {hW' : IsConnectedSkew W'} {hV' : IsConnectedSkew V'} {a a' c : ℕ} {ℓ J J' : ℕ+}
  {e f : HField}

private theorem chi_dh {D : Diagram} (hD : IsConnectedSkew D) (s : span D = c)
    (hℓ : (ℓ : ℕ) = c) : dh ℓ (chi hD) = 1 := by
  rw [dh_chi hD (by omega), ite_eq_left (by omega)]

/-- Equal slopes on two words with distinct extremes vanish. -/
private theorem separate (hℓ : (ℓ : ℕ) = c) {j : ℕ} (jc : j < c) (ne : e ≠ f)
    (cW : Full W hW a c J e ∨ Short W hW a c ℓ J e)
    (cV : Full V hV a c J f ∨ Short V hV a c ℓ J f)
    (eq : dh J (vA hW (a + j)) = dh J (uA hV (a + j))) :
    dh J (vA hW (a + j)) = 0 := by
  rcases cW with ⟨e0, D, hD, sD, χD, vD⟩ | ⟨e0, sW⟩ <;>
    rcases cV with ⟨f0, E, hE, sE, χE, vE⟩ | ⟨f0, sV⟩
  · have x := (vD j jc).2
    have y := (vE j jc).1
    have χne : chi hD ≠ chi hE := by
      rw [χD, χE]
      exact fun q => ne (inv_injective (neg_injective q))
    rw [x, y, neg_inj, div_eq_div_iff (chi_ne_zero hD) (chi_ne_zero hE)] at eq
    obtain ⟨z, -⟩ := sep_two (dh_vA_below hD (by omega) (by omega)) (dh_uA hE (by omega) j)
      (chi_dh hD sD hℓ) (chi_dh hE sE hℓ) χne eq
    rw [x, z, zero_div, neg_zero]
  · have x := (vD j jc).2
    have fy := (sV j jc).1.1
    have e1 : vA hD j = -dh J (uA hV (a + j)) * chi hD := by
      rw [← eq, x, neg_neg, div_mul_cancel₀ _ (chi_ne_zero hD)]
    obtain ⟨z, -⟩ := sep_one (dh_vA_below hD (by omega) (by omega))
      (by rw [dh_neg, fy, neg_zero]) (chi_dh hD sD hℓ) e1
    rw [x, z, zero_div, neg_zero]
  · have y := (vE j jc).1
    have fx := (sW j jc).2.1
    have e1 : uA hE j = -dh J (vA hW (a + j)) * chi hE := by
      rw [eq, y, neg_neg, div_mul_cancel₀ _ (chi_ne_zero hE)]
    obtain ⟨-, z⟩ := sep_one (dh_uA hE (by omega) j)
      (by rw [dh_neg, fx, neg_zero]) (chi_dh hE sE hℓ) e1
    exact neg_eq_zero.mp z
  · exact absurd (e0.trans f0.symm) ne

private theorem weights {x y : HField} (fx : Free ℓ x) (fy : Free ℓ y) {b b' : ℕ} (b0 : 0 < b)
    (b0' : 0 < b') (ne : b ≠ b') (e : (b : HField) * x = (b' : HField) * y) : x = 0 ∧ y = 0 :=
  eq_zero_of_weights fx.2 fy.2 b0 b0' ne e

private theorem dh_comb {p q : HField} (p0 : dh ℓ p = 0) (q0 : dh ℓ q = 0) (b b' : ℕ) :
    dh ℓ ((b : HField) * p - (b' : HField) * q) = 0 := by
  have nat : ∀ k : ℕ, dh ℓ (k : HField) = 0 := fun k => by
    simpa using dh_algebraMap ℓ (k : Lambda)
  rw [dh_sub, dh_mul, dh_mul, nat, nat, p0, q0]
  ring

/-- **The elimination**: the weighted sum of the two pole equations forces every slope to
vanish.  `W`, `W'` carry the extreme `e` and `V`, `V'` the extreme `f`. -/
private theorem eliminate (hℓ : (ℓ : ℕ) = c) {j : ℕ} (jc : j < c) (ne : e ≠ f)
    {b b' : ℕ} (b0 : 0 < b) (b0' : 0 < b') (bb : b ≠ b')
    (cW : Full W hW a c J e ∨ Short W hW a c ℓ J e)
    (cV : Full V hV a c J f ∨ Short V hV a c ℓ J f)
    (cW' : Full W' hW' a' c J' e ∨ Short W' hW' a' c ℓ J' e)
    (cV' : Full V' hV' a' c J' f ∨ Short V' hV' a' c ℓ J' f)
    (eq : (b : HField) * (dh J (uA hV (a + j)) - dh J (vA hW (a + j)))
      + (b' : HField) * (dh J' (uA hW' (a' + j)) - dh J' (vA hV' (a' + j))) = 0) :
    dh J (vA hW (a + j)) = 0 ∧ dh J (uA hV (a + j)) = 0 := by
  have bn : (b : HField) ≠ 0 := Nat.cast_ne_zero.mpr b0.ne'
  have bn' : (b' : HField) ≠ 0 := Nat.cast_ne_zero.mpr b0'.ne'
  -- two full items of the same word on the two orders have one monic
  have same : ∀ {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
      {g : HField}, chi hD = -g⁻¹ → chi hD' = -g⁻¹ → chi hD' = chi hD :=
    fun _ _ _ p q => q.trans p.symm
  rcases cW with ⟨e0, D, hD, sD, χD, vD⟩ | ⟨e0, sW⟩ <;>
    rcases cV with ⟨f0, E, hE, sE, χE, vE⟩ | ⟨f0, sV⟩ <;>
    rcases cW' with ⟨e0', D', hD', sD', χD', vD'⟩ | ⟨e0', sW'⟩ <;>
    rcases cV' with ⟨f0', E', hE', sE', χE', vE'⟩ | ⟨f0', sV'⟩
  all_goals first
    | exact absurd e0 e0'
    | exact absurd e0' e0
    | exact absurd f0 f0'
    | exact absurd f0' f0
    | exact absurd (e0.trans f0.symm) ne
    | skip
  · have x1 := (vD j jc).2
    have x2 := (vE j jc).1
    have x4 := (vD' j jc).1
    have x3 := (vE' j jc).2
    rw [same hD hD' χD χD'] at x4
    rw [same hE hE' χE χE'] at x3
    have p1 := dh_vA_below (b := ℓ) (r := j) hD (by omega) (by omega)
    have p4 := dh_uA (a := ℓ) hD' (by omega) j
    have p2 := dh_uA (a := ℓ) hE (by omega) j
    have p3 := dh_vA_below (b := ℓ) (r := j) hE' (by omega) (by omega)
    have χne : chi hD ≠ chi hE := by
      rw [χD, χE]
      exact fun q => ne (inv_injective (neg_injective q))
    rw [x1, x2, x3, x4] at eq
    have cross : ((b : HField) * vA hD j - (b' : HField) * uA hD' j) * chi hE
        = ((b : HField) * uA hE j - (b' : HField) * vA hE' j) * chi hD := by
      have d0 := chi_ne_zero hD
      have d1 := chi_ne_zero hE
      field_simp at eq
      linear_combination eq
    obtain ⟨A, B'⟩ := sep_two (dh_comb p1 p4 b b') (dh_comb p2 p3 b b') (chi_dh hD sD hℓ)
      (chi_dh hE sE hℓ) χne cross
    obtain ⟨z1, -⟩ := eq_zero_of_weights (gaussUnit_vA hD) (gaussUnit_uA hD') b0 b0' bb
      (sub_eq_zero.mp A)
    obtain ⟨z2, -⟩ := eq_zero_of_weights (gaussUnit_uA hE) (gaussUnit_vA hE') b0 b0' bb
      (sub_eq_zero.mp B')
    rw [x1, x2, z1, z2]
    simp
  · have x1 := (vD j jc).2
    have x4 := (vD' j jc).1
    rw [same hD hD' χD χD'] at x4
    have p1 := dh_vA_below (b := ℓ) (r := j) hD (by omega) (by omega)
    have p4 := dh_uA (a := ℓ) hD' (by omega) j
    have f2 := (sV j jc).1
    have f3 := (sV' j jc).2
    rw [x1, x4] at eq
    set y2 := dh J (uA hV (a + j)) with h2
    set y3 := dh J' (vA hV' (a' + j)) with h3
    have cross : (b : HField) * vA hD j - (b' : HField) * uA hD' j
        = ((b' : HField) * y3 - (b : HField) * y2) * chi hD := by
      have d0 := chi_ne_zero hD
      field_simp at eq
      linear_combination eq
    obtain ⟨A, B'⟩ := sep_one (dh_comb p1 p4 b b') (dh_comb f3.1 f2.1 b' b)
      (chi_dh hD sD hℓ) cross
    obtain ⟨z1, -⟩ := eq_zero_of_weights (gaussUnit_vA hD) (gaussUnit_uA hD') b0 b0' bb
      (sub_eq_zero.mp A)
    obtain ⟨z2, -⟩ := weights f2 f3 b0 b0' bb (sub_eq_zero.mp B').symm
    rw [x1, z1, z2]
    simp
  · have x2 := (vE j jc).1
    have x3 := (vE' j jc).2
    rw [same hE hE' χE χE'] at x3
    have p2 := dh_uA (a := ℓ) hE (by omega) j
    have p3 := dh_vA_below (b := ℓ) (r := j) hE' (by omega) (by omega)
    have f1 := (sW j jc).2
    have f4 := (sW' j jc).1
    rw [x2, x3] at eq
    set y1 := dh J (vA hW (a + j)) with h1
    set y4 := dh J' (uA hW' (a' + j)) with h4
    have cross : (b : HField) * uA hE j - (b' : HField) * vA hE' j
        = ((b' : HField) * y4 - (b : HField) * y1) * chi hE := by
      have d1 := chi_ne_zero hE
      field_simp at eq
      linear_combination -eq
    obtain ⟨A, B'⟩ := sep_one (dh_comb p2 p3 b b') (dh_comb f4.1 f1.1 b' b)
      (chi_dh hE sE hℓ) cross
    obtain ⟨z2, -⟩ := eq_zero_of_weights (gaussUnit_uA hE) (gaussUnit_vA hE') b0 b0' bb
      (sub_eq_zero.mp A)
    obtain ⟨-, z1⟩ := weights f4 f1 b0' b0 bb.symm (sub_eq_zero.mp B')
    rw [x2, z1, z2]
    simp

/-! ## No odd offset below `c` -/

open private row_zero powC_below powC_first changed_row_Q
  from SkewExistenceAyb.Signal2.FirstOffset
open private subst_split from SkewExistenceAyb.Signal.Substitution

/-- The row `Q`, after the substitution, at the total `N`. -/
private theorem changed_row_top (d : Offsets h m n Q t q₀ X' Y' 1 φ s) :
    ∑ q ∈ range (N - Q + 1), powC φ (N - Q) q * ent h.xM Q q = -1 := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have rest : ∑ p ∈ range Q, ∑ q ∈ range (N - Q + 1),
      powC φ Q p * powC φ (N - Q) q * ent h.xM p q = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    have pQ := mem_range.mp hp
    have qj := mem_range.mp hq
    rcases Nat.eq_zero_or_pos p with z | pos
    · rw [z, row_zero, mul_zero]
    · rw [low_rows d.mN d.data d.changed d.low d.slice pos pQ q (by omega),
        ite_eq_right (by omega), mul_zero]
  have split := subst_split φ (ent h.xM) (i := Q) (j := N - Q)
    (powC_self d.tangent.1 d.tangent.2 Q)
  rw [rest, add_zero, ← d.rep Q (by omega) (N - Q) (by omega),
    d.slice Q (N - Q) (by omega) (by omega) (by omega), mul_one,
    d.even_Q.add_one.neg_one_pow] at split
  exact split.symm

/-- The row `Q` of `[X]` at the odd columns past the source. -/
private theorem row_Q (d : Offsets h m n Q t q₀ X' Y' 1 φ s) :
    ∀ j ≤ s, Odd j → ent h.xM Q (m - Q + j)
      = if j = s then -(if s = N - m then 1 else 0)
          - ((m - Q : ℕ) : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) else 0 := by
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have sc := d.le
  have vX : ∀ i j, i ≤ N → j ≤ N → i + j < m → ent h.xM i j = 0 :=
    fun i j hi hj c => d.data.vX i j hi hj c
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro js oj
    have j0 : 0 < j := oj.pos
    have e : ∑ q ∈ range (m - Q + j + 1), powC φ (m - Q + j) q * ent h.xM Q q
        = -(if j = N - m then 1 else 0) := by
      split_ifs with c
      · rw [show m - Q + j = N - Q by omega]
        exact changed_row_top d
      · rw [changed_row_Q d (j := m - Q + j) (by omega),
          ite_eq_right (show ¬ m - Q + j = m - Q by omega), neg_zero]
    rw [show m - Q + j + 1 = (m - Q) + (j + 1) by omega, sum_range_add, sum_eq_zero, zero_add,
      sum_range_succ, powC_self d.tangent.1 d.tangent.2, one_mul] at e
    swap
    · intro q hq
      have := mem_range.mp hq
      rw [vX Q q (by omega) (by omega) (by omega), mul_zero]
    have mQ : Even (m - Q) := (Nat.even_sub (by omega)).mpr (iff_of_true d.even_m d.even_Q)
    have rest : ∑ i ∈ range j, powC φ (m - Q + j) (m - Q + i) * ent h.xM Q (m - Q + i)
        = if j = s then ((m - Q : ℕ) : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) else 0 := by
      have other : ∀ i < j, i ≠ 0 →
          powC φ (m - Q + j) (m - Q + i) * ent h.xM Q (m - Q + i) = 0 := by
        intro i ij i0
        rcases Nat.even_or_odd i with ei | oi
        · have od : Odd (m - Q + j - (m - Q + i)) := by
            rw [show m - Q + j - (m - Q + i) = j - i by omega]
            exact Nat.Odd.sub_even ij.le oj ei
          rw [powC_below d (by omega) od (by omega), zero_mul]
        · rw [ih i ij (by omega) oi, ite_eq_right (by omega), mul_zero]
      rw [sum_eq_single 0 (fun i hi i0 => other i (mem_range.mp hi) i0)
        (fun c => absurd (mem_range.mpr j0) c), Nat.add_zero]
      split_ifs with c
      · rw [powC_first d (show m - Q + j = m - Q + s by omega)]
      · have od : Odd (m - Q + j - (m - Q)) := by rwa [Nat.add_sub_cancel_left]
        rw [powC_below d (by omega) od (by omega), zero_mul]
    rw [rest] at e
    split_ifs at e ⊢
    all_goals first
      | omega
      | linear_combination e

private theorem wS_zero {A : Diagram} (hA : IsConnectedSkew A) : coeff 0 (wS hA) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
    PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]

/-- Both signals vanish at the closing of a positive item. -/
private theorem item_closing {W : Diagram} (hW : IsConnectedSkew W) {a b : ℕ}
    (it : IsPositiveItem (wordX W) (wordY W) a b) (bW : b < span W) :
    uA hW b = 0 ∧ vA hW b = 0 := by
  obtain ⟨D, hD⟩ := exists_itemOf hW it bW
  have l0 := it.lt
  have e : a + (b - a) = b := by omega
  have sD := hD.span_eq
  have hDc := hD.connected
  constructor
  · refine (isInput_uA hW).support b fun mem => ?_
    have := (hD.mem_boundaryY (k := b - a) le_rfl).mpr (by rwa [e])
    exact (uA_ne_zero_iff hDc).mpr this (uA_of_le hDc (by omega))
  · refine vA_test hW ?_ (by omega)
    obtain ⟨S⟩ := nonempty_seats hDc
    have last : b - a ∈ boundaryX D := S.mem_boundaryX.mpr ⟨Fin.last _, by rw [S.x_last, sD]⟩
    have := (hD.mem_boundaryX (k := b - a) le_rfl).mp last
    rwa [e] at this

/-- The closing slopes of a word with a cut at `t`. -/
private theorem closing_slope {W : Diagram} (hW : IsConnectedSkew W) (sW : span W = N) {t : ℕ}
    (t2 : 2 ≤ t) (tN : t < N) (cut : IsCut W t) (T : ℕ+) (hT : (T : ℕ) = t) :
    (dh T (uA hW t) = 0 ∨ dh T (uA hW t) = -1) ∧ (dh T (vA hW t) = 0 ∨ dh T (vA hW t) = 1) := by
  by_cases before : IsCut W (t - 1)
  · have sl := singleton_slopes hW (t := t) (by omega) (by omega) before cut T hT
    constructor
    · by_cases z : uA hW t = 0
      · exact Or.inl (by rw [z, dh_zero])
      · exact Or.inr (sl.2.1 z).2
    · by_cases z : vA hW t = 0
      · exact Or.inl (by rw [z, dh_zero])
      · exact Or.inr (sl.1 z).2
  obtain ⟨b, e, bu, ve, it, eW⟩ := exists_covering_item hW (u := t - 1) (v := t) (by omega)
    (by omega) (by omega) fun x x1 x2 => by rwa [show x = t - 1 by omega]
  have et : e = t := by
    by_contra q
    have := it.above t (by omega) (by omega)
    have r : wordHeight (wordX W) (wordY W) t = 1 := cut.2
    omega
  subst et
  obtain ⟨u, v⟩ := item_closing hW it (by omega)
  rw [u, v, dh_zero]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- A word with cuts at both ends and a nonzero extreme has the item. -/
private theorem item_of_extreme {W : Diagram} (hW : IsConnectedSkew W) (sW : span W = N)
    {a c : ℕ} (a1 : 1 ≤ a) (c0 : 0 < c) (acN : a + c < N) (left : IsCut W (a - 1))
    (right : IsCut W (a + c)) (ne : ent (cM hW sW) a (N - (a + c)) ≠ 0) :
    IsPositiveItem (wordX W) (wordY W) a (a + c) := by
  obtain ⟨b, e, bu, ve, it, eW⟩ := exists_covering_item hW (u := a) (v := a + c) a1
    (by omega) (by omega) fun x x1 x2 q => ne (cM_eq_zero_of_cut hW sW q x1 x2 (by omega))
  have ba : b = a := by
    by_contra q
    have := it.above (a - 1) (by omega) (by omega)
    have l : wordHeight (wordX W) (wordY W) (a - 1) = 1 := left.2
    omega
  have ea : e = a + c := by
    by_contra q
    have := it.above (a + c) (by omega) (by omega)
    have r : wordHeight (wordX W) (wordY W) (a + c) = 1 := right.2
    omega
  subst ba ea
  exact it

/-- The contradiction on the order with diagonal one. -/
private theorem false_of_offset (d : Offsets h m n Q t q₀ X' Y' 1 φ s)
    (α : coeff (s + 1) φ ≠ 0) : False := by
  have sc := d.le
  have Q2 := d.two_le_Q
  have Qm : 2 * Q + 1 ≤ m := d.data.double
  have mN := d.mN
  have s0 : 0 < s := d.odd.pos
  have cover := (covering_width d one_ne_zero sc α).1
  obtain ⟨⟨F1, F2⟩, ⟨B1, B2⟩⟩ := d.exposed_cuts cover
  obtain ⟨rF1, rF2⟩ := d.exposed_cuts_rotate cover F (Or.inl rfl)
  obtain ⟨rB1, rB2⟩ := d.exposed_cuts_rotate cover B (Or.inr rfl)
  set c := N - m with hc
  set ℓ : ℕ+ := ⟨c, by omega⟩ with hℓ
  set J : ℕ+ := ⟨Q + c, by omega⟩ with hJ
  set J' : ℕ+ := ⟨m - Q + c, by omega⟩ with hJ'
  have Jv : (J : ℕ) = Q + c := rfl
  have J'v : (J' : ℕ) = m - Q + c := rfl
  have hrF := isConnectedSkew_rotate h.left
  have hrB := isConnectedSkew_rotate h.right
  have srF : span (rotate F) = N := span_rotate.trans h.span_left
  have srB : span (rotate B) = N := span_rotate.trans h.span_right
  -- the four items, with their common extremes
  set e := ent (cM h.left h.span_left) Q (N - (Q + c)) with he
  set f := ent (cM h.right h.span_right) Q (N - (Q + c)) with hf
  have flipE : ∀ {A : Diagram} (hA : IsConnectedSkew A) (sA : span A = N)
      (sA' : span (rotate A) = N),
      ent (cM (isConnectedSkew_rotate hA) sA') (m - Q) (N - (m - Q + c))
        = ent (cM hA sA) Q (N - (Q + c)) := by
    intro A hA sA sA'
    rw [cM_rotate hA sA, show N - (m - Q + c) = Q by omega,
      show N - (Q + c) = m - Q by omega]
    unfold ent
    by_cases p : m - Q < N + 1 ∧ Q < N + 1
    · rw [dite_eq_left p, dite_eq_left p.symm]
      rfl
    · exact absurd ⟨by omega, by omega⟩ p
  have cF := dichotomy h.left h.span_left (a := Q) (c := c) (by omega) (by omega) (by omega) F1 F2
    ℓ rfl J Jv
  have cB := dichotomy h.right h.span_right (a := Q) (c := c) (by omega) (by omega) (by omega) B1
    B2 ℓ rfl J Jv
  have cF' := dichotomy hrF srF (a := m - Q) (c := c) (by omega) (by omega) (by omega) rF1 rF2 ℓ
    rfl J' J'v
  have cB' := dichotomy hrB srB (a := m - Q) (c := c) (by omega) (by omega) (by omega) rB1 rB2 ℓ
    rfl J' J'v
  rw [flipE h.left h.span_left srF] at cF'
  rw [flipE h.right h.span_right srB] at cB'
  rw [← he] at cF cF'
  rw [← hf] at cB cB'
  have aQ : ent h.xM Q (m - Q) = f - e := by
    have x : h.xM = cM h.right h.span_right - cM h.left h.span_left := rfl
    rw [he, hf, show N - (Q + c) = m - Q by omega, x]
    unfold ent
    split_ifs
    · rfl
    · rw [sub_zero]
  have ne : e ≠ f := fun q => d.data.activeX (by rw [aQ, q, sub_self])
  -- the reversed order
  have r := d.reverse
  have good : ∀ x < Q + s, x < N → Odd x → vA h.left x = 0 ∧ uA h.right x = 0 := by
    rcases d.no_bad_date one_ne_zero with ⟨-, g⟩ | ⟨q, -⟩
    · exact g
    · exact absurd q (by norm_num)
  have good' : ∀ x < Q + s, x < N → Odd x →
      vA (reversed h).left x = 0 ∧ uA (reversed h).right x = 0 := by
    rcases r.no_bad_date one_ne_zero with ⟨-, g⟩ | ⟨q, -⟩
    · exact g
    · exact absurd q (by norm_num)
  have mQ : Even (m - Q) := (Nat.even_sub (by omega)).mpr (iff_of_true d.even_m d.even_Q)
  -- the two differences of slopes, given the earlier ones
  have direct : ∀ j ≤ s, Odd j →
      (∀ x < j, Odd x → dh J (vA h.left (Q + x)) = 0 ∧ dh J (uA h.right (Q + x)) = 0) →
      dh J (uA h.right (Q + j)) - dh J (vA h.left (Q + j))
        = if j = s then -((Q : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q)) else 0 := by
    intro j js oj earlier
    have oQj : Odd (Q + j) := d.even_Q.add_odd oj
    rw [slope_row h J (by omega) (by omega) oj
      (fun x xj ox => good x (by omega) (by omega) ox)
      (fun y yQ => ⟨(low_dh h.left (by omega) F1 (by omega) yQ).2,
        (low_dh h.right (by omega) B1 (by omega) yQ).1⟩) earlier,
      show N - (J : ℕ) = m - Q by omega]
    by_cases q : j = s
    · have eqv : (Q + j = (J : ℕ)) = (s = N - m) := propext (by omega)
      simp only [eqv]
      obtain ⟨zero, lead⟩ := d.leading_point
      rw [ite_eq_left q, q, sum_range_succ, Nat.sub_self, wS_zero, mul_one, lead,
        sum_eq_zero (fun b hb => by rw [zero b (mem_range.mp hb), zero_mul]), zero_add]
      ring
    · rw [ite_eq_right q, ite_eq_right (show ¬ Q + j = (J : ℕ) by omega), sub_zero]
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      rw [d.odd_rows (Q + j) oQj (by omega) (by omega) b (by omega), ite_eq_right (by omega),
        zero_mul]
  have back : ∀ j ≤ s, Odd j →
      (∀ x < j, Odd x → dh J' (vA (reversed h).left (m - Q + x)) = 0
        ∧ dh J' (uA (reversed h).right (m - Q + x)) = 0) →
      dh J' (uA hrF (m - Q + j)) - dh J' (vA hrB (m - Q + j))
        = if j = s then ((m - Q : ℕ) : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q)
          else 0 := by
    intro j js oj earlier
    have row := slope_row (reversed h) (a := m - Q) J' (by omega) (by omega) oj
      (fun x xj ox => good' x (by omega) (by omega) ox)
      (fun y yQ => ⟨(low_dh hrB (by omega) rB1 (by omega) yQ).2,
        (low_dh hrF (by omega) rF1 (by omega) yQ).1⟩) earlier
    change dh J' (uA hrF (m - Q + j)) - dh J' (vA hrB (m - Q + j)) = _ at row
    rw [row, show N - (J' : ℕ) = Q by omega, ent_reversed h, sum_range_succ, Nat.sub_self,
      wS_zero, mul_one, sum_eq_zero, zero_add]
    swap
    · intro b hb
      have bQ := mem_range.mp hb
      have z : ent h.xM b (m - Q + j) = 0 := by
        rcases Nat.eq_zero_or_pos b with q | q
        · rw [q, row_zero]
        · rw [low_rows d.mN d.data d.changed d.low d.slice q bQ (m - Q + j) (by omega),
            ite_eq_right (by omega)]
      simp only [flip, ite_true, z, neg_zero, zero_mul]
    simp only [flip, ite_true, row_Q d j js oj]
    have top : m - Q + j = (J' : ℕ) ↔ j = N - m := by omega
    simp only [top]
    split_ifs
    all_goals first
      | omega
      | ring
  -- induction on the odd offsets, separately on the two orders
  have early : ∀ j < s, Odd j →
      (dh J (vA h.left (Q + j)) = 0 ∧ dh J (uA h.right (Q + j)) = 0) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro js oj
      have eq := direct j js.le oj fun x xj ox => ih x xj (by omega) ox
      rw [ite_eq_right js.ne, sub_eq_zero] at eq
      have z := separate (c := c) (hW := h.left) (hV := h.right) rfl (by omega) ne cF cB eq.symm
      exact ⟨z, by rw [eq, z]⟩
  have early' : ∀ j < s, Odd j →
      (dh J' (vA hrB (m - Q + j)) = 0 ∧ dh J' (uA hrF (m - Q + j)) = 0) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro js oj
      have eq := back j js.le oj fun x xj ox => ih x xj (by omega) ox
      rw [ite_eq_right js.ne, sub_eq_zero] at eq
      have z := separate (c := c) (hW := hrB) (hV := hrF) rfl (by omega) ne.symm cB' cF' eq.symm
      exact ⟨z, by rw [eq, z]⟩
  have first := direct s le_rfl d.odd early
  have second := back s le_rfl d.odd early'
  rw [ite_eq_left rfl] at first second
  have moved : (Q : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) α) d.data.activeX
  rcases sc.lt_or_eq with sc | top
  · -- the two weighted pole equations
    have sum : ((m - Q : ℕ) : HField) * (dh J (uA h.right (Q + s)) - dh J (vA h.left (Q + s)))
        + (Q : HField) * (dh J' (uA hrF (m - Q + s)) - dh J' (vA hrB (m - Q + s))) = 0 := by
      rw [first, second]
      ring
    obtain ⟨z1, z2⟩ := eliminate (c := c) (hW := h.left) (hV := h.right) (hW' := hrF)
      (hV' := hrB) rfl
      (by omega) ne (b := m - Q) (b' := Q) (by omega) (by omega) (by omega) cF cB cF' cB' sum
    rw [z1, z2, sub_zero] at first
    refine neg_ne_zero.mpr ?_ first.symm
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) α) d.data.activeX
  -- the closing derivatives
  have eJ : Q + s = (J : ℕ) := by omega
  have eJ' : m - Q + s = (J' : ℕ) := by omega
  have B2' : IsCut B (Q + s) := by rwa [show Q + s = Q + c by omega]
  have F2' : IsCut F (Q + s) := by rwa [show Q + s = Q + c by omega]
  have rF2' : IsCut (rotate F) (m - Q + s) := by rwa [show m - Q + s = m - Q + c by omega]
  have rB2' : IsCut (rotate B) (m - Q + s) := by rwa [show m - Q + s = m - Q + c by omega]
  have own : ∀ {W : Diagram} (hW : IsConnectedSkew W) (sW : span W = N) {a : ℕ}, 1 ≤ a →
      a + c < N → IsCut W (a - 1) → IsCut W (a + c) → ent (cM hW sW) a (N - (a + c)) ≠ 0 →
      uA hW (a + s) = 0 ∧ vA hW (a + s) = 0 := by
    intro W hW sW a a1 acN l r nz
    have it := item_of_extreme hW sW a1 (by omega) acN l r nz
    rw [show a + s = a + c by omega]
    exact item_closing hW it (by omega)
  have one : e ≠ 0 ∨ f ≠ 0 := by
    by_contra q
    push Not at q
    exact ne (q.1.trans q.2.symm)
  -- on each order the difference of the slopes is `0` or `-1`
  have dir : dh J (uA h.right (Q + s)) - dh J (vA h.left (Q + s)) = 0 ∨
      dh J (uA h.right (Q + s)) - dh J (vA h.left (Q + s)) = -1 := by
    rcases one with nz | nz
    · have z := own h.left h.span_left (a := Q) (by omega) (by omega) F1 F2 (he ▸ nz)
      rw [z.2, dh_zero, sub_zero]
      exact (closing_slope h.right h.span_right (by omega) (by omega) B2' J eJ.symm).1
    · have z := own h.right h.span_right (a := Q) (by omega) (by omega) B1 B2 (hf ▸ nz)
      rw [z.1, dh_zero, zero_sub]
      rcases (closing_slope h.left h.span_left (by omega) (by omega) F2' J eJ.symm).2 with q | q
      · exact Or.inl (by rw [q, neg_zero])
      · exact Or.inr (by rw [q])
  have rev : dh J' (uA hrF (m - Q + s)) - dh J' (vA hrB (m - Q + s)) = 0 ∨
      dh J' (uA hrF (m - Q + s)) - dh J' (vA hrB (m - Q + s)) = -1 := by
    rcases one with nz | nz
    · have z := own hrF srF (a := m - Q) (by omega) (by omega) rF1 rF2
        (by rw [flipE h.left h.span_left srF, ← he]; exact nz)
      rw [z.1, dh_zero, zero_sub]
      rcases (closing_slope hrB srB (by omega) (by omega) rB2' J' eJ'.symm).2 with q | q
      · exact Or.inl (by rw [q, neg_zero])
      · exact Or.inr (by rw [q])
    · have z := own hrB srB (a := m - Q) (by omega) (by omega) rB1 rB2
        (by rw [flipE h.right h.span_right srB, ← hf]; exact nz)
      rw [z.2, dh_zero, sub_zero]
      exact (closing_slope hrF srF (by omega) (by omega) rF2' J' eJ'.symm).1
  rw [first] at dir
  rw [second] at rev
  have d1 : (Q : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) = 1 := by
    rcases dir with q | q
    · exact absurd (neg_eq_zero.mp q) moved
    · exact neg_inj.mp q
  have d2 : ((m - Q : ℕ) : HField) * coeff (s + 1) φ * ent h.xM Q (m - Q) = -1 := by
    rcases rev with q | q
    · refine absurd q (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) α)
        d.data.activeX)
    · exact q
  have total : (m : HField) * (coeff (s + 1) φ * ent h.xM Q (m - Q)) = 0 := by
    have split : (m : HField) = (Q : HField) + ((m - Q : ℕ) : HField) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega : Q ≤ m)]
    rw [split]
    linear_combination d1 + d2
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (mul_ne_zero α d.data.activeX) total

/-- **There is no odd offset through `N - m`.** -/
theorem offset_eq_zero (d : Offsets h m n Q t q₀ X' Y' ε φ s) (ε0 : ε ≠ 0) :
    coeff (s + 1) φ = 0 := by
  by_contra α
  rcases d.no_bad_date ε0 with ⟨e, -⟩ | ⟨e, -⟩
  · subst e
    exact false_of_offset d α
  · have d' := d.swap
    rw [e, neg_neg] at d'
    exact false_of_offset d' α

end SkewExistenceAyb.Signal2
