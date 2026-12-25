/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.HeadAssertions
import SkewExistenceAyb.Induction.Heights

/-!
# The lag marker

`lem:lag-marker` of `shields-2026-skew-existence-ayb.tex`.  The empty visible rows after the head
and the far borders force the items opened there to be narrow and the same in both words, so the
single change of the head is the only change.  The log coefficient of the row is then `R[D]` times
a polynomial in the letters from `D` on.

**Differs from the paper's route.**  The polynomial is not divided by a prime: the marker direction
`d` has `d R[D] ≠ 0`, `d (d R[D]) = 0` and is nilpotent on the polynomial, so
`d (R[D] λ) = 0` gives `λ = 0`.
-/

namespace SkewExistenceAyb.Coefficient

open Finset Matrix SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The diagonal visible entry at a neutral letter: `-1` at a unit, `0` at a vacancy. -/
theorem diag_entry {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N) {j : ℕ}
    (hj : 0 < j) (c1 : IsCut A (j - 1)) (c2 : IsCut A j) :
    ent (cM hA hN) j (N - j) = if j ∈ boundaryY A then -1 else 0 := by
  have hjN : j < N := hN ▸ c2.1
  have hnN : ∀ x : Fin 1, j + (x : ℕ) < N + 1 := fun x => by have := x.isLt; omega
  have e := local_entry hA hN (n := 1) (D := j) (m := j) (by omega) hj le_rfl (by omega) c1 c2 hnN
    (uS hA)⁻¹ (uS (isConnectedSkew_rotate hA))⁻¹ (fun _ _ => rfl) (fun _ _ => rfl) 0 0
  obtain ⟨sq, card⟩ := local_square hA hN (n := 1) (D := j) (m := j) (by omega) hj le_rfl c1 c2
    hnN
  have one : ∀ {B : Diagram} (hB : IsConnectedSkew B), mulMat 1 (uS hB)⁻¹ = 1 := by
    intro B hB
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [mulMat_diag, Matrix.one_apply_eq, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one]
  rw [one, one, Matrix.one_mul, Matrix.mul_one] at e
  change ent (cM hA hN) (j + 0) (N - (j + 0)) = _ at e
  rw [Nat.add_zero] at e
  rw [e]
  split_ifs with h
  · have h0 : (0 : Fin 1) ∈ localSet 1 j (boundaryY A) := mem_localSet.mpr (by simpa using h)
    have := sq.left 0 h0 0 h0
    rw [Matrix.mul_apply, Fin.sum_univ_one, mulMat_diag, ite_eq_left rfl] at this
    have h1 : PowerSeries.constantCoeff (hS : PowerSeries HField) = 1 := by
      rw [hS, PowerSeries.constantCoeff_mk]
      simp [hK]
    rw [h1, mul_one] at this
    rw [this]
  · have : localL hA hN hnN 0 0 = 0 := by
      by_contra c
      exact h (by simpa using mem_localSet.mp (sq.support 0 0 c).1)
    rw [this, neg_zero]

private theorem ent_xM {F G : Diagram} {N : ℕ} (h : Coequal F G N) {i a : ℕ} (hi : i ≤ N)
    (ha : a ≤ N) :
    ent h.xM i a = ent (cM h.right h.span_right) i a - ent (cM h.left h.span_left) i a := by
  simp only [Coequal.xM]
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]

private theorem ratio_at_lag {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D : ℕ}
    (low : ∀ i < D, uA h.left i = uA h.right i) (hD : 0 < D) :
    coeff D (uS h.right * (uS h.left)⁻¹) = uA h.right D - uA h.left D := by
  have e1 : coeff D (uS h.right * (uS h.left)⁻¹)
      = coeff D ((uS h.right - uS h.left) * (uS h.left)⁻¹) := by
    rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left), map_sub,
      PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
  rw [e1, PowerSeries.coeff_mul, sum_eq_single (D, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one, mul_one, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
  · intro p hp hpne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have : p.1 < D := by
      have : p.2 ≠ 0 := fun c => hpne (Prod.ext (show p.1 = D by omega) c)
      omega
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low p.1 this, sub_self,
      zero_mul]
  · intro c
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero D)) c

/-- **The last raw of a row.**  If the difference `Δ` of the inputs at the lag involves no letter
above `h_m`, then the row `D` of `[X]` vanishes before the column `N - m`, where its entry is the
slope of `Δ` in `h_m`. -/
theorem row_of_letters {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDN : D ≤ N) (hm : 0 < m) (hmN : m ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (above : ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0) :
    (∀ b < N - m, ent h.xM D b = 0) ∧
      ∀ a : ℕ+, (a : ℕ) = m → dh a (uA h.right D - uA h.left D) = ent h.xM D (N - m) := by
  have zl := zlog_sub h hD low
  have row : ∀ a : ℕ+, (a : ℕ) ≤ N → dh a (uA h.right D - uA h.left D)
      = ∑ b ∈ range (N - a + 1), ent h.xM D b * coeff (N - a - b) (wS h.left) := by
    intro a ha
    rw [← ratio_at_lag h low hD]
    exact dh_row h a ha hDN hD (zl D (by omega))
  have W0 : coeff 0 (wS h.left) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
  have zero : ∀ b < N - m, ent h.xM D b = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb
      obtain ⟨a, ha⟩ : ∃ a : ℕ+, (a : ℕ) = N - b := ⟨⟨N - b, by omega⟩, rfl⟩
      have e := row a (by omega)
      rw [above a (by omega), sum_eq_single b, show N - (a : ℕ) - b = 0 by omega, W0, mul_one] at e
      · exact e.symm
      · intro x hx hne
        have := mem_range.mp hx
        rw [ih x (by omega) (by omega), zero_mul]
      · intro c
        exact absurd (mem_range.mpr (by omega)) c
  refine ⟨zero, fun a ha => ?_⟩
  rw [row a (by omega), ha, sum_eq_single (N - m), Nat.sub_self, W0, mul_one]
  · intro x hx hne
    have := mem_range.mp hx
    rw [zero x (by omega), zero_mul]
  · intro c
    exact absurd (mem_range.mpr (by omega)) c

/-- With the last input of the row `D` at `m`, the difference at the lag has highest letter `h_m`
with a nonzero slope. -/
theorem letters_of_row {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m : ℕ} (hD : 0 < D)
    (hDN : D ≤ N) (hmN : m ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (input : ent h.xM D (N - m) ≠ 0) (last : ∀ a < N - m, ent h.xM D a = 0) (am : ℕ+)
    (ham : (am : ℕ) = m) :
    dh am (uA h.right D - uA h.left D) ≠ 0 ∧
      ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0 := by
  have zl := zlog_sub h hD low
  have row : ∀ a : ℕ+, (a : ℕ) ≤ N → dh a (uA h.right D - uA h.left D)
      = ∑ b ∈ range (N - a + 1), ent h.xM D b * coeff (N - a - b) (wS h.left) := by
    intro a ha
    rw [← ratio_at_lag h low hD]
    exact dh_row h a ha hDN hD (zl D (by omega))
  have above : ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0 := by
    intro a ha
    by_cases haN : (a : ℕ) ≤ N
    · rw [row a haN]
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      rw [last b (by omega), zero_mul]
    · have h1 := h.span_left
      have h2 := h.span_right
      rw [dh_sub, dh_uA h.right (by omega), dh_uA h.left (by omega), sub_zero]
  refine ⟨?_, above⟩
  rw [(row_of_letters h hD hDN (ham ▸ am.pos) hmN low above).2 am ham]
  exact input

/-- **The width bound.**  Two items with one opening `j`, one extent `s` and one monic, whose
right multipliers agree through `s`, cannot have `s ≥ D` when the far border entry
`[X]_{j+D, j+m}` vanishes: it carries the pivot `(D, m)` of the intrinsic comparison. -/
theorem wide_item {F G C C' : Diagram} {N : ℕ} (h : Coequal F G N) {D m j s : ℕ} (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (am : ℕ+) (ham : (am : ℕ) = m)
    (top : dh am (uA h.right D - uA h.left D) ≠ 0)
    (above : ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0)
    (hC : ItemOf F j s C) (hC' : ItemOf G j s C') (hcls : cellSchur C = cellSchur C')
    (hchi : chi hC'.connected = chi hC.connected)
    (mu_eq : ∀ y ≤ s, coeff y (hC'.mu h.right) = coeff y (hC.mu h.left))
    (wide : D ≤ s) (hmj : 0 < m)
    (far : j + m ≤ N → ent h.xM (j + D) (N - (j + m)) = 0) : False := by
  classical
  have hFN := h.span_left
  have hGN := h.span_right
  have hjs : j + s < N := hFN ▸ hC.lt_span
  have cc : ∀ {A : Diagram} (hA : IsConnectedSkew A),
      PowerSeries.constantCoeff (uS hA) ≠ 0 := fun hA => constantCoeff_uS hA
  have one : ∀ {A : Diagram} (hA : IsConnectedSkew A), PowerSeries.constantCoeff (uS hA) = 1 :=
    fun hA => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  -- the intrinsic ratio is the ambient one through `s`
  have md : ∀ {f g : PowerSeries HField}, (∀ n ≤ s, coeff n f = coeff n g) →
      (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣ f - g := fun e =>
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => by rw [map_sub, e n (by omega), sub_self]
  have P1 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
      uS hC'.connected * (uS hC.connected)⁻¹
        - uS (isConnectedSkew_rotate hC.connected)
            * (uS (isConnectedSkew_rotate hC'.connected))⁻¹ :=
    md fun n hn => paired_ratio hC.connected hC'.connected hcls (by rw [hC.span_eq]; exact hn)
  have P2 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
      uS h.right * (uS h.left)⁻¹
        - uS (isConnectedSkew_rotate h.left) * (uS (isConnectedSkew_rotate h.right))⁻¹ :=
    md fun n hn => paired_ratio h.left h.right h.schur (by omega)
  have M : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
      uS (isConnectedSkew_rotate hC.connected) * (uS (isConnectedSkew_rotate hC'.connected))⁻¹
        - uS (isConnectedSkew_rotate h.left) * (uS (isConnectedSkew_rotate h.right))⁻¹ := by
    have d1 := md (f := hC'.mu h.right) (g := hC.mu h.left) mu_eq
    simp only [ItemOf.mu] at d1
    have x1 := PowerSeries.mul_inv_cancel _ (cc (isConnectedSkew_rotate h.left))
    have x2 := PowerSeries.mul_inv_cancel _ (cc (isConnectedSkew_rotate hC'.connected))
    have e : uS (isConnectedSkew_rotate hC.connected)
            * (uS (isConnectedSkew_rotate hC'.connected))⁻¹
          - uS (isConnectedSkew_rotate h.left) * (uS (isConnectedSkew_rotate h.right))⁻¹
        = -(uS (isConnectedSkew_rotate hC'.connected)
              * (uS (isConnectedSkew_rotate h.right))⁻¹
            - uS (isConnectedSkew_rotate hC.connected) * (uS (isConnectedSkew_rotate h.left))⁻¹)
          * (uS (isConnectedSkew_rotate h.left)
              * (uS (isConnectedSkew_rotate hC'.connected))⁻¹) := by
      linear_combination
        (-(uS (isConnectedSkew_rotate hC.connected)
            * (uS (isConnectedSkew_rotate hC'.connected))⁻¹)) * x1
          + (uS (isConnectedSkew_rotate h.left)
              * (uS (isConnectedSkew_rotate h.right))⁻¹) * x2
    rw [e]
    exact (dvd_neg.mpr d1).mul_right _
  have ratio : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
      uS hC'.connected * (uS hC.connected)⁻¹ - uS h.right * (uS h.left)⁻¹ := by
    have := dvd_add (dvd_add P1 M) (dvd_neg.mpr P2)
    convert this using 1
    ring
  have coeq : ∀ n ≤ s, coeff n (uS hC'.connected * (uS hC.connected)⁻¹)
      = coeff n (uS h.right * (uS h.left)⁻¹) := fun n hn => by
    have := PowerSeries.X_pow_dvd_iff.mp ratio n (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have order : ∀ {a b : PowerSeries HField}, PowerSeries.constantCoeff a = 1 →
      PowerSeries.constantCoeff b = 1 → ∀ n, (∀ i < n, coeff i b = coeff i a) →
      coeff n (b * a⁻¹) = (if n = 0 then 1 else 0) + (coeff n b - coeff n a) := by
    intro a b a1 b1 n hl
    have a0 : PowerSeries.constantCoeff a ≠ 0 := by rw [a1]; exact one_ne_zero
    have e1 : b * a⁻¹ = 1 + (b - a) * a⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ a0]
      ring
    rw [e1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul, sum_eq_single (n, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, a1, inv_one, mul_one, map_sub]
    · intro p hp hpne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 < n := by
        have : p.2 ≠ 0 := fun c' => hpne (Prod.ext (show p.1 = n by omega) c')
        omega
      rw [map_sub, hl p.1 this, sub_self, zero_mul]
    · intro c'
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) c'
  have cin : ∀ n ≤ D, (∀ i < n, uA hC.connected i = uA hC'.connected i) ∧
      uA hC'.connected n - uA hC.connected n = uA h.right n - uA h.left n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have below : ∀ i < n, uA hC.connected i = uA hC'.connected i := fun i hi => by
        have := (ih i hi (by omega)).2
        rw [low i (by omega), sub_self, sub_eq_zero] at this
        exact this.symm
      refine ⟨below, ?_⟩
      have r := coeq n (by omega)
      rw [order (one _) (one _) n (fun i hi => by
          simp only [uS, PowerSeries.coeff_mk, below i hi]),
        order (one _) (one _) n (fun i hi => by
          simp only [uS, PowerSeries.coeff_mk, low i (by omega)])] at r
      simp only [uS, PowerSeries.coeff_mk] at r
      exact add_left_cancel r
  -- the intrinsic comparison has lag `D`, with the same last raw
  have h' : Coequal C C' s := ⟨hC.connected, hC'.connected, hcls, hC.span_eq⟩
  have low' : ∀ i < D, uA h'.left i = uA h'.right i := (cin D le_rfl).1
  have dE : uA h'.right D - uA h'.left D = uA h.right D - uA h.left D := (cin D le_rfl).2
  have hms : m < s := by
    by_contra c
    apply top
    rw [← dE, dh_sub, dh_uA h'.right (by have := h'.span_right; omega),
      dh_uA h'.left (by have := h'.span_left; omega), sub_zero]
  have above' : ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h'.right D - uA h'.left D) = 0 :=
    fun a ha => by rw [dE]; exact above a ha
  obtain ⟨zero, slope⟩ := row_of_letters h' hD wide hmj hms.le low' above'
  have pivot : ent h'.xM D (s - m) ≠ 0 := by
    rw [← slope am ham, dE]
    exact top
  have rows : ∀ p < D, ∀ a ≤ s, ent h'.xM p a = 0 := by
    intro p hp a ha
    rcases Nat.eq_zero_or_pos p with c | c
    · rw [c, ent_of_lt _ (Nat.succ_pos s) (by omega)]
      exact h'.xM_zero_row _
    refine (h'.row_eq_zero_iff (by omega) c).2 (sub_eq_zero.1 ?_) a ha
    rw [zlog_sub h' hD low' p (by omega)]
    have : coeff p (uS h'.right * (uS h'.left)⁻¹) = 0 := by
      rw [order (one _) (one _) p (fun i hi => by
        simp only [uS, PowerSeries.coeff_mk, low' i (by omega)])]
      simp only [uS, PowerSeries.coeff_mk, low' p hp, sub_self, ite_eq_right c.ne', add_zero]
    rw [this, mul_zero]
  have deep : D < s - m := by
    have flip : ent h'.xM (s - m) D ≠ 0 := by
      rw [h'.ent_skew]
      exact neg_ne_zero.mpr pivot
    have h1 : ¬ s - m < D := fun c => flip (rows _ c D wide)
    have h2 : s - m ≠ D := fun c => by
      apply pivot
      have e := h'.ent_skew D D
      rw [c]
      have : (2 : HField) * ent h'.xM D D = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    omega
  -- the far border is the pivot
  apply pivot
  have eG := hC'.local_block h.right hGN (x := D) (y := s - m) wide (by omega)
  have eF := hC.local_block h.left hFN (x := D) (y := s - m) wide (by omega)
  rw [show j + s - (s - m) = j + m by omega] at eG eF
  have nu_eq : ∀ t ≤ s, coeff t (hC'.nu h.right) = coeff t (hC.nu h.left) := by
    intro t ht
    have d1 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
        hC'.nu h.right - hC.nu h.left := by
      simp only [ItemOf.nu]
      have x1 := PowerSeries.mul_inv_cancel _ (cc h.left)
      have x2 := PowerSeries.mul_inv_cancel _ (cc hC.connected)
      have e : uS hC'.connected * (uS h.right)⁻¹ - uS hC.connected * (uS h.left)⁻¹
          = (uS hC'.connected * (uS hC.connected)⁻¹ - uS h.right * (uS h.left)⁻¹)
              * (uS hC.connected * (uS h.right)⁻¹) := by
        have x3 := PowerSeries.mul_inv_cancel _ (cc h.right)
        linear_combination (-(uS hC'.connected * (uS h.right)⁻¹)) * x2
          + (uS hC.connected * (uS h.left)⁻¹) * x3
      rw [e]
      exact ratio.mul_right _
    have := PowerSeries.X_pow_dvd_iff.mp d1 t (by omega)
    rwa [map_sub, sub_eq_zero] at this
  have zfar := far (by omega)
  rw [ent_xM h (by omega) (by omega), eG, eF, hchi, ← sum_sub_distrib] at zfar
  have inner : ∀ p ∈ range (D + 1), p ≠ D →
      (∑ q ∈ range (s - m + 1), coeff (D - p) (hC'.nu h.right) * coeff (s - m - q) (hC'.mu h.right)
          * (ent (cM hC'.connected hC'.span_eq) p q
            - if p = 0 ∧ q = 0 then (chi hC.connected)⁻¹ else 0))
        - (∑ q ∈ range (s - m + 1), coeff (D - p) (hC.nu h.left) * coeff (s - m - q) (hC.mu h.left)
          * (ent (cM hC.connected hC.span_eq) p q
            - if p = 0 ∧ q = 0 then (chi hC.connected)⁻¹ else 0)) = 0 := by
    intro p hp hpD
    have := mem_range.mp hp
    rw [← sum_sub_distrib]
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    have x := rows p (by omega) q (by omega)
    rw [ent_xM h' (by omega) (by omega), sub_eq_zero] at x
    change ent (cM hC'.connected hC'.span_eq) p q = ent (cM hC.connected hC.span_eq) p q at x
    rw [nu_eq _ (by omega), mu_eq _ (by omega), x, sub_self]
  rw [sum_eq_single D inner (fun c => absurd (mem_range.mpr (Nat.lt_succ_self D)) c),
    ← sum_sub_distrib, sum_eq_single (s - m)] at zfar
  · have n0 : ∀ {A E : Diagram} (hE : ItemOf A j s E) (hA : IsConnectedSkew A),
        coeff 0 (hE.nu hA) = 1 ∧ coeff 0 (hE.mu hA) = 1 := by
      intro A E hE hA
      constructor <;>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] <;>
        simp only [ItemOf.nu, ItemOf.mu, map_mul, PowerSeries.constantCoeff_inv, one, inv_one,
          mul_one]
    rw [Nat.sub_self, Nat.sub_self, (n0 hC' h.right).1, (n0 hC' h.right).2, (n0 hC h.left).1,
      (n0 hC h.left).2] at zfar
    simp only [one_mul] at zfar
    rw [ent_xM h' (by omega) (by omega)]
    change ent (cM hC'.connected hC'.span_eq) D (s - m)
      - ent (cM hC.connected hC.span_eq) D (s - m) = 0
    linear_combination zfar
  · intro q hq hne
    have := mem_range.mp hq
    have x := zero q (by omega)
    rw [ent_xM h' (by omega) (by omega), sub_eq_zero] at x
    change ent (cM hC'.connected hC'.span_eq) D q = ent (cM hC.connected hC.span_eq) D q at x
    rw [nu_eq _ (by omega), mu_eq _ (by omega), x, sub_self]
  · intro c
    exact absurd (mem_range.mpr (Nat.lt_succ_self (s - m))) c

/-- **The items opened after the head agree.**  With cuts of both words at `m`, no visible
difference on the opening rows `m < i ≤ r` and vanishing far borders, the words agree from `m` to
every cut `c` of the first word at which the item covering `r` has not yet been passed, and the
items there have width below `D`. -/
theorem words_after_head {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m r : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (low : ∀ i < D, uA h.left i = uA h.right i) (cF : IsCut F m) (cG : IsCut G m)
    (am : ℕ+) (ham : (am : ℕ) = m) (top : dh am (uA h.right D - uA h.left D) ≠ 0)
    (above : ∀ a : ℕ+, m < (a : ℕ) → dh a (uA h.right D - uA h.left D) = 0)
    (far : ∀ y, m < y → y ≤ r → y + m ≤ N → ent h.xM (y + D) (N - (y + m)) = 0)
    (visible : ∀ i j, m < i → i ≤ r → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0) :
    ∀ c, m ≤ c → (∀ k, r ≤ k → k < c → ¬ IsCut F k) → IsCut F c →
      IsCut G c ∧ (∀ k, m < k → k ≤ c → wordX G k = wordX F k ∧ wordY G k = wordY F k) ∧
        ∀ a b, m ≤ a → a < b → b ≤ c → IsCut F a → IsCut F b →
          (∀ x, a < x → x < b → ¬ IsCut F x) → b ≤ a + D := by
  classical
  have hFN := h.span_left
  have hGN := h.span_right
  have hcwF := closedWord_wordX_wordY h.left
  have hcwG := closedWord_wordX_wordY h.right
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hmc hfirst cFc
    rcases hmc.lt_or_eq with hlt | heq
    swap
    · subst heq
      exact ⟨cG, fun k h1 h3 => absurd h3 (by omega),
        fun a b h1 h3 h4 => absurd h4 (by omega)⟩
    have hcN : c < N := hFN ▸ cFc.1
    -- the last cut of the first word below `c`
    set c' := Nat.findGreatest (IsCut F) (c - 1) with hc'
    have hmc' : m ≤ c' := Nat.le_findGreatest (by omega) cF
    have hc'c : c' ≤ c - 1 := Nat.findGreatest_le _
    have cF' : IsCut F c' := Nat.findGreatest_spec (P := IsCut F) (m := m) (by omega) cF
    have hc'r : c' < r := by
      by_contra q
      exact hfirst c' (by omega) (by omega) cF'
    obtain ⟨cG', ag, wid⟩ := ih c' (by omega) hmc' (fun k h1 h3 => hfirst k h1 (by omega)) cF'
    have nocut : ∀ k, c' < k → k < c → heightB F k ≠ 1 := by
      intro k h1 h3 h4
      have : k ≤ c' := Nat.le_findGreatest (P := IsCut F) (by omega) ⟨by omega, h4⟩
      omega
    obtain ⟨j, hj⟩ : ∃ j, j = c' + 1 := ⟨_, rfl⟩
    have hj1 : j - 1 = c' := by omega
    have hjc : j ≤ c := by omega
    have cFj : IsCut F (j - 1) := hj1 ▸ cF'
    have cGj : IsCut G (j - 1) := hj1 ▸ cG'
    -- an extreme of one word over a cut of the other is a visible difference
    have vis0 : ∀ b, j ≤ b → b ≤ N →
        ent (cM h.right hGN) j (N - b) = ent (cM h.left hFN) j (N - b) := by
      intro b h1 h3
      have v := visible j b (by omega) (by omega) h1 h3
      rw [ent_xM h (by omega) (by omega), sub_eq_zero] at v
      exact v
    -- it suffices to match the item at `j`
    have done : c ≤ c' + D → IsCut G c →
        (∀ k, j ≤ k → k ≤ c → wordX G k = wordX F k ∧ wordY G k = wordY F k) →
        IsCut G c ∧ (∀ k, m < k → k ≤ c → wordX G k = wordX F k ∧ wordY G k = wordY F k) ∧
          ∀ a b, m ≤ a → a < b → b ≤ c → IsCut F a → IsCut F b →
            (∀ x, a < x → x < b → ¬ IsCut F x) → b ≤ a + D := by
      intro width g items
      refine ⟨g, fun k h1 h3 => ?_, fun a b h1 h3 h4 cFa cFb between => ?_⟩
      · rcases Nat.lt_or_ge k j with q | q
        · exact ag k h1 (by omega)
        · exact items k q h3
      rcases Nat.lt_or_ge c' b with q | q
      swap
      · exact wid a b h1 h3 q cFa cFb between
      have hbc : b = c := by
        rcases h4.lt_or_eq with p | p
        · exact absurd cFb.2 (nocut b q p)
        · exact p
      have hac : a = c' := by
        rcases lt_trichotomy a c' with p | p | p
        · exact absurd cF' (between c' p (by omega))
        · exact p
        · exact absurd cFa.2 (nocut a p (by omega))
      omega
    have itemF := exists_item_of_cut hcwF (a := j) (by omega) (hFN.symm ▸ (by omega : j < N))
      cFj.2
    have itemG := exists_item_of_cut hcwG (a := j) (by omega) (hGN.symm ▸ (by omega : j < N))
      cGj.2
    rcases itemF with nF | ⟨b, hb, iF⟩
    · have hcj : c = j := by
        by_contra q
        exact nocut j (by omega) (by omega) nF.2.2
      have cFj' : IsCut F j := ⟨hFN.symm ▸ (by omega : j < N), nF.2.2⟩
      rcases itemG with nG | ⟨b', hb', iG⟩
      · have cGj' : IsCut G j := ⟨hGN.symm ▸ (by omega : j < N), nG.2.2⟩
        have v := vis0 j le_rfl (by omega)
        rw [diag_entry h.right hGN (by omega) cGj cGj',
          diag_entry h.left hFN (by omega) cFj cFj'] at v
        have flat : ∀ {A : Diagram}, IsNeutralItem (wordX A) (wordY A) j →
            wordX A j = wordY A j := by
          intro A n
          have e1 := wordHeight_succ (wordX A) (wordY A) (j - 1)
          rw [show j - 1 + 1 = j by omega, n.2.2, n.2.1] at e1
          omega
        have mem : ∀ {A : Diagram}, IsConnectedSkew A → span A = N →
            (j ∈ boundaryY A ↔ wordY A j = 1) := by
          intro A _ hA
          simp only [boundaryY, mem_filter, mem_range, and_iff_right_iff_imp]
          intro _
          omega
        rw [if_congr (mem h.right hGN) rfl rfl, if_congr (mem h.left hFN) rfl rfl] at v
        have yG := (hcwG.binary j (by omega) (hGN.symm ▸ (by omega : j < N))).2
        have yF := (hcwF.binary j (by omega) (hFN.symm ▸ (by omega : j < N))).2
        have yy : wordY G j = wordY F j := by
          rcases yG with a | a <;> rcases yF with b | b <;> simp [a, b] at v ⊢
        refine done (by omega) (hcj ▸ cGj') fun k h1 h3 => ?_
        have : k = j := by omega
        subst this
        exact ⟨by rw [flat nG, flat nF, yy], yy⟩
      · exfalso
        obtain ⟨C', hC'⟩ := exists_itemOf h.right iG hb'
        have hl := iG.lt
        have hbN : b' < N := hGN ▸ hb'
        have ex := hC'.extreme_ne_zero h.right hGN
        rw [show j + (b' - j) = b' by omega] at ex
        apply ex
        rw [vis0 b' (by omega) (by omega),
          cM_eq_zero_of_cut h.left hFN cFj' le_rfl (by omega) (by omega)]
    have hbN : b < N := hFN ▸ hb
    have hbl := iF.lt
    have cFb : IsCut F b := ⟨hb, iF.ret⟩
    have hbc : b = c := by
      rcases lt_trichotomy b c with q | q | q
      · exact absurd iF.ret (nocut b (by omega) q)
      · exact q
      · have := iF.above c hjc q
        have h1 : heightB F c = 1 := cFc.2
        rw [heightB] at h1
        omega
    obtain ⟨C, hC⟩ := exists_itemOf h.left iF hb
    have exF := hC.extreme h.left hFN
    rw [show j + (b - j) = b by omega] at exF
    have neF : ent (cM h.left hFN) j (N - b) ≠ 0 := by
      rw [exF, neg_ne_zero]; exact inv_ne_zero (chi_ne_zero _)
    rcases itemG with nG | ⟨b', hb', iG⟩
    · exfalso
      have cGj' : IsCut G j := ⟨hGN.symm ▸ (by omega : j < N), nG.2.2⟩
      apply neF
      rw [← vis0 b (by omega) (by omega),
        cM_eq_zero_of_cut h.right hGN cGj' le_rfl (by omega) (by omega)]
    have hbN' : b' < N := hGN ▸ hb'
    have hbl' := iG.lt
    have cGb : IsCut G b' := ⟨hb', iG.ret⟩
    obtain ⟨C', hC'⟩ := exists_itemOf h.right iG hb'
    have exG := hC'.extreme h.right hGN
    rw [show j + (b' - j) = b' by omega] at exG
    have neG : ent (cM h.right hGN) j (N - b') ≠ 0 := by
      rw [exG, neg_ne_zero]; exact inv_ne_zero (chi_ne_zero _)
    have hbb : b' = b := by
      rcases lt_trichotomy b' b with q | q | q
      · exfalso
        apply neF
        rw [← vis0 b (by omega) (by omega),
          cM_eq_zero_of_cut h.right hGN cGb (by omega) q (by omega)]
      · exact q
      · exfalso
        apply neG
        rw [vis0 b' (by omega) (by omega),
          cM_eq_zero_of_cut h.left hFN cFb (by omega) q (by omega)]
    subst hbb
    have hsp : span C = span C' := hC.span_eq.trans hC'.span_eq.symm
    have hchi : chi hC'.connected = chi hC.connected := by
      have v := vis0 b' (by omega) (by omega)
      rw [exG, exF, neg_inj, _root_.inv_inj] at v
      exact v
    have hcls : cellSchur C = cellSchur C' :=
      cellSchur_eq_of_chi_eq hC.connected hC'.connected hsp hchi.symm
    have key : b' - j < D ∧ uA hC.connected = uA hC'.connected := by
      set s := b' - j with hs
      -- the opening row reads `μ`
      have row : ∀ {A E : Diagram} (hE : ItemOf A j s E) (hA : IsConnectedSkew A)
          (hN : span A = N) (y : ℕ), y ≤ s →
          ent (cM hA hN) j (N - (j + s - y))
            = -(coeff y (hE.mu hA) * (chi hE.connected)⁻¹) := by
        intro A E hE hA hN y hy
        have e := hE.local_block hA hN (x := 0) (y := y) (Nat.zero_le _) hy
        have nu0 : coeff 0 (hE.nu hA) = 1 := by
          rw [ItemOf.nu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
            PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
        have row0 : ∀ q, ent (cM hE.connected hE.span_eq) 0 q = 0 := by
          intro q
          by_cases hq : q < s + 1
          swap
          · unfold ent
            rw [dite_eq_right fun c => hq c.2]
          rw [ent_of_lt _ (Nat.succ_pos s) hq, cM, Matrix.mul_apply]
          exact sum_eq_zero fun k _ => by
            rw [show (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) = 0 from rfl, qM_zero_row, zero_mul]
        rw [Nat.add_zero] at e
        rw [e]
        simp only [zero_add, range_one, sum_singleton, true_and, Nat.sub_zero, nu0, one_mul,
          row0, zero_sub]
        rw [sum_eq_single 0]
        · rw [ite_eq_left rfl, Nat.sub_zero, mul_neg]
        · intro q _ hq
          rw [ite_eq_right hq, neg_zero, mul_zero]
        · intro c
          exact absurd (mem_range.mpr (Nat.succ_pos y)) c
      have mu_eq : ∀ y ≤ s, coeff y (hC'.mu h.right) = coeff y (hC.mu h.left) := by
        intro y hy
        have v := vis0 (j + s - y) (by omega) (by omega)
        rw [row hC' h.right hGN y hy, row hC h.left hFN y hy, hchi, neg_inj] at v
        exact mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) v
      -- a wide item would carry the pivot of the lag to the far border
      have hsD : s < D := by
        by_contra wide
        exact wide_item h hD low am ham top above hC hC' hcls hchi mu_eq (by omega)
          (by omega) (fun q => far j (by omega) (by omega) q)
      refine ⟨hsD, ?_⟩
      -- hence the turned item inputs agree through `s`
      have rot : ∀ i ≤ s, uA (isConnectedSkew_rotate hC.connected) i
          = uA (isConnectedSkew_rotate hC'.connected) i := by
        have cc : ∀ {A : Diagram} (hA : IsConnectedSkew A),
            PowerSeries.constantCoeff (uS hA) ≠ 0 := fun hA => constantCoeff_uS hA
        have amb := uA_rotate_agree h (show D ≤ N by
          have := h.span_left ▸ cF.1
          omega) low
        have d1 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
            hC'.mu h.right - hC.mu h.left :=
          PowerSeries.X_pow_dvd_iff.mpr fun y hy => by
            rw [map_sub, mu_eq y (by omega), sub_self]
        have d2 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
            uS (isConnectedSkew_rotate h.right) - uS (isConnectedSkew_rotate h.left) :=
          PowerSeries.X_pow_dvd_iff.mpr fun y hy => by
            simp only [uS, map_sub, PowerSeries.coeff_mk, amb y (by omega), sub_self]
        have d3 : (PowerSeries.X : PowerSeries HField) ^ (s + 1) ∣
            uS (isConnectedSkew_rotate hC'.connected)
              - uS (isConnectedSkew_rotate hC.connected) := by
          have x1 := PowerSeries.inv_mul_cancel _ (cc (isConnectedSkew_rotate h.left))
          have x2 := PowerSeries.inv_mul_cancel _ (cc (isConnectedSkew_rotate h.right))
          have e : uS (isConnectedSkew_rotate hC'.connected)
                - uS (isConnectedSkew_rotate hC.connected)
              = (hC'.mu h.right - hC.mu h.left) * uS (isConnectedSkew_rotate h.right)
                + hC.mu h.left * (uS (isConnectedSkew_rotate h.right)
                  - uS (isConnectedSkew_rotate h.left)) := by
            simp only [ItemOf.mu]
            linear_combination (-(uS (isConnectedSkew_rotate hC'.connected))) * x2
              + uS (isConnectedSkew_rotate hC.connected) * x1
          rw [e]
          exact dvd_add (d1.mul_right _) (d2.mul_left _)
        intro i hi
        have := PowerSeries.X_pow_dvd_iff.mp d3 i (by omega)
        simp only [uS, map_sub, PowerSeries.coeff_mk, sub_eq_zero] at this
        exact this.symm
      funext n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.lt_or_ge s n with q | q
        · have e1 := hC.span_eq
          have e2 := hC'.span_eq
          rw [uA_of_le hC.connected (show span C ≤ n by omega),
            uA_of_le hC'.connected (show span C' ≤ n by omega)]
        have r := paired_ratio hC.connected hC'.connected hcls (m := n)
          (by have := hC.span_eq; omega)
        have order : ∀ {a b : PowerSeries HField}, PowerSeries.constantCoeff a = 1 →
            PowerSeries.constantCoeff b = 1 → (∀ i < n, coeff i b = coeff i a) →
            coeff n (b * a⁻¹) = (if n = 0 then 1 else 0) + (coeff n b - coeff n a) := by
          intro a b a1 b1 hl
          have a0 : PowerSeries.constantCoeff a ≠ 0 := by rw [a1]; exact one_ne_zero
          have e1 : b * a⁻¹ = 1 + (b - a) * a⁻¹ := by
            rw [sub_mul, PowerSeries.mul_inv_cancel _ a0]
            ring
          rw [e1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul, sum_eq_single (n, 0)]
          · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
              PowerSeries.constantCoeff_inv, a1, inv_one, mul_one, map_sub]
          · intro p hp hpne
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            have : p.1 < n := by
              have : p.2 ≠ 0 := fun c' => hpne (Prod.ext (show p.1 = n by omega) c')
              omega
            rw [map_sub, hl p.1 this, sub_self, zero_mul]
          · intro c'
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) c'
        have one : ∀ {A : Diagram} (hA : IsConnectedSkew A),
            PowerSeries.constantCoeff (uS hA) = 1 :=
          fun hA => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
        change coeff n (uS hC'.connected * (uS hC.connected)⁻¹)
          = coeff n (uS (isConnectedSkew_rotate hC.connected)
              * (uS (isConnectedSkew_rotate hC'.connected))⁻¹) at r
        rw [order (one _) (one _) (fun i hi => by
            simp only [uS, PowerSeries.coeff_mk, ih i hi]),
          order (one _) (one _) (fun i hi => by
            simp only [uS, PowerSeries.coeff_mk, rot i (by omega)])] at r
        simp only [uS, PowerSeries.coeff_mk, rot n q, sub_self] at r
        exact (sub_eq_zero.mp (add_left_cancel r)).symm
    have hsmall := key.1
    have hu := key.2
    have ht : IsTranslate C C' := eq_translate_of_uA_eq hC.connected hC'.connected hsp hu
    have hsD : b' - j < D := hsmall
    refine done (by omega) (hbc ▸ cGb) fun k h1 h3 => ?_
    obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
    have ht' : t ≤ b' - j := by omega
    have w := words_of_isTranslate hC.connected ht (k := t) (by rw [hC.span_eq]; exact ht')
    exact ⟨by rw [← hC'.wordX_eq t ht', ← hC.wordX_eq t ht', w.1],
      by rw [← hC'.wordY_eq t ht', ← hC.wordY_eq t ht', w.2]⟩

/-! ## Letters above the lag -/

/-- The elements in the letters below `D`. -/
def Below (D : ℕ) (x : HField) : Prop := ∀ a : ℕ+, D ≤ a → dh a x = 0

/-- The polynomials in the letters from `D` on, over the letters below `D`. -/
noncomputable def abovePoly (D : ℕ) : Subring HField :=
  Subring.closure {x | Below D x ∨ ∃ a : ℕ+, D ≤ a ∧ x = hK a}

theorem Below.mem {D : ℕ} {x : HField} (h : Below D x) : x ∈ abovePoly D :=
  Subring.subset_closure (Or.inl h)

theorem below_hK {D n : ℕ} (hn : n < D) : Below D (hK n) := by
  intro a ha
  rw [dh_hK, ite_eq_right (by omega)]

theorem hK_mem (D n : ℕ) : hK n ∈ abovePoly D := by
  rcases Nat.lt_or_ge n D with h | h
  · exact (below_hK h).mem
  rcases Nat.eq_zero_or_pos n with c | c
  · have : (hK 0 : HField) = 1 := by simp [hK]
    rw [c, this]
    exact one_mem _
  exact Subring.subset_closure (Or.inr ⟨⟨n, c⟩, h, rfl⟩)

/-- A padded inverse of a square of side at most `D` uses letters below `D` only. -/
theorem below_inverse {n D : ℕ} (hn : n ≤ D) {S T : Finset (Fin n)}
    {L : Matrix (Fin n) (Fin n) HField} (hL : IsPaddedInverse (mulMat n hS) S T L) (x y : Fin n) :
    Below D (L x y) := by
  intro a ha
  have zT : ∀ p q : Fin n, dh a (mulMat n (hS : PowerSeries HField) p q) = 0 := by
    intro p q
    simp only [mulMat, Matrix.of_apply]
    split_ifs
    · rw [hS, PowerSeries.coeff_mk]
      exact below_hK (by have := p.isLt; omega) a ha
    · exact dh_zero a
  by_cases hx : x ∈ S
  swap
  · have : L x y = 0 := by
      by_contra c
      exact hx (hL.support x y c).1
    rw [this, dh_zero]
  by_cases hy : y ∈ T
  swap
  · have : L x y = 0 := by
      by_contra c
      exact hy (hL.support x y c).2
    rw [this, dh_zero]
  -- the derivative of a column is a homogeneous solution
  set v : Fin n → HField := fun z => dh a (L z y) with hv
  have vS : ∀ z, z ∉ S → v z = 0 := fun z hz => by
    have : L z y = 0 := by
      by_contra c
      exact hz (hL.support z y c).1
    simp only [hv, this, dh_zero]
  have hom : ∀ p ∈ T, (mulMat n hS *ᵥ v) p = 0 := by
    intro p hp
    have e := hL.right p hp y hy
    have d := congrArg (dh a) e
    rw [Matrix.mul_apply, dh_sum] at d
    have r : dh a (if p = y then (1 : HField) else 0) = 0 := by
      split_ifs
      · simpa using dh_algebraMap a 1
      · exact dh_zero a
    rw [r] at d
    change ∑ q, mulMat n hS p q * v q = 0
    rw [← d]
    exact sum_congr rfl fun q _ => by rw [dh_mul, zT, zero_mul, zero_add]
  have : v x = ((L * mulMat n hS) *ᵥ v) x := by
    change v x = ∑ z, (L * mulMat n hS) x z * v z
    rw [sum_eq_single x]
    · rw [hL.left x hx x hx, ite_eq_left rfl, one_mul]
    · intro z _ hz
      by_cases hzS : z ∈ S
      · rw [hL.left x hx z hzS, ite_eq_right hz.symm, zero_mul]
      · rw [vS z hzS, mul_zero]
    · intro c
      exact absurd (mem_univ _) c
  change v x = 0
  rw [this, ← Matrix.mulVec_mulVec]
  change ∑ p, L x p * (mulMat n hS *ᵥ v) p = 0
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ T
  · rw [hom p hp, mul_zero]
  · have : L x p = 0 := by
      by_contra c
      exact hp (hL.support x p c).2
    rw [this, zero_mul]

/-- A cut of a word at `N - D` is a cut of its turn at `D - 1`. -/
private theorem cut_turn {A : Diagram} (hA : IsConnectedSkew A) {N D : ℕ} (hAN : span A = N)
    (hD : 0 < D) (hDN : D < N) (cut : IsCut A (N - D)) : IsCut (rotate A) (D - 1) := by
  refine ⟨by rw [span_rotate]; omega, ?_⟩
  rw [Induction.heightB_rotate hA (by omega), show span A - 1 - (D - 1) = N - D by omega]
  exact cut.2

/-- The inverse of the input of `F` below `D` uses letters below `D`. -/
theorem below_inv_uS {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D : ℕ} (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D) :
    ∀ t < D, Below D (coeff t (uS h.left)⁻¹) := by
  have uFlow : ∀ i < D, Below D (uA h.left i) := by
    intro i hi a ha
    obtain ⟨-, cut, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix h.left cut
    rw [← hPu i (by omega)]
    exact dh_uA hP (by omega) i
  have Vlow : ∀ t < D, Below D (coeff t (uS h.left)⁻¹) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht a ha
      have c0 : PowerSeries.constantCoeff (uS h.left) = 1 := by
        rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
      rw [PowerSeries.coeff_inv]
      split_ifs
      · simpa [c0] using dh_algebraMap a 1
      rw [c0, inv_one, neg_one_mul, dh_neg, neg_eq_zero, dh_sum]
      refine sum_eq_zero fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      split_ifs with q
      · rw [dh_mul, ih p.2 q (by omega) a ha, mul_zero, add_zero]
        have : Below D (coeff p.1 (uS h.left)) := by
          rw [uS, PowerSeries.coeff_mk]
          exact uFlow p.1 (by omega)
        rw [this a ha, zero_mul]
      · exact dh_zero a
  exact Vlow

/-! ## The marker -/

/-- A derivation which kills `α = d c` and is nilpotent on `lam` forces `lam = 0` when
`d (c * lam) = 0`. -/
private theorem eq_zero_of_marker (d : HField → HField) (dadd : ∀ x y, d (x + y) = d x + d y)
    (dmul : ∀ x y, d (x * y) = d x * y + x * d y) (dnat : ∀ n : ℕ, d n = 0) {c lam α : HField}
    (hc : d c = α) (hα : d α = 0) (α0 : α ≠ 0) (h : d (c * lam) = 0)
    (nil : ∃ n, d^[n] lam = 0) : lam = 0 := by
  have d0 : d 0 = 0 := by simpa using dnat 0
  have iter : ∀ k, d^[k + 1] (c * lam) = c * d^[k + 1] lam + (k + 1 : ℕ) * α * d^[k] lam := by
    intro k
    induction k with
    | zero => simp [dmul, hc, add_comm]
    | succ k ih =>
      rw [Function.iterate_succ_apply' d (k + 1), ih, dadd, dmul, dmul, dmul, dnat, hα, hc,
        ← Function.iterate_succ_apply' d (k + 1), ← Function.iterate_succ_apply' d k]
      push_cast
      ring
  have zero : ∀ k, d^[k + 1] (c * lam) = 0 := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => rw [Function.iterate_succ_apply', ih, d0]
  obtain ⟨n, hn⟩ := nil
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih ?_
    have e := iter n
    rw [zero, hn, mul_zero, zero_add, eq_comm] at e
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero) α0)

/-- A derivation which kills the letters below `D` and is nilpotent on the letters from `D` on is
nilpotent on every polynomial in them. -/
private theorem nilpotent_of_mem (d : HField → HField) (dadd : ∀ x y, d (x + y) = d x + d y)
    (dmul : ∀ x y, d (x * y) = d x * y + x * d y) {D : ℕ} (low : ∀ x, Below D x → d x = 0)
    (letter : ∀ a : ℕ+, D ≤ a → d (d (hK a)) = 0) {x : HField} (hx : x ∈ abovePoly D) :
    ∃ n, d^[n] x = 0 := by
  have d0 : d 0 = 0 := low 0 fun a _ => dh_zero a
  have iter0 : ∀ n, d^[n] 0 = 0 := fun n => Function.iterate_fixed d0 n
  have iadd : ∀ n x y, d^[n] (x + y) = d^[n] x + d^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x y; simp only [Function.iterate_succ_apply, dadd, ih]
  have mono : ∀ {n m x}, n ≤ m → d^[n] x = 0 → d^[m] x = 0 := by
    intro n m x h e
    rw [show m = (m - n) + n by omega, Function.iterate_add_apply, e, iter0]
  have prod : ∀ s n m x y, n + m = s → d^[n] x = 0 → d^[m] y = 0 → d^[s] (x * y) = 0 := by
    intro s
    induction s with
    | zero =>
      intro n m x y hs hx _
      have : n = 0 := by omega
      subst this
      simp only [Function.iterate_zero_apply] at hx ⊢
      rw [hx, zero_mul]
    | succ s ih =>
      intro n m x y hs hx hy
      rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hx
        rw [hx, zero_mul, iter0]
      rcases m with _ | m
      · simp only [Function.iterate_zero_apply] at hy
        rw [hy, mul_zero, iter0]
      rw [Function.iterate_succ_apply, dmul, iadd,
        ih n (m + 1) (d x) y (by omega) (by rwa [← Function.iterate_succ_apply]) hy,
        ih (n + 1) m x (d y) (by omega) hx (by rwa [← Function.iterate_succ_apply]), add_zero]
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with h | ⟨a, ha, rfl⟩
    · exact ⟨1, low x h⟩
    · exact ⟨2, letter a ha⟩
  | zero => exact ⟨0, rfl⟩
  | one =>
    refine ⟨1, low 1 fun a _ => ?_⟩
    simpa using dh_algebraMap a 1
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, by rw [iadd, mono (le_max_left _ _) hn, mono (le_max_right _ _) hm,
      add_zero]⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    have := iadd n x (-x)
    rw [add_neg_cancel, iter0, hn, zero_add] at this
    exact this.symm
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, prod _ n m x y rfl hn hm⟩

/-- **`eq:lag-polynomial`.**  Under the head and far-border hypotheses of `lem:lag-marker`, the
coefficient `R[D + δ]` of `R = U_G / U_F` is `R[D]` times a polynomial in the letters from `D`
on. -/
theorem lag_polynomial {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D J₀ δ : ℕ} (hD : 0 < D)
    (hJ : J₀ ≤ δ) (hδ : δ < D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (far : ∀ y, D + J₀ < y → y ≤ D + δ → y + (D + J₀) ≤ N →
      ent h.xM (y + D) (N - (y + (D + J₀))) = 0)
    (visible : ∀ i j, D < i → i ≤ D + δ → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0) :
    ∃ lam ∈ abovePoly D, coeff (D + δ) (uS h.right * (uS h.left)⁻¹)
      = (uA h.right D - uA h.left D) * lam := by
  classical
  have hFN := h.span_left
  have hGN := h.span_right
  obtain ⟨m, hm⟩ : ∃ m, m = D + J₀ := ⟨_, rfl⟩
  rw [← hm] at input last far
  have hDm : D ≤ m := by omega
  have h2 : m < 2 * D := by omega
  have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
    (uA_congr h.left h.right (hFN.trans hGN.symm) fun k hk => words_of_isTranslate h.left ht hk) D)
  have half : 2 * D < N := hFN ▸ eq_half h.left h.right h.schur hne hD low ne
  obtain ⟨cF, cG, one, -⟩ := lag_corner_complete h hD hDm h2 low ne
    (fun i j h1 h3 h4 h5 => visible i j h1 (by omega) h4 h5) input last
  have hmN : m < N := hFN ▸ cF.1
  -- the first cut of the first word from the row on
  have ex : ∃ c, D + δ ≤ c ∧ IsCut F c := by
    refine ⟨N - 1, by omega, by omega, ?_⟩
    have := (closedWord_wordX_wordY h.left).height_pred
    rw [hFN] at this
    exact this
  obtain ⟨e, he⟩ : ∃ e, e = Nat.find ex := ⟨_, rfl⟩
  have eprop : D + δ ≤ e ∧ IsCut F e := he ▸ Nat.find_spec ex
  have efirst : ∀ k, D + δ ≤ k → k < e → ¬ IsCut F k := fun k h1 h3 q =>
    Nat.find_min ex (he ▸ h3) ⟨h1, q⟩
  have heN : e < N := hFN ▸ eprop.2.1
  have hme : m ≤ e := by omega
  obtain ⟨am, ham⟩ : ∃ am : ℕ+, (am : ℕ) = m := ⟨⟨m, by omega⟩, rfl⟩
  obtain ⟨top, above⟩ := letters_of_row h hD (by omega : D ≤ N) hmN.le low input last am ham
  have after := words_after_head h hD hDm low cF cG am ham top above far
    (fun i j h1 h3 h4 h5 => visible i j (by omega) h3 h4 h5)
  obtain ⟨cGe, ag, widths⟩ := after e hme efirst eprop.2
  have span_eq : span F = span G := hFN.trans hGN.symm
  have memX : ∀ k, m < k → k ≤ e → (k ∈ boundaryX G ↔ k ∈ boundaryX F) := fun k h1 h3 => by
    simp only [boundaryX, mem_filter, mem_range, span_eq, (ag k h1 h3).1]
  have memY : ∀ k, m < k → k ≤ e → (k ∈ boundaryY G ↔ k ∈ boundaryY F) := fun k h1 h3 => by
    simp only [boundaryY, mem_filter, mem_range, span_eq, (ag k h1 h3).2]
  -- the line on the union
  set Δ : ℕ → HField := fun k => uA h.right k - uA h.left k with hΔ
  have ΔD : Δ D ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have Δlow : ∀ k < D, Δ k = 0 := fun k hk => by simp only [hΔ, low k hk, sub_self]
  obtain ⟨e', efree, -, line⟩ :=
    union_line h.left h.right span_eq hD hDm h2 cF low ne one
  have upto : ∀ c, m ≤ c → c ≤ e → IsCut F c → ∀ k ≤ c, Δ k / Δ D ∈ abovePoly D := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hmc hce cFc k hk
      rcases hmc.lt_or_eq with hlt | heq
      swap
      · refine Below.mem fun a ha => ?_
        have : Δ k / Δ D = e' k := by
          change (uA h.right k - uA h.left k) / Δ D = e' k
          rw [line k (by omega)]
          exact mul_div_cancel_left₀ _ ΔD
        rw [this]
        exact efree a ha k
      have hcN : c < N := by omega
      obtain ⟨c', hc'⟩ : ∃ c', c' = Nat.findGreatest (IsCut F) (c - 1) := ⟨_, rfl⟩
      have hmc' : m ≤ c' := hc' ▸ Nat.le_findGreatest (by omega) cF
      have hc'c : c' ≤ c - 1 := hc' ▸ Nat.findGreatest_le _
      have cF' : IsCut F c' :=
        hc' ▸ Nat.findGreatest_spec (P := IsCut F) (m := m) (by omega) cF
      have nocut : ∀ x, c' < x → x < c → ¬ IsCut F x := by
        intro x h1 h3 q
        have : x ≤ c' := hc' ▸ Nat.le_findGreatest (P := IsCut F) (by omega) q
        omega
      have prev := ih c' (by omega) hmc' (by omega) cF'
      rcases Nat.lt_or_ge c' k with hkc | hkc
      swap
      · exact prev k hkc
      have hc'r : c' < D + δ := by
        by_contra q
        exact efirst c' (by omega) (by omega) cF'
      have width : c ≤ c' + D := widths c' c hmc' (by omega) hce cF' cFc nocut
      obtain ⟨cGc, -⟩ := after c hmc (fun x h1 h3 => efirst x h1 (by omega)) cFc
      -- the block `(c', c]`
      obtain ⟨s, hs⟩ : ∃ s, s = c' + 1 := ⟨_, rfl⟩
      obtain ⟨n, hn⟩ : ∃ n, n = c - s + 1 := ⟨_, rfl⟩
      have hnD : n ≤ D := by omega
      have hnm : ∀ x : Fin n, s + (x : ℕ) ≤ c := fun x => by have := x.isLt; omega
      have hnN : ∀ x : Fin n, s + (x : ℕ) < N + 1 := fun x => by have := hnm x; omega
      obtain ⟨sq, -⟩ := local_square h.left hFN hn (by omega : 0 < s) (by omega : s ≤ c)
        (show IsCut F (s - 1) by rwa [show s - 1 = c' by omega]) cFc hnN
      set L := localL h.left hFN hnN with hL
      set v : Fin n → HField := fun x => Δ (s + x) / Δ D with hv
      have vS : ∀ x, x ∉ localSet n s (boundaryY F) → v x = 0 := by
        intro x hx
        have hxm := hnm x
        have nF : s + (x : ℕ) ∉ boundaryY F := fun q => hx (mem_localSet.mpr q)
        have nG : s + (x : ℕ) ∉ boundaryY G := fun q =>
          nF ((memY _ (by omega) (by omega)).mp q)
        simp only [hv, hΔ, (isInput_uA h.right).support _ nG, (isInput_uA h.left).support _ nF,
          sub_self, zero_div]
      set f : Fin n → HField := fun x => (mulMat n hS *ᵥ v) x with hf
      have fmem : ∀ x ∈ localSet n s (boundaryX F), f x ∈ abovePoly D := by
        intro x hx
        have hxm := hnm x
        have xF := mem_localSet.mp hx
        have xG : s + (x : ℕ) ∈ boundaryX G := (memX _ (by omega) (by omega)).mpr xF
        have zero : heat (fun k => Δ k / Δ D) (s + x) = 0 := by
          have : heat (fun k => Δ k / Δ D) (s + x)
              = (heat (uA h.right) (s + x) - heat (uA h.left) (s + x)) / Δ D := by
            unfold heat
            rw [← sum_sub_distrib, sum_div]
            exact sum_congr rfl fun y _ => by
              simp only [hΔ]
              ring
          rw [this, (isInput_uA h.right).test _ xG (by omega),
            (isInput_uA h.left).test _ xF (by omega), sub_self, zero_div]
        have split : heat (fun k => Δ k / Δ D) (s + x)
            = (∑ y ∈ range s, hK (s + x - y) * (Δ y / Δ D)) + f x := by
          unfold heat
          rw [show s + (x : ℕ) + 1 = s + ((x : ℕ) + 1) by omega, sum_range_add]
          congr 1
          have := mulMat_mulVec (K := HField) (n := n) hS
            (PowerSeries.mk fun j => Δ (s + j) / Δ D) x
          simp only [PowerSeries.coeff_mk] at this
          change _ = (mulMat n hS *ᵥ fun j : Fin n => Δ (s + j) / Δ D) x
          rw [this, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            ← sum_range_reflect]
          refine sum_congr rfl fun j hj => ?_
          have := mem_range.mp hj
          simp only [hS, PowerSeries.coeff_mk]
          congr 2
          · omega
        rw [split] at zero
        rw [eq_neg_of_add_eq_zero_right zero]
        refine neg_mem (sum_mem fun y hy => mul_mem (hK_mem D _) (prev y ?_))
        have := mem_range.mp hy
        omega
      obtain ⟨y, hy⟩ : ∃ y : Fin n, k = s + y :=
        ⟨⟨k - s, by omega⟩, by change k = s + (k - s); omega⟩
      change Δ k / Δ D ∈ abovePoly D
      rw [hy]
      change v y ∈ abovePoly D
      by_cases hyS : y ∈ localSet n s (boundaryY F)
      swap
      · rw [vS y hyS]
        exact zero_mem _
      have solve : v y = ∑ x, L y x * f x := by
        have : v y = ((L * mulMat n hS) *ᵥ v) y := by
          change v y = ∑ z, (L * mulMat n hS) y z * v z
          rw [sum_eq_single y]
          · rw [sq.left y hyS y hyS, ite_eq_left rfl, one_mul]
          · intro z _ hz
            by_cases hzS : z ∈ localSet n s (boundaryY F)
            · rw [sq.left y hyS z hzS, ite_eq_right hz.symm, zero_mul]
            · rw [vS z hzS, mul_zero]
          · intro q
            exact absurd (mem_univ _) q
        rw [this, ← Matrix.mulVec_mulVec]
        rfl
      rw [solve]
      refine sum_mem fun x _ => ?_
      by_cases hx : x ∈ localSet n s (boundaryX F)
      · exact mul_mem (below_inverse hnD sq y x).mem (fmem x hx)
      · have : L y x = 0 := by
          by_contra q
          exact hx (sq.support y x q).2
        rw [this, zero_mul]
        exact zero_mem _
  have Vlow := below_inv_uS h hD low ne
  -- the log rows through the row
  set R := uS h.right * (uS h.left)⁻¹ with hR
  have Rc : ∀ i, D ≤ i → coeff i R
      = Δ D * ∑ k ∈ range (i + 1), (Δ k / Δ D) * coeff (i - k) (uS h.left)⁻¹ := by
    intro i hi
    have e1 : coeff i R = coeff i ((uS h.right - uS h.left) * (uS h.left)⁻¹) := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left), map_sub,
        PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
    rw [e1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ ΔD, map_sub, uS, uS, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
  set lam := ∑ k ∈ range (D + δ + 1), (Δ k / Δ D) * coeff (D + δ - k) (uS h.left)⁻¹ with hlam
  have lmem : lam ∈ abovePoly D := by
    refine sum_mem fun k hk => ?_
    have := mem_range.mp hk
    rcases Nat.lt_or_ge k D with c | c
    · rw [Δlow k c, zero_div, zero_mul]
      exact zero_mem _
    exact mul_mem (upto e hme le_rfl eprop.2 k (by omega)) (Vlow _ (by omega)).mem
  exact ⟨lam, lmem, Rc (D + δ) (by omega)⟩

/-- **`lem:lag-marker`.**  On a coequal arrow of lag `D` let `J₀ ≤ δ < D`, let the row `D` have
its last input at `m = D + J₀`, let the visible difference vanish on the rows `D < i ≤ D + δ`,
let the far border entries `[X]_{y+D, y+m}` vanish for `m < y ≤ D + δ`, and
let the row `D + δ` vanish at the input `m`.  Then the whole row vanishes. -/
theorem lag_marker {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D J₀ δ : ℕ} (hD : 0 < D)
    (hJ : J₀ ≤ δ) (hδ : δ < D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (far : ∀ y, D + J₀ < y → y ≤ D + δ → y + (D + J₀) ≤ N →
      ent h.xM (y + D) (N - (y + (D + J₀))) = 0)
    (visible : ∀ i j, D < i → i ≤ D + δ → i ≤ j → j ≤ N → ent h.xM i (N - j) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    (marker : ent h.xM (D + δ) (N - (D + J₀)) = 0) :
    ∀ a ≤ N, ent h.xM (D + δ) a = 0 := by
  classical
  have hFN := h.span_left
  have hGN := h.span_right
  obtain ⟨m, hm⟩ : ∃ m, m = D + J₀ := ⟨_, rfl⟩
  have hDm : D ≤ m := by omega
  have h2 : m < 2 * D := by omega
  have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
    (uA_congr h.left h.right (hFN.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left ht hk) D)
  have half : 2 * D < N := hFN ▸ eq_half h.left h.right h.schur hne hD low ne
  obtain ⟨lam, lmem, poly⟩ := lag_polynomial h hD hJ hδ low ne far visible input last
  rw [← hm] at input last marker
  have hmN : m < N := by omega
  obtain ⟨cF, cG, -, -⟩ := lag_corner_complete h hD hDm h2 low ne
    (fun i j h1 h3 h4 h5 => visible i j h1 (by omega) h4 h5) input last
  set Δ : ℕ → HField := fun k => uA h.right k - uA h.left k with hΔ
  have zl := zlog_sub h hD low
  set R := uS h.right * (uS h.left)⁻¹ with hR
  have Vlow := below_inv_uS h hD low ne
  have cDR : coeff D R = Δ D := ratio_at_lag h low hD
  -- the marker direction
  set W := wS h.left with hW
  have Wlow : ∀ i < D, Below D (coeff i W⁻¹) := by
    intro i
    have turn : ∀ t < D, Below D (coeff t (uS (isConnectedSkew_rotate h.left))⁻¹) := by
      have uTlow : ∀ i < D, Below D (uA (isConnectedSkew_rotate h.left) i) := by
        intro i hi a ha
        have hne' : ¬ IsTranslate F G := hne
        obtain ⟨-, -, cut, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
        have cr : IsCut (rotate F) (D - 1) := cut_turn h.left hFN hD (by omega) (hFN ▸ cut)
        obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix (isConnectedSkew_rotate h.left) cr
        rw [← hPu i (by omega)]
        exact dh_uA hP (by omega) i
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht a ha
        have c0 : PowerSeries.constantCoeff (uS (isConnectedSkew_rotate h.left)) = 1 := by
          rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
        rw [PowerSeries.coeff_inv]
        split_ifs
        · simpa [c0] using dh_algebraMap a 1
        rw [c0, inv_one, neg_one_mul, dh_neg, neg_eq_zero, dh_sum]
        refine sum_eq_zero fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        split_ifs with q
        · rw [dh_mul, ih p.2 q (by omega) a ha, mul_zero, add_zero]
          have : Below D (coeff p.1 (uS (isConnectedSkew_rotate h.left))) := by
            rw [uS, PowerSeries.coeff_mk]
            exact uTlow p.1 (by omega)
          rw [this a ha, zero_mul]
        · exact dh_zero a
    intro hi a ha
    rw [hW, wS, PowerSeries.mul_inv_rev, PowerSeries.coeff_mul, dh_sum]
    refine sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [dh_mul, turn p.1 (by omega) a ha, Vlow p.2 (by omega) a ha, zero_mul, mul_zero,
      add_zero]
  set d : HField → HField := h.markerDirection D J₀ δ with hd
  have dadd : ∀ x y, d (x + y) = d x + d y := fun x y => by
    simp only [hd, Coequal.markerDirection, dh_add, mul_add, sum_add_distrib]
  have dmul : ∀ x y, d (x * y) = d x * y + x * d y := fun x y => by
    simp only [hd, Coequal.markerDirection, dh_mul, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have idx : ∀ k ∈ range (δ - J₀ + 1), (((D + J₀ + k).toPNat' : ℕ+) : ℕ) = m + k ∧ k < D := by
    intro k hk
    have := mem_range.mp hk
    rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    omega
  have dlow : ∀ x, Below D x → d x = 0 := by
    intro x hx
    simp only [hd, Coequal.markerDirection]
    refine sum_eq_zero fun k hk => ?_
    have := idx k hk
    rw [hx _ (by omega), mul_zero]
  have dnat : ∀ n : ℕ, d n = 0 := fun n => dlow _ fun a _ => by
    simpa using dh_algebraMap a (n : Lambda)
  have letter : ∀ a : ℕ+, D ≤ a → d (d (hK a)) = 0 := by
    intro a _
    refine dlow _ fun b hb => ?_
    simp only [hd, Coequal.markerDirection, dh_sum]
    refine sum_eq_zero fun k hk => ?_
    have := idx k hk
    rw [dh_mul, ← hW, Wlow k this.2 b hb, zero_mul, zero_add, dh_hK]
    split_ifs
    · rw [show dh b (1 : HField) = 0 by simpa using dh_algebraMap b 1, mul_zero]
    · rw [dh_zero, mul_zero]
  -- the row `D`
  set am : ℕ+ := ⟨m, by omega⟩ with ham
  have dRow : ∀ a : ℕ+, (a : ℕ) ≤ N → dh a (Δ D)
      = ∑ b ∈ range (N - a + 1), ent h.xM D b * coeff (N - a - b) W := by
    intro a ha
    rw [← cDR]
    exact dh_row h a ha (by omega) hD (zl D (by omega))
  have atm : dh am (Δ D) = ent h.xM D (N - m) := by
    rw [dRow am (show m ≤ N by omega), sum_eq_single (N - m)]
    · change ent h.xM D (N - m) * coeff (N - m - (N - m)) W = _
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hW, wS, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one,
        mul_one]
    · intro b hb hbne
      have := mem_range.mp hb
      change b < N - m + 1 at this
      rw [last b (by omega), zero_mul]
    · intro c
      exact absurd (mem_range.mpr (show N - m < N - m + 1 by omega)) c
  have above : ∀ a : ℕ+, m < (a : ℕ) → dh a (Δ D) = 0 := by
    intro a ha
    by_cases haN : (a : ℕ) ≤ N
    · rw [dRow a haN]
      refine sum_eq_zero fun b hb => ?_
      have := mem_range.mp hb
      rw [last b (by omega), zero_mul]
    · change dh a (uA h.right D - uA h.left D) = 0
      rw [dh_sub, dh_uA h.right (by omega), dh_uA h.left (by omega), sub_zero]
  have dcD : d (Δ D) = ent h.xM D (N - m) := by
    simp only [hd, Coequal.markerDirection]
    rw [sum_eq_single 0]
    · have e0 : (D + J₀ + 0).toPNat' = am := by
        refine PNat.coe_injective ?_
        rw [(idx 0 (mem_range.mpr (Nat.succ_pos _))).1]
        rfl
      rw [e0, atm, ← hW, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, hW, wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one, inv_one, one_mul]
    · intro k hk hk0
      have := idx k hk
      rw [above _ (by omega), mul_zero]
    · intro c
      exact absurd (mem_range.mpr (Nat.succ_pos _)) c
  -- the entry `[X]_{D,m}` uses letters below `D`
  have αlow : Below D (ent h.xM D (N - m)) := by
    obtain ⟨n, hn⟩ : ∃ n, n = m - D + 1 := ⟨_, rfl⟩
    have hnD : n ≤ D := by omega
    have hnN : ∀ x : Fin n, D + (x : ℕ) < N + 1 := fun x => by have := x.isLt; omega
    obtain ⟨-, cutF, -, cutG, -⟩ := cutWindow F G h.left h.right h.schur D hD low ne
    have entry : ∀ (A : Diagram) (hA : IsConnectedSkew A) (hAN : span A = N),
        IsCut A (D - 1) → IsCut A m → (∀ i < D, Below D (coeff i (uS hA)⁻¹)) →
        (∀ i < D, Below D (coeff i (uS (isConnectedSkew_rotate hA))⁻¹)) →
        Below D (ent (cM hA hAN) D (N - m)) := by
      intro A hA hAN c1 c2 f1 f2 a ha
      have e := local_entry hA hAN hn hD hDm h2 c1 c2 hnN (uS hA)⁻¹
        (uS (isConnectedSkew_rotate hA))⁻¹ (fun _ _ => rfl) (fun _ _ => rfl)
        ⟨0, by omega⟩ ⟨m - D, by omega⟩
      change ent (cM hA hAN) (D + 0) (N - (D + (m - D))) = _ at e
      rw [Nat.add_zero, Nat.add_sub_cancel' hDm] at e
      rw [e]
      obtain ⟨sq, -⟩ := local_square hA hAN hn hD hDm c1 c2 hnN
      have Lm := below_inverse hnD sq
      have mm : ∀ (g : PowerSeries HField), (∀ i < D, Below D (coeff i g)) → ∀ x y : Fin n,
          dh a (mulMat n g x y) = 0 := by
        intro g hg x y
        simp only [mulMat, Matrix.of_apply]
        split_ifs
        · exact hg _ (by have := x.isLt; omega) a ha
        · exact dh_zero a
      rw [dh_neg, neg_eq_zero, Matrix.mul_apply, dh_sum]
      refine sum_eq_zero fun q _ => ?_
      rw [dh_mul, mm _ f2, mul_zero, add_zero, Matrix.mul_apply, dh_sum, sum_eq_zero, zero_mul]
      intro p _
      rw [dh_mul, mm _ f1, zero_mul, zero_add, Lm p q a ha, mul_zero]
    have invlow : ∀ {A : Diagram} (hA : IsConnectedSkew A), (∀ i < D, Below D (uA hA i)) →
        ∀ t < D, Below D (coeff t (uS hA)⁻¹) := by
      intro A hA ul t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht a ha
        have c0 : PowerSeries.constantCoeff (uS hA) = 1 := by
          rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
        rw [PowerSeries.coeff_inv]
        split_ifs
        · simpa [c0] using dh_algebraMap a 1
        rw [c0, inv_one, neg_one_mul, dh_neg, neg_eq_zero, dh_sum]
        refine sum_eq_zero fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        split_ifs with q
        · rw [dh_mul, ih p.2 q (by omega) a ha, mul_zero, add_zero]
          have : Below D (coeff p.1 (uS hA)) := by
            rw [uS, PowerSeries.coeff_mk]
            exact ul p.1 (by omega)
          rw [this a ha, zero_mul]
        · exact dh_zero a
    have prefix_low : ∀ {A : Diagram} (hA : IsConnectedSkew A), IsCut A (D - 1) →
        ∀ i < D, Below D (uA hA i) := by
      intro A hA cut i hi a ha
      obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA cut
      rw [← hPu i (by omega)]
      exact dh_uA hP (by omega) i
    have lowE : ∀ (A : Diagram) (hA : IsConnectedSkew A) (hAN : span A = N), IsCut A (D - 1) →
        IsCut A (N - D) → IsCut A m → Below D (ent (cM hA hAN) D (N - m)) := by
      intro A hA hAN c1 c3 c2
      exact entry A hA hAN c1 c2 (invlow hA (prefix_low hA c1))
        (invlow (isConnectedSkew_rotate hA)
          (prefix_low (isConnectedSkew_rotate hA) (cut_turn hA hAN hD (by omega) c3)))
    obtain ⟨-, c1, c3, c4, c5⟩ := cutWindow F G h.left h.right h.schur D hD low ne
    rw [hFN] at c3 c5
    intro a ha
    have e : ent h.xM D (N - m) = ent (cM h.right hGN) D (N - m)
        - ent (cM h.left hFN) D (N - m) := by
      simp only [Coequal.xM]
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
    rw [e, dh_sub, lowE G h.right hGN c4 c5 cG a ha, lowE F h.left hFN c1 c3 cF a ha, sub_zero]
  -- the conclusion
  have logc : h.logCoeff (D + δ) = Δ D * lam := by
    unfold Coequal.logCoeff
    rw [zl (D + δ) (by omega), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), poly]
  have zero : d (Δ D * lam) = 0 := by
    rw [← logc, hd, h.markerDirection_logCoeff hD (by omega) (by omega), ← hm, marker]
    intro a ha
    rcases Nat.eq_zero_or_pos δ with c | c
    · exact absurd (by rwa [show D + δ = D by omega, show m = D by omega] at marker)
        (show ent h.xM D (N - D) ≠ 0 by rwa [show m = D by omega] at input)
    have v := visible (D + δ) (N - a) (by omega) le_rfl (by omega) (by omega)
    rwa [show N - (N - a) = a by omega] at v
  have l0 : lam = 0 :=
    eq_zero_of_marker d dadd dmul dnat dcD (dlow _ αlow) input zero
      (nilpotent_of_mem d dadd dmul dlow letter lmem)
  refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_)
  rw [zl (D + δ) (by omega), poly, l0, mul_zero, mul_zero]

end SkewExistenceAyb.Coefficient
