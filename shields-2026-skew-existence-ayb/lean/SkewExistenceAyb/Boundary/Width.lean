/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.Boundary.Diagonals
import SkewExistenceAyb.Boundary.Letters
import SkewExistenceAyb.Boundary.PairedInput

/-!
# The width of a covering item

Formalizes `lem:width` with `eq:upper-ends` of `shields-2026-skew-existence-ayb.tex`
(`subsec:local-borders`).
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix MvPolynomial
open PowerSeries (coeff)

variable {N m u H a l K : ℕ}

/-! ## Logarithmic derivatives of series -/

/-- Two series agree through degree `n`. -/
def Agree (n : ℕ) (f g : PowerSeries HField) : Prop := ∀ k ≤ n, coeff k f = coeff k g

theorem Agree.mul {n : ℕ} {f f' g g' : PowerSeries HField} (h : Agree n f f')
    (h' : Agree n g g') : Agree n (f * g) (f' * g') := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.1 (by omega), h' p.2 (by omega)]

theorem Agree.inv {n : ℕ} {f g : PowerSeries HField} (h : Agree n f g)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) :
    Agree n f⁻¹ g⁻¹ := by
  intro k hk
  have h1 : toep k f = toep k g := toep_congr fun j hj => h j (by omega)
  have h2 := toep_inv_congr hf hg h1
  have h3 := congrFun (congrFun h2 (Fin.last k)) 0
  simpa [toep] using h3

/-- `z f' / f`. -/
noncomputable def zl (f : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.X * PowerSeries.derivative f * f⁻¹

theorem zl_mul {f g : PowerSeries HField} (hf : PowerSeries.constantCoeff f ≠ 0)
    (hg : PowerSeries.constantCoeff g ≠ 0) : zl (f * g) = zl f + zl g := by
  have h1 := PowerSeries.mul_inv_cancel _ hf
  have h2 := PowerSeries.mul_inv_cancel _ hg
  rw [zl, zl, zl, Derivation.leibniz, PowerSeries.mul_inv_rev, smul_eq_mul, smul_eq_mul]
  linear_combination (PowerSeries.X * PowerSeries.derivative g * g⁻¹) * h1
    + (PowerSeries.X * PowerSeries.derivative f * f⁻¹) * h2

private theorem coeff_zl (f : PowerSeries HField) (k : ℕ) :
    coeff k (zl f) = ∑ j ∈ Finset.range (k + 1), (j : HField) * coeff j f * coeff (k - j) f⁻¹ := by
  rw [zl, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

theorem Agree.zl {n : ℕ} {f g : PowerSeries HField} (h : Agree n f g)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) :
    Agree n (SkewExistenceAyb.zl f) (SkewExistenceAyb.zl g) := by
  intro k hk
  rw [coeff_zl, coeff_zl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [h j (by omega), h.inv hf hg (k - j) (by omega)]

/-- With agreement below `K`, the difference of `z f'/f` at `K` is `K` times that of `f`. -/
theorem coeff_zl_sub {K : ℕ} {f g : PowerSeries HField} (h : ∀ k < K, coeff k f = coeff k g)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    coeff K (zl f) - coeff K (zl g) = K * (coeff K f - coeff K g) := by
  have hf0 : PowerSeries.constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by rw [hg]; exact one_ne_zero
  have inv0 : ∀ e : PowerSeries HField, PowerSeries.constantCoeff e = 1 → coeff 0 e⁻¹ = 1 := by
    intro e he
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, he,
      inv_one]
  rw [coeff_zl, coeff_zl, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
    inv0 f hf, inv0 g hg]
  have : ∑ j ∈ Finset.range K, (j : HField) * coeff j f * coeff (K - j) f⁻¹
      = ∑ j ∈ Finset.range K, (j : HField) * coeff j g * coeff (K - j) g⁻¹ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have ag : Agree (K - j) f g := fun k hk => h k (by omega)
    rw [h j hjK, ag.inv hf0 hg0 (K - j) le_rfl]
  rw [this]; ring

/-! ## The partial derivatives commute -/

private theorem pderiv_comm (a b : ℕ+) (p : Lambda) :
    pderiv a (pderiv b p) = pderiv b (pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have h : ∀ c d : ℕ+, pderiv c (pderiv d (X i : Lambda)) = 0 := by
      intro c d
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [pderiv_mul, map_add, h, mul_zero, add_zero, hp]
    ring

theorem dh_comm (a b : ℕ+) (x : HField) : dh a (dh b x) = dh b (dh a x) := by
  set δ : HField → HField := fun y => dh a (dh b y) - dh b (dh a y) with hδ
  have mul : ∀ y z, δ (y * z) = δ y * z + y * δ z := fun y z => by
    simp only [hδ, dh_mul, dh_add]; ring
  have poly : ∀ p : Lambda, δ (algebraMap Lambda HField p) = 0 := fun p => by
    simp only [hδ, dh_algebraMap, pderiv_comm a b, sub_self]
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Lambda) x
  have hq0 : algebraMap Lambda HField q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (nonZeroDivisors.ne_zero hq)
  have h := mul (algebraMap Lambda HField p / algebraMap Lambda HField q)
    (algebraMap Lambda HField q)
  rw [div_mul_cancel₀ _ hq0, poly, poly, mul_zero, add_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hq0)

/-! ## The setting -/

namespace Coequal

variable {F G : Diagram}

theorem swap (h : Coequal F G N) : Coequal G F N :=
  ⟨h.right, h.left, h.schur.symm, h.span_right⟩

theorem ent_swap (h : Coequal F G N) (i j : ℕ) : ent h.swap.xM i j = -ent h.xM i j := by
  unfold ent
  split_ifs
  · have e : h.swap.xM = -h.xM := by
      change cM h.left _ - cM h.right _ = -(cM h.right h.span_right - cM h.left h.span_left)
      rw [neg_sub]
    rw [e, Matrix.neg_apply]
  · rw [neg_zero]

theorem ent_xM (h : Coequal F G N) (i j : ℕ) :
    ent h.xM i j = ent (cM h.right h.span_right) i j - ent (cM h.left h.span_left) i j := by
  unfold ent
  split_ifs
  · rfl
  · rw [sub_zero]

theorem vanish_swap (h : Coequal F G N) (vX : VanishesBelow (ent h.xM) N m) :
    VanishesBelow (ent h.swap.xM) N m := fun i j hi hj hij => by
  rw [h.ent_swap, vX i j hi hj hij, neg_zero]

theorem diag_swap (h : Coequal F G N) (i : ℕ) :
    diagList (ent h.swap.xM) m i = -diagList (ent h.xM) m i := by
  unfold diagList
  split_ifs
  · exact h.ent_swap _ _
  · rw [neg_zero]

end Coequal

/-- Column `0` of `C_D` vanishes. -/
theorem ent_cM_col_zero {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N) (i : ℕ) :
    ent (cM hD hN) i 0 = 0 := by
  by_cases hi : i < N + 1
  swap
  · unfold ent
    rw [dite_eq_right fun c => hi c.1]
  have hN' : span (rotate D) = N := span_rotate.trans hN
  rw [ent_of_lt _ hi (Nat.succ_pos N)]
  have h := cM_rotate hD hN hN'
  have e := congrFun (congrFun h 0) ⟨i, hi⟩
  rw [transpose_apply] at e
  change cM hD hN ⟨i, hi⟩ 0 = 0
  rw [← e, cM, mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [qM_zero_row, zero_mul]

theorem ent_cM_row_zero {D : Diagram} (hD : IsConnectedSkew D) (hN : span D = N) (j : ℕ) :
    ent (cM hD hN) 0 j = 0 := by
  by_cases hj : j < N + 1
  swap
  · unfold ent
    rw [dite_eq_right fun c => hj c.2]
  rw [ent_of_lt _ (Nat.succ_pos N) hj, cM, mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [show (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 from rfl, qM_zero_row, zero_mul]

/-! ## The two borders -/

theorem constantCoeff_nu {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (h.nu hA) = 1 ∧ PowerSeries.constantCoeff (h.mu hA) = 1 := by
  have u : ∀ {B : Diagram} (hB : IsConnectedSkew B), PowerSeries.constantCoeff (uS hB) = 1 :=
    fun hB => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  simp only [ItemOf.nu, ItemOf.mu, map_mul, PowerSeries.constantCoeff_inv, u, inv_one, mul_one,
    and_self]

/-- The row of the opening: `[C_A]_{a, a+l-y} = -μ[y] / χ_D`. -/
theorem ItemOf.opening_row {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hN : span A = N) {y : ℕ} (hy : y ≤ l) :
    ent (cM hA hN) a (N - (a + l - y)) = -(coeff y (h.mu hA) * (chi h.connected)⁻¹) := by
  have e := h.local_block hA hN (x := 0) (y := y) (Nat.zero_le _) hy
  rw [Nat.add_zero] at e
  rw [e, Finset.sum_range_one, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (constantCoeff_nu h hA).1, ent_cM_row_zero, ite_eq_left ⟨rfl, rfl⟩]
    ring
  · intro q _ hq
    rw [ent_cM_row_zero, ite_eq_right fun c => hq c.2, sub_zero, mul_zero]
  · simp

/-- The column of the closing: `[C_A]_{a+x, a+l} = -ν[x] / χ_D`. -/
theorem ItemOf.closing_col {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hN : span A = N) {x : ℕ} (hx : x ≤ l) :
    ent (cM hA hN) (a + x) (N - (a + l)) = -(coeff x (h.nu hA) * (chi h.connected)⁻¹) := by
  have e := h.local_block hA hN (x := x) (y := 0) hx (Nat.zero_le _)
  rw [Nat.sub_zero] at e
  rw [e, Finset.sum_eq_single 0]
  · rw [Finset.sum_range_one, Nat.sub_zero, Nat.sub_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := h.mu hA), (constantCoeff_nu h hA).2,
      ent_cM_col_zero, ite_eq_left ⟨rfl, rfl⟩]
    ring
  · intro p _ hp
    rw [Finset.sum_range_one, ent_cM_col_zero, ite_eq_right fun c => hp c.1, sub_zero, mul_zero]
  · simp

/-! ## Matched items -/

/-- A matched item of the two words. -/
structure Matched {F G D D' : Diagram} (h : Coequal F G N) (a l : ℕ) : Prop where
  left : ItemOf F a l D
  right : ItemOf G a l D'
  chi_eq : chi right.connected = chi left.connected

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- The intrinsic words of a matched item are coequal of span `l`. -/
theorem coequal (M : Matched (D := D) (D' := D') h a l) : Coequal D D' l :=
  ⟨M.left.connected, M.right.connected,
    cellSchur_eq_of_chi_eq M.left.connected M.right.connected
      (by rw [M.left.span_eq, M.right.span_eq]) M.chi_eq.symm, M.left.span_eq⟩

/-- `ν μ` agrees on the two words through degree `l`. -/
theorem nu_mul_mu (M : Matched (D := D) (D' := D') h a l) :
    Agree l (M.left.nu h.left * M.left.mu h.left) (M.right.nu h.right * M.right.mu h.right) := by
  have e : ∀ {A E : Diagram} (hE : ItemOf A a l E) (hA : IsConnectedSkew A),
      hE.nu hA * hE.mu hA = wS hE.connected * (wS hA)⁻¹ := by
    intro A E hE hA
    rw [ItemOf.nu, ItemOf.mu, wS, wS, PowerSeries.mul_inv_rev]
    ring
  rw [e, e]
  have hd := M.coequal
  have h1 : Agree l (wS M.left.connected) (wS M.right.connected) := fun k hk => by
    rw [coeff_wS, coeff_wS]
    exact paired_input M.left.connected M.right.connected hd.schur (M.left.span_eq.symm ▸ hk)
  have hlN : l ≤ N := by
    have := M.left.lt_span
    rw [h.span_left] at this
    omega
  have h2 : Agree l (wS h.left) (wS h.right) := fun k hk => by
    rw [coeff_wS, coeff_wS]
    exact paired_input h.left h.right h.schur (h.span_left.symm ▸ (hk.trans hlN))
  exact h1.mul (h2.inv (constantCoeff_wS _) (constantCoeff_wS _))

/-- The difference of `X` on the item when the multipliers agree. -/
theorem diff (M : Matched (D := D) (D' := D') h a l) {x y : ℕ} (hx : x ≤ l) (hy : y ≤ l)
    (hν : Agree x (M.left.nu h.left) (M.right.nu h.right))
    (hμ : Agree y (M.left.mu h.left) (M.right.mu h.right)) :
    ent h.xM (a + x) (N - (a + l - y))
      = ∑ p ∈ Finset.range (x + 1), ∑ q ∈ Finset.range (y + 1),
          coeff (x - p) (M.left.nu h.left) * coeff (y - q) (M.left.mu h.left)
            * ent M.coequal.xM p q := by
  rw [h.ent_xM, M.right.local_block h.right h.span_right hx hy,
    M.left.local_block h.left h.span_left hx hy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_range.mp hp
  have := Finset.mem_range.mp hq
  rw [← hν (x - p) (by omega), ← hμ (y - q) (by omega), M.chi_eq, M.coequal.ent_xM]
  ring

/-- The intrinsic `z (log R)'` is the ambient one plus that of `ν' / ν`. -/
theorem zlog_diff (M : Matched (D := D) (D' := D') h a l) (i : ℕ) :
    coeff i (zlog M.right.connected) - coeff i (zlog M.left.connected)
      = (coeff i (zlog h.right) - coeff i (zlog h.left))
        + (coeff i (zl (M.right.nu h.right)) - coeff i (zl (M.left.nu h.left))) := by
  have e : ∀ {A E : Diagram} (hE : ItemOf A a l E) (hA : IsConnectedSkew A),
      zlog hE.connected = zlog hA + zl (hE.nu hA) := by
    intro A E hE hA
    have hν : PowerSeries.constantCoeff (hE.nu hA) ≠ 0 := by
      rw [(constantCoeff_nu hE hA).1]; exact one_ne_zero
    have hu : uS hE.connected = uS hA * hE.nu hA := by
      rw [ItemOf.nu, mul_left_comm, uS_mul_inv, mul_one]
    change zl (uS hE.connected) = zl (uS hA) + _
    rw [hu, zl_mul (constantCoeff_uS hA) hν]
  rw [e M.right h.right, e M.left h.left, map_add, map_add]
  ring

end Matched

/-! ## Back substitution -/

/-- **Upper back substitution in `eq:log-row`.**  If the derivatives of `c_p` vanish from column
`l - q` on, the row `p` of `X` vanishes through column `q`. -/
theorem row_zero_of_logs {D D' : Diagram} (h : Coequal D D' l) {p q : ℕ} (hp : p ≤ l)
    (hq : q < l)
    (hlog : ∀ s : ℕ+, l - q ≤ s → (s : ℕ) ≤ l →
      coeff p (qS h.right s) = coeff p (qS h.left s)) :
    ∀ b ≤ q, ent h.xM p b = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hb
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [ent_of_lt _ (by omega) (Nat.succ_pos l)]
    exact h.xM_zero_col _
  set s : ℕ+ := ⟨l - b, by omega⟩ with hs
  have hsv : (s : ℕ) = l - b := rfl
  have hrow := h.log_row s (by omega) hp
  rw [hlog s (by omega) (by omega), sub_self, Finset.sum_eq_single b] at hrow
  · have hw : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
    rw [show l - (s : ℕ) - b = 0 by omega, hw, mul_one] at hrow
    exact hrow.symm
  · intro c hc hne
    have := Finset.mem_range.mp hc
    rw [ih c (by omega) (by omega), zero_mul]
  · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn

private theorem coeff_mul_sub {K : ℕ} (hK : 0 < K) {f g f' g' : PowerSeries HField}
    (hf : ∀ k < K, coeff k f = coeff k f') (hg : ∀ k < K, coeff k g = coeff k g')
    (cf : PowerSeries.constantCoeff f = 1) (cg : PowerSeries.constantCoeff g = 1)
    (cf' : PowerSeries.constantCoeff f' = 1) (cg' : PowerSeries.constantCoeff g' = 1) :
    coeff K (f * g) - coeff K (f' * g')
      = (coeff K f - coeff K f') + (coeff K g - coeff K g') := by
  have c0 : ∀ e : PowerSeries HField, PowerSeries.constantCoeff e = 1 → coeff 0 e = 1 :=
    fun e he => by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have split : ∀ e e' : PowerSeries HField, PowerSeries.constantCoeff e = 1 →
      PowerSeries.constantCoeff e' = 1 → coeff K (e * e')
        = coeff K e' + (∑ j ∈ Finset.range (K - 1), coeff (j + 1) e * coeff (K - (j + 1)) e')
          + coeff K e := by
    intro e e' he he'
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : K.succ = (K - 1) + 1 + 1 := by omega
    rw [this, Finset.sum_range_succ, Finset.sum_range_succ']
    have e1 : K - 1 + 1 = K := by omega
    simp only [e1, Nat.sub_zero, Nat.sub_self, c0 e he, c0 e' he', one_mul, mul_one]
    ring
  rw [split f g cf cg, split f' g' cf' cg']
  have : ∑ j ∈ Finset.range (K - 1), coeff (j + 1) f * coeff (K - (j + 1)) g
      = ∑ j ∈ Finset.range (K - 1), coeff (j + 1) f' * coeff (K - (j + 1)) g' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hf (j + 1) (by omega), hg (K - (j + 1)) (by omega)]
  rw [this]; ring

/-- Two positive items with the same opening have the same closing. -/
theorem IsPositiveItem.end_unique {X Y : ℕ → ℤ} {a b c : ℕ} (h : IsPositiveItem X Y a b)
    (h' : IsPositiveItem X Y a c) : b = c := by
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · have := h'.above b h.lt.le hbc
    have := h.ret
    omega
  · exact hbc
  · have := h.above c h'.lt.le hbc
    have := h'.ret
    omega

/-! ## The width -/

namespace Coequal

variable {F G : Diagram}

/-- A positive item `[a, e]` of `F` or `G` covering `[u, u + H]`. -/
def Covers (_h : Coequal F G N) (u H a e : ℕ) : Prop :=
  (IsPositiveItem (wordX F) (wordY F) a e ∨ IsPositiveItem (wordX G) (wordY G) a e) ∧ e < N ∧
    a ≤ u ∧ u + H ≤ e

/-- The equations of `eq:upper-ends` on a matched item of width `l = H + K`. -/
structure UpperEnds (h : Coequal F G N) (m u l K : ℕ) (chiD : HField) : Prop where
  end_eq : diagList (ent h.xM) m (u + K) = -diagList (ent h.xM) m u
  shift : ∀ i, 0 < i → i < K → diagList (ent h.xM) m (u + i) = diagList (ent h.xM) m i
  deriv : ∀ s : ℕ+, (s : ℕ) = l →
    chiD * dh s (diagList (ent h.xM) m u)
      = -diagList (ent h.xM) m K - diagList (ent h.xM) m u

private theorem core (h : Coequal F G N) (hN : N = m + H) (hH : 0 < H)
    (vX : VanishesBelow (ent h.xM) N m) {u A l : ℕ} (hu : 1 ≤ u) (hum : u < m)
    (ha : diagList (ent h.xM) m u ≠ 0) (hmin : ∀ i < u, diagList (ent h.xM) m i = 0)
    {D : Diagram} (hD : ItemOf F A l D) (hpos : IsPositiveItem (wordX F) (wordY F) A (A + l))
    (hA : A ≤ u) (hcov : u + H ≤ A + l)
    (first : ∀ b e, h.Covers u H b e → A ≤ b ∧ (b = A → e ≤ A + l)) :
    A = u ∧ l - H ≤ u ∧
      (H < l → ∃ D', ∃ M : Matched (D := D) (D' := D') h A l,
        IsPositiveItem (wordX G) (wordY G) A (A + l) ∧
          h.UpperEnds m u l (l - H) (chi M.left.connected)) := by
  have hal : A + l < N := h.span_left ▸ hD.lt_span
  have hA1 := hD.one_le
  set a := diagList (ent h.xM) m with hadef
  have aval : ∀ i ≤ m, a i = ent h.xM i (m - i) := fun i hi => by
    rw [hadef, diagList, ite_eq_left hi]
  -- the extreme matches the item on the other word
  have matching : H < l → ∃ D', ∃ _ : Matched (D := D) (D' := D') h A l,
      IsPositiveItem (wordX G) (wordY G) A (A + l) := by
    intro hl
    have hF := hD.extreme_ne_zero h.left h.span_left
    have h0 : ent h.xM A (N - (A + l)) = 0 := vX _ _ (by omega) (by omega) (by omega)
    rw [h.ent_xM, sub_eq_zero] at h0
    have hG : ent (cM h.right h.span_right) A (N - (A + l)) ≠ 0 := h0 ▸ hF
    obtain ⟨b, e, hb, he, hitem, heN⟩ :=
      exists_item_of_cM_ne_zero h.right h.span_right hA1 hpos.lt hal hG
    have heN' : e < N := h.span_right ▸ heN
    have hc := first b e ⟨Or.inr hitem, heN', by omega, by omega⟩
    obtain rfl : A = b := le_antisymm hc.1 hb
    obtain rfl : e = A + l := le_antisymm (hc.2 rfl) he
    obtain ⟨D', hD'⟩ := exists_itemOf h.right hitem heN
    rw [show A + l - A = l by omega] at hD'
    have h1 := hD.extreme h.left h.span_left
    have h2 := hD'.extreme h.right h.span_right
    rw [h0, h1, neg_inj, _root_.inv_inj] at h2
    exact ⟨D', ⟨hD, hD', h2.symm⟩, hitem⟩
  have intr : ∀ {D' : Diagram} (M : Matched (D := D) (D' := D') h A l) (p : ℕ) (s : ℕ+),
      0 < p → (s : ℕ) ≤ N →
      Agree p (M.left.nu h.left) (M.right.nu h.right) →
      coeff p (qS M.right.connected s) - coeff p (qS M.left.connected s)
        = coeff p (qS h.right s) - coeff p (qS h.left s) := by
    intro D' M p s hp hs hν
    have e := congrArg (dh s) (M.zlog_diff p)
    have hz : coeff p (zl (M.right.nu h.right)) = coeff p (zl (M.left.nu h.left)) := by
      have c1 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
        rw [(constantCoeff_nu M.left h.left).1]; exact one_ne_zero
      have c2 : PowerSeries.constantCoeff (M.right.nu h.right) ≠ 0 := by
        rw [(constantCoeff_nu M.right h.right).1]; exact one_ne_zero
      exact (hν.zl c1 c2 p le_rfl).symm
    rw [hz, sub_self, add_zero, dh_sub, dh_sub, dh_coeff_zlog, dh_coeff_zlog, dh_coeff_zlog,
      dh_coeff_zlog, ← mul_sub, ← mul_sub] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') e
  have amb0 : ∀ (p : ℕ) (s : ℕ+), p ≤ N → (s : ℕ) ≤ N → p + H < s →
      coeff p (qS h.right s) - coeff p (qS h.left s) = 0 := fun p s hp hs hlt =>
    h.reach_bound vX s hs hp (by omega)
  have amb1 : ∀ (p : ℕ) (s : ℕ+), p ≤ m → (s : ℕ) = p + H →
      coeff p (qS h.right s) - coeff p (qS h.left s) = a p := fun p s hp hs =>
    h.reach_eq (by omega) vX s hp (by omega)
  have nuagree : ∀ {D' : Diagram} (M : Matched (D := D) (D' := D') h A l) (n : ℕ), n ≤ l →
      Agree n (M.left.mu h.left) (M.right.mu h.right) →
      Agree n (M.left.nu h.left) (M.right.nu h.right) := by
    intro D' M n hn hμ
    have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
      rw [(constantCoeff_nu M.left h.left).2]; exact one_ne_zero
    have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
      rw [(constantCoeff_nu M.right h.right).2]; exact one_ne_zero
    have hmul : Agree n (M.left.nu h.left * M.left.mu h.left)
        (M.right.nu h.right * M.right.mu h.right) := fun k hk => M.nu_mul_mu k (hk.trans hn)
    have := hmul.mul (hμ.inv c1 c2)
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
      PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  -- the opening is `u`
  have hAu : A = u := by
    refine le_antisymm hA (not_lt.mp fun hlt => ?_)
    have hl : H < l := by omega
    obtain ⟨D', M, -⟩ := matching hl
    have hμ : Agree (l - H) (M.left.mu h.left) (M.right.mu h.right) := by
      intro y hy
      have hy' : y ≤ l := by omega
      have h0 : ent h.xM A (N - (A + l - y)) = 0 := by
        rcases hy.lt_or_eq with hlt' | rfl
        · exact vX _ _ (by omega) (by omega) (by omega)
        · rw [show N - (A + l - (l - H)) = m - A by omega, ← aval A (by omega)]
          exact hmin A hlt
      rw [h.ent_xM, M.right.opening_row h.right h.span_right hy',
        M.left.opening_row h.left h.span_left hy', M.chi_eq, sub_eq_zero, neg_inj] at h0
      exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) h0).symm
    have hν := nuagree M (l - H) (by omega) hμ
    set x := u - A with hx
    set y := l - H - x with hy
    have hd := M.diff (x := x) (y := y) (by omega) (by omega)
      (fun k hk => hν k (by omega)) (fun k hk => hμ k (by omega))
    rw [show A + x = u by omega, show N - (A + l - y) = m - u by omega, ← aval u hum.le] at hd
    refine ha (hd.trans (Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_))
    have hpx : p ≤ x := by have := Finset.mem_range.mp hp; omega
    have hqy : q ≤ y := by have := Finset.mem_range.mp hq; omega
    have h0 : ent M.coequal.xM p q = 0 := by
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
        exact M.coequal.xM_zero_row _
      refine row_zero_of_logs M.coequal (q := y) (by omega) (by omega) (fun s hs hsl => ?_) q hqy
      have e := intr M p s hp0 (by omega) (fun k hk => hν k (by omega))
      have z : coeff p (qS h.right s) - coeff p (qS h.left s) = 0 := by
        rcases (show p + H ≤ s by omega).lt_or_eq with hlt' | heq
        · exact amb0 p s (by omega) (by omega) hlt'
        · rw [amb1 p s (by omega) heq.symm]
          exact hmin p (by omega)
      exact sub_eq_zero.mp (e.trans z)
    rw [h0, mul_zero]
  subst hAu
  refine ⟨rfl, ?_⟩
  by_cases hl : H < l
  swap
  · exact ⟨by omega, fun c => absurd c hl⟩
  obtain ⟨D', M, hGitem⟩ := matching hl
  set K := l - H with hK
  have hK0 : 0 < K := by omega
  have hKm : K ≤ m := by omega
  have huK : A + K < m := by omega
  set chiD := chi M.left.connected with hchiD
  have hchi0 : chiD ≠ 0 := chi_ne_zero _
  -- the column multipliers
  have row : ∀ y ≤ K, ent h.xM A (N - (A + l - y))
      = (coeff y (M.left.mu h.left) - coeff y (M.right.mu h.right)) * chiD⁻¹ := by
    intro y hy
    rw [h.ent_xM, M.right.opening_row h.right h.span_right (by omega),
      M.left.opening_row h.left h.span_left (by omega), M.chi_eq]
    ring
  have hμlow : ∀ y < K, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
    intro y hy
    have h0 : ent h.xM A (N - (A + l - y)) = 0 := vX _ _ (by omega) (by omega) (by omega)
    rw [row y hy.le] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero hchi0))
  have hμK : a A * chiD
      = coeff K (M.left.mu h.left) - coeff K (M.right.mu h.right) := by
    have e := row K le_rfl
    rw [show N - (A + l - K) = m - A by omega, ← aval A hum.le] at e
    rw [e, inv_mul_cancel_right₀ hchi0]
  have hνlow : ∀ k < K, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
    intro k hk
    exact nuagree M (K - 1) (by omega) (fun j hj => hμlow j (by omega)) k (by omega)
  have c1 := constantCoeff_nu M.left h.left
  have c2 := constantCoeff_nu M.right h.right
  have hνK : coeff K (M.right.nu h.right) - coeff K (M.left.nu h.left) = a A * chiD := by
    have e := coeff_mul_sub hK0 hνlow hμlow c1.1 c1.2 c2.1 c2.2
    rw [M.nu_mul_mu K (by omega), sub_self] at e
    rw [hμK]
    linear_combination e
  have endEq : a (A + K) = -a A := by
    have e : ent h.xM (A + K) (N - (A + l))
        = -((coeff K (M.right.nu h.right) - coeff K (M.left.nu h.left)) * chiD⁻¹) := by
      rw [h.ent_xM, M.right.closing_col h.right h.span_right (by omega),
        M.left.closing_col h.left h.span_left (by omega), M.chi_eq]
      ring
    rw [show N - (A + l) = m - (A + K) by omega, ← aval (A + K) huK.le, hνK,
      mul_inv_cancel_right₀ hchi0] at e
    exact e
  have shift : ∀ i, 0 < i → i < K → a (A + i) = a i := by
    intro i hi0 hiK
    have hd := M.diff (x := i) (y := K - i) (by omega) (by omega)
      (fun k hk => hνlow k (by omega)) (fun k hk => hμlow k (by omega))
    rw [show N - (A + l - (K - i)) = m - (A + i) by omega, ← aval (A + i) (by omega)] at hd
    have zlow : ∀ p ≤ i, ∀ q ≤ K - i, ¬ (p = i ∧ q = K - i) → ent M.coequal.xM p q = 0 := by
      intro p hp q hq hne
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
        exact M.coequal.xM_zero_row _
      have logs : ∀ s : ℕ+, p + H < s → (s : ℕ) ≤ l →
          coeff p (qS M.right.connected s) = coeff p (qS M.left.connected s) := by
        intro s hs hsl
        have e := intr M p s hp0 (by omega) (fun k hk => hνlow k (by omega))
        exact sub_eq_zero.mp (e.trans (amb0 p s (by omega) (by omega) hs))
      rcases hp.lt_or_eq with hpi | rfl
      · exact row_zero_of_logs M.coequal (q := K - i) (by omega) (by omega)
          (fun s hs hsl => logs s (by omega) hsl) q hq
      · have hq' : q ≤ K - p - 1 := by
          rcases hq.lt_or_eq with hlt | heq
          · omega
          · exact absurd ⟨rfl, heq⟩ hne
        exact row_zero_of_logs M.coequal (q := K - p - 1) (by omega) (by omega)
          (fun s hs hsl => logs s (by omega) hsl) q hq'
    have corner : ent M.coequal.xM i (K - i) = a i := by
      set s : ℕ+ := ⟨i + H, by omega⟩ with hs
      have hsv : (s : ℕ) = i + H := rfl
      have e := intr M i s hi0 (by omega) (fun k hk => hνlow k (by omega))
      rw [amb1 i s (by omega) hsv, M.coequal.log_row s (by omega) (by omega),
        Finset.sum_eq_single (K - i)] at e
      · have hw : coeff 0 (wS M.coequal.left) = 1 := by
          rw [coeff_wS, pairedW]; simp [uA_zero]
        rwa [show l - (s : ℕ) - (K - i) = 0 by omega, hw, mul_one] at e
      · intro b hb hne
        have := Finset.mem_range.mp hb
        rw [zlow i le_rfl b (by omega) (fun c => hne c.2), zero_mul]
      · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn
    rw [hd, Finset.sum_eq_single i, Finset.sum_eq_single (K - i)]
    · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, c1.1, c1.2, one_mul, one_mul, corner]
    · intro q hq hne
      have := Finset.mem_range.mp hq
      rw [zlow i le_rfl q (by omega) (fun c => hne c.2), mul_zero]
    · simp
    · intro p hp hne
      have := Finset.mem_range.mp hp
      refine Finset.sum_eq_zero fun q hq => ?_
      have := Finset.mem_range.mp hq
      rw [zlow p (by omega) q (by omega) (fun c => hne c.1), mul_zero]
    · simp
  have deriv : ∀ s : ℕ+, (s : ℕ) = l → chiD * dh s (a A) = -a K - a A := by
    intro s hs
    have e := M.zlog_diff K
    have ez := coeff_zl_sub (K := K) (fun k hk => (hνlow k hk).symm) c2.1 c1.1
    rw [ez, hνK] at e
    have e' := congrArg (dh s) e
    have intr0 : dh s (coeff K (zlog M.right.connected) - coeff K (zlog M.left.connected))
        = 0 := by
      have z : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E = l → qS hE s = 0 := by
        intro E hE hEs
        rw [qS, dS_uS_eq_zero hE (by omega), zero_mul]
      rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, z _ M.right.span_eq, z _ M.left.span_eq,
        map_zero, mul_zero, sub_zero]
    have amb : dh s (coeff K (zlog h.right) - coeff K (zlog h.left)) = K * a K := by
      rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, amb1 K s hKm (by omega)]
    have dK : dh s (K : HField) = 0 := by
      have := dh_algebraMap s (K : Lambda)
      simpa using this
    have dchi : dh s chiD = 1 := by
      rw [hchiD, dh_chi M.left.connected (by rw [M.left.span_eq]; omega),
        ite_eq_left (by rw [M.left.span_eq]; exact hs)]
    rw [intr0, dh_add, amb, dh_mul, dK, zero_mul, zero_add, dh_mul, dchi, mul_one] at e'
    have hKne : (K : HField) ≠ 0 := Nat.cast_ne_zero.mpr hK0.ne'
    have : dh s (a A) * chiD + a A + a K = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hKne
      linear_combination -e'
    linear_combination this
  have hKu : K ≤ A := by
    by_contra hc
    have hl' : 0 < l := by omega
    set s : ℕ+ := ⟨l, hl'⟩ with hs
    set t : ℕ+ := ⟨A + H, by omega⟩ with ht
    have hu0 : (A : HField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have dA : dh s (A : HField) = 0 := by
      have := dh_algebraMap s (A : Lambda)
      simpa using this
    have key : (A : HField) * a A
        = dh t (coeff A (zlog h.right) - coeff A (zlog h.left)) := by
      rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, amb1 A t hum.le rfl]
    have zero : dh s (a A) = 0 := by
      have e := congrArg (dh s) key
      rw [dh_mul, dA, zero_mul, zero_add, dh_comm, dh_sub s, dh_coeff_zlog, dh_coeff_zlog,
        ← mul_sub, amb0 A s (by omega) (by change l ≤ N; omega) (by change A + H < l; omega),
        mul_zero, dh_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hu0
    have d := deriv s rfl
    rw [zero, mul_zero] at d
    have desc : ∀ j, 0 < j → j ≤ K → a j = 0 ∨ a j = a A := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
      intro hj0 hjK
      rcases lt_trichotomy j A with hlt | rfl | hgt
      · exact Or.inl (hmin j hlt)
      · exact Or.inr rfl
      have := shift (j - A) (by omega) (by omega)
      rw [show A + (j - A) = j by omega] at this
      rw [this]
      exact ih (j - A) (by omega) (by omega) (by omega)
    rcases desc K hK0 le_rfl with h0 | h0
    · rw [h0, neg_zero, zero_sub] at d
      exact ha (neg_eq_zero.mp d.symm)
    · rw [h0] at d
      have : (2 : HField) * a A = 0 := by linear_combination d
      exact ha ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  exact ⟨hKu, fun _ => ⟨D', M, hGitem, ⟨endEq, shift, deriv⟩⟩⟩

/-- **`lem:width`** with `eq:upper-ends`.  With `H = N - m > 0` and `u` the least index of the
first diagonal of `X`: some positive item covers `[u, u + H]`, every covering item is
`[u, u + l]` with `0 ≤ K = l - H ≤ u`, and for `K > 0` both words have this item with equal
monic and the equations of `eq:upper-ends` hold.  Both endpoints `u`, `u + K` then lie in the
support, so the gcd of the support divides `K`. -/
theorem width (h : Coequal F G N) (hN : N = m + H) (hH : 0 < H)
    (vX : VanishesBelow (ent h.xM) N m) {u : ℕ} (hu : 1 ≤ u) (hum : u < m)
    (ha : diagList (ent h.xM) m u ≠ 0) (hmin : ∀ i < u, diagList (ent h.xM) m i = 0) :
    ∃ l, H ≤ l ∧ l - H ≤ u ∧ h.Covers u H u (u + l) ∧
      (∀ b e, h.Covers u H b e → b = u ∧ e = u + l) ∧
      (H < l → ∃ D D', ∃ M : Matched (D := D) (D' := D') h u l,
        h.UpperEnds m u l (l - H) (chi M.left.connected)) := by
  classical
  -- a covering item exists
  have hex : ∃ b e, h.Covers u H b e := by
    have ha' : ent h.xM u (m - u) ≠ 0 := by rwa [diagList, ite_eq_left hum.le] at ha
    obtain ⟨A, hAFG, b, e, h1, h2, h3, h4⟩ :=
      h.exists_item_of_diag (by omega) hu hum ha'
    have hNm : N - m = H := by omega
    rw [hNm] at h2
    rcases hAFG with rfl | rfl
    · exact ⟨b, e, Or.inl h3, h.span_left ▸ h4, h1, h2⟩
    · exact ⟨b, e, Or.inr h3, h.span_right ▸ h4, h1, h2⟩
  -- the earliest opening, and the longest item there
  set A := Nat.find hex with hAdef
  have hAex : ∃ e, h.Covers u H A e := Nat.find_spec hex
  set S := (Finset.range N).filter fun e => h.Covers u H A e with hS
  have hSne : S.Nonempty := by
    obtain ⟨e, he⟩ := hAex
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he.2.1, he⟩⟩
  set E := S.max' hSne with hE
  have hAE : h.Covers u H A E := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have first : ∀ b e, h.Covers u H b e → A ≤ b ∧ (b = A → e ≤ E) := by
    intro b e hbe
    refine ⟨Nat.find_min' hex ⟨e, hbe⟩, fun c => ?_⟩
    exact S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbe.2.1, c ▸ hbe⟩)
  set l := E - A with hl
  have hEl : E = A + l := by have := hAE.2.2; omega
  have hcov : u + H ≤ A + l := hEl ▸ hAE.2.2.2
  have hAu : A ≤ u := hAE.2.2.1
  have hEN : A + l < N := hEl ▸ hAE.2.1
  have first' : ∀ b e, h.Covers u H b e → A ≤ b ∧ (b = A → e ≤ A + l) := hEl ▸ first
  have firstSwap : ∀ b e, h.swap.Covers u H b e → A ≤ b ∧ (b = A → e ≤ A + l) :=
    fun b e hc => first' b e ⟨hc.1.symm, hc.2⟩
  -- the statement on whichever word carries it
  have main : A = u ∧ l - H ≤ u ∧ (H < l → ∃ D D', ∃ M : Matched (D := D) (D' := D') h A l,
      IsPositiveItem (wordX F) (wordY F) A (A + l) ∧
      IsPositiveItem (wordX G) (wordY G) A (A + l) ∧
      h.UpperEnds m u l (l - H) (chi M.left.connected)) ∧
      (IsPositiveItem (wordX F) (wordY F) A (A + l) ∨
        IsPositiveItem (wordX G) (wordY G) A (A + l)) := by
    have hitem := hEl ▸ hAE.1
    rcases hitem with hF | hG
    · obtain ⟨D, hD⟩ := exists_itemOf h.left hF (by rw [h.span_left]; exact hEN)
      rw [show A + l - A = l by omega] at hD
      obtain ⟨h1, h2, h3⟩ := core h hN hH vX hu hum ha hmin hD hF hAu hcov first'
      refine ⟨h1, h2, fun c => ?_, Or.inl hF⟩
      obtain ⟨D', M, hG, hU⟩ := h3 c
      exact ⟨D, D', M, hF, hG, hU⟩
    · obtain ⟨D, hD⟩ := exists_itemOf h.right hG (by rw [h.span_right]; exact hEN)
      rw [show A + l - A = l by omega] at hD
      have ha' : diagList (ent h.swap.xM) m u ≠ 0 := by
        rw [h.diag_swap, neg_ne_zero]; exact ha
      have hmin' : ∀ i < u, diagList (ent h.swap.xM) m i = 0 := fun i hi => by
        rw [h.diag_swap, hmin i hi, neg_zero]
      obtain ⟨h1, h2, h3⟩ := core h.swap hN hH (h.vanish_swap vX) hu hum ha' hmin' hD hG hAu
        hcov firstSwap
      refine ⟨h1, h2, fun c => ?_, Or.inr hG⟩
      obtain ⟨D', M, hF, hU⟩ := h3 c
      have hchi : chi M.right.connected = chi M.left.connected := M.chi_eq
      refine ⟨D', D, ⟨M.right, M.left, hchi.symm⟩, hF, hG, ?_, ?_, ?_⟩
      · have e := hU.end_eq
        rw [h.diag_swap, h.diag_swap, neg_inj] at e
        exact e
      · intro i hi hiK
        have e := hU.shift i hi hiK
        rw [h.diag_swap, h.diag_swap, neg_inj] at e
        exact e
      · intro s hs
        have e := hU.deriv s hs
        rw [h.diag_swap, h.diag_swap, dh_neg, mul_neg] at e
        change chi M.right.connected * _ = _
        rw [hchi]
        linear_combination -e
  obtain ⟨hAu', hKu, hmatch, hone⟩ := main
  have hHl : H ≤ l := by omega
  refine ⟨l, hHl, hKu, ?_, fun b e hbe => ?_, fun c => ?_⟩
  · rw [← hAu']
    exact hEl ▸ hAu' ▸ hAE
  · have hb : b = u := le_antisymm hbe.2.2.1 (hAu' ▸ (first' b e hbe).1)
    refine ⟨hb, ?_⟩
    have hle := (first' b e hbe).2 (hb.trans hAu'.symm)
    rcases hHl.lt_or_eq with hlt | heq
    swap
    · have := hbe.2.2.2
      omega
    obtain ⟨-, -, -, hF, hG, -⟩ := hmatch hlt
    rcases hbe.1 with hb1 | hb1
    · rw [hb, ← hAu'] at hb1
      rw [← hAu']
      exact hb1.end_unique hF
    · rw [hb, ← hAu'] at hb1
      rw [← hAu']
      exact hb1.end_unique hG
  · obtain ⟨D, D', M, -, -, hU⟩ := hmatch c
    clear_value A
    subst hAu'
    exact ⟨D, D', M, hU⟩

end Coequal

end SkewExistenceAyb
