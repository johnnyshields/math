/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalHeads
import SkewExistenceAyb.Reach.PrincipalSquare
import SkewExistenceAyb.Closeout.StoppedLemma
import SkewExistenceAyb.Boundary.Width

/-!
# The natural weight and the two signals

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads`, `eq:natural-weight` and
`eq:head-power`.  Here `φ` is the normalizing change of variable, `z θ` its compositional
inverse, and `X' = substXY φ X`.

* `natural_entry`: row `a + s` of `[X]` through column `a + H` has the one entry
  `a_a [z^s] θ^a`.
* `natural_weight`, `natural_low`: hence `∂_{h_{a+H}} c_{a+s} = a_a [z^s] θ^a`, and the rows
  before `a` do not respond.
* `one_cap_tail`: the hypothesis of `eq:natural-weight` under `eq:one-cap`.
* `Activation`, `head_power`, `natural_tangent`: with a weak head of width `H` at `a`, one gain,
  and a stop, `lem:stopped-power` gives the input `θ^a U_F`; two such activations force
  `θ^p = 1` through `t`, and then the rows of the first one vanish.
* `head_width_eq`: the head has width `H`, given that the wider intrinsic pair is nonliteral
  with lag at least the excess.

The two weak heads are supplied in `WeakHead` (one gain) and `NaturalStop` (the stop).
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewGluing
  SkewRestorationClock SkewRestorationClock.Words Finset
open PowerSeries (coeff X)

variable {F B : Diagram} {N m P a s : ℕ} {h : Coequal F B N} {φ θ : PowerSeries HField}

/-- A triangular substitution keeps the vanishing below a total. -/
theorem substXY_below {M : ℕ → ℕ → HField} {N m : ℕ} (vM : VanishesBelow M N m) {i j : ℕ}
    (iN : i ≤ N) (jN : j ≤ N) (lt : i + j < m) : substXY φ M i j = 0 := by
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have := mem_range.1 hp
  have := mem_range.1 hq
  rw [vM p q (by omega) (by omega) (by omega), mul_zero]

/-- **The entries behind `eq:natural-weight`**: let `p ∣ a`, `s < p`, and let the normalized
entries above total `m` vanish on rows through `a + s` and second exponents through `m - a`.
Then `[X]_{a+s, b}` is zero for `b < m - a`, and `a_a [z^s] θ^a` at `b = m - a`. -/
theorem natural_entry (h : Coequal F B N) (hφ : PowerSeries.constantCoeff φ = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X)
    (vX : VanishesBelow (ent h.xM) N m)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i) (Pa : P ∣ a) (am : a ≤ m) (mN : m ≤ N)
    (sP : s < P) (asN : a + s ≤ N)
    (tail : ∀ i j, i ≤ a + s → j ≤ m - a → m < i + j → substXY φ (ent h.xM) i j = 0)
    {b : ℕ} (hb : b ≤ m - a) :
    ent h.xM (a + s) b = if b = m - a then ent h.xM a (m - a) * coeff s (θ ^ a) else 0 := by
  have ψ0 : PowerSeries.constantCoeff (X * θ) = 0 := by simp
  have ψ1 : coeff 1 (X * θ) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]
  -- only the leading point enters
  have only : ∀ p ≤ a + s, ∀ q ≤ b, substXY φ (ent h.xM) p q ≠ 0 → p = a ∧ q = m - a := by
    intro p hp q hq ne
    have tot : p + q = m := by
      rcases lt_trichotomy (p + q) m with c | c | c
      · exact absurd (substXY_below vX (by omega) (by omega) c) ne
      · exact c
      · exact absurd (tail p q hp (by omega) c) ne
    have eq : substXY φ (ent h.xM) p q = ent h.xM p q := by
      have inv' := substXY_inverse hφ ψ0 inv (ent h.xM) p q
      have low : ∀ x y, x ≤ p → y ≤ q → x + y < m → substXY φ (ent h.xM) x y = 0 :=
        fun x y _ _ c => substXY_below vX (by omega) (by omega) c
      rw [substXY, sum_eq_single p, sum_eq_single q, powC_self ψ0 ψ1, powC_self ψ0 ψ1, one_mul,
        one_mul] at inv'
      · exact inv'
      · intro y hy ne'
        have := mem_range.1 hy
        rw [low p y le_rfl (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
      · intro x hx ne'
        have := mem_range.1 hx
        refine sum_eq_zero fun y hy => ?_
        have := mem_range.1 hy
        rw [low x y (by omega) (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
    have pP : P ∣ p := period p (by omega) (by
      rw [show m - p = q by omega, ← eq]
      exact ne)
    have ap : a ≤ p := by omega
    have : p - a = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub pP Pa) (by omega)
    omega
  rw [← substXY_inverse hφ ψ0 inv (ent h.xM) (a + s) b, substXY]
  split_ifs with c
  · have lead : substXY φ (ent h.xM) a (m - a) = ent h.xM a (m - a) := by
      have inv' := substXY_inverse hφ ψ0 inv (ent h.xM) a (m - a)
      have low : ∀ x y, x ≤ a → y ≤ m - a → x + y < m → substXY φ (ent h.xM) x y = 0 :=
        fun x y _ _ c => substXY_below vX (by omega) (by omega) c
      rw [substXY, sum_eq_single a, sum_eq_single (m - a), powC_self ψ0 ψ1, powC_self ψ0 ψ1,
        one_mul, one_mul] at inv'
      · exact inv'
      · intro y hy ne'
        have := mem_range.1 hy
        rw [low a y le_rfl (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
      · intro x hx ne'
        have := mem_range.1 hx
        refine sum_eq_zero fun y hy => ?_
        have := mem_range.1 hy
        rw [low x y (by omega) (by omega) (by omega), mul_zero]
      · exact fun c => absurd (mem_range.2 (Nat.lt_succ_self _)) c
    rw [sum_eq_single a, sum_eq_single (m - a), lead, c, powC_self ψ0 ψ1, mul_one]
    · rw [powC, mul_pow, add_comm a s, PowerSeries.coeff_X_pow_mul, mul_comm]
    · intro q hq ne
      have := mem_range.1 hq
      by_cases z : substXY φ (ent h.xM) a q = 0
      · rw [z, mul_zero]
      · exact absurd (only a (by omega) q (by omega) z).2 ne
    · exact fun d => absurd (mem_range.2 (by omega)) d
    · intro p hp ne
      have := mem_range.1 hp
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.1 hq
      by_cases z : substXY φ (ent h.xM) p q = 0
      · rw [z, mul_zero]
      · exact absurd (only p (by omega) q (by omega) z).1 ne
    · exact fun d => absurd (mem_range.2 (by omega)) d
  · refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    have := mem_range.1 hp
    have := mem_range.1 hq
    by_cases z : substXY φ (ent h.xM) p q = 0
    · rw [z, mul_zero]
    · have := (only p (by omega) q (by omega) z).2
      omega

/-- **`eq:natural-weight`**: `∂_{h_ℓ} c_{a+s} = a_a [z^s] θ^a` with `ℓ = a + H`. -/
theorem natural_weight (h : Coequal F B N) (hφ : PowerSeries.constantCoeff φ = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X)
    (vX : VanishesBelow (ent h.xM) N m)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i) (Pa : P ∣ a) (am : a ≤ m) (mN : m ≤ N)
    (sP : s < P) (asN : a + s ≤ N)
    (tail : ∀ i j, i ≤ a + s → j ≤ m - a → m < i + j → substXY φ (ent h.xM) i j = 0)
    (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + (N - m)) :
    coeff (a + s) (qS h.right ℓ - qS h.left ℓ) = ent h.xM a (m - a) * coeff s (θ ^ a) := by
  have e : N - (ℓ : ℕ) = m - a := by omega
  have W0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW]
    simp [uA_zero]
  rw [map_sub, h.log_row ℓ (by omega) asN, e, sum_eq_single (m - a),
    natural_entry h hφ hθ inv vX period Pa am mN sP asN tail le_rfl, ite_eq_left rfl,
    Nat.sub_self, W0, mul_one]
  · intro b hb ne
    have := mem_range.1 hb
    rw [natural_entry h hφ hθ inv vX period Pa am mN sP asN tail (b := b) (by omega),
      ite_eq_right ne, zero_mul]
  · exact fun d => absurd (mem_range.2 (Nat.lt_succ_self _)) d

/-- The rows before `a` do not respond to `h_{a+H}`. -/
theorem natural_low (h : Coequal F B N) (vX : VanishesBelow (ent h.xM) N m) (am : a ≤ m)
    (mN : m ≤ N) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + (N - m)) :
    ∀ k < a, coeff k (qS h.right ℓ - qS h.left ℓ) = 0 := by
  intro k hk
  rw [map_sub, h.log_row ℓ (by omega) (by omega)]
  refine sum_eq_zero fun b hb => ?_
  have := mem_range.1 hb
  rw [vX k b (by omega) (by omega) (by omega), zero_mul]

/-- **The `eq:one-cap` version**: if the only positive layers through `t` are the two caps
`(p, m - p + u)` and their mirrors with `u > 0`, the hypothesis of `eq:natural-weight` holds at
every `a` with `p ≤ a ≤ m - 2 p`. -/
theorem one_cap_tail {t : ℕ} {Z : ℕ → ℕ → HField} (Pa : P ≤ a) (am : a + 2 * P ≤ m) (sP : s < P)
    (st : s ≤ t)
    (caps : ∀ i j, m < i + j → i + j ≤ m + t → Z i j ≠ 0 →
      (i = P ∧ m - P < j) ∨ (j = P ∧ m - P < i)) :
    ∀ i j, i ≤ a + s → j ≤ m - a → m < i + j → Z i j = 0 := by
  intro i j hi hj c
  by_contra ne
  rcases caps i j c (by omega) ne with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- A weak head of width `w` at `a` with one gain, cut before `a` and stopped at `a + e`, the
letters after the head through the stop being literal; `s` is the last date read and `D` the
lag.  These are the hypotheses of `lem:stopped-power`. -/
structure Activation (h : Coequal F B N) (D a w s e : ℕ) (ℓ : ℕ+) : Prop where
  cut : ∀ k < a, coeff k (qS h.left ℓ) = 0
  hse : s ≤ e
  hwe : w ≤ e
  heD : e < D + w
  hFe : a + e < span F
  hGe : a + e < span B
  before : heightB F (a - 1) = 1
  stop : heightB F (a + e) = 1
  one : ∑ i ∈ range (w + 1), gain F B (a + i) = 1
  literal : ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY B) ∧
    (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX B)

/-- **`eq:head-power`**: at an activation the union word has input `θ^a U_F` through `s`, and at
the lag, if `θ^a = 1` through `s`, the rows `D + i`, `0 < i ≤ s`, of the comparison vanish. -/
theorem head_power {D t : ℕ} (h : Coequal F B N) (hφ : PowerSeries.constantCoeff φ = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X)
    (vX : VanishesBelow (ent h.xM) N m)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i) (Pa : P ∣ a) (am : a ≤ m) (mN : m ≤ N)
    (tP : t < P) (tD : t < D) (atN : a + t ≤ N)
    (tail : ∀ i j, i ≤ a + t → j ≤ m - a → m < i + j → substXY φ (ent h.xM) i j = 0)
    (active : ent h.xM a (m - a) ≠ 0) (lag : ∀ k < D, uA h.left k = uA h.right k)
    {e : ℕ} {ℓ : ℕ+} (hℓ : (ℓ : ℕ) = a + (N - m)) (A : Activation h D a (N - m) t e ℓ) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e + 1 ∧
      (∀ k ≤ t, uA hW k = coeff k (θ ^ a * uS h.left)) ∧
      (a = D → uA h.right D ≠ uA h.left D → (∀ i, 0 < i → i ≤ t → coeff i (θ ^ a) = 0) →
        ∀ i, 0 < i → i ≤ t → coeff (D + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
          ∀ k : ℕ+, coeff (D + i) (qS h.right k - qS h.left k) = 0) := by
  have T0 : coeff 0 (θ ^ a) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]
  obtain ⟨W, hW, hs, -, input, rows⟩ := Closeout.stopped_power_lemma h.left h.right D a (N - m) t e
    ℓ hℓ (ent h.xM a (m - a)) (θ ^ a) active T0 tD (fun k hk => (lag k hk).symm) A.cut
    (natural_low h vX am mN ℓ hℓ)
    (fun i hi => natural_weight h hφ hθ inv vX period Pa am mN (by omega) (by omega)
      (fun x y hx hy c => tail x y (by omega) hy c) ℓ hℓ)
    A.hse A.hwe A.heD A.hFe A.hGe A.before A.stop A.one A.literal
  exact ⟨W, hW, hs, input, rows⟩

/-- **Two activations give a trivial tangent** (`subsec:natural-heads`): with activations at
distinct positive multiples `a₁`, `a₂` of `p`, `θ^p = 1` through `t`; and if `a₁` is the lag,
the rows `D + i`, `0 < i ≤ t`, of the comparison vanish. -/
theorem natural_tangent {D t a₁ a₂ e₁ e₂ : ℕ} {ℓ₁ ℓ₂ : ℕ+} (h : Coequal F B N)
    (hφ : PowerSeries.constantCoeff φ = 0)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : φ.subst (X * θ) = X)
    (vX : VanishesBelow (ent h.xM) N m)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → P ∣ i) (mN : m ≤ N) (tP : t < P) (tD : t < D)
    (lag : ∀ k < D, uA h.left k = uA h.right k)
    (Pa₁ : P ∣ a₁) (Pa₂ : P ∣ a₂) (a₁0 : 0 < a₁) (a₂0 : 0 < a₂) (ne : a₁ ≠ a₂)
    (a₁m : a₁ ≤ m) (a₂m : a₂ ≤ m) (a₁N : a₁ + t ≤ N) (a₂N : a₂ + t ≤ N)
    (tail₁ : ∀ i j, i ≤ a₁ + t → j ≤ m - a₁ → m < i + j → substXY φ (ent h.xM) i j = 0)
    (tail₂ : ∀ i j, i ≤ a₂ + t → j ≤ m - a₂ → m < i + j → substXY φ (ent h.xM) i j = 0)
    (active₁ : ent h.xM a₁ (m - a₁) ≠ 0) (active₂ : ent h.xM a₂ (m - a₂) ≠ 0)
    (hℓ₁ : (ℓ₁ : ℕ) = a₁ + (N - m)) (hℓ₂ : (ℓ₂ : ℕ) = a₂ + (N - m))
    (A₁ : Activation h D a₁ (N - m) t e₁ ℓ₁) (A₂ : Activation h D a₂ (N - m) t e₂ ℓ₂) :
    (∀ i, 0 < i → i ≤ t → coeff i (θ ^ P) = 0) ∧
      (a₁ = D → uA h.right D ≠ uA h.left D →
        ∀ i, 0 < i → i ≤ t → coeff (D + i) (uS h.right * (uS h.left)⁻¹) = 0 ∧
          ∀ k : ℕ+, coeff (D + i) (qS h.right k - qS h.left k) = 0) := by
  obtain ⟨W₁, h₁, s₁, in₁, rows⟩ := head_power h hφ hθ inv vX period Pa₁ a₁m mN tP tD a₁N tail₁
    active₁ lag hℓ₁ A₁
  obtain ⟨W₂, h₂, s₂, in₂, -⟩ := head_power h hφ hθ inv vX period Pa₂ a₂m mN tP tD a₂N tail₂
    active₂ lag hℓ₂ A₂
  have P0 : 0 < P := by omega
  obtain ⟨j, hj⟩ := Pa₁
  obtain ⟨k, hk⟩ := Pa₂
  have j0 : 0 < j := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hj; omega
  have k0 : 0 < k := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hk; omega
  have T0 : coeff 0 (θ ^ P) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]
  have U0 : coeff 0 (uS h.left) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have triv := head_power_trivial h.left h₁ h₂ (θ ^ P) (uS h.left) T0 U0 j0 k0
    (fun c => ne (by rw [hj, hk, c]))
    (show t < span F by have := A₁.hFe; have := A₁.hse; omega)
    (by have := A₁.hse; omega) (by have := A₂.hse; omega)
    (fun i _ => by rw [uS, PowerSeries.coeff_mk])
    (fun i hi => by rw [← pow_mul, ← hj]; exact in₁ i hi)
    (fun i hi => by rw [← pow_mul, ← hk]; exact in₂ i hi)
  refine ⟨triv, fun aD first => rows aD first fun i i0 it => ?_⟩
  -- `θ^a = (θ^p)^j` is `1` through `t`
  have order : X ^ (t + 1) ∣ θ ^ P - 1 := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with c
    · rw [c, T0, sub_self]
    · rw [triv d (by omega) (by omega), sub_zero]
  have : X ^ (t + 1) ∣ θ ^ a₁ - 1 := by
    have := order.trans (sub_dvd_pow_sub_pow (θ ^ P) 1 j)
    rwa [one_pow, ← pow_mul, ← hj] at this
  have := PowerSeries.X_pow_dvd_iff.1 this i (by omega)
  rwa [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at this

/-- **The head has width `H`** (`subsec:natural-heads`).  Let every covering item of
`[u, u + H]` be `[u, u + l]` with `l ≥ H` and excess zero or larger than `H`, and, for positive
excess, let the two intrinsic words of the item be nonliteral with inputs agreeing below the
excess.  Then `l = H`.  The last hypothesis is the assertion of the paper on the first different
item; it is not proved here. -/
theorem head_width_eq {u H l : ℕ} (h : Coequal F B N) (Hl : H ≤ l)
    (excess : l = H ∨ H < l - H)
    (items : H < l → ∃ D D' : Diagram, Matched (D := D) (D' := D') h u l)
    (lag : ∀ (D D' : Diagram) (M : Matched (D := D) (D' := D') h u l), H < l →
      ¬IsTranslate D D' ∧
        ∀ i < l - H, uA M.left.connected i = uA M.right.connected i) : l = H := by
  classical
  rcases excess with e | big
  · exact e
  have wide : H < l := by omega
  obtain ⟨D, D', M⟩ := items wide
  obtain ⟨literal, agree⟩ := lag D D' M wide
  have ne : uA M.left.connected ≠ uA M.right.connected := fun c =>
    literal (eq_translate_of_uA_eq M.left.connected M.right.connected
      (M.left.span_eq.trans M.right.span_eq.symm) c)
  have ex : ∃ d, uA M.left.connected d ≠ uA M.right.connected d := Function.ne_iff.1 ne
  set d := Nat.find ex with hd
  have dne := Nat.find_spec ex
  have low : ∀ i < d, uA M.left.connected i = uA M.right.connected i := fun i hi => by
    by_contra c
    exact Nat.find_min ex hi c
  have dK : l - H ≤ d := by
    by_contra c
    exact dne (agree d (by omega))
  have d0 : 0 < d := by omega
  have half := eq_half M.left.connected M.right.connected M.coequal.schur literal d0 low dne
  rw [M.left.span_eq] at half
  omega

end SkewExistenceAyb.OneShort
