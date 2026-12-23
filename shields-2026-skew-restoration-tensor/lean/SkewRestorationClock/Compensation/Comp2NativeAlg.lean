/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NativeAlg.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.NativePair
import SkewRestorationClock.Compensation.Comp2Euler
import SkewRestorationClock.Ribbon.CapTable

/-!
# The two native choices cannot both span

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:native-pair`, second sentence): "If both native choices spanned, let their
reciprocal corners be `l_0, l_1`.  A doubly nonspanning sum would be the affine interpolation of the
two native paired sums at zero corner, with coefficient `l_0/(l_0 - l_1)` on the second.  This is
nonconstant in `h_w`.  The trace of a principal projection is its rank, and the trace after
multiplication by `M_{z𝓗'/𝓗}` is the weight of its weak determinant by the Euler derivative.  Both
traces are constant on each actual pair.  But the two native ranks differ in the ordinary cases, and
in the mixed cases the weights differ by the nonzero phase gap, by `eq:cap-table` (weight is the
row sum minus the column sum).  Their turns have the same ranks and weights.  This contradicts the
interpolation."

* `deriv_interp_ne`: with `c_j χ_j = κ`, `∂ χ_j = 1` (each `χ_j` monic in `h_w`), `χ_0 ≠ χ_1`,
  `∂ κ = 0`, the interpolation coefficient `t` with `t (c_0 - c_1) = c_0` has `∂ t ≠ 0`
  (it is `χ_1/(χ_1 - χ_0)` and `∂ t = 1/(χ_1 - χ_0)`), so `t` is not a constant of `∂`.
* `trace_interp_eq`: a functional `tr (G ·)` that is constant (killed by `∂`) on `S`, `N_0`, `N_1`
  takes equal values on `N_0` and `N_1`.
* `listRank`, `listWeight`: the rank and the weight of the paired sum of a head with lists `(R, C)`
  and of its turn `(w - C, w - R)`; `caps_invariants_differ`: for the neutral heads `Z_0`, `Z_1` of
  `eq:cap-table` (`capTable_HH`, `capTable_VV`, `capTable_HV`, `capTable_VH`) the rank differs
  (cases HH, VV) or the weight differs (cases HV, VH).
* `not_both_native_spanning`: assembles the contradiction.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewGluing SkewRestorationClock.Ribbon

section Interp

variable {F : Type*} [Field F]

/-- **The interpolation coefficient is not a constant.** -/
theorem deriv_interp_ne (D : Derivation ℤ F F) {κ χ0 χ1 c0 c1 t : F} (hκ : κ ≠ 0)
    (hc0 : c0 * χ0 = κ) (hc1 : c1 * χ1 = κ) (hD0 : D χ0 = 1) (hD1 : D χ1 = 1) (hχ : χ0 ≠ χ1)
    (ht : t * (c0 - c1) = c0) : D t ≠ 0 := by
  have hκt : κ * (t * (χ1 - χ0) - χ1) = 0 := by
    linear_combination (χ0 * χ1) * ht + (χ1 - t * χ1) * hc0 + (t * χ0) * hc1
  have ht' : t * (χ1 - χ0) = χ1 := by
    have := (mul_eq_zero.mp hκt).resolve_left hκ
    linear_combination this
  have h1 := congrArg D ht'
  rw [Derivation.leibniz, Derivation.map_sub, hD0, hD1, sub_self, smul_zero, zero_add,
    smul_eq_mul] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- **Constant traces force equal native traces.** -/
theorem trace_interp_eq (D : Derivation ℤ F F) {n : Type*} [Fintype n]
    (N0 N1 S G : Matrix n n F) (t : F) (hS : S = N0 + t • (N1 - N0)) (hDt : D t ≠ 0)
    (h0 : D (Matrix.trace (G * N0)) = 0) (h1 : D (Matrix.trace (G * N1)) = 0)
    (hs : D (Matrix.trace (G * S)) = 0) : Matrix.trace (G * N0) = Matrix.trace (G * N1) := by
  have e : Matrix.trace (G * S) =
      Matrix.trace (G * N0) + t * (Matrix.trace (G * N1) - Matrix.trace (G * N0)) := by
    rw [hS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]
  rw [e, Derivation.map_add, Derivation.leibniz, Derivation.map_sub, h0, h1, sub_zero, smul_zero,
    zero_add, zero_add, smul_eq_mul] at hs
  have : Matrix.trace (G * N1) - Matrix.trace (G * N0) = 0 :=
    (mul_eq_zero.mp hs).resolve_right hDt
  exact (sub_eq_zero.mp this).symm

end Interp

section Lists

/-- The rank of the paired sum of a head with lists `(R, C)` and of its turn: `|C| + |R|`. -/
def listRank (R C : Finset ℕ) : ℤ := R.card + C.card

/-- The weight of the paired sum of a head with lists `(R, C)` and of its turn `(w - C, w - R)`:
`2 (Σ R - Σ C) + w (|C| - |R|)`. -/
def listWeight (w : ℕ) (R C : Finset ℕ) : ℤ :=
  2 * ((∑ r ∈ R, (r : ℤ)) - ∑ c ∈ C, (c : ℤ)) + w * ((C.card : ℤ) - R.card)

/-- **The two neutral heads of `eq:cap-table` differ in rank or in weight.** -/
theorem caps_invariants_differ (w : ℕ) {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C) :
    listRank (slotHead cs s t R C 0 0).1 (slotHead cs s t R C 0 0).2 ≠
        listRank (slotHead cs s t R C 1 1).1 (slotHead cs s t R C 1 1).2 ∨
      listWeight w (slotHead cs s t R C 0 0).1 (slotHead cs s t R C 0 0).2 ≠
        listWeight w (slotHead cs s t R C 1 1).1 (slotHead cs s t R C 1 1).2 := by
  cases cs with
  | a =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨-, h0, h1, -⟩ := capTable_HH (s := s) (t := t) hs ht
    rw [h0, h1]
    left
    have e1 := Finset.card_erase_add_one hs
    have e2 := Finset.card_erase_add_one ht
    simp only [listRank]
    omega
  | b =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨-, h0, h1, -⟩ := capTable_VV (s := s) (t := t) ht hs
    rw [h0, h1]
    left
    have e1 := Finset.card_insert_of_notMem ht
    have e2 := Finset.card_insert_of_notMem hs
    simp only [listRank]
    omega
  | c =>
    obtain ⟨hs, ht⟩ := hbase
    obtain ⟨-, h0, h1, -⟩ := capTable_HV (s := s) (t := t) (C := C) hs ht
    rw [h0, h1]
    right
    have hst : s ≠ t := fun h => ht (h ▸ hs)
    have hts : t ∉ R.erase s := fun h => ht (Finset.mem_of_mem_erase h)
    have e1 := Finset.card_erase_add_one hs
    have e2 := Finset.card_insert_of_notMem hts
    have e3 : ∑ r ∈ insert t (R.erase s), (r : ℤ) = t + ∑ r ∈ R.erase s, (r : ℤ) :=
      Finset.sum_insert hts
    have e4 : ∑ r ∈ R.erase s, (r : ℤ) + s = ∑ r ∈ R, (r : ℤ) := Finset.sum_erase_add R _ hs
    simp only [listWeight]
    have : (s : ℤ) ≠ t := by exact_mod_cast hst
    intro h
    apply this
    have hc : ((insert t (R.erase s)).card : ℤ) = R.card := by omega
    rw [hc, e3] at h
    nlinarith
  | d =>
    obtain ⟨ht, hs⟩ := hbase
    obtain ⟨-, h0, h1, -⟩ := capTable_VH (s := s) (t := t) (R := R) ht hs
    rw [h0, h1]
    right
    have hst : s ≠ t := fun h => hs (h ▸ ht)
    have hst' : s ∉ C.erase t := fun h => hs (Finset.mem_of_mem_erase h)
    have e1 := Finset.card_erase_add_one ht
    have e2 := Finset.card_insert_of_notMem hst'
    have e3 : ∑ r ∈ insert s (C.erase t), (r : ℤ) = s + ∑ r ∈ C.erase t, (r : ℤ) :=
      Finset.sum_insert hst'
    have e4 : ∑ r ∈ C.erase t, (r : ℤ) + t = ∑ r ∈ C, (r : ℤ) := Finset.sum_erase_add C _ ht
    simp only [listWeight]
    have : (s : ℤ) ≠ t := by exact_mod_cast hst
    intro h
    apply this
    have hc : ((insert s (C.erase t)).card : ℤ) = C.card := by omega
    rw [hc, e3] at h
    nlinarith

end Lists

section Turn

variable {K : Type*} [Field K] {w : ℕ}

/-- The head of a board under a gauge `a`: `M_{1/a} L M_{H a}`. -/
noncomputable def gaugedHead (H : K⟦X⟧) (a : K⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  mulMat w a⁻¹ * L * mulMat w (H * a)

theorem sum_rev_cast (S : Finset (Fin (w + 1))) :
    (∑ c ∈ S.image Fin.rev, ((c : ℕ) : K)) = ∑ c ∈ S, ((w : K) - ((c : ℕ) : K)) := by
  rw [Finset.sum_image (fun x _ y _ h => Fin.rev_injective h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.val_rev]
  have : (c : ℕ) ≤ w := Nat.lt_succ_iff.mp c.2
  rw [show w + 1 - ((c : ℕ) + 1) = w - (c : ℕ) by omega, Nat.cast_sub this]

/-- **Rank and weight of a paired native sum.**  The plus reading has the board `L⁺` on the
selection `(C, I)`, the minus reading the board `L⁻` on the turned selection `(rev I, rev C)`,
each under its own gauge.  The sum of the two heads has trace the rank and, against `M_g` with
`H g = z 𝓗'`, the weight of the lists `(R, C) = (I, C)`. -/
theorem trace_native_pair {H g : K⟦X⟧} {Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {Cp Ip Cm Im : Finset (Fin (w + 1))} (hp : IsPaddedInverse (mulMat w H) Lp Cp Ip)
    (hm : IsPaddedInverse (mulMat w H) Lm Cm Im) (hCm : Cm = Ip.image Fin.rev)
    (hIm : Im = Cp.image Fin.rev) (hHg : H * g = X * (PowerSeries.derivative (R := K)) H)
    {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    Matrix.trace (gaugedHead H a Lp + gaugedHead H b Lm) =
        ((listRank (Ip.image Fin.val) (Cp.image Fin.val) : ℤ) : K) ∧
      Matrix.trace (mulMat w g * (gaugedHead H a Lp + gaugedHead H b Lm)) =
        ((listWeight w (Ip.image Fin.val) (Cp.image Fin.val) : ℤ) : K) := by
  have inj : Function.Injective (Fin.val : Fin (w + 1) → ℕ) := Fin.val_injective
  constructor
  · rw [Matrix.trace_add]
    unfold gaugedHead
    rw [trace_gauged_head hp ha, trace_gauged_head hm hb, hCm, Finset.card_image_of_injective _
      Fin.rev_injective]
    simp only [listRank, Finset.card_image_of_injective _ inj]
    push_cast
    ring
  · rw [Matrix.mul_add, Matrix.trace_add]
    unfold gaugedHead
    rw [trace_mul_gauged_head ha g, trace_mul_gauged_head hb g, hHg, trace_euler hp, trace_euler hm,
      hIm, hCm, sum_rev_cast, sum_rev_cast]
    simp only [listWeight, Finset.card_image_of_injective _ inj, Finset.sum_image
      (fun x _ y _ h => inj h)]
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring

/-- **The traces of an actual paired sum are integers.**  For any two boards the sum of the gauged
heads has integer rank, and integer weight against `M_g` with `H g = z 𝓗'`. -/
theorem trace_pair_int {H g : K⟦X⟧} {Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {Cp Ip Cm Im : Finset (Fin (w + 1))} (hp : IsPaddedInverse (mulMat w H) Lp Cp Ip)
    (hm : IsPaddedInverse (mulMat w H) Lm Cm Im) (hHg : H * g = X * (PowerSeries.derivative (R := K)) H)
    {a b : K⟦X⟧} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    (∃ n : ℤ, Matrix.trace (gaugedHead H a Lp + gaugedHead H b Lm) = n) ∧
      ∃ n : ℤ, Matrix.trace (mulMat w g * (gaugedHead H a Lp + gaugedHead H b Lm)) = n := by
  constructor
  · refine ⟨(Cp.card : ℤ) + Cm.card, ?_⟩
    rw [Matrix.trace_add]
    unfold gaugedHead
    rw [trace_gauged_head hp ha, trace_gauged_head hm hb]
    push_cast; rfl
  · refine ⟨((∑ i ∈ Ip, ((i : ℕ) : ℤ)) - ∑ c ∈ Cp, ((c : ℕ) : ℤ)) +
      ((∑ i ∈ Im, ((i : ℕ) : ℤ)) - ∑ c ∈ Cm, ((c : ℕ) : ℤ)), ?_⟩
    rw [Matrix.mul_add, Matrix.trace_add]
    unfold gaugedHead
    rw [trace_mul_gauged_head ha g, trace_mul_gauged_head hb g, hHg, trace_euler hp, trace_euler hm]
    push_cast; rfl

end Turn

section Assemble

variable {F : Type*} [Field F] [CharZero F] {w : ℕ}

/-- **The two native choices cannot both span.**  Let `N_0`, `N_1` be the native paired sums and `S`
the paired sum of an actual doubly nonspanning pair, `S = N_0 + τ (N_1 - N_0)` with zero corner.
Suppose the corners of the native sums are `κ/χ_0`, `κ/χ_1` with `χ_j` monic in the letter
differentiated by `D` (`D χ_j = 1`), `χ_0 ≠ χ_1`.  Let the traces of `S` be integers and the
traces of `N_0`, `N_1` against `1` and `M` be the rank and the weight of the neutral heads
`Z_0`, `Z_1` of `eq:cap-table` for the base lists `(R, C)`.  Then there is a contradiction. -/
theorem not_both_native_spanning (D : Derivation ℤ F F)
    (N0 N1 S Mz : Matrix (Fin (w + 1)) (Fin (w + 1)) F) (τ κ χ0 χ1 : F) (hκ : κ ≠ 0)
    (hc0 : corner N0 * χ0 = κ) (hc1 : corner N1 * χ1 = κ) (hD0 : D χ0 = 1) (hD1 : D χ1 = 1)
    (hχ : χ0 ≠ χ1) (hS : S = N0 + τ • (N1 - N0)) (hz : corner S = 0)
    {cs : AttachCase} {sl tl : ℕ} {R C : Finset ℕ} (hbase : IsBase cs sl tl R C)
    (hr0 : Matrix.trace N0 = (listRank (slotHead cs sl tl R C 0 0).1
      (slotHead cs sl tl R C 0 0).2 : ℤ))
    (hr1 : Matrix.trace N1 = (listRank (slotHead cs sl tl R C 1 1).1
      (slotHead cs sl tl R C 1 1).2 : ℤ))
    (hw0 : Matrix.trace (Mz * N0) = (listWeight w (slotHead cs sl tl R C 0 0).1
      (slotHead cs sl tl R C 0 0).2 : ℤ))
    (hw1 : Matrix.trace (Mz * N1) = (listWeight w (slotHead cs sl tl R C 1 1).1
      (slotHead cs sl tl R C 1 1).2 : ℤ))
    (hS1 : ∃ n : ℤ, Matrix.trace S = n) (hS2 : ∃ n : ℤ, Matrix.trace (Mz * S) = n) : False := by
  have hc0ne : corner N0 ≠ 0 := fun h => hκ (by rw [← hc0, h, zero_mul])
  have hcne : corner N0 ≠ corner N1 := by
    intro h
    apply hχ
    rw [← h] at hc1
    exact mul_left_cancel₀ hc0ne (hc0.trans hc1.symm)
  have ht := interp_coeff_of_corner_zero N0 N1 S τ hS hz hcne
  have ht' : τ * (corner N0 - corner N1) = corner N0 := by
    rw [ht]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hcne)
  have hDt := deriv_interp_ne D hκ hc0 hc1 hD0 hD1 hχ ht'
  have hone : ∀ N : Matrix (Fin (w + 1)) (Fin (w + 1)) F, Matrix.trace ((1 : Matrix _ _ F) * N) =
      Matrix.trace N := fun N => by rw [Matrix.one_mul]
  obtain ⟨n1, hn1⟩ := hS1
  obtain ⟨n2, hn2⟩ := hS2
  have e1 := trace_interp_eq D N0 N1 S 1 τ hS hDt
    (by rw [hone, hr0, Derivation.map_intCast]) (by rw [hone, hr1, Derivation.map_intCast])
    (by rw [hone, hn1, Derivation.map_intCast])
  have e2 := trace_interp_eq D N0 N1 S Mz τ hS hDt
    (by rw [hw0, Derivation.map_intCast]) (by rw [hw1, Derivation.map_intCast])
    (by rw [hn2, Derivation.map_intCast])
  rw [hone, hone, hr0, hr1] at e1
  rw [hw0, hw1] at e2
  have e1' := Int.cast_injective e1
  have e2' := Int.cast_injective e2
  rcases caps_invariants_differ w hbase with h | h
  · exact h e1'
  · exact h e2'

/-- **The two native choices cannot both span, from the boards.**  The native paired sums are the
sums of the gauged heads of the plus board and of the turned minus board on the neutral lists
`Z_0`, `Z_1` of `eq:cap-table`. -/
theorem not_both_native_spanning_boards (D : Derivation ℤ F F) {H g : F⟦X⟧}
    (hHg : H * g = X * (PowerSeries.derivative (R := F)) H)
    (S : Matrix (Fin (w + 1)) (Fin (w + 1)) F) (τ κ χ0 χ1 : F) (hκ : κ ≠ 0)
    (hD0 : D χ0 = 1) (hD1 : D χ1 = 1) (hχ : χ0 ≠ χ1)
    {cs : AttachCase} {sl tl : ℕ} {R C : Finset ℕ} (hbase : IsBase cs sl tl R C)
    {Lp0 Lm0 Lp1 Lm1 : Matrix (Fin (w + 1)) (Fin (w + 1)) F}
    {Cp0 Ip0 Cm0 Im0 Cp1 Ip1 Cm1 Im1 : Finset (Fin (w + 1))}
    (hp0 : IsPaddedInverse (mulMat w H) Lp0 Cp0 Ip0) (hm0 : IsPaddedInverse (mulMat w H) Lm0 Cm0 Im0)
    (hp1 : IsPaddedInverse (mulMat w H) Lp1 Cp1 Ip1) (hm1 : IsPaddedInverse (mulMat w H) Lm1 Cm1 Im1)
    (hCm0 : Cm0 = Ip0.image Fin.rev) (hIm0 : Im0 = Cp0.image Fin.rev)
    (hCm1 : Cm1 = Ip1.image Fin.rev) (hIm1 : Im1 = Cp1.image Fin.rev)
    (hR0 : Ip0.image Fin.val = (slotHead cs sl tl R C 0 0).1)
    (hC0 : Cp0.image Fin.val = (slotHead cs sl tl R C 0 0).2)
    (hR1 : Ip1.image Fin.val = (slotHead cs sl tl R C 1 1).1)
    (hC1 : Cp1.image Fin.val = (slotHead cs sl tl R C 1 1).2)
    {a0 b0 a1 b1 : F⟦X⟧} (ha0 : constantCoeff a0 ≠ 0) (hb0 : constantCoeff b0 ≠ 0)
    (ha1 : constantCoeff a1 ≠ 0) (hb1 : constantCoeff b1 ≠ 0)
    (hc0 : corner (gaugedHead H a0 Lp0 + gaugedHead H b0 Lm0) * χ0 = κ)
    (hc1 : corner (gaugedHead H a1 Lp1 + gaugedHead H b1 Lm1) * χ1 = κ)
    (hS : S = (gaugedHead H a0 Lp0 + gaugedHead H b0 Lm0) +
      τ • ((gaugedHead H a1 Lp1 + gaugedHead H b1 Lm1) -
        (gaugedHead H a0 Lp0 + gaugedHead H b0 Lm0))) (hz : corner S = 0)
    (hS1 : ∃ n : ℤ, Matrix.trace S = n) (hS2 : ∃ n : ℤ, Matrix.trace (mulMat w g * S) = n) :
    False := by
  obtain ⟨r0, w0⟩ := trace_native_pair hp0 hm0 hCm0 hIm0 hHg ha0 hb0
  obtain ⟨r1, w1⟩ := trace_native_pair hp1 hm1 hCm1 hIm1 hHg ha1 hb1
  rw [hR0, hC0] at r0 w0
  rw [hR1, hC1] at r1 w1
  exact not_both_native_spanning D _ _ S (mulMat w g) τ κ χ0 χ1 hκ hc0 hc1 hD0 hD1 hχ hS hz hbase
    r0 r1 w0 w1 hS1 hS2

end Assemble

end SkewRestorationClock.Compensation
