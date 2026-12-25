/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.HeadAdjust

/-!
# The forward comparison after the head adjustment

After the head adjustment the backward values of the second placement, read from its gap, are
those of the first plus a multiple `κ` of the initial unit on the `t` positions of the preceding
window.  The load of the second gap then differs by `κ` times the force of date `t`, and its earlier
term by the matching part of the unit.  On a gap along which the unit of the word continues, these
two changes cancel.  So equal compensated rows on the two gaps give equal entries.
-/

namespace SkewExistenceAyb.History

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- A row of a lower triangular Toeplitz matrix as a sum over a range. -/
theorem toep_mulVec_range {n : ℕ} (f : PowerSeries HField) (g : ℕ → HField) (i : Fin (n + 1)) :
    (toep n f *ᵥ fun a : Fin (n + 1) => g a.val) i
      = ∑ j ∈ range (i.val + 1), coeff (i.val - j) f * g j := by
  have ilt := i.isLt
  have e : (toep n f *ᵥ fun a : Fin (n + 1) => g a.val) i
      = ∑ j ∈ range (n + 1), (if j ≤ i.val then coeff (i.val - j) f else 0) * g j := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (if j ≤ i.val then coeff (i.val - j) f else 0) * g j)]
    rfl
  rw [e, ← sum_subset (range_mono (show i.val + 1 ≤ n + 1 by omega)) fun j _ hj => ?_]
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [ite_eq_left (by omega)]
  · rw [mem_range] at hj
    rw [ite_eq_right (by omega), zero_mul]

/-- The initial unit read backwards from the offset `t`. -/
noncomputable def unitBack (t k : ℕ) : HField :=
  if 1 ≤ k ∧ k ≤ t then coeff (t - k) (uS hA) else 0

/-- A weak mask along which the initial unit continues from the offset `t` solves the load
`-f`, `f` the force of date `t`, by the unit. -/
theorem unit_continues {t m : ℕ} (h : t + m < N) (hN : span A = N) (W : WeakMask m)
    (inputs : ∀ k : Fin (m + 1), t + k.val ∈ boundaryY A → k ∈ W.S)
    (tests : ∀ k ∈ W.P, t + k.val ∈ boundaryX A) (k : Fin (m + 1)) :
    (W.inverse *ᵥ fun q : Fin (m + 1) => -postForce (uS hA) t q.val) k
      = coeff (t + k.val) (uS hA) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 1) → HField, f = fun q => -postForce (uS hA) t q.val :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (m + 1) → HField, v = fun q => coeff (t + q.val) (uS hA) :=
    ⟨_, rfl⟩
  rw [← hf]
  have heat : ∀ q ∈ W.P, (heatSquare m *ᵥ v) q = f q := by
    intro q hq
    have qlt := q.isLt
    have z : coeff (t + q.val) (hS * uS hA) = 0 := by
      rw [coeff_hS_mul_uS]
      exact vA_test hA (tests q hq) (by omega)
    have sum : coeff (t + q.val) (hS * uS hA)
        = postForce (uS hA) t q.val + (heatSquare m *ᵥ v) q := by
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Prod.swap_prod_mk]
      rw [show (t + q.val).succ = t + (q.val + 1) by omega, Finset.sum_range_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold postForce
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hS, PowerSeries.coeff_mk]
      · rw [heatSquare_eq_toep, hv, toep_mulVec_range hS (fun a => coeff (t + a) (uS hA))]
        refine sum_congr rfl fun j hj => ?_
        rw [show t + q.val - (t + j) = q.val - j by omega]
    rw [z] at sum
    rw [hf]
    exact (neg_eq_of_add_eq_zero_right sum.symm).symm
  have zero := eq_zero_of_paddedInverse W.isPaddedInverse (v - W.inverse *ᵥ f) (fun x hx => by
    have vx : v x = 0 := by
      rw [hv]
      change coeff (t + x.val) (uS hA) = 0
      rw [uS, PowerSeries.coeff_mk]
      exact (isInput_uA hA).support _ fun c => hx (inputs x c)
    have lx : (W.inverse *ᵥ f) x = 0 := by
      unfold mulVec dotProduct
      exact Finset.sum_eq_zero fun q _ => by
        have : W.inverse x q = 0 := by_contra fun c => hx (W.isPaddedInverse.support _ _ c).1
        change W.inverse x q * f q = 0
        rw [this, zero_mul]
    rw [Pi.sub_apply, vx, lx, sub_zero]) (fun p hp => by
    have r : (heatSquare m *ᵥ (W.inverse *ᵥ f)) p = f p := by
      rw [mulVec_mulVec]
      change ∑ q, (heatSquare m * W.inverse) p q * f q = f p
      rw [Finset.sum_eq_single p]
      · rw [W.isPaddedInverse.right p hp p hp, ite_eq_left rfl, one_mul]
      · intro q _ qp
        by_cases hq : q ∈ W.P
        · rw [W.isPaddedInverse.right p hp q hq, ite_eq_right (Ne.symm qp), zero_mul]
        · have z : (heatSquare m * W.inverse) p q = 0 := by
            rw [mul_apply]
            refine Finset.sum_eq_zero fun y _ => ?_
            have : W.inverse y q = 0 :=
              by_contra fun c => hq (W.isPaddedInverse.support _ _ c).2
            rw [this, mul_zero]
          rw [z, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [mulVec_sub, Pi.sub_apply, r, heat p hp, sub_self])
  have := (sub_eq_zero.1 (congrFun zero k)).symm
  rw [this, hv]

/-- **The forward comparison with the head adjustment.**  `s₁`, `s₂` are the starts of the two
gaps, `p` the distance of the columns before them.  If the backward values differ by `κ` times the
initial unit, the unit continues along the second gap, and the compensated rows at `w > 0` on the
two gaps are equal, then the two entries are equal. -/
theorem entry_eq_of_adjusted {s₁ s₂ n t p : ℕ} (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n)) (cut₂₀ : IsCut A (s₂ - 1))
    (cut₂₁ : IsCut A (s₂ + n)) (h₁ : s₁ + n < N) (h₂ : s₂ + n < N) (tn : t + n < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = s₁) (p₂ : y₂.val + p = s₂) (κ : HField)
    (back : ∀ k, 1 ≤ k → backInput hA hN s₂ y₂ k
      = backInput hA hN s₁ y₁ k + κ * unitBack hA t k)
    (ts₁ : t ≤ s₂)
    (inputs : ∀ k : Fin (n + 1), t + k.val ∈ boundaryY A →
      k ∈ (gapMask hA s₂0 cut₂₀ cut₂₁).S)
    (tests : ∀ k ∈ (gapMask hA s₂0 cut₂₀ cut₂₁).P, t + k.val ∈ boundaryX A)
    (w : Fin (n + 1)) (w0 : 0 < w.val)
    (rows : (gapMask hA s₁0 cut₁₀ cut₁₁).stopPostRow (uS hA) w 0
      = (gapMask hA s₂0 cut₂₀ cut₂₁).stopPostRow (uS hA) w 0) :
    kernelEntry hA hN (s₁ + w.val) y₁.val = kernelEntry hA hN (s₂ + w.val) y₂.val := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  set M := max (max s₁ s₂) t with hM
  -- sums over the positions before the two gaps
  have shift : ∀ f : ℕ → HField,
      ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s₂),
          f (s₂ - z.val) * (lM hA hN *ᵥ kernelLoad hA y₂) z
        = (∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s₁),
            f (s₁ - z.val) * (lM hA hN *ᵥ kernelLoad hA y₁) z)
          + κ * ∑ j ∈ range t, f (t - j) * coeff j (uS hA) := by
    intro f
    have unit : ∑ m ∈ Icc 1 M, f m * unitBack hA t m
        = ∑ j ∈ range t, f (t - j) * coeff j (uS hA) := by
      symm
      refine Finset.sum_of_injOn (fun j => t - j) (fun a ha b hb c => ?_) (fun j hj => ?_)
        (fun m hm hm' => ?_) (fun j hj => ?_)
      · have := mem_range.1 (mem_coe.1 ha)
        have := mem_range.1 (mem_coe.1 hb)
        have c' : t - a = t - b := c
        omega
      · have := mem_range.1 hj
        refine mem_coe.2 (mem_Icc.2 ⟨?_, ?_⟩) <;> dsimp only <;> omega
      · rw [unitBack, ite_eq_right, mul_zero]
        rintro ⟨m1, mt⟩
        refine hm' ⟨t - m, mem_coe.2 (mem_range.2 (by omega)), ?_⟩
        change t - (t - m) = m
        omega
      · have := mem_range.1 hj
        rw [unitBack, ite_eq_left ⟨by omega, by omega⟩, show t - (t - j) = j by omega]
    rw [sum_before hA hN (M := M) (by omega) (by omega),
      sum_before hA hN (M := M) (by omega) (by omega), ← unit, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [back m (mem_Icc.1 hm).1]
    ring
  have early : earlierTerm hA hN s₂ y₂ w.val = earlierTerm hA hN s₁ y₁ w.val
      - κ * ∑ j ∈ range t, coeff (w.val + (t - j)) (uS hA)⁻¹ * coeff j (uS hA) := by
    have term : ∀ (s : ℕ) (y : Fin (N + 1)), earlierTerm hA hN s y w.val
        = -∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
          coeff (w.val + (s - z.val)) (uS hA)⁻¹ * (lM hA hN *ᵥ kernelLoad hA y) z := by
      intro s y
      unfold earlierTerm
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have zs : z.val < s := (mem_filter.1 hz).2
      rw [show s + w.val - z.val = w.val + (s - z.val) by omega]
    rw [term, term, shift fun m => coeff (w.val + m) (uS hA)⁻¹]
    ring
  have load : gapLoad hA hN s₂ n h₂ (kernelLoad hA y₂)
      = gapLoad hA hN s₁ n h₁ (kernelLoad hA y₁)
        + κ • fun q : Fin (n + 1) => -postForce (uS hA) t q.val := by
    funext k
    have klt := k.isLt
    have heat : ∀ (s : ℕ) (hs : s + n < N) (y : Fin (N + 1)),
        ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
            toep N hS ⟨s + k.val, by omega⟩ z * (lM hA hN *ᵥ kernelLoad hA y) z
          = ∑ z ∈ univ.filter (fun z : Fin (N + 1) => z.val < s),
            coeff (k.val + (s - z.val)) hS * (lM hA hN *ᵥ kernelLoad hA y) z := by
      intro s hs y
      refine Finset.sum_congr rfl fun z hz => ?_
      have zs : z.val < s := (mem_filter.1 hz).2
      have le : z ≤ (⟨s + k.val, by omega⟩ : Fin (N + 1)) :=
        Fin.le_def.2 (by change z.val ≤ s + k.val; omega)
      simp only [toep, of_apply]
      rw [ite_eq_left le]
      change coeff (s + k.val - z.val) hS * _ = _
      rw [show s + k.val - z.val = k.val + (s - z.val) by omega]
    have col : ∀ (s : ℕ) (hs : s + n < N) (y : Fin (N + 1)), y.val + p = s →
        kernelLoad hA y ⟨s + k.val, by omega⟩
          = coeff (k.val + p) (uS (isConnectedSkew_rotate hA))⁻¹ := by
      intro s hs y hy
      have le : y.val ≤ s + k.val := by omega
      rw [kernelLoad_apply]
      change (if y.val ≤ s + k.val then coeff (s + k.val - y.val) _ else 0) = _
      rw [ite_eq_left le]
      congr 2
      omega
    have force : postForce (uS hA) t k.val
        = ∑ j ∈ range t, coeff (k.val + (t - j)) hS * coeff j (uS hA) := by
      unfold postForce
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [show k.val + (t - j) = t + k.val - j by omega]
      simp only [hS, PowerSeries.coeff_mk]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold gapLoad
    rw [col s₁ h₁ y₁ p₁, col s₂ h₂ y₂ p₂, heat s₁ h₁ y₁, heat s₂ h₂ y₂,
      shift fun m => coeff (k.val + m) hS, ← force]
    ring
  have row : ∀ W : WeakMask n, ∀ g : Fin (n + 1) → HField,
      (toep n (uS hA)⁻¹ *ᵥ (W.inverse *ᵥ g)) w = W.stopPostRow (uS hA) w 0 ⬝ᵥ g := by
    intro W g
    rw [mulVec_mulVec, stopPostRow_eq]
    change ∑ l, (toep n (uS hA)⁻¹ * W.inverse) w l * g l
      = ∑ l, postRow (uS hA) W.inverse w 0 l * g l
    exact sum_congr rfl fun l _ => by simp [postRow]
  -- the unit on the second gap
  have cont := unit_continues hA tn hN (gapMask hA s₂0 cut₂₀ cut₂₁) inputs tests
  have quot : (toep n (uS hA)⁻¹ *ᵥ fun k : Fin (n + 1) => coeff (t + k.val) (uS hA)) w
      = -∑ j ∈ range t, coeff (w.val + (t - j)) (uS hA)⁻¹ * coeff j (uS hA) := by
    have inv : coeff (t + w.val) ((uS hA)⁻¹ * uS hA) = 0 := by
      rw [PowerSeries.inv_mul_cancel, PowerSeries.coeff_one, ite_eq_right (by omega)]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
      exact one_ne_zero
    have sum : coeff (t + w.val) ((uS hA)⁻¹ * uS hA)
        = (∑ j ∈ range t, coeff (w.val + (t - j)) (uS hA)⁻¹ * coeff j (uS hA))
          + (toep n (uS hA)⁻¹ *ᵥ fun k : Fin (n + 1) => coeff (t + k.val) (uS hA)) w := by
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Prod.swap_prod_mk]
      rw [show (t + w.val).succ = t + (w.val + 1) by omega, Finset.sum_range_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [show t + w.val - j = w.val + (t - j) by omega]
      · rw [toep_mulVec_range (uS hA)⁻¹ (fun a => coeff (t + a) (uS hA))]
        refine sum_congr rfl fun j hj => ?_
        rw [show t + w.val - (t + j) = w.val - j by omega]
    rw [inv] at sum
    exact (neg_eq_of_add_eq_zero_right sum.symm).symm
  have q : (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        *ᵥ fun q : Fin (n + 1) => -postForce (uS hA) t q.val)) w
      = -∑ j ∈ range t, coeff (w.val + (t - j)) (uS hA)⁻¹ * coeff j (uS hA) := by
    rw [show (gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        *ᵥ (fun q : Fin (n + 1) => -postForce (uS hA) t q.val)
        = fun k : Fin (n + 1) => coeff (t + k.val) (uS hA) from funext cont]
    exact quot
  have same : (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse
        *ᵥ gapLoad hA hN s₁ n h₁ (kernelLoad hA y₁))) w
      = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        *ᵥ gapLoad hA hN s₁ n h₁ (kernelLoad hA y₁))) w := by
    rw [row, row, rows]
  rw [entry_on_gap hA hN s₁0 cut₁₀ cut₁₁ h₁ y₁ w, entry_on_gap hA hN s₂0 cut₂₀ cut₂₁ h₂ y₂ w,
    early, load]
  simp only [mulVec_neg, mulVec_add, mulVec_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [q, same]
  ring

/-- **The head adjustment at the gaps.**  `o₁`, `o₂` are two origins with a common negative input,
their windows of length `t = m + 1` having inputs in a mask `(S, P)` of total excess one and tests
containing `P`.  Read from the positions `oᵢ + t`, the backward values differ by a multiple of the
initial unit. -/
theorem exists_backInput_adjusted {o₁ o₂ m p : ℕ} (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = o₁) (p₂ : y₂.val + p = o₂)
    (back : ∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A o₁ m ⊆ S) (inputs₂ : gapS A o₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A o₁ m) (tests₂ : P ⊆ gapP A o₂ m) :
    ∃ κ : HField, ∀ k, 1 ≤ k → backInput hA hN (o₂ + (m + 1)) y₂ k
      = backInput hA hN (o₁ + (m + 1)) y₁ k + κ * unitBack hA (m + 1) k := by
  have eq := load_eq_of_backInput hA hN h₁ h₂ y₁ y₂ p₁ p₂ back
  have supp : ∀ (s : ℕ) (hs : s + m < N) (y : Fin (N + 1)), gapS A s m ⊆ S →
      ∀ k, k ∉ S → windowSol hA hN s m hs y k = 0 := by
    intro s hs y sub k hk
    unfold windowSol mulVec dotProduct
    refine Finset.sum_eq_zero fun q _ => ?_
    change lM hA hN _ q * _ = 0
    rw [(isProperInv_lM hA hN).row_eq_zero, zero_mul]
    rintro ⟨c, -⟩
    exact hk (sub (mem_filter.2 ⟨mem_univ _, c⟩))
  have diff : windowSol hA hN o₂ m h₂ y₂ - windowSol hA hN o₁ m h₁ y₁ ∈ homog S P :=
    mem_homog.2 ⟨fun x hx => by
        rw [Pi.sub_apply, supp o₂ h₂ y₂ inputs₂ x hx, supp o₁ h₁ y₁ inputs₁ x hx, sub_zero],
      fun q hq => by
        rw [mulVec_sub, Pi.sub_apply, heat_windowSol hA hN h₂ y₂ q (tests₂ hq),
          heat_windowSol hA hN h₁ y₁ q (tests₁ hq), eq.1, sub_self]⟩
  obtain ⟨v, _, _, line⟩ := homog_line total weak
  obtain ⟨a, ha⟩ := line _ unit
  obtain ⟨d, hd⟩ := line _ diff
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have a0 : a ≠ 0 := by
    intro h
    have := congrFun ha 0
    simp [h, vec, u0] at this
  have e : windowSol hA hN o₂ m h₂ y₂ - windowSol hA hN o₁ m h₁ y₁
      = (d * a⁻¹) • vec m (uS hA) := by
    rw [hd, ha, smul_smul, inv_mul_cancel_right₀ a0]
  refine ⟨d * a⁻¹, fun k k1 => ?_⟩
  by_cases hk : k ≤ m + 1
  · have val : ∀ (o : ℕ) (ho : o + m < N) (y : Fin (N + 1)),
        backInput hA hN (o + (m + 1)) y k
          = windowSol hA hN o m ho y ⟨m + 1 - k, by omega⟩ := by
      intro o ho y
      have c : k ≤ o + (m + 1) ∧ o + (m + 1) - k < N + 1 := ⟨by omega, by omega⟩
      rw [backInput, dite_eq_left c]
      unfold windowSol
      congr 1
      exact Fin.ext (by change o + (m + 1) - k = o + (m + 1 - k); omega)
    have at_k := congrFun e ⟨m + 1 - k, by omega⟩
    rw [Pi.sub_apply, sub_eq_iff_eq_add'] at at_k
    rw [val o₁ h₁, val o₂ h₂, at_k, unitBack, ite_eq_left ⟨k1, hk⟩]
    rfl
  · have val : ∀ (o : ℕ) (y : Fin (N + 1)),
        backInput hA hN (o + (m + 1)) y k = backInput hA hN o y (k - (m + 1)) := by
      intro o y
      unfold backInput
      by_cases c : k - (m + 1) ≤ o ∧ o - (k - (m + 1)) < N + 1
      · have c' : k ≤ o + (m + 1) ∧ o + (m + 1) - k < N + 1 := ⟨by omega, by omega⟩
        rw [dite_eq_left c, dite_eq_left c']
        congr 1
        exact Fin.ext (by change o + (m + 1) - k = o - (k - (m + 1)); omega)
      · have c' : ¬(k ≤ o + (m + 1) ∧ o + (m + 1) - k < N + 1) := by omega
        rw [dite_eq_right c, dite_eq_right c']
    rw [val, val, unitBack, ite_eq_right (by omega), mul_zero, add_zero,
      back (k - (m + 1)) (by omega)]

/-- **The forward comparison of `lem:short-window-row` from the words**, conditional on the cuts
which end the touched wholes before `τ` and on the scalar equation.  The gaps start at `oᵢ + t`,
`t = m + 1`, after two windows with a common negative input. -/
theorem forward_of_words {o₁ o₂ m n p τ : ℕ} (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = o₁) (p₂ : y₂.val + p = o₂)
    (back : ∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A o₁ m ⊆ S) (inputs₂ : gapS A o₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A o₁ m) (tests₂ : P ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (g₁ : o₁ + (m + 1) + n < N) (g₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (w : Fin (n + 1)) (w0 : 0 < w.val) (τ0 : 0 < τ)
    (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (wτ : w.val < τ)
    (whole₁ : ∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (o₁ + (m + 1) + k.val))
    (whole₂ : ∃ k : Fin (n + 1), w ≤ k ∧ k.val < τ ∧ IsCut A (o₂ + (m + 1) + k.val))
    (scalar : ∑ l, ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).stopPostRow
          (uS hA) w 0 l
        - (gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).stopPostRow (uS hA) w 0 l)
          * postForce (uS hA) τ l.val = 0) :
    kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val
      = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val := by
  obtain ⟨κ, adj⟩ := exists_backInput_adjusted hA hN h₁ h₂ y₁ y₂ p₁ p₂ back total weak unit
    inputs₁ inputs₂ tests₁ tests₂
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨k₁, wk₁, kτ₁, c₁⟩ := whole₁
  obtain ⟨k₂, wk₂, kτ₂, c₂⟩ := whole₂
  have rows := short_window_rows_eq_of_stops
    (gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁)
    (gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁) τ0 (uS hA) u0 hu w wτ
    (gapMask_stopFrom_lt hA _ cut₁₀ cut₁₁ w k₁ wk₁ kτ₁ c₁)
    (gapMask_stopFrom_lt hA _ cut₂₀ cut₂₁ w k₂ wk₂ kτ₂ c₂) scalar
  refine entry_eq_of_adjusted hA hN (s₁ := o₁ + (m + 1)) (s₂ := o₂ + (m + 1)) (t := m + 1)
    (p := p + (m + 1)) (by omega) (by omega) cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ tn y₁ y₂ (by omega)
    (by omega) κ adj (by omega) (fun k hk => mem_filter.2 ⟨mem_univ _, inputs k hk⟩)
    (fun k hk => tests k (mem_filter.1 hk).2) w w0 rows

end SkewExistenceAyb.History
