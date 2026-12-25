/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.KillData

/-!
# The selected data do not depend on the direction

`subsec:phase-coordinates`, "They determine `P, Q, b`": on a common template there are one aligned
ratio `S` and one normalized opposed port series `Q`, both constants of every derivation which
kills the two port signals of the direct word.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction

/-- **The multiplier and the opposed port series of a common template.** -/
theorem exists_selected_data {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sA : span A = M * b + w) (sB : span B = M * b + w) (sD : span D = M) (sE : span E = M)
    (hco : cellSchur D = cellSchur E) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portA : ∀ j ≤ M, bit A pY.1 (j * b + pY.2) = bit D .Y j ∧
      bit A pX.1 (j * b + pX.2) = bit D .X j)
    (portB : ∀ j ≤ M, bit B pY.1 (j * b + pY.2) = bit E .Y j ∧
      bit B pX.1 (j * b + pX.2) = bit E .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → bit A l k = c ∧ bit B l k = c) :
    ∃ S Q : HField⟦X⟧,
      (∀ k ≤ M * b + w, uA hB k = coeff k (expand b hb S * mk (uA hA))) ∧
      constantCoeff Q = 1 ∧
      (∀ j < M, coeff j Q = coeff j (stream (isConnectedSkew_rotate hB) b
        (pX.1.swap, w - pX.2))) ∧
      ∀ d : IntDeriv HField,
        (∀ p : Label × ℕ, p = pY ∨ p = pX → ∀ j < M, d (signal hA p.1 (j * b + p.2)) = 0) →
        (∀ i, d (coeff i S) = 0) ∧ ∀ i, d (coeff i Q) = 0 := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  have pY2 : pY.2 < b := by omega
  have pX2 : pX.2 < b := by omega
  have bM : 1 * b ≤ M * b := Nat.mul_le_mul_right b M0
  have headA : ∀ (p : Label × ℕ), p = pY ∨ p = pX → signal hA p.1 p.2 ≠ 0 := by
    intro p hp
    refine signal_ne_zero_of_bit hA (by rcases hp with rfl | rfl <;> omega) ?_
    have h1 := (portA 0 (Nat.zero_le _)).1
    have h2 := (portA 0 (Nat.zero_le _)).2
    rw [zero_mul, zero_add, bit_zero] at h1 h2
    rcases hp with rfl | rfl
    exacts [h1, h2]
  obtain ⟨S, S0, rel, dS⟩ := ratio_killed hA hB hD hE hb hw sA sB sD sE hco hpY hpX hne portA
    portB off
  -- the opposed word
  have hB' := isConnectedSkew_rotate hB
  have hE' := isConnectedSkew_rotate hE
  have sB' : span (rotate B) = M * b + w := span_rotate.trans sB
  have sE' : span (rotate E) = M := span_rotate.trans sE
  have refl : ∀ j ≤ M, ∀ r ≤ w, M * b + w - (j * b + (w - r)) = (M - j) * b + r := by
    intro j hj r hr
    have : j * b ≤ M * b := Nat.mul_le_mul_right b hj
    rw [Nat.sub_mul]
    omega
  have port' : ∀ j ≤ M,
      bit (rotate B) pX.1.swap (j * b + (w - pX.2)) = bit (rotate E) .Y j ∧
      bit (rotate B) pY.1.swap (j * b + (w - pY.2)) = bit (rotate E) .X j := by
    intro j hj
    have jb : j * b ≤ M * b := Nat.mul_le_mul_right b hj
    have Y' : bit (rotate E) .Y j = 1 - bit E .X (M - j) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    have X' : bit (rotate E) .X j = 1 - bit E .Y (M - j) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    constructor
    · rw [bit_rotate hB (by omega), Label.swap_swap, sB, refl j hj _ hpX, Y',
        (portB _ (Nat.sub_le _ _)).2]
    · rw [bit_rotate hB (by omega), Label.swap_swap, sB, refl j hj _ hpY, X',
        (portB _ (Nat.sub_le _ _)).1]
  have off' : ∀ l' : Label, ∀ s < b, (l', s) ≠ (pX.1.swap, w - pX.2) →
      (l', s) ≠ (pY.1.swap, w - pY.2) → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = s → bit (rotate B) l' k = c := by
    intro l' s hs n1 n2
    set t := (w + b - s) % b with ht
    have tb : t < b := Nat.mod_lt _ (by omega)
    have inv : ∀ p : Label × ℕ, p.2 ≤ w → (l'.swap, t) = p → (l', s) = (p.1.swap, w - p.2) := by
      intro p hp e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2
      refine Prod.ext (by rw [← e1, Label.swap_swap]) ?_
      change s = w - p.2
      rcases le_or_gt s w with h | h
      · rw [ht, show w + b - s = (w - s) + b by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at e2
        omega
      · rw [ht, Nat.mod_eq_of_lt (by omega)] at e2
        omega
    obtain ⟨c, hc⟩ := off l'.swap t tb (fun e => n2 (inv pY hpY e))
      (fun e => n1 (inv pX hpX e))
    refine ⟨1 - c, fun k hk hks => ?_⟩
    have mod : (M * b + w - k) % b = t := by
      have e : k / b * b + s = k := hks ▸ Nat.div_add_mod' k b
      have qM : k / b ≤ M := by
        refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
        rw [Nat.succ_mul]
        omega
      have : k / b * b ≤ M * b := Nat.mul_le_mul_right b qM
      have lhs : (M * b + w - k + b) % b = (w + b - s + (M - k / b) * b) % b := by
        congr 1
        rw [Nat.sub_mul]
        omega
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at lhs
      exact lhs
    rw [bit_rotate hB (by omega), sB, (hc _ (Nat.sub_le _ _) mod).2]
  have ne' : (pX.1.swap, w - pX.2) ≠ (pY.1.swap, w - pY.2) := by
    intro e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    refine hne (Prod.ext ?_ (by omega))
    have := congrArg Label.swap e1
    rw [Label.swap_swap, Label.swap_swap] at this
    exact this.symm
  obtain ⟨Q, Qs, dQ⟩ := outer_killed hB' hE' hb hw sB' sE' (pY := (pX.1.swap, w - pX.2))
    (pX := (pY.1.swap, w - pY.2)) (Nat.sub_le _ _) (Nat.sub_le _ _) ne' port' off'
  have h2 : signal hB' pX.1.swap (w - pX.2) ≠ 0 := by
    refine signal_ne_zero_of_bit hB' (by omega) ?_
    have := (port' 0 (Nat.zero_le _)).1
    rwa [zero_mul, zero_add, bit_zero] at this
  have Q0 : constantCoeff Q = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Qs 0 M0, stream, coeff_mk, zero_mul, zero_add,
      div_self h2]
  refine ⟨S, Q, rel, Q0, Qs, fun d kill => ?_⟩
  -- the two port streams of `A` are constants
  have streams : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ j < M,
      d (coeff j (stream hA b p)) = 0 := by
    intro p hp j hj
    have z0 := kill p hp 0 M0
    rw [zero_mul, zero_add] at z0
    rw [stream, coeff_mk]
    exact deriv_div_zero _ (kill p hp j hj) z0
  refine ⟨fun i => dS d (fun j hj => streams pY (.inl rfl) j hj)
    (fun j hj => streams pX (.inr rfl) j hj) i, fun i => dQ d ?_ i⟩
  -- the ratio of the opposed streams is the normalized common heat
  set G₁ := phase b (mk (signal hA pY.1)) pY.2 with hG₁
  set G₂ := phase b (mk (signal hA pX.1)) pX.2 with hG₂
  set K := G₂ * G₁⁻¹ with hKdef
  have cG : ∀ (p : Label × ℕ), constantCoeff (phase b (mk (signal hA p.1)) p.2)
      = signal hA p.1 p.2 := fun p => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phase, zero_mul, zero_add, coeff_mk]
  have G10 : constantCoeff G₁ ≠ 0 := by
    rw [hG₁, cG]
    exact headA pY (.inl rfl)
  -- the port phases of `B` are `S` times those of `A`
  have fs : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ a < M,
      coeff a (phase b (mk (signal hB p.1)) p.2)
        = coeff a (S * phase b (mk (signal hA p.1)) p.2) := by
    intro p hp a ha
    have pb : p.2 < b := by rcases hp with rfl | rfl <;> assumption
    have le : a * b + p.2 ≤ span A := by
      have : (a + 1) * b ≤ M * b := Nat.mul_le_mul_right b ha
      rw [add_mul, one_mul] at this
      omega
    have h4 := four_static (f := b) hA hB co hb S (fun k hk => rel k (by omega)) p.2 pb a le
    obtain ⟨pl, pr⟩ := p
    cases pl
    exacts [h4.2.1, h4.1]
  have BK : (PowerSeries.X : HField⟦X⟧) ^ M ∣
      phase b (mk (signal hB pX.1)) pX.2 - K * phase b (mk (signal hB pY.1)) pY.2 := by
    have near : ∀ (p : Label × ℕ), p = pY ∨ p = pX → (PowerSeries.X : HField⟦X⟧) ^ M ∣
        phase b (mk (signal hB p.1)) p.2 - S * phase b (mk (signal hA p.1)) p.2 := by
      intro p hp
      rw [X_pow_dvd_iff]
      intro a ha
      rw [map_sub, sub_eq_zero]
      exact fs p hp a ha
    have e : K * G₁ = G₂ := by
      rw [hKdef, mul_assoc, PowerSeries.inv_mul_cancel _ G10, mul_one]
    have := dvd_sub (near pX (.inr rfl)) ((near pY (.inl rfl)).mul_left K)
    rwa [← hG₁, ← hG₂, show K * (phase b (mk (signal hB pY.1)) pY.2 - S * G₁)
        = K * phase b (mk (signal hB pY.1)) pY.2 - S * G₂ by rw [mul_sub, mul_left_comm, e],
      sub_sub_sub_cancel_right] at this
  set KB := phase b (mk (signal hB pX.1)) pX.2 * (phase b (mk (signal hB pY.1)) pY.2)⁻¹ with hKB
  have headB : signal hB pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hB (by omega) ?_
    have := (portB 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add, bit_zero] at this
    exact this
  have B10 : constantCoeff (phase b (mk (signal hB pY.1)) pY.2) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phase, zero_mul, zero_add, coeff_mk]
    exact headB
  have KKB : (PowerSeries.X : HField⟦X⟧) ^ M ∣ KB - K := by
    have := BK.mul_right (phase b (mk (signal hB pY.1)) pY.2)⁻¹
    rwa [sub_mul, mul_assoc K, PowerSeries.mul_inv_cancel _ B10, mul_one, ← hKB] at this
  -- the opposed series
  have opp := opposed_selected (f := b) hB (L := M) (v := w) (l₁ := pY.1) (l₂ := pX.1)
    (r₁ := pY.2) (r₂ := pX.2) sB hw hpY hpX hne (fun l' s hs n1 n2 => by
      obtain ⟨c, hc⟩ := off l' s hs n1 n2
      exact ⟨c, fun k hk e => (hc k (by omega) e).2⟩) (K := KB)
    (by rw [hKB, mul_assoc, PowerSeries.inv_mul_cancel _ B10, mul_one]) headB
  set H₁ := opposedSeries hB b w pY.1 pY.2 with hH₁
  set H₂ := opposedSeries hB b w pX.1 pX.2 with hH₂
  set ε : HField⟦X⟧ := labelSign pY.1 * labelSign pX.1 with hε
  have H12 : (PowerSeries.X : HField⟦X⟧) ^ M ∣ H₁ + ε * K * H₂ := by
    have h1 : (PowerSeries.X : HField⟦X⟧) ^ M ∣ ε * (K - KB) * H₂ :=
      ((dvd_sub_comm.1 KKB).mul_left ε).mul_right H₂
    have := dvd_add opp h1
    rwa [show H₁ + ε * KB * H₂ + ε * (K - KB) * H₂ = H₁ + ε * K * H₂ by ring] at this
  -- heads of the opposed streams
  have opos : ∀ (p : Label × ℕ) (q : Label × ℕ), p.2 ≤ w →
      bit (rotate B) p.1.swap (w - p.2) = 1 → signal hB' p.1.swap (w - p.2) ≠ 0 :=
    fun p _ _ h => signal_ne_zero_of_bit hB' (by omega) h
  have h2 : signal hB' pX.1.swap (w - pX.2) ≠ 0 := by
    refine opos pX pX hpX ?_
    have := (port' 0 (Nat.zero_le _)).1
    rwa [zero_mul, zero_add, bit_zero] at this
  have h1 : signal hB' pY.1.swap (w - pY.2) ≠ 0 := by
    refine opos pY pY hpY ?_
    have := (port' 0 (Nat.zero_le _)).2
    rwa [zero_mul, zero_add, bit_zero] at this
  have cH : ∀ (p : Label × ℕ) j, coeff j (opposedSeries hB b w p.1 p.2)
      = signal hB' p.1.swap (j * b + (w - p.2)) := fun p j => by
    rw [opposedSeries, coeff_phase, coeff_mk]
  set c₁ := signal hB' pY.1.swap (w - pY.2) with hc₁
  set c₂ := signal hB' pX.1.swap (w - pX.2) with hc₂
  have s1 : stream hB' b (pX.1.swap, w - pX.2) = PowerSeries.C c₂⁻¹ * H₂ :=
    PowerSeries.ext fun j => by
      rw [PowerSeries.coeff_C_mul, hH₂, cH, stream, coeff_mk, div_eq_inv_mul]
  have s2 : stream hB' b (pY.1.swap, w - pY.2) = PowerSeries.C c₁⁻¹ * H₁ :=
    PowerSeries.ext fun j => by
      rw [PowerSeries.coeff_C_mul, hH₁, cH, stream, coeff_mk, div_eq_inv_mul]
  have H20 : constantCoeff H₂ = c₂ := by
    rw [← coeff_zero_eq_constantCoeff_apply, hH₂, cH, zero_mul, zero_add]
  have H10 : constantCoeff H₁ = c₁ := by
    rw [← coeff_zero_eq_constantCoeff_apply, hH₁, cH, zero_mul, zero_add]
  have εC : ∃ e : HField, ε = PowerSeries.C e := by
    refine ⟨(if pY.1 = .Y then 1 else -1) * (if pX.1 = .Y then 1 else -1), ?_⟩
    rw [hε, map_mul]
    cases pY.1 <;> cases pX.1 <;> simp [labelSign]
  obtain ⟨e, he⟩ := εC
  have heads : c₁ + e * constantCoeff K * c₂ = 0 := by
    have := X_pow_dvd_iff.1 H12 0 M0
    rwa [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_mul, H10, H20, he,
      constantCoeff_C] at this
  have ratio : (PowerSeries.X : HField⟦X⟧) ^ M ∣
      stream hB' b (pY.1.swap, w - pY.2) * (stream hB' b (pX.1.swap, w - pX.2))⁻¹
        - PowerSeries.C (constantCoeff K)⁻¹ * K := by
    have K0 : constantCoeff K ≠ 0 := by
      intro c
      rw [c, mul_zero, zero_mul, add_zero] at heads
      exact h1 heads
    have s20 : constantCoeff (stream hB' b (pX.1.swap, w - pX.2)) ≠ 0 := by
      rw [s1, map_mul, constantCoeff_C, H20, inv_mul_cancel₀ h2]
      exact one_ne_zero
    have main : (PowerSeries.X : HField⟦X⟧) ^ M ∣ stream hB' b (pY.1.swap, w - pY.2)
        - PowerSeries.C (constantCoeff K)⁻¹ * K * stream hB' b (pX.1.swap, w - pX.2) := by
      have scal : c₁⁻¹ * -e = (constantCoeff K)⁻¹ * c₂⁻¹ := by
        have e1 : c₁ = -(e * constantCoeff K * c₂) := eq_neg_of_add_eq_zero_left heads
        have e0 : e ≠ 0 := by
          intro c
          rw [c, zero_mul, zero_mul, neg_zero] at e1
          exact h1 e1
        rw [e1]
        field_simp
      have eq : stream hB' b (pY.1.swap, w - pY.2)
          - PowerSeries.C (constantCoeff K)⁻¹ * K * stream hB' b (pX.1.swap, w - pX.2)
          = PowerSeries.C c₁⁻¹ * (H₁ + ε * K * H₂) := by
        have : PowerSeries.C c₁⁻¹ * PowerSeries.C (-e)
            = PowerSeries.C (constantCoeff K)⁻¹ * PowerSeries.C c₂⁻¹ := by
          rw [← map_mul, ← map_mul, scal]
        rw [map_neg] at this
        rw [s1, s2, he]
        linear_combination (K * H₂) * this
      rw [eq]
      exact H12.mul_left _
    have := main.mul_right (stream hB' b (pX.1.swap, w - pX.2))⁻¹
    rwa [sub_mul, mul_assoc (PowerSeries.C (constantCoeff K)⁻¹ * K),
      PowerSeries.mul_inv_cancel _ s20, mul_one] at this
  -- `K` is a constant of the static directions
  have Gk : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ j < M,
      d (coeff j (phase b (mk (signal hA p.1)) p.2)) = 0 := by
    intro p hp j hj
    rw [coeff_phase, coeff_mk]
    exact kill p hp j hj
  have Kk : ∀ j < M, d (coeff j K) = 0 := by
    have inv : ∀ j < M, d (coeff j G₁⁻¹) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have e1 := congrArg (fun g => d (coeff j g)) (PowerSeries.mul_inv_cancel _ G10)
        beta_reduce at e1
        have z : d (coeff j (1 : HField⟦X⟧)) = 0 := by
          rw [coeff_one]
          split_ifs <;> simp
        rw [z, coeff_mul, map_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ'] at e1
        have rest : ∑ i ∈ range j, d (coeff (i + 1) G₁ * coeff (j - (i + 1)) G₁⁻¹) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          refine deriv_mul_zero _ ?_ (ih _ (by omega) (by omega))
          exact Gk pY (.inl rfl) _ (by omega)
        have g0 : d (coeff 0 G₁) = 0 := Gk pY (.inl rfl) 0 M0
        rw [rest, zero_add, Nat.sub_zero, deriv_mul, g0, mul_zero, add_zero, mul_eq_zero] at e1
        exact e1.resolve_left (by rwa [coeff_zero_eq_constantCoeff_apply])
    intro j hj
    rw [hKdef, coeff_mul, map_sum]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine deriv_mul_zero _ ?_ (inv _ (by omega))
    exact Gk pX (.inr rfl) _ (by omega)
  intro j hj
  have := X_pow_dvd_iff.1 ratio j hj
  rw [map_sub, sub_eq_zero] at this
  have K0 : d (constantCoeff K) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Kk 0 M0
  rw [this, PowerSeries.coeff_C_mul]
  exact deriv_mul_zero _ (deriv_inv_zero _ K0) (Kk j hj)

end SkewExistenceAyb.PhaseCoords.SortForm
