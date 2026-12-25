/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.FullPeriod
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# The stable period and the two caps

Formalizes the calculations on the lists in `shields-2026-skew-existence-ayb.tex`,
`subsec:physical-growth`: the growth of the period from `d` to a stable step `g ∣ E` at which every
`y^v`, `0 < v < g`, has period `g`, and, when `q = p` and `g < p`, the vanishing of the cap entries
of costs below `g`.

The passage between the lists and the physical entries (the substitution is trivial below `E`, and
`eq:cap-row` turns the vanishing caps into the agreement of the two forward caps) concerns the
matrices and is not formalized here.

**Differs from the paper's route.**  The cap costs are confined at each step by the constant
frequency argument of `lem:product` (`mul_diff_eq_zero`) on a progression of grades, in place of a
projection on a single Fourier mode.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

/-- The costs satisfying the convolution equation below `g` are multiples of the least period of
`F_0`: sum the equation at the first other cost over a class other than `0`. -/
theorem first_step {d H : ℤ} {F : ℕ → ℤ → K} (hd : 0 < d) (hH0 : 0 ≤ H) (hHd : H < d)
    (hF0 : ∀ s : ℤ, Periodic (F 0) s ↔ d ∣ s) :
    ∀ g : ℤ, 0 < g → d ∣ g → ∀ α : ℕ → K,
      (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) →
      (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
        ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
      ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a ≠ 0 → d ∣ (a : ℤ) := by
  intro g hg hdg α hper heq a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha0 hag hα
    by_contra hda
    have hF0d : Periodic (F 0) d := (hF0 d).2 dvd_rfl
    have hF0m : ∀ t k : ℤ, F 0 (t + d * k) = F 0 t := fun t k => by
      have := hF0d.int_mul k t
      simp only [Int.cast_id] at this
      rwa [mul_comm]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * d = g := by
      obtain ⟨c, hc⟩ := hdg
      have : 0 ≤ c := by
        by_contra h
        have : d * c ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd.le
        omega
      exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
    have : NeZero n := ⟨fun h => by
      rw [h, Nat.cast_zero, zero_mul] at hn
      omega⟩
    -- a class other than `0` on which `F_0` changes under the shift `a`
    obtain ⟨κ, hκ0, hκd, hκ⟩ : ∃ κ : ℤ, 0 < κ ∧ κ < d ∧ F 0 (κ + a) ≠ F 0 κ := by
      by_contra hcon
      have hoff : ∀ κ : ℤ, 0 < κ → κ < d → F 0 (κ + a) = F 0 κ := fun κ h1 h2 =>
        by_contra fun h => hcon ⟨κ, h1, h2, h⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d := ⟨d.toNat, by omega⟩
      have : NeZero m := ⟨by omega⟩
      have h1 := Meas.sum_cycle (E := 1) (g := d) (c := a) (n := m) (by rw [hm, mul_one])
        (one_dvd _) (F 0) (fun t t' _ ⟨k, hk⟩ => by
          rw [show t' = t + d * k by linear_combination hk]
          exact hF0m t k)
      simp only [one_mul] at h1
      rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne m)))
        (fun i hi h0 => by
          rw [mem_range] at hi
          rw [hoff i (by omega) (by omega), sub_self]), Nat.cast_zero, zero_add,
        sub_eq_zero] at h1
      refine hda ((hF0 a).1 fun t => ?_)
      have h2 : F 0 (t % d + a) = F 0 (t % d) := by
        rcases eq_or_lt_of_le (Int.emod_nonneg t hd.ne') with h | h
        · rw [← h, zero_add]
          exact h1.symm
        · exact hoff _ h (Int.emod_lt_of_pos _ hd)
      have e : t = t % d + d * (t / d) := by rw [Int.emod_add_mul_ediv]
      rw [e, add_right_comm, hF0m, hF0m, h2]
    -- the equation at the total `a`, summed over the class
    have h : ∑ i ∈ range n, ∑ w ∈ Ico 1 (a + 1),
        α w * (F (a - w) (d * i + κ) - F (a - w) (d * i + κ + w)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      have h1 : d * ((i : ℤ) + 1) ≤ d * n := mul_le_mul_of_nonneg_left (by omega) hd.le
      rw [mul_comm d (n : ℤ), hn, mul_add, mul_one] at h1
      have h2 : 0 ≤ d * (i : ℤ) := mul_nonneg hd.le (Int.natCast_nonneg _)
      exact heq a ha0 hag _ (by omega) (by omega)
    rw [sum_comm, sum_Ico_succ_top (by omega : 1 ≤ a), Nat.sub_self] at h
    have hearly : ∑ w ∈ Ico 1 a, ∑ i ∈ range n,
        α w * (F (a - w) (d * i + κ) - F (a - w) (d * i + κ + w)) = 0 := by
      refine sum_eq_zero fun w hw => ?_
      rw [mem_Ico] at hw
      by_cases hαw : α w = 0
      · exact sum_eq_zero fun _ _ => by rw [hαw, zero_mul]
      have hdw := ih w hw.2 (by omega) (by omega) hαw
      rw [← mul_sum]
      refine mul_eq_zero_of_right _ ?_
      have := Meas.sum_cycle (E := d) (g := g) (c := w) (n := n) hn hdw
        (fun t => F (a - w) (t + κ)) (fun t t' ht ⟨k, hk⟩ => by
          have hCs : ∀ k : ℤ, (((a - w : ℕ)) : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t + κ + k * g := by
            refine fun k => Or.inr (Or.inr fun c => ?_)
            have h1 : d ∣ t + κ + k * g := hdg.trans c
            have h2 := (h1.sub (hdg.mul_left k)).sub ht
            rw [add_sub_cancel_right, add_sub_cancel_left] at h2
            have := Int.le_of_dvd hκ0 h2
            omega
          have h1 : Periodic (fun k : ℤ => F (a - w) (t + κ + k * g)) 1 := fun k => by
            change F (a - w) (t + κ + (k + 1) * g) = F (a - w) (t + κ + k * g)
            rw [show t + κ + (k + 1) * g = t + κ + k * g + g by ring]
            exact hper (a - w) (by omega) _ (hCs k)
          have h2 := h1.int_mul k 0
          simp only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] at h2
          rwa [show t' + κ = t + κ + k * g by linear_combination hk])
      simpa only [add_right_comm _ (w : ℤ) κ] using this
    rw [hearly, zero_add] at h
    have hlast : ∀ i ∈ range n, α a * (F 0 (d * (i : ℤ) + κ) - F 0 (d * i + κ + a))
        = α a * (F 0 κ - F 0 (κ + a)) := fun i _ => by
      rw [add_comm (d * (i : ℤ)) κ, hF0m, add_right_comm, hF0m]
    rw [sum_congr rfl hlast, sum_const, card_range, nsmul_eq_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact NeZero.ne n (Nat.cast_eq_zero.1 h)
    · exact (mul_eq_zero.1 h).elim hα (fun h => hκ (sub_eq_zero.1 h).symm)

/-- The actual least-positive-shift chain of the stable-period construction.  At the exceptional
positive grade only classes off the current step are tested. -/
inductive StablePeriodChain (F : ℕ → ℤ → K) (H d : ℤ) : ℤ → Prop
  | base : StablePeriodChain F H d d
  | step {D E : ℤ} (prev : StablePeriodChain F H d D) (E0 : 0 < E) (DE : D ∣ E)
      (keeps : ∀ v : ℕ, 0 < v → (v : ℤ) < D → ∀ t,
        ((v : ℤ) = H → ¬D ∣ t) → F v (t + E) = F v t)
      (least : ∀ s : ℤ, D ∣ s →
        (∀ v : ℕ, 0 < v → (v : ℤ) < D → ∀ t,
          ((v : ℤ) = H → ¬D ∣ t) → F v (t + s) = F v t) → E ∣ s) :
      StablePeriodChain F H d E

/-- **The stable period.**  Let `F_v` be lists with `F_0` of least period `d`, all of period `E`
off the exceptional class at `v = H`.  Then there is `g` with `d ∣ g ∣ E` such that each `F_v`,
`v < g`, has period `g` (off `g ℤ` when `v = H ≠ 0`), and such that any coefficients `α` satisfying
the convolution equation below `g` vanish at the positive costs below `g`. -/
theorem stable_period_with_chain {d E H : ℤ} {F : ℕ → ℤ → K} (hd : 0 < d) (hE : 0 < E)
    (hH0 : 0 ≤ H) (hHd : H < d)
    (hF0 : ∀ s : ℤ, Periodic (F 0) s ↔ d ∣ s)
    (hFE : ∀ v : ℕ, (v : ℤ) < E → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬E ∣ t) → F v (t + E) = F v t) :
    ∃ g : ℤ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧
      (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) ∧
      (∀ α : ℕ → K, (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
          ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
        ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a = 0) ∧ StablePeriodChain F H d g := by
  -- the periods of the lists below the grade `δ`, among the multiples of `δ`
  have hEd : d ∣ E := by
    refine (hF0 E).1 fun t => ?_
    exact hFE 0 (by simpa using hE) t (by
      by_cases h : H = 0
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by simpa using Ne.symm h))
  have main : ∀ n : ℕ, ∀ δ : ℤ, (E - δ).toNat = n → 0 < δ → δ ∣ E → d ∣ δ →
      StablePeriodChain F H d δ →
      (∀ g : ℤ, 0 < g → δ ∣ g → ∀ α : ℕ → K,
        (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) →
        (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
          ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
        ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a ≠ 0 → δ ∣ (a : ℤ)) →
      ∃ g : ℤ, 0 < g ∧ g ∣ E ∧
        (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) ∧
        (∀ α : ℕ → K, (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
            ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
          ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a = 0) ∧ StablePeriodChain F H d g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro δ hn hδ0 hδE hdδ chain J
      set C : ℕ → ℤ → Prop := fun v t => (v : ℤ) ≠ H ∨ H = 0 ∨ ¬δ ∣ t with hC
      have hstab : ∀ v t s, δ ∣ s → C v t → C v (t + s) := fun v t s hs h => by
        refine h.imp_right (Or.imp_right fun h c => h ?_)
        have := c.sub hs
        rwa [add_sub_cancel_right] at this
      let S : AddSubgroup ℤ :=
        { carrier := {s | δ ∣ s ∧ ∀ v : ℕ, (v : ℤ) < δ → ∀ t, C v t → F v (t + s) = F v t}
          zero_mem' := ⟨dvd_zero δ, fun v _ t _ => by rw [add_zero]⟩
          add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun v hv t ht => by
            rw [← add_assoc, hb.2 v hv _ (hstab v t a ha.1 ht), ha.2 v hv t ht]⟩
          neg_mem' := fun {a} ha => ⟨ha.1.neg_right, fun v hv t ht => by
            have := ha.2 v hv (t + -a) (hstab v t _ ha.1.neg_right ht)
            rwa [neg_add_cancel_right, eq_comm] at this⟩ }
      have hδle : δ ≤ E := Int.le_of_dvd hE hδE
      have hES : E ∈ S := ⟨hδE, fun v hv t ht => hFE v (by omega) t
        (ht.imp_right (Or.imp_right fun h c => h (hδE.trans c)))⟩
      obtain ⟨g0, hg0⟩ := Int.subgroup_cyclic S
      rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg0
      set δ' : ℤ := (g0.natAbs : ℤ) with hδ'
      have hmem : ∀ s, s ∈ S ↔ δ' ∣ s := fun s => by rw [hg0, Int.mem_zmultiples_iff]
      have hδ'S : δ' ∈ S := (hmem _).2 dvd_rfl
      have hδ'E : δ' ∣ E := (hmem _).1 hES
      have hδ'0 : 0 < δ' := by
        refine lt_of_le_of_ne (Int.natCast_nonneg _) fun c => ?_
        rw [← c, zero_dvd_iff] at hδ'E
        omega
      have hδδ' : δ ∣ δ' := hδ'S.1
      have hδ'le : δ' ≤ E := Int.le_of_dvd hE hδ'E
      -- the costs are multiples of `δ'` at any later step
      have J' : ∀ g : ℤ, 0 < g → δ' ∣ g → ∀ α : ℕ → K,
          (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) →
          (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
            ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
          ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a ≠ 0 → δ' ∣ (a : ℤ) := by
        intro g hg hδ'g α hper heq a ha0 hag haα
        have hδg : δ ∣ g := hδδ'.trans hδ'g
        have hgrid := J g hg hδg α hper heq
        refine (hmem _).1 ⟨hgrid a ha0 hag haα, fun v hv t ht => ?_⟩
        have hδa := hgrid a ha0 hag haα
        obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = δ := ⟨δ.toNat, by omega⟩
        have he0 : 0 < e := by omega
        obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) * δ = g := by
          obtain ⟨c, hc⟩ := hδg
          have : 0 ≤ c := by
            by_contra h
            have : δ * c ≤ δ * (-1) := mul_le_mul_of_nonneg_left (by omega) hδ0.le
            omega
          exact ⟨c.toNat, by rw [Int.toNat_of_nonneg this, mul_comm, hc]⟩
        have : NeZero n' := ⟨fun h => by
          rw [h, Nat.cast_zero, zero_mul] at hn'
          omega⟩
        -- the class of `t`
        set c : ℤ := t % δ with hc
        have hc0 : 0 ≤ c := Int.emod_nonneg _ hδ0.ne'
        have hcδ : c < δ := Int.emod_lt_of_pos _ hδ0
        have htc : δ ∣ t - c := by
          rw [hc, Int.emod_def, sub_sub_cancel]
          exact dvd_mul_right _ _
        have hCc : C v c := ht.imp_right (Or.imp_right fun h c' => h (by
          have := c'.add htc
          rwa [add_sub_cancel] at this))
        -- the lists are periodic on the class
        have hperg : ∀ w : ℕ, (w : ℤ) < g → δ ∣ (w : ℤ) - v → ∀ s s', δ ∣ s - c → g ∣ s' - s →
            F w s' = F w s := by
          intro w hw hwv s s' hs ⟨k, hk⟩
          have hCs : ∀ k : ℤ, (w : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ s + k * g := by
            intro k
            by_cases h1 : (w : ℤ) = H
            swap
            · exact Or.inl h1
            rcases hCc with h2 | h2 | h2
            · have := Int.le_of_dvd hδ0 hdδ
              exact absurd (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := δ) (x := (v : ℤ) - H)
                (h1 ▸ dvd_sub_comm.1 hwv) (abs_lt.2 ⟨by omega, by omega⟩))) h2
            · exact Or.inr (Or.inl h2)
            refine Or.inr (Or.inr fun c' => h2 ?_)
            have h3 : δ ∣ s + k * g := hδg.trans c'
            have := (h3.sub (hδg.mul_left k)).sub hs
            rwa [add_sub_cancel_right, sub_sub_cancel] at this
          have h1 : Periodic (fun k : ℤ => F w (s + k * g)) 1 := fun k => by
            change F w (s + (k + 1) * g) = F w (s + k * g)
            rw [show s + (k + 1) * g = s + k * g + g by ring]
            exact hper w hw _ (hCs k)
          have h2 := h1.int_mul k 0
          simp only [Int.cast_id, mul_one, zero_add, zero_mul, add_zero] at h2
          rwa [show s' = s + k * g by linear_combination hk]
        have hav : (a : ℤ) + v < g := by
          have : δ ≤ g - a := Int.le_of_dvd (by omega) (hδg.sub hδa)
          omega
        set pos : ZMod n' → ℤ := fun z => c + δ * z.val with hpos
        have hpos' : ∀ (z : ZMod n') (k : ℕ), g ∣ pos (z + k) - (pos z + δ * k) := by
          intro z k
          have h1 : (n' : ℤ) ∣ (z.val : ℤ) + k - ((z + (k : ZMod n')).val : ℤ) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have h2 := mul_dvd_mul_left δ h1
          rw [mul_comm δ (n' : ℤ), hn'] at h2
          have h3 := h2.neg_right
          simp only [hpos]
          convert h3 using 1
          ring
        have hcls : ∀ (z : ZMod n') (k : ℤ), δ ∣ pos z + δ * k - c := fun z k => by
          simp only [hpos]
          rw [show c + δ * (z.val : ℤ) + δ * k - c = δ * (z.val + k) by ring]
          exact dvd_mul_right _ _
        have hzero : ∀ b : ℕ, 0 < b → (b : ℤ) < g → ¬δ ∣ (b : ℤ) → α b = 0 := fun b h1 h2 h3 =>
          by_contra fun h => h3 (hgrid b h1 h2 h)
        -- the equations on the progression of grades `v + δ ℕ`
        set m := a / e with hm
        have hea : e * m = a := by
          refine Nat.mul_div_cancel' ?_
          rw [← Int.natCast_dvd_natCast, he]
          exact hδa
        set cf : ℕ → K := fun k => α (e * k) with hcf
        set L : ℕ → ZMod n' → K := fun l z => F (v + e * l) (pos z) with hL
        have hsum : ∀ T ≤ m, ∃ β, ∀ z, ∑ pr ∈ HasAntidiagonal.antidiagonal T,
            cf pr.1 * (L pr.2 (z + (pr.1 : ZMod n')) - L pr.2 z) = β := by
          intro T hT
          refine ⟨0, fun z => ?_⟩
          set r := v + e * T with hr
          have heT : e * T ≤ a := hea ▸ Nat.mul_le_mul_left _ hT
          have hrg : (r : ℤ) < g := by
            have : (r : ℤ) ≤ v + a := by exact_mod_cast Nat.add_le_add_left heT v
            omega
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k l => cf k * (L l (z + (k : ZMod n')) - L l z))]
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · have : T = 0 := by
              rcases Nat.eq_zero_or_pos T with h | h
              · exact h
              have := Nat.mul_pos he0 h
              omega
            subst this
            simp
          obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j : ℤ, 1 ≤ j ∧ j ≤ g ∧ g ∣ j - pos z := by
            refine ⟨(pos z - 1) % g + 1, ?_, ?_, ?_⟩
            · have := Int.emod_nonneg (pos z - 1) hg.ne'
              omega
            · have := Int.emod_lt_of_pos (pos z - 1) hg
              omega
            · rw [Int.emod_def]
              exact ⟨-((pos z - 1) / g), by ring⟩
          have h := heq r hr0 hrg j hj1 hj2
          have h1 : ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w))
              = ∑ w ∈ range (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) := by
            rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos r), Nat.cast_zero, add_zero,
              sub_self, mul_zero, zero_add]
          have h2 : ∑ w ∈ range (r + 1), α w * (F (r - w) j - F (r - w) (j + w))
              = ∑ k ∈ range (T + 1), α (e * k) * (F (r - e * k) j
                - F (r - e * k) (j + (e * k : ℕ))) := by
            rw [← sum_image (f := fun w : ℕ => α w * (F (r - w) j - F (r - w) (j + w)))
              (g := fun k => e * k) (s := range (T + 1))
              fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left he0 h]
            symm
            refine sum_subset (fun w hw => ?_) fun w hw hw' => ?_
            · obtain ⟨k, hk, rfl⟩ := mem_image.1 hw
              rw [mem_range] at hk ⊢
              have : e * k ≤ e * T := Nat.mul_le_mul_left _ (by omega)
              omega
            rw [mem_range] at hw
            rcases Nat.eq_zero_or_pos w with rfl | hw0
            · rw [Nat.cast_zero, add_zero, sub_self, mul_zero]
            refine mul_eq_zero_of_left (hzero w hw0 (by omega) fun c' => ?_) _
            rw [← he, Int.natCast_dvd_natCast] at c'
            obtain ⟨k, rfl⟩ := c'
            refine hw' (mem_image.2 ⟨k, mem_range.2 ?_, rfl⟩)
            by_contra hk
            have : e * (T + 1) ≤ e * k := Nat.mul_le_mul_left _ (by omega)
            have : v < e := by omega
            rw [Nat.mul_add] at *
            omega
          rw [← h1.trans h2 |>.symm.trans h |> fun h3 => neg_eq_zero.2 h3, ← sum_neg_distrib]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          have hkT : e * k ≤ e * T := Nat.mul_le_mul_left _ (by omega)
          have e1 : r - e * k = v + e * (T - k) := by
            rw [Nat.mul_sub]
            omega
          have hw : (((v + e * (T - k) : ℕ)) : ℤ) < g := by
            rw [← e1]
            omega
          have hwv : δ ∣ (((v + e * (T - k) : ℕ)) : ℤ) - v := by
            push_cast
            rw [add_sub_cancel_left, he]
            exact dvd_mul_right _ _
          have c1 : F (v + e * (T - k)) j = F (v + e * (T - k)) (pos z) :=
            hperg _ hw hwv _ _ (by simpa using hcls z 0) hj3
          have c2 : F (v + e * (T - k)) (j + (e * k : ℕ))
              = F (v + e * (T - k)) (pos (z + (k : ZMod n'))) := by
            have e2 : (((e * k : ℕ)) : ℤ) = δ * k := by rw [Nat.cast_mul, he]
            refine hperg _ hw hwv _ _ (by
              have := (hpos' z k).trans (dvd_refl _)
              have h4 := (hδg.trans this).add (hcls z k)
              rwa [show pos (z + (k : ZMod n')) - (pos z + δ * k) + (pos z + δ * k - c)
                = pos (z + (k : ZMod n')) - c by ring] at h4) ?_
            have h4 := hj3.sub (hpos' z k)
            rwa [e2, show j + δ * (k : ℤ) - pos (z + (k : ZMod n'))
              = j - pos z - (pos (z + (k : ZMod n')) - (pos z + δ * k)) by ring]
          simp only [hcf, hL]
          rw [e1, c1, c2]
          ring
        -- the constant frequency
        have key := mul_diff_eq_zero cf (fun k => (k : ZMod n')) L m hsum (a := m) (b := 0)
          le_rfl
        have hcfm : cf m ≠ 0 := by
          simp only [hcf]
          rwa [hea]
        obtain ⟨z, hz⟩ : ∃ z : ZMod n', g ∣ t - pos z := by
          obtain ⟨k, hk⟩ := htc
          refine ⟨(k : ZMod n'), ?_⟩
          have h1 : (n' : ℤ) ∣ k - ((k : ZMod n').val : ℤ) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
          have h2 := mul_dvd_mul_left δ h1
          rw [mul_comm δ (n' : ℤ), hn'] at h2
          simp only [hpos]
          convert h2 using 1
          linear_combination hk
        have h1 := (mul_eq_zero.1 (key z)).resolve_left hcfm
        simp only [hL, mul_zero, add_zero, sub_eq_zero] at h1
        have hv' : (v : ℤ) < g := by omega
        have hvv : δ ∣ (v : ℤ) - v := by
          rw [sub_self]
          exact dvd_zero δ
        have c3 : F v t = F v (pos z) :=
          hperg v hv' hvv _ _ (by simpa using hcls z 0) hz
        have c4 : F v (t + a) = F v (pos (z + (m : ZMod n'))) := by
          have e2 : (a : ℤ) = δ * m := by rw [← he, ← hea, Nat.cast_mul]
          refine hperg v hv' hvv _ _ (by
            have h4 := (hδg.trans (hpos' z m)).add (hcls z m)
            rwa [show pos (z + (m : ZMod n')) - (pos z + δ * m) + (pos z + δ * m - c)
              = pos (z + (m : ZMod n')) - c by ring] at h4) ?_
          have h4 := hz.sub (hpos' z m)
          rwa [e2, show t + δ * (m : ℤ) - pos (z + (m : ZMod n'))
            = t - pos z - (pos (z + (m : ZMod n')) - (pos z + δ * m)) by ring]
        rw [c3, c4, h1]
      rcases eq_or_lt_of_le (Int.le_of_dvd hδ'0 hδδ') with h | h
      · -- the step is stable
        have hper : ∀ v : ℕ, (v : ℤ) < δ → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬δ ∣ t) →
            F v (t + δ) = F v t := fun v hv t ht => by
          have := hδ'S.2 v hv t ht
          rwa [← h] at this
        refine ⟨δ, hδ0, hδE, hper, ?_, chain⟩
        intro α heq a ha0 haδ
        by_contra hα
        have h1 := J δ hδ0 dvd_rfl α hper heq a ha0 haδ hα
        have := Int.le_of_dvd (by omega) h1
        omega
      · have next : StablePeriodChain F H d δ' := by
          refine StablePeriodChain.step chain hδ'0 hδδ' ?_ ?_
          · intro v v0 vd t off
            apply hδ'S.2 v vd t
            by_cases eq : (v : ℤ) = H
            · exact Or.inr (Or.inr (off eq))
            · exact Or.inl eq
          · intro s hs keeps
            apply (hmem s).1
            refine ⟨hs, ?_⟩
            intro v vd t guard
            rcases Nat.eq_zero_or_pos v with rfl | v0
            · exact (hF0 s).2 (hdδ.trans hs) t
            · apply keeps v v0 vd t
              intro eq
              rcases guard with ne | hzero | off
              · exact (ne eq).elim
              · have : v = 0 := by omega
                omega
              · exact off
        exact ih (E - δ').toNat (by omega) δ' rfl hδ'0 hδ'E (hdδ.trans hδδ') next J'
  obtain ⟨g, hg0, hgE, hper, hα, chain⟩ := main (E - d).toNat d rfl hd hEd dvd_rfl
    StablePeriodChain.base (first_step hd hH0 hHd hF0)
  refine ⟨g, hg0, ?_, hgE, hper, hα, chain⟩
  refine (hF0 g).1 fun t => hper 0 (by simpa using hg0) t ?_
  by_cases h : H = 0
  · exact Or.inr (Or.inl h)
  · exact Or.inl (by simpa using Ne.symm h)

/-- The stable period, projected from its actual least-shift chain. -/
theorem stable_period {d E H : ℤ} {F : ℕ → ℤ → K} (hd : 0 < d) (hE : 0 < E)
    (hH0 : 0 ≤ H) (hHd : H < d)
    (hF0 : ∀ s : ℤ, Periodic (F 0) s ↔ d ∣ s)
    (hFE : ∀ v : ℕ, (v : ℤ) < E → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬E ∣ t) → F v (t + E) = F v t) :
    ∃ g : ℤ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧
      (∀ v : ℕ, (v : ℤ) < g → ∀ t, ((v : ℤ) ≠ H ∨ H = 0 ∨ ¬g ∣ t) → F v (t + g) = F v t) ∧
      ∀ α : ℕ → K, (∀ r : ℕ, 0 < r → (r : ℤ) < g → ∀ j : ℤ, 1 ≤ j → j ≤ g →
          ∑ w ∈ Ico 1 (r + 1), α w * (F (r - w) j - F (r - w) (j + w)) = 0) →
        ∀ a : ℕ, 0 < a → (a : ℤ) < g → α a = 0 := by
  obtain ⟨g, g0, dg, gE, per, alpha, _⟩ := stable_period_with_chain hd hE hH0 hHd hF0 hFE
  exact ⟨g, g0, dg, gE, per, alpha⟩

end SkewExistenceAyb.FullDiagonal
