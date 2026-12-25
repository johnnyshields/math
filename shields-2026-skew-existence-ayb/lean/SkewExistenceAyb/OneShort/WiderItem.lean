/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalDrive

/-!
# The second power from a wider item

`shields-2026-skew-existence-ayb.tex`, `subsec:natural-heads` with `subsec:no-drop`.  Let
`N = m + H`, `H < Q`, and let `[x, x + l]`, `l = H + K > H`, be an item of both words which covers
`[a, a + H]` at an interior active `a`.  Then the interior word of the item has input
`θ ^ x U_F` through `c < Q`, where `Q ∣ x` and `x ≥ 2 Q`.  With the union of the head at `Q`,
whose input is `θ ^ Q U_F`, this gives `θ ^ Q = 1` through `c`.

* `ratio_of_interior`: an interior active position gives the rows, with no hypothesis on the
  width of its covering item.
* `naturalDrive`: `Layers.NaturalDriveStatement`, and so `noDropRows`.

**Differs from the paper's route.**  No width alternative is used.  An item of width
`l ≤ Q + H` covering an active `a` has `a` at an end, its two end entries are opposite, so
`K = Q`, and the column of the opening reads `ν = θ ^ x`.  A wider item has `Q ∣ K`, its rows
`Q + r`, `r ≤ c`, are those of the head at `Q`, and the column of `x + Q` reads `ν = θ ^ x`.
The intrinsic lag, the alignment of the two ends and `l ≥ 3 Q + H` are not needed.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewExistenceAyb.Classification SkewGluing SkewRestorationClock
  SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff X)

variable {F B D D' : Diagram} {N m Q H c x l K : ℕ} {h : Coequal F B N}
  {Ψ θ : PowerSeries HField}

/-- The coefficient at `K > 0` of a product of two unit series changes, between two pairs agreeing
below `K`, by the sum of the two changes. -/
private theorem coeff_mul_top {f g f' g' : PowerSeries HField} (_K0 : 0 < K)
    (f0 : coeff 0 f' = 1) (g0 : coeff 0 g = 1) (hf : ∀ k < K, coeff k f = coeff k f')
    (hg : ∀ k < K, coeff k g = coeff k g') :
    coeff K (f * g) - coeff K (f' * g') = (coeff K f - coeff K f') + (coeff K g - coeff K g') := by
  have split : f * g - f' * g' = (f - f') * g + f' * (g - g') := by ring
  have one : coeff K ((f - f') * g) = coeff K f - coeff K f' := by
    rw [PowerSeries.coeff_mul, sum_eq_single (K, 0)]
    · rw [g0, mul_one, map_sub]
    · intro p hp ne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.1 ≠ K := fun d => ne (Prod.ext d (by simp only; omega))
      rw [map_sub, hf p.1 (by omega), sub_self, zero_mul]
    · exact fun d => absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) d
  have two : coeff K (f' * (g - g')) = coeff K g - coeff K g' := by
    rw [PowerSeries.coeff_mul, sum_eq_single (0, K)]
    · rw [f0, one_mul, map_sub]
    · intro p hp ne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have : p.2 ≠ K := fun d => ne (Prod.ext (by simp only; omega) d)
      rw [map_sub (coeff p.2), hg p.2 (by omega), sub_self, mul_zero]
    · exact fun d => absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) d
  rw [← map_sub, split, map_add, one, two]

/-- The interior inputs of a matched item agree wherever the ambient inputs and the row borders
do. -/
private theorem interior_agree (M : Matched (D := D) (D' := D') h x l) {k : ℕ}
    (amb : ∀ i < k, uA h.left i = uA h.right i)
    (nu : ∀ i < k, coeff i (M.left.nu h.left) = coeff i (M.right.nu h.right)) :
    ∀ i < k, uA M.coequal.left i = uA M.coequal.right i := by
  have split : ∀ {A E : Diagram} (hE : ItemOf A x l E) (hA : IsConnectedSkew A),
      uS hE.connected = uS hA * hE.nu hA := by
    intro A E hE hA
    rw [ItemOf.nu, mul_left_comm, uS_mul_inv, mul_one]
  have e : Agree (k - 1) (uS M.left.connected) (uS M.right.connected) := by
    intro j hj
    rw [split M.left h.left, split M.right h.right]
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · have j0 : j = 0 := by omega
      subst j0
      rw [← split M.left h.left, ← split M.right h.right, uS, uS, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, uA_zero, uA_zero]
    have a : Agree (k - 1) (uS h.left) (uS h.right) := fun i hi => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, amb i (by omega)]
    exact a.mul (fun i hi => nu i (by omega)) j hj
  intro i hi
  have := e i (by omega)
  rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this

/-- **The interior word of a wider item carries `θ ^ x`** (`subsec:natural-heads`, the second
power).  `[x, x + H + K]`, `K > 0`, is an item covering `[a, a + H]` at an active `a`. -/
theorem wider_power (M : Matched (D := D) (D' := D') h x (H + K))
    (zero : PowerSeries.constantCoeff Ψ = 0) (_one : coeff 1 Ψ = 1)
    (hθ : PowerSeries.constantCoeff θ = 1) (inv : Ψ.subst (X * θ) = X)
    (mN : N = m + H) (HQ : H < Q) (Qm : Q ∣ m) (Q0 : 0 < Q)
    (vX : VanishesBelow (ent h.xM) N m)
    (active : ent h.xM Q (m - Q) ≠ 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (cQ : c < Q)
    (vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0)
    (K0 : 0 < K) {a : ℕ} (xa : x ≤ a) (ay : a + H ≤ x + (H + K))
    (activeA : ent h.xM a (m - a) ≠ 0) :
    Q ≤ K ∧ Q ∣ x ∧ ∀ s ≤ c, coeff s (M.left.nu h.left) = coeff s (θ ^ x) := by
  have r : h.ReachLE H := fun i j iN jN d => vX i j iN jN (by omega)
  have lN : x + (H + K) < N := h.span_left ▸ M.left.lt_span
  have x1 := M.left.one_le
  have nuA : ∀ k < K, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) :=
    fun k hk => M.reach_nu r k (by omega)
  have muA : ∀ k < K, coeff k (M.left.mu h.left) = coeff k (M.right.mu h.right) :=
    fun k hk => M.reach_mu r k (by omega)
  have cF := constantCoeff_nu M.left h.left
  have cB := constantCoeff_nu M.right h.right
  have c0 : ∀ f : PowerSeries HField, PowerSeries.constantCoeff f = 1 → coeff 0 f = 1 :=
    fun f e => by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set l := H + K with hl
  -- the interior rows below `min Q K` vanish
  have rows : ∀ p, p < Q → p < K → ∀ q, ent M.coequal.xM p q = 0 := by
    intro p pQ pK q
    have ag : ∀ i < min Q K, uA M.coequal.left i = uA M.coequal.right i :=
      interior_agree M (fun i hi => agree i (by omega)) (fun i hi => nuA i (by omega))
    exact rows_below_lag M.coequal (show min Q K ≤ l by omega) ag (by omega) q
  have KQ : Q ≤ K := by
    by_contra small
    rw [not_le] at small
    have inner : ∀ i, 0 < i → i < K → ent h.xM (x + i) (m - (x + i)) = 0 := by
      intro i i0 iK
      have d := M.diff (x := i) (y := K - i) (by omega) (by omega)
        (fun k hk => nuA k (by omega)) (fun k hk => muA k (by omega))
      rw [show N - (x + l - (K - i)) = m - (x + i) by omega] at d
      rw [d]
      refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
      rw [mem_range] at hp
      rw [rows p (by omega) (by omega), mul_zero]
    have lo : ent h.xM x (m - x) = -((coeff K (M.right.mu h.right)
        - coeff K (M.left.mu h.left)) * (chi M.left.connected)⁻¹) := by
      rw [show m - x = N - (x + l - K) by omega, h.ent_xM,
        M.right.opening_row h.right h.span_right (by omega),
        M.left.opening_row h.left h.span_left (by omega), M.chi_eq]
      ring
    have hi : ent h.xM (x + K) (m - (x + K)) = -((coeff K (M.right.nu h.right)
        - coeff K (M.left.nu h.left)) * (chi M.left.connected)⁻¹) := by
      rw [show m - (x + K) = N - (x + l) by omega, h.ent_xM,
        M.right.closing_col h.right h.span_right (by omega),
        M.left.closing_col h.left h.span_left (by omega), M.chi_eq]
      ring
    have sum : coeff K (M.right.nu h.right) - coeff K (M.left.nu h.left)
        = -(coeff K (M.right.mu h.right) - coeff K (M.left.mu h.left)) := by
      have top := coeff_mul_top (f := M.right.nu h.right) (g := M.right.mu h.right)
        (f' := M.left.nu h.left) (g' := M.left.mu h.left) K0 (c0 _ cF.1) (c0 _ cB.2)
        (fun k hk => (nuA k hk).symm) (fun k hk => (muA k hk).symm)
      rw [← M.nu_mul_mu K (by omega), sub_self] at top
      linear_combination -top
    have opp : ent h.xM (x + K) (m - (x + K)) = -ent h.xM x (m - x) := by
      rw [hi, lo, sum]
      ring
    obtain ⟨i, rfl⟩ : ∃ i, a = x + i := ⟨a - x, by omega⟩
    have iK : i ≤ K := by omega
    have ends : ent h.xM x (m - x) ≠ 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · simpa using activeA
      rcases lt_or_eq_of_le iK with d | rfl
      · exact absurd (inner i i0 d) activeA
      intro z
      rw [opp, z, neg_zero] at activeA
      exact activeA rfl
    have Qx : Q ∣ x := period x (by omega) ends
    have QxK : Q ∣ x + K := period (x + K) (by omega) (by rw [opp]; exact neg_ne_zero.2 ends)
    have := Nat.le_of_dvd K0 ((Nat.dvd_add_right Qx).1 QxK)
    omega
  rcases eq_or_lt_of_le KQ with QK | QK
  · -- the grid opening
    subst QK
    have inner : ∀ i, 0 < i → i < Q → ent h.xM (x + i) (m - (x + i)) = 0 := by
      intro i i0 iK
      have d := M.diff (x := i) (y := Q - i) (by omega) (by omega)
        (fun k hk => nuA k (by omega)) (fun k hk => muA k (by omega))
      rw [show N - (x + l - (Q - i)) = m - (x + i) by omega] at d
      rw [d]
      refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
      rw [mem_range] at hp
      rw [rows p (by omega) (by omega), mul_zero]
    set Δ := coeff Q (M.right.mu h.right) - coeff Q (M.left.mu h.left) with hΔ
    have col : ∀ s ≤ c, ent h.xM (x + s) (m - x)
        = -(coeff s (M.left.nu h.left) * Δ * (chi M.left.connected)⁻¹) := by
      intro s sc
      rw [show m - x = N - (x + l - Q) by omega, h.ent_xM,
        M.right.local_block h.right h.span_right (by omega) (by omega),
        M.left.local_block h.left h.span_left (by omega) (by omega), M.chi_eq, ← sum_sub_distrib]
      have term : ∀ p ∈ range (s + 1), (∑ q ∈ range (Q + 1),
          coeff (s - p) (M.right.nu h.right) * coeff (Q - q) (M.right.mu h.right)
            * (ent (cM M.right.connected M.right.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi M.left.connected)⁻¹ else 0))
          - (∑ q ∈ range (Q + 1),
          coeff (s - p) (M.left.nu h.left) * coeff (Q - q) (M.left.mu h.left)
            * (ent (cM M.left.connected M.left.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi M.left.connected)⁻¹ else 0))
          = if p = 0 then -(coeff s (M.left.nu h.left) * Δ * (chi M.left.connected)⁻¹) else 0 := by
        intro p hp
        rw [mem_range] at hp
        have same : ∀ q, ent (cM M.right.connected M.right.span_eq) p q
            = ent (cM M.left.connected M.left.span_eq) p q := fun q => by
          have e := rows p (by omega) (by omega) q
          rw [M.coequal.ent_xM, sub_eq_zero] at e
          exact e
        rw [← sum_sub_distrib, sum_eq_single 0]
        · rw [← nuA (s - p) (by omega), same, ent_cM_col_zero, Nat.sub_zero]
          by_cases p0 : p = 0
          · subst p0
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Nat.sub_zero, hΔ]
            ring
          · rw [ite_eq_right (fun d => p0 d.1), ite_eq_right p0]
            ring
        · intro q hq q0
          rw [mem_range] at hq
          rw [← nuA (s - p) (by omega), ← muA (Q - q) (by omega), same, sub_self]
        · exact fun d => absurd (mem_range.2 (Nat.succ_pos _)) d
      rw [sum_congr rfl term, sum_ite_eq' (range (s + 1)) 0, ite_eq_left (mem_range.2 (by omega))]
    have lo : ent h.xM x (m - x) = -(Δ * (chi M.left.connected)⁻¹) := by
      have := col 0 (Nat.zero_le _)
      rwa [Nat.add_zero, c0 _ cF.1, one_mul] at this
    have opp : ent h.xM (x + Q) (m - (x + Q)) = -ent h.xM x (m - x) := by
      have hi : ent h.xM (x + Q) (m - (x + Q)) = -((coeff Q (M.right.nu h.right)
          - coeff Q (M.left.nu h.left)) * (chi M.left.connected)⁻¹) := by
        rw [show m - (x + Q) = N - (x + l) by omega, h.ent_xM,
          M.right.closing_col h.right h.span_right (by omega),
          M.left.closing_col h.left h.span_left (by omega), M.chi_eq]
        ring
      have top := coeff_mul_top (f := M.right.nu h.right) (g := M.right.mu h.right)
        (f' := M.left.nu h.left) (g' := M.left.mu h.left) K0 (c0 _ cF.1) (c0 _ cB.2)
        (fun k hk => (nuA k hk).symm) (fun k hk => (muA k hk).symm)
      rw [← M.nu_mul_mu Q (by omega), sub_self] at top
      rw [hi, lo, show coeff Q (M.right.nu h.right) - coeff Q (M.left.nu h.left) = -Δ by
        rw [hΔ]; linear_combination -top]
      ring
    have ends : ent h.xM x (m - x) ≠ 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, a = x + i := ⟨a - x, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · simpa using activeA
      rcases lt_or_eq_of_le (show i ≤ Q by omega) with d | rfl
      · exact absurd (inner i i0 d) activeA
      intro z
      rw [opp, z, neg_zero] at activeA
      exact activeA rfl
    have Qx : Q ∣ x := period x (by omega) ends
    have xQm : x + Q < m := by omega
    have xQ : x + Q + Q ≤ m := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub Qm (Nat.dvd_add Qx dvd_rfl))
      omega
    have xge : Q ≤ x := Nat.le_of_dvd (by omega) Qx
    refine ⟨le_rfl, Qx, fun s sc => ?_⟩
    have nat := natural_entry (P := Q) (a := x) (s := s) h zero hθ inv vX period Qx
      (by omega) (by omega) (by omega) (by omega)
      (fun i j hi hj d => vanish i j (by omega) (by omega) d (by omega)) (b := m - x) le_rfl
    rw [ite_eq_left rfl, col s sc, lo] at nat
    have ne : Δ * (chi M.left.connected)⁻¹ ≠ 0 := fun z => ends (by rw [lo, z, neg_zero])
    refine mul_left_cancel₀ ne ?_
    linear_combination -nat
  · -- the wider item
    have rK := M.reach_interior r
    have vD : VanishesBelow (ent M.coequal.xM) l K := fun i j iN jN d =>
      rK i j iN jN (by omega)
    have diagD : ∀ i, 0 < i → i < K → ent M.coequal.xM i (K - i) = ent h.xM i (m - i) := by
      intro i i0 iK
      set ℓ : ℕ+ := ⟨i + H, by omega⟩ with hℓ
      have amb := h.reach_eq (m := m) (by omega) vX ℓ (i := i) (by omega)
        (show i + H = i + (N - m) by omega)
      have intr := M.coequal.reach_eq (m := K) (by omega) vD ℓ (i := i) (by omega)
        (show i + H = i + (l - K) by omega)
      rw [M.reach_raw r i0 (by omega) ℓ, amb] at intr
      rw [diagList, diagList, ite_eq_left (by omega), ite_eq_left (by omega)] at intr
      exact intr.symm
    have activeQD : ent M.coequal.xM Q (K - Q) = ent h.xM Q (m - Q) := diagD Q Q0 QK
    have mirror : ent h.xM (K - Q) (m - (K - Q)) = -ent h.xM Q (m - Q) := by
      rw [← diagD (K - Q) (by omega) (by omega), show K - (K - Q) = Q by omega,
        M.coequal.ent_skew, activeQD]
    have QKQ : Q ∣ K - Q := period (K - Q) (by omega) (by rw [mirror]; exact neg_ne_zero.2 active)
    have K2 : Q + Q ≤ K := by
      have := Nat.le_of_dvd (by omega) QKQ
      omega
    have three : Q + Q + Q ≤ m := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) (dvd_refl Q))
      omega
    -- the rows `Q + s` of the interior carrier are those of the head at `Q`
    have rank : ∀ s ≤ c, ∀ q ≤ K - Q, ent M.coequal.xM (Q + s) q
        = if q = K - Q then ent h.xM Q (m - Q) * coeff s (θ ^ Q) else 0 := by
      intro s sc q
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        intro qK
        have wD : coeff 0 (wS M.coequal.left) = 1 := by
          rw [coeff_wS, pairedW]
          simp [uA_zero]
        have w : coeff 0 (wS h.left) = 1 := by
          rw [coeff_wS, pairedW]
          simp [uA_zero]
        set ℓ : ℕ+ := ⟨l - q, by omega⟩ with hℓ
        have hℓv : (ℓ : ℕ) = l - q := rfl
        have intr := M.coequal.log_row ℓ (by omega) (i := Q + s) (by omega)
        have amb := h.log_row ℓ (by omega) (i := Q + s) (by omega)
        rw [M.reach_raw r (by omega) (by omega) ℓ, amb] at intr
        have read : ∀ b ∈ range (N - (ℓ : ℕ) + 1), ent h.xM (Q + s) b * coeff (N - ℓ - b)
            (wS h.left) = if b = m - Q then ent h.xM Q (m - Q) * coeff s (θ ^ Q)
              * coeff (N - ℓ - (m - Q)) (wS h.left) else 0 := by
          intro b hb
          rw [mem_range] at hb
          have nat := natural_entry (P := Q) (a := Q) (s := s) h zero hθ inv vX period dvd_rfl
            (by omega) (by omega) (by omega) (by omega)
            (fun i j hi hj d => vanish i j (by omega) (by omega) d (by omega)) (b := b)
            (by omega)
          rw [nat]
          split_ifs with e
          · rw [e]
          · rw [zero_mul]
        rw [sum_congr rfl read, sum_ite_eq' (range (N - (ℓ : ℕ) + 1)) (m - Q),
          show l - (ℓ : ℕ) = q by omega, sum_range_succ,
          sum_eq_zero (fun b hb => by
            rw [mem_range] at hb
            rw [ih b hb (by omega), ite_eq_right (by omega), zero_mul]),
          zero_add, Nat.sub_self, wD, mul_one] at intr
        rw [← intr]
        by_cases e : q = K - Q
        · rw [ite_eq_left e, ite_eq_left (mem_range.2 (by omega)),
            show N - (ℓ : ℕ) - (m - Q) = 0 by omega, w, mul_one]
        · rw [ite_eq_right e, ite_eq_right (by rw [mem_range]; omega)]
    have col : ∀ s ≤ c, ent h.xM (x + Q + s) (m - (x + Q))
        = ent h.xM Q (m - Q) * coeff s (M.left.nu h.left * θ ^ Q) := by
      intro s sc
      have d := M.diff (x := Q + s) (y := K - Q) (by omega) (by omega)
        (fun k hk => nuA k (by omega)) (fun k hk => muA k (by omega))
      rw [show x + (Q + s) = x + Q + s by omega,
        show N - (x + l - (K - Q)) = m - (x + Q) by omega] at d
      have term : ∀ p ∈ range (Q + s + 1), (∑ q ∈ range (K - Q + 1),
          coeff (Q + s - p) (M.left.nu h.left) * coeff (K - Q - q) (M.left.mu h.left)
            * ent M.coequal.xM p q)
          = if Q ≤ p then coeff (s - (p - Q)) (M.left.nu h.left)
              * (ent h.xM Q (m - Q) * coeff (p - Q) (θ ^ Q)) else 0 := by
        intro p hp
        rw [mem_range] at hp
        split_ifs with e
        · obtain ⟨t, rfl⟩ : ∃ t, p = Q + t := ⟨p - Q, by omega⟩
          rw [sum_eq_single (K - Q), rank t (by omega) _ le_rfl, ite_eq_left rfl, Nat.sub_self,
            c0 _ cF.2, mul_one, show Q + s - (Q + t) = s - t by omega,
            show Q + t - Q = t by omega]
          · intro q hq ne
            rw [mem_range] at hq
            rw [rank t (by omega) q (by omega), ite_eq_right ne, mul_zero]
          · exact fun g => absurd (mem_range.2 (Nat.lt_succ_self _)) g
        · refine sum_eq_zero fun q _ => ?_
          rw [rows p (by omega) (by omega), mul_zero]
      rw [d, sum_congr rfl term, show Q + s + 1 = Q + (s + 1) by omega, sum_range_add,
        sum_eq_zero (fun p hp => by
          rw [mem_range] at hp
          rw [ite_eq_right (by omega)]), zero_add, mul_comm (M.left.nu h.left),
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      ring
    have thetaQ : ∀ k : ℕ, coeff 0 (θ ^ k) = 1 := fun k => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]
    have activeXQ : ent h.xM (x + Q) (m - (x + Q)) = ent h.xM Q (m - Q) := by
      have := col 0 (Nat.zero_le _)
      rwa [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, cF.1, map_pow,
        hθ, one_pow, one_mul, mul_one] at this
    have QxQ : Q ∣ x + Q := period (x + Q) (by omega) (by rw [activeXQ]; exact active)
    have Qx : Q ∣ x := (Nat.dvd_add_left dvd_rfl).1 QxQ
    have xQ : x + Q + Q + Q ≤ m := by
      have h₁ : Q ∣ x + Q + Q := Nat.dvd_add QxQ dvd_rfl
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub Qm h₁)
      omega
    have series : ∀ s ≤ c, coeff s (θ ^ (x + Q)) = coeff s (M.left.nu h.left * θ ^ Q) := by
      intro s sc
      have nat := natural_entry (P := Q) (a := x + Q) (s := s) h zero hθ inv vX period QxQ
        (by omega) (by omega) (by omega) (by omega)
        (fun i j hi hj d => vanish i j (by omega) (by omega) d (by omega))
        (b := m - (x + Q)) le_rfl
      rw [ite_eq_left rfl, col s sc, activeXQ] at nat
      exact (mul_left_cancel₀ active nat).symm
    refine ⟨KQ, Qx, ?_⟩
    have dvd : (X : PowerSeries HField) ^ (c + 1) ∣ (θ ^ x - M.left.nu h.left) * θ ^ Q := by
      refine PowerSeries.X_pow_dvd_iff.2 fun s hs => ?_
      rw [sub_mul, ← pow_add, map_sub, series s (by omega), sub_self]
    have unit : IsUnit (θ ^ Q) := by
      refine (PowerSeries.isUnit_iff_constantCoeff.2 ?_).pow Q
      rw [hθ]
      exact isUnit_one
    intro s sc
    have := PowerSeries.X_pow_dvd_iff.1 (unit.dvd_mul_right.1 dvd) s (by omega)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

/-- **The rows from any interior active position** (`subsec:no-drop`): under the entry of the case
at `D = Q`, with `0 < H = N - m < Q`, the leading layer through total `N` after the change `Ψ`,
the vanishing of the costs through `c < Q` with both exponents at most `m - Q`, and an active `a`
with `Q < a < m - Q`, the ratio of the two inputs has no term in degrees `Q + i`, `0 < i ≤ c`. -/
theorem ratio_of_interior {Ψ : PowerSeries HField} {a : ℕ}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (mN : N = m + H) (H0 : 0 < H) (HQ : H < Q) (Qm : Q ∣ m) (double : 2 * Q + 1 ≤ m)
    (vX : VanishesBelow (ent h.xM) N m)
    (lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j = if i + j = m then ent h.xM i j else 0)
    (active : ent h.xM Q (m - Q) ≠ 0) (least : ∀ i < Q, ent h.xM i (m - i) = 0)
    (period : ∀ i ≤ m, ent h.xM i (m - i) ≠ 0 → Q ∣ i)
    (agree : ∀ i < Q, uA h.left i = uA h.right i) (ne : uA h.left Q ≠ uA h.right Q)
    (cQ : c < Q)
    (vanish : ∀ i j, i + Q ≤ m → j + Q ≤ m → m < i + j → i + j ≤ m + c →
      substXY Ψ (ent h.xM) i j = 0)
    (Qa : Q < a) (am : a < m - Q) (activeA : ent h.xM a (m - a) ≠ 0) :
    ∀ i, 0 < i → i ≤ c → coeff (Q + i) (uS h.right * (uS h.left)⁻¹) = 0 := by
  have Q0 : 0 < Q := by omega
  have three : Q + Q + Q ≤ m := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub Qm dvd_rfl) (dvd_refl Q))
    omega
  by_cases cover : h.Covers a (N - m) a (a + (N - m))
  · rw [show N - m = H by omega] at cover
    exact ratio_of_second_head zero one mN H0 HQ Qm double vX lead active least period agree ne
      cQ vanish Qa am activeA cover
  obtain ⟨x, l, D, D', M, xa, ay, wide, itemF, itemB, -, -⟩ :=
    wider_item h (show m < N by omega) (show 0 < a by omega) (show a < m by omega) vX activeA
      cover
  obtain ⟨K, rfl⟩ : ∃ K, l = H + K := ⟨l - H, by omega⟩
  have K0 : 0 < K := by omega
  have layer : LeadingLayer h Ψ m Q := ⟨lead, period⟩
  obtain ⟨θ, hθ, inv⟩ := exists_subst_inverse zero one
  obtain ⟨KQ, Qx, nu⟩ := wider_power M zero one hθ inv mN HQ Qm Q0 vX active period agree cQ vanish
    K0 xa (by omega) activeA
  -- the union of the head at `Q`
  obtain ⟨S, cov₁, -, c₃⟩ := stopData_box zero one mN H0 HQ Qm double vX lead active least
    period agree ne cQ vanish
  have cF := (natural_head layer zero one mN HQ dvd_rfl Q0 (by omega) active cov₁).2.1
  have x1 := M.left.one_le
  have xQ : x ≠ Q := by
    intro e
    have := itemF.above (Q + H) (by omega) (by omega)
    have c := cF.2
    unfold heightB at c
    omega
  obtain ⟨j, hj⟩ := Qx
  have j2 : 2 ≤ j := by
    rcases j with _ | _ | j
    · omega
    · omega
    · omega
  obtain ⟨e, He, te, eQ, stop⟩ := stop_exists S dvd_rfl cF c₃ (by omega)
  set ℓ : ℕ+ := ⟨Q + H, by omega⟩ with hℓ
  obtain ⟨e₁, -, A⟩ := activation_of_stop layer zero one mN HQ dvd_rfl Q0 (by omega) active cov₁
    (t := c) (D := Q) cQ agree He te eQ stop ℓ rfl
  have eH : N - m = H := by omega
  have A' : Activation h Q Q (N - m) c e₁ ℓ := by rw [eH]; exact A
  obtain ⟨W, hW, hs, input, rows⟩ := head_power h zero hθ inv vX period dvd_rfl (by omega)
    (by omega) cQ cQ (by omega)
    (fun i j hi hj d => vanish i j (by omega) (by omega) d (by omega)) active agree
    (show (ℓ : ℕ) = Q + (N - m) by rw [eH]; rfl) A'
  have T0 : coeff 0 (θ ^ Q) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hθ, one_pow]
  have two : ∀ k ≤ c, uA M.left.connected k = coeff k ((θ ^ Q) ^ j * uS h.left) := by
    intro k kc
    have split : uS M.left.connected = uS h.left * M.left.nu h.left := by
      rw [ItemOf.nu, mul_left_comm, uS_mul_inv, mul_one]
    have e : coeff k (uS M.left.connected) = uA M.left.connected k := by
      rw [uS, PowerSeries.coeff_mk]
    rw [← e, split, ← pow_mul, ← hj, mul_comm (θ ^ x), PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [nu p.2 (by omega)]
  have triv : ∀ i, 0 < i → i ≤ c → coeff i (θ ^ Q) = 0 :=
    trivial_of_two_powers h.left hW M.left.connected (θ ^ Q) T0 j c j2
      (show c < span F by rw [h.span_left]; omega)
      (by rw [hs]; have := A.hse; omega) (by rw [M.left.span_eq]; omega) input two
  intro i i0 ic
  exact (rows rfl ne.symm triv i i0 ic).1

/-- **`Layers.NaturalDriveStatement`** (`subsec:natural-heads`, `subsec:no-drop`): the physical
rows `Q + l`, `0 < l ≤ c`, vanish under the vanishing principal square through `c < Q`. -/
theorem naturalDrive : NaturalDriveStatement := by
  intro N _ _ F B _ h m n Q t q₀ mN nm _ data interior X' Y' φ ch low h0 h1 gcd norm c cQ square
    l l1 lc j jN
  obtain ⟨a, Qa, am, activeD⟩ := interior
  have double := data.double
  have Q0 : 0 < Q := by omega
  have activeA : ent h.xM a (m - a) ≠ 0 := by
    rwa [diagList, ite_eq_left (by omega : a ≤ m)] at activeD
  obtain ⟨HQ, Qm, period, Ψ, Ψ0, Ψ1, -, lead, vanish⟩ := drive_data mN nm data ch low h0 h1
    gcd norm cQ square
  have ratio := ratio_of_interior (h := h) (H := N - m) Ψ0 Ψ1 (by omega) (by omega) HQ Qm
    double data.vX lead data.activeX data.minX period data.lag_eq data.lag_ne cQ vanish Qa am
    activeA
  exact rows_of_ratio h Q0 cQ data.lag_eq ratio (by omega) lc (by omega) j jN

/-- **`CapOpeningStatement`** holds. -/
theorem capOpening : CapOpeningStatement :=
  fun N FM OB F B pair h m n Q t q₀ mN nm lose data interior _ X' Y' φ ch low h0 h1 gcd norm c
    cQ square _ => naturalDrive N FM OB F B pair h m n Q t q₀ mN nm lose data interior X' Y' φ
      ch low h0 h1 gcd norm c cQ square

/-- **`LargerOpeningStatement`** holds. -/
theorem largerOpening : LargerOpeningStatement := largerOpening_of_capOpening capOpening

/-- **The rows below a vanishing principal square at `p = Q`** (`subsec:no-drop`). -/
theorem noDropRows : NoDropRowsStatement := noDropRows_of_drive naturalDrive

end SkewExistenceAyb.OneShort
