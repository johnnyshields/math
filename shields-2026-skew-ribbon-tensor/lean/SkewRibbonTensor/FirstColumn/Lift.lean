/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.LiftCombinatorics
import SkewRibbonTensor.FirstColumn.LiftPerturbation
import SkewRibbonTensor.FirstColumn.Switches

/-!
# Lifting the exceptional pair and rigidity

Assembles `lem:rigidity` from the switch-period result and the exceptional transition
classification of `subsec:lift`, using the input-target reversal condition.
-/

namespace SkewRibbonTensor.FirstColumn

/-! ### Main rigidity theorem (`lem:rigidity`) -/

section Rigidity

private lemma rho_const_on_class {m g : ℕ} {P Pb A B : Fin m → ℤ}
    (hm : 0 < m) (hper_rho : HasCyclicPeriod m (rho P Pb A B) g)
    (hoff_rho : ∀ i : Fin m, ¬ g ∣ i.val → rho P Pb A B i = (1 + P i) * (1 + B i - A i))
    {j : ℕ} (hj0 : 0 < j) (hjg : j < g) :
    ∀ i₁ i₂ : ℕ, ∀ (hi₁ : j + g * i₁ < m) (hi₂ : j + g * i₂ < m),
      (1 + P ⟨j + g * i₁, hi₁⟩) * (1 + B ⟨j + g * i₁, hi₁⟩ - A ⟨j + g * i₁, hi₁⟩) =
      (1 + P ⟨j + g * i₂, hi₂⟩) * (1 + B ⟨j + g * i₂, hi₂⟩ - A ⟨j + g * i₂, hi₂⟩) := by
  have hnd (i : ℕ) : ¬ g ∣ j + g * i := fun h =>
    (Nat.not_le_of_gt hjg) (Nat.le_of_dvd hj0 ((Nat.dvd_add_left (dvd_mul_right g i)).mp h))
  have hstep : ∀ k : ℕ, ∀ hk : j + g * k < m,
      rho P Pb A B ⟨j + g * k, hk⟩ = rho P Pb A B ⟨j, by omega⟩ := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : j + g * k < m :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_succ k)) j).trans_lt hk
      have hp := hper_rho hm ⟨j + g * k, hk'⟩
      rw [show (⟨((⟨j + g * k, hk'⟩ : Fin m).val + g) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨j + g * (k + 1), hk⟩ from Fin.ext (by
          change (j + g * k + g) % m = j + g * (k + 1)
          rw [show j + g * k + g = j + g * (k + 1) by ring, Nat.mod_eq_of_lt hk])] at hp
      rw [hp, ih hk']
  intro i₁ i₂ hi₁ hi₂
  rw [← hoff_rho ⟨j + g * i₁, hi₁⟩ (hnd i₁), ← hoff_rho ⟨j + g * i₂, hi₂⟩ (hnd i₂),
    hstep i₁ hi₁, hstep i₂ hi₂]

private lemma hasCyclicPeriod_of_const_classes {m g : ℕ} (hg0 : 0 < g) (hgm : g ∣ m)
    (C : Fin m → ℤ)
    (hconst : ∀ j : ℕ, j < g → ∀ i₁ i₂ : ℕ,
      ∀ (hi₁ : j + g * i₁ < m) (hi₂ : j + g * i₂ < m),
      C ⟨j + g * i₁, hi₁⟩ = C ⟨j + g * i₂, hi₂⟩) :
    HasCyclicPeriod m C g := by
  intro hm r
  let j := r.val % g
  have hjg : j < g := Nat.mod_lt r.val hg0
  have hr_eq : r.val = j + g * (r.val / g) :=
    (Nat.div_add_mod r.val g).symm.trans (Nat.add_comm _ _)
  let r' := (r.val + g) % m
  have hr'_mod : r' % g = j := by
    change ((r.val + g) % m) % g = r.val % g
    rw [Nat.mod_mod_of_dvd _ hgm, Nat.add_mod_right]
  have hr'_eq : r' = j + g * (r' / g) := by
    calc r' = g * (r' / g) + r' % g := (Nat.div_add_mod r' g).symm
      _ = j + g * (r' / g) := by rw [hr'_mod, Nat.add_comm]
  have h1 := hconst j hjg (r' / g) (r.val / g) (by rw [← hr'_eq]; exact Nat.mod_lt _ hm)
    (by rw [← hr_eq]; exact r.isLt)
  have heq1 : (⟨j + g * (r' / g), by rw [← hr'_eq]; exact Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨(r.val + g) % m, Nat.mod_lt _ hm⟩ := Fin.ext hr'_eq.symm
  have heq2 : (⟨j + g * (r.val / g), by rw [← hr_eq]; exact r.isLt⟩ : Fin m) = r :=
    Fin.ext hr_eq.symm
  rwa [heq1, heq2] at h1

/-- `lem:rigidity`: for full or restricted comparisons of common switch gcd `g`, if every
nonconstant input `A_t` equals some target `B_{t'}` or its reverse, then every target `B_t` has
cyclic period `g`. The comparisons may be oriented separately for each target. -/
theorem lem_rigidity {ι : Type*} {m g : ℕ} {P Q Pb Qb A B : ι → Fin m → ℤ}
    (H : ∀ t : ι, RestrictedPrefixHyp m (P t) (Q t) (Pb t) (Qb t) (A t) (B t))
    (hg : ∀ t, switchGcd m (P t) (Q t) = g)
    (h_orbit : ∀ t : ι, (∃ i₁ i₂ : Fin m, A t i₁ ≠ A t i₂) →
      ∃ t' : ι, A t = B t' ∨
        A t = fun i : Fin m => B t' ⟨m - 1 - i.val, by omega⟩) :
    ∀ t : ι, HasCyclicPeriod m (B t) g := by
  intro t
  have hg0 : 0 < g := by rw [← hg t]; exact g_pos (H t)
  have hgm : g ∣ m := by rw [← hg t]; exact g_dvd_m (P t) (Q t)
  set n := m / g
  have hgn : g * n = m := Nat.mul_div_cancel' hgm
  have hn3 : 3 ≤ n := by
    have h1 := g_le_minSwitch (H t)
    rw [hg t] at h1
    have h2 := two_mul_minSwitch_lt_m (H t)
    have hlt : g * 2 < g * n := by rw [hgn, Nat.mul_comm g 2]; omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hm3g : g * 3 ≤ m := hgn ▸ Nat.mul_le_mul_left g hn3
  have h_class_dichot : ∀ (t₀ : ι) (j : ℕ) (hj0 : 0 < j) (hjg : j < g)
      (hgrid0 : ∀ i : Fin m, g ∣ i.val → A t₀ i = 1 ∧ B t₀ i = 0)
      (hρ_const : ∀ i₁ i₂ : ℕ, ∀ (hi₁ : j + g * i₁ < m) (hi₂ : j + g * i₂ < m),
        (1 + P t₀ ⟨j + g * i₁, hi₁⟩) * (1 + B t₀ ⟨j + g * i₁, hi₁⟩ - A t₀ ⟨j + g * i₁, hi₁⟩) =
        (1 + P t₀ ⟨j + g * i₂, hi₂⟩) * (1 + B t₀ ⟨j + g * i₂, hi₂⟩ - A t₀ ⟨j + g * i₂, hi₂⟩))
      (hρ_ne : ∀ i : ℕ, ∀ hi : j + g * i < m,
        (1 + P t₀ ⟨j + g * i, hi⟩) * (1 + B t₀ ⟨j + g * i, hi⟩ - A t₀ ⟨j + g * i, hi⟩) ≠ 0),
      (∀ i₁ i₂ : ℕ, ∀ (hi₁ : j + g * i₁ < m) (hi₂ : j + g * i₂ < m),
        B t₀ ⟨j + g * i₁, hi₁⟩ = B t₀ ⟨j + g * i₂, hi₂⟩) ∨
      (n = 3 ∧ B t₀ ⟨j + g * 0, by omega⟩ = 0 ∧ B t₀ ⟨j + g * 1, by omega⟩ = 1 ∧
        B t₀ ⟨j + g * 2, by omega⟩ = 1 ∧ A t₀ ⟨j + g * 0, by omega⟩ = 0 ∧
        A t₀ ⟨j + g * 1, by omega⟩ = 1 ∧ A t₀ ⟨j + g * 2, by omega⟩ = 0) := by
    intro t₀ j hj0 hjg hgrid0 hρ_const hρ_ne
    let q : Fin n → Bool × Bool × Bool := fun i =>
      let idx : Fin m := ⟨j + g * i.val, class_index_lt hgn hjg i.isLt⟩
      (A t₀ idx == 1, B t₀ idx == 1, P t₀ idx == 1)
    have htrans : ∀ i₁ i₂ : ℕ, ∀ (hi₁ : i₁ + 1 < n) (hi₂ : i₂ + 1 < n),
        transLambda (q ⟨i₁, by omega⟩) (q ⟨i₁ + 1, hi₁⟩) =
          transLambda (q ⟨i₂, by omega⟩) (q ⟨i₂ + 1, hi₂⟩) := by
      have h := lift_const_transitions (H t₀) (by simpa only [hg t₀] using hgrid0) hj0
        (by simpa only [hg t₀] using hjg) (by simpa only [hg t₀] using hρ_const)
        (by simpa only [hg t₀] using hρ_ne)
      simpa only [hg t₀, n, q] using h
    have hρ_q : ∀ i : Fin n, stateRho (q i) = (1 + P t₀ ⟨j + g * 0, by omega⟩) *
        (1 + B t₀ ⟨j + g * 0, by omega⟩ - A t₀ ⟨j + g * 0, by omega⟩) := by
      intro i
      let idx : Fin m := ⟨j + g * i.val, class_index_lt hgn hjg i.isLt⟩
      change (1 + boolToInt (P t₀ idx == 1)) *
        (1 + boolToInt (B t₀ idx == 1) - boolToInt (A t₀ idx == 1)) = _
      rw [boolToInt_of_binary _ ((H t₀).hA idx), boolToInt_of_binary _ ((H t₀).hB idx),
        boolToInt_of_binary _ ((H t₀).hP idx)]
      exact hρ_const i.val 0 idx.isLt (by omega)
    rcases lift_state_classification hn3 q _ (hρ_ne 0 (by omega)) hρ_q htrans with
      hconst | ⟨hn3_eq, hβ0, hβ1, hβ2, hα0, hα1, hα2⟩
    · left
      intro i₁ i₂ hi₁ hi₂
      have heq := hconst ⟨i₁, class_index_lt_of_lt hgn hi₁⟩ ⟨i₂, class_index_lt_of_lt hgn hi₂⟩
      change (B t₀ ⟨j + g * i₁, hi₁⟩ == 1) = (B t₀ ⟨j + g * i₂, hi₂⟩ == 1) at heq
      simpa only [boolToInt_of_binary _ ((H t₀).hB ⟨j + g * i₁, hi₁⟩),
        boolToInt_of_binary _ ((H t₀).hB ⟨j + g * i₂, hi₂⟩)] using congrArg boolToInt heq
    · right
      have h_eq0 (C : Fin m → ℤ) (hC : IsBinaryMask C) (i : Fin m) (h : (C i == 1) = false) :
          C i = 0 :=
        (boolToInt_of_binary _ (hC i)).symm.trans (congrArg boolToInt h)
      have h_eq1 (C : Fin m → ℤ) (hC : IsBinaryMask C) (i : Fin m) (h : (C i == 1) = true) :
          C i = 1 :=
        (boolToInt_of_binary _ (hC i)).symm.trans (congrArg boolToInt h)
      exact ⟨hn3_eq, h_eq0 _ (H t₀).hB _ hβ0, h_eq1 _ (H t₀).hB _ hβ1,
        h_eq1 _ (H t₀).hB _ hβ2, h_eq0 _ (H t₀).hA _ hα0,
        h_eq1 _ (H t₀).hA _ hα1, h_eq0 _ (H t₀).hA _ hα2⟩
  have h_not_010 : ∀ t₀ : ι, ¬ (n = 3 ∧ ∃ (j : ℕ) (_hjg : j < g),
      B t₀ ⟨j + g * 0, by omega⟩ = 0 ∧ B t₀ ⟨j + g * 1, by omega⟩ = 1 ∧
      B t₀ ⟨j + g * 2, by omega⟩ = 0) := by
    rintro t₀ ⟨hn3_eq, j, hjg, hB0, hB1, hB2⟩
    have hsw := lem_switch_period (H t₀)
    dsimp only at hsw
    rw [hg t₀] at hsw
    have h10 : A t₀ ⟨0, (H t₀).hm⟩ = 1 ∧ B t₀ ⟨0, (H t₀).hm⟩ = 0 := by
      by_contra hnot
      have hstep := hsw.1 hnot (H t₀).hm ⟨j + g * 0, by omega⟩
      have heq : (⟨((⟨j + g * 0, by omega⟩ : Fin m).val + g) % m,
          Nat.mod_lt _ (H t₀).hm⟩ : Fin m) = ⟨j + g * 1, by omega⟩ :=
        Fin.ext (by
          change (j + g * 0 + g) % m = j + g * 1
          rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
      rw [heq, hB0, hB1] at hstep; omega
    obtain ⟨hgrid0, hper_rho, hoff_rho⟩ := hsw.2 h10
    have hj0 : 0 < j := by
      by_contra hjz
      have hjz' : j = 0 := by omega
      subst j
      have hB1' := (hgrid0 ⟨0 + g * 1, by omega⟩ ⟨1, by ring⟩).2
      exact (zero_ne_one : (0 : ℤ) ≠ 1) (hB1'.symm.trans hB1)
    have hρ_const := rho_const_on_class (H t₀).hm hper_rho hoff_rho hj0 hjg
    have hρ_ne : ∀ i : ℕ, ∀ hi : j + g * i < m,
        (1 + P t₀ ⟨j + g * i, hi⟩) * (1 + B t₀ ⟨j + g * i, hi⟩ - A t₀ ⟨j + g * i, hi⟩) ≠ 0 := by
      intro i hi hzero; rw [hρ_const i 1 hi (by omega)] at hzero
      have hP1 : 1 + P t₀ ⟨j + g * 1, by omega⟩ ≠ 0 := by
        rcases (H t₀).hP ⟨j + g * 1, by omega⟩ with h | h <;> omega
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h hP1
      · rw [hB1] at h; rcases (H t₀).hA ⟨j + g * 1, by omega⟩ with h' | h' <;> omega
    rcases h_class_dichot t₀ j hj0 hjg hgrid0 hρ_const hρ_ne with hconst | ⟨_, _, _, hB2', _, _, _⟩
    · have := hconst 0 1 (by omega) (by omega); omega
    · omega
  have hsw := lem_switch_period (H t)
  dsimp only at hsw
  rw [hg t] at hsw
  by_cases h10 : A t ⟨0, (H t).hm⟩ = 1 ∧ B t ⟨0, (H t).hm⟩ = 0
  · obtain ⟨hgrid, hper_rho, hoff_rho⟩ := hsw.2 h10
    refine hasCyclicPeriod_of_const_classes hg0 hgm (B t) ?_
    intro j hjg i₁ i₂ hi₁ hi₂
    by_cases hj0 : j = 0
    · subst hj0
      rw [(hgrid ⟨0 + g * i₁, hi₁⟩ ⟨i₁, by ring⟩).2,
        (hgrid ⟨0 + g * i₂, hi₂⟩ ⟨i₂, by ring⟩).2]
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hρ_const := rho_const_on_class (H t).hm hper_rho hoff_rho hj_pos hjg
      by_cases hρz : (1 + P t ⟨j + g * 0, by omega⟩) *
          (1 + B t ⟨j + g * 0, by omega⟩ - A t ⟨j + g * 0, by omega⟩) = 0
      · have hB_zero : ∀ i : ℕ, ∀ hi : j + g * i < m, B t ⟨j + g * i, hi⟩ = 0 := by
          intro i hi
          have h0 : (1 + P t ⟨j + g * i, hi⟩) *
              (1 + B t ⟨j + g * i, hi⟩ - A t ⟨j + g * i, hi⟩) = 0 := by
            rw [hρ_const i 0 hi (by omega), hρz]
          have hP_ne : 1 + P t ⟨j + g * i, hi⟩ ≠ 0 := by
            rcases (H t).hP ⟨j + g * i, hi⟩ with h | h <;> omega
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hP_ne
          · rcases (H t).hB ⟨j + g * i, hi⟩ with h1 | h1 <;>
              rcases (H t).hA ⟨j + g * i, hi⟩ with h2 | h2 <;> omega
        rw [hB_zero i₁ hi₁, hB_zero i₂ hi₂]
      · have hρ_ne : ∀ i : ℕ, ∀ hi : j + g * i < m,
            (1 + P t ⟨j + g * i, hi⟩) * (1 + B t ⟨j + g * i, hi⟩ - A t ⟨j + g * i, hi⟩) ≠ 0 := by
          intro i hi h0; rw [hρ_const i 0 hi (by omega)] at h0; exact hρz h0
        rcases h_class_dichot t j hj_pos hjg hgrid hρ_const hρ_ne with
          hconst | ⟨hn3_eq, _, _, _, hA0_val, hA1_val, hA2_val⟩
        · exact hconst i₁ i₂ hi₁ hi₂
        · exfalso
          obtain ⟨t', ht' | ht'⟩ := h_orbit t ⟨⟨j + g * 0, by omega⟩, ⟨j + g * 1, by omega⟩,
            by rw [hA0_val, hA1_val]; decide⟩
          · refine h_not_010 t' ⟨hn3_eq, j, hjg, ?_, ?_, ?_⟩
            · rw [← ht']; exact hA0_val
            · rw [← ht']; exact hA1_val
            · rw [← ht']; exact hA2_val
          · have hm_eq : g * 3 = m := by rw [← hn3_eq]; exact hgn
            refine h_not_010 t' ⟨hn3_eq, g - 1 - j, by omega, ?_, ?_, ?_⟩
            · have heq : (⟨g - 1 - j + g * 0, by omega⟩ : Fin m) =
                  ⟨m - 1 - (j + g * 2), by omega⟩ :=
                Fin.ext (by change g - 1 - j + g * 0 = m - 1 - (j + g * 2); omega)
              rw [heq, ← congrFun ht' ⟨j + g * 2, by omega⟩]; exact hA2_val
            · have heq : (⟨g - 1 - j + g * 1, by omega⟩ : Fin m) =
                  ⟨m - 1 - (j + g * 1), by omega⟩ :=
                Fin.ext (by change g - 1 - j + g * 1 = m - 1 - (j + g * 1); omega)
              rw [heq, ← congrFun ht' ⟨j + g * 1, by omega⟩]; exact hA1_val
            · have heq : (⟨g - 1 - j + g * 2, by omega⟩ : Fin m) =
                  ⟨m - 1 - (j + g * 0), by omega⟩ :=
                Fin.ext (by change g - 1 - j + g * 2 = m - 1 - (j + g * 0); omega)
              rw [heq, ← congrFun ht' ⟨j + g * 0, by omega⟩]; exact hA0_val
  · exact hsw.1 h10

end Rigidity

end SkewRibbonTensor.FirstColumn
