/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FirstColumn.Quadratic

/-!
# First-column switch step and switch periodicity

Formalizes `eq:switch-step` and `lem:switch-period` (`subsec:switches`) of
`shields-2026-skew-ribbon-tensor.tex`, showing that under `RestrictedPrefixHyp` either
`B` has cyclic period `g = gcd(m, S)`, or `(a, b) = (1, 0)` with `A_i = 1, B_i = 0` on the
`g`-grid and `ρ_i = (1 + P_i)(1 + B_i - A_i)` constant on each nonzero residue class modulo `g`.
Sorry-free.
-/

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset

/-! ### Switch step and switch periodicity (`eq:switch-step`, `lem:switch-period`) -/

section SwitchPeriod

/-- `eq:switch-step` (`subsec:switches`). -/
theorem switch_step {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {z : ℤ}
    (ha : A ⟨0, H.hm⟩ = z) (hb : B ⟨0, H.hm⟩ = z)
    {i j k : Fin m} (hi0 : 0 < i.val) (hj0 : 0 < j.val) (hk_eq : k.val = i.val + j.val)
    (hsw_i : sigma P Q i.val ≠ 0) (hnsw_j : sigma P Q j.val = 0) (ht_j : tau P Pb j.val = 0) :
    tau P Pb k.val = 0 ∧
      zeta P Pb A B k = zeta P Pb A B j + (if B i ≠ z then 1 else 0) * omega A B k := by
  have hti : tau P Pb i.val = 0 := by
    exact (sigma_disjoint_tau H i.val).resolve_left hsw_i
  have htk : tau P Pb k.val = 0 := by
    rcases H.mode with ⟨_, _, hsigned, _, _⟩ | ⟨_, _, _, hPbe, _, _, _, _, _, _⟩
    · have : NeZero m := ⟨H.hm.ne'⟩
      have hneg_val : (-(i.val : ZMod m)).val = m - i.val := zmod_neg_val_of_lt hi0 i.isLt
      have hj_val : (j.val : ZMod m).val = j.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
      have hk_val : (k.val : ZMod m).val = k.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
      have hsum : -(i.val : ZMod m) + (k.val : ZMod m) = (j.val : ZMod m) := by
        rw [hk_eq]; push_cast; ring
      by_contra hne
      have h1 := hsigned (-(i.val : ZMod m)) (k.val : ZMod m) (by
        dsimp only
        rw [hneg_val, hk_val, sigma_rev H hi0 i.isLt]
        exact mul_ne_zero (neg_ne_zero.mpr hsw_i) hne)
      dsimp only at h1
      simp only [hneg_val, hsum, hk_val, hj_val, sigma_rev H hi0 i.isLt, hnsw_j, ht_j,
        mul_zero, zero_mul, add_zero] at h1
      have hmul : sigma P Q i.val * tau P Pb k.val = 0 := by linear_combination -h1
      exact hne ((mul_eq_zero.mp hmul).resolve_left hsw_i)
    · rw [tau_of_lt k.isLt, hPbe, sub_self]
  have hq := switch_quadratic H (i := i) (j := j) (k := k) hi0 hj0 hk_eq
  simp only [hnsw_j, hti, ht_j, add_zero, zero_mul, sub_zero, mul_zero] at hq
  have hdi : d P Q A B i = B i - z := by
    unfold d; rw [sigma_of_lt i.isLt] at hsw_i; simp only [Fin.eta] at hsw_i
    rw [ite_eq_left (by omega), hb]
  have hcancel : rho P Pb A B k - rho P Pb A B j = d P Q A B i * omega A B k := by
    have hmul : sigma P Q i.val * (rho P Pb A B k - rho P Pb A B j - d P Q A B i * omega A B k) =
        0 := by linear_combination hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsw_i)
  have hζ_ind : (1 - 2 * z) * d P Q A B i = if B i ≠ z then 1 else 0 := by
    rw [hdi]
    rcases H.hA ⟨0, H.hm⟩ with hz0 | hz1
    · have : z = 0 := by omega
      subst this; rcases H.hB i with hB | hB <;> simp [hB]
    · have : z = 1 := by omega
      subst this; rcases H.hB i with hB | hB <;> simp [hB]
  refine ⟨htk, ?_⟩
  unfold zeta; rw [ha]; linear_combination (1 - 2 * z) * hcancel + omega A B k * hζ_ind

private lemma switch_step_nat {m i j k : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) {z : ℤ}
    (ha : A ⟨0, H.hm⟩ = z) (hb : B ⟨0, H.hm⟩ = z)
    (hi0 : 0 < i) (hj0 : 0 < j) (hk : k < m) (hk_eq : k = i + j)
    (hsi : sigma P Q i ≠ 0) (hsj : sigma P Q j = 0) (htj : tau P Pb j = 0) :
    tau P Pb k = 0 ∧ zeta P Pb A B ⟨k, hk⟩ = zeta P Pb A B ⟨j, by omega⟩ +
      (if B ⟨i, by omega⟩ ≠ z then 1 else 0) * omega A B ⟨k, hk⟩ :=
  switch_step H ha hb (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (k := ⟨k, hk⟩)
    hi0 hj0 hk_eq hsi hsj htj

private lemma wrap_sub {m k s : ℕ} (_hm : 0 < m) (hk : k < m) (hs : s < m)
    (h : m ≤ k + s) : (k + s) % m = k - (m - s) := by
  have he : k + s = m + (k - (m - s)) := by omega
  rw [he, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

private def periodSubgroup (m : ℕ) (hm : 0 < m) (C : Fin m → ℤ) : AddSubgroup (ZMod m) where
  carrier := {x : ZMod m | ∀ i : Fin m, C ⟨(i.val + x.val) % m, Nat.mod_lt _ hm⟩ = C i}
  add_mem' {x y} hx hy i := by
    have : NeZero m := ⟨hm.ne'⟩
    have h1 := hy ⟨(i.val + x.val) % m, Nat.mod_lt _ hm⟩
    have h2 : ((i.val + x.val) % m + y.val) % m = (i.val + (x + y).val) % m := by
      rw [Nat.mod_add_mod, ZMod.val_add, Nat.add_mod_mod, Nat.add_assoc]
    exact (congrArg C (Fin.ext h2)).symm.trans (h1.trans (hx i))
  zero_mem' i := by simp [Nat.mod_eq_of_lt i.isLt]
  neg_mem' {x} hx i := by
    have : NeZero m := ⟨hm.ne'⟩
    have hs : ((i.val + (-x).val) % m + x.val) % m = i.val := by
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, ← ZMod.val_add, neg_add_cancel,
        ZMod.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    have hx' := hx ⟨(i.val + (-x).val) % m, Nat.mod_lt _ hm⟩
    exact hx'.symm.trans (congrArg C (Fin.ext hs))

private lemma periodSubgroup_gcd {m : ℕ} (hm : 0 < m) (C : Fin m → ℤ) {a b : ℕ}
    (ha : (a : ZMod m) ∈ periodSubgroup m hm C)
    (hb : (b : ZMod m) ∈ periodSubgroup m hm C) :
    ((Nat.gcd a b : ℕ) : ZMod m) ∈ periodSubgroup m hm C := by
  have hz := congrArg (Int.cast : ℤ → ZMod m) (Nat.gcd_eq_gcd_ab a b)
  push_cast at hz
  have hcast : ((Nat.gcd a b : ℕ) : ZMod m) =
      Nat.gcdA a b • (a : ZMod m) + Nat.gcdB a b • (b : ZMod m) := by
    simpa only [zsmul_eq_mul, mul_comm] using hz
  rw [hcast]
  exact (periodSubgroup m hm C).add_mem ((periodSubgroup m hm C).zsmul_mem ha _)
    ((periodSubgroup m hm C).zsmul_mem hb _)

private lemma cyclic_period_of_switches {m : ℕ} (hm : 0 < m) (P Q C : Fin m → ℤ)
    (hS : ∀ s ∈ switchSet P Q, ∀ i : Fin m, C ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩ = C i) :
    HasCyclicPeriod m C (switchGcd m P Q) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm_mem : (m : ZMod m) ∈ periodSubgroup m hm C := by
    rw [ZMod.natCast_self]; exact (periodSubgroup m hm C).zero_mem
  have hS_mem : ∀ s ∈ switchSet P Q, (s : ZMod m) ∈ periodSubgroup m hm C := fun s hs i => by
    simpa only [ZMod.val_natCast, Nat.add_mod_mod] using hS s hs i
  have hfin_gcd : ∀ T : Finset ℕ, (∀ s ∈ T, (s : ZMod m) ∈ periodSubgroup m hm C) →
      (↑(T.gcd id) : ZMod m) ∈ periodSubgroup m hm C := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S _ ih =>
      intro hT
      rw [Finset.gcd_insert]
      exact periodSubgroup_gcd hm C (hT a (Finset.mem_insert_self a S))
        (ih fun s hs => hT s (Finset.mem_insert_of_mem hs))
  have hg_mem := periodSubgroup_gcd hm C hm_mem (hfin_gcd _ hS_mem)
  intro _ i
  simpa only [switchGcd, ZMod.val_natCast, Nat.add_mod_mod] using hg_mem i

private lemma cyclic_period_of_step {m s : ℕ} (hm : 0 < m) (C : Fin m → ℤ)
    (hstep : ∀ i : Fin m, C ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩ = C i) :
    HasCyclicPeriod m C (Nat.gcd m s) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm_mem : (m : ZMod m) ∈ periodSubgroup m hm C := by
    rw [ZMod.natCast_self]; exact (periodSubgroup m hm C).zero_mem
  have hs_mem : (s : ZMod m) ∈ periodSubgroup m hm C := fun i => by
    simpa only [ZMod.val_natCast, Nat.add_mod_mod] using hstep i
  have hg_mem := periodSubgroup_gcd hm C hm_mem hs_mem
  intro _ i
  simpa only [ZMod.val_natCast, Nat.add_mod_mod] using hg_mem i

private lemma period_eq_of_mod_eq {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {D : Fin m → ℤ}
    (hp : HasCyclicPeriod m D c) {i j : Fin m} (hij : i.val % c = j.val % c) : D i = D j := by
  have hrepr : ∀ k (hk : k < m), D ⟨k, hk⟩ = D ⟨k % c, (Nat.mod_le k c).trans_lt hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hlt : k < c
      · exact congrArg D (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
      · have hle : c ≤ k := Nat.le_of_not_gt hlt
        have hsub : k - c < k := Nat.sub_lt (hc.trans_le hle) hc
        have hs : k - c + c = k := Nat.sub_add_cancel hle
        have hstep := hp hm ⟨k - c, hsub.trans hk⟩
        simp only [hs, Nat.mod_eq_of_lt hk] at hstep
        have hmod : (k - c) % c = k % c := (Nat.add_mod_right (k - c) c).symm.trans
          (congrArg (· % c) hs)
        exact hstep.trans ((ih _ hsub (hsub.trans hk)).trans (congrArg D (Fin.ext hmod)))
  exact (hrepr i.val i.isLt).trans ((congrArg D (Fin.ext hij)).trans (hrepr j.val j.isLt).symm)

private lemma period_of_nonbase_step {m s : ℕ} (hm : 0 < m) (D : Fin m → ℤ) (z : ℤ)
    (h : ∀ i : Fin m, D i ≠ z → D ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩ = D i) :
    HasCyclicPeriod m D s := by
  have hiter (v : ℤ) (hv : v ≠ z) (n : ℕ) (i : Fin m) (hi : D i = v) :
      D ⟨(i.val + n * s) % m, Nat.mod_lt _ hm⟩ = v := by
    induction n with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using hi
    | succ n ih =>
      have ht := h ⟨(i.val + n * s) % m, Nat.mod_lt _ hm⟩ (fun he => hv (ih.symm.trans he))
      have hsuc : i.val + (n + 1) * s = i.val + n * s + s := by ring
      simpa only [Nat.mod_add_mod, hsuc, ih] using ht
  intro _ i
  by_cases hni : D i ≠ z
  · exact h i hni
  · by_contra hne
    let j : Fin m := ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩
    have hnj : D j ≠ z := fun heq => hne (heq.trans (not_not.mp hni).symm)
    have hround : ((i.val + s) % m + (m - 1) * s) % m = i.val := by
      have heq : i.val + s + (m - 1) * s = i.val + m * s := by
        calc i.val + s + (m - 1) * s = i.val + ((m - 1) + 1) * s := by ring
          _ = _ := by rw [Nat.sub_add_cancel hm]
      rw [Nat.mod_add_mod, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hr := hiter (D j) hnj (m - 1) j rfl
    have hj : (⟨(j.val + (m - 1) * s) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hround
    exact hne (hr.symm.trans (congrArg D hj))

private lemma lem_switch_period_pos {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (hσs : sigma P Q (minSwitch H) = 1) :
    let i0 : Fin m := ⟨0, H.hm⟩; let g := switchGcd m P Q
    (¬ (A i0 = 1 ∧ B i0 = 0) → HasCyclicPeriod m B g) ∧
    (A i0 = 1 ∧ B i0 = 0 →
      (∀ i : Fin m, g ∣ i.val → A i = 1 ∧ B i = 0) ∧
      HasCyclicPeriod m (rho P Pb A B) g ∧
      (∀ i : Fin m, ¬ g ∣ i.val → rho P Pb A B i = (1 + P i) * (1 + B i - A i))) := by
  intro i0 g
  set s := minSwitch H
  have hs0 : 0 < s := minSwitch_pos H
  have hs_lt : s < m := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
  have h2s_lt : 2 * s < m := two_mul_minSwitch_lt_m H
  let is : Fin m := ⟨s, hs_lt⟩; let i2s : Fin m := ⟨2 * s, h2s_lt⟩
  let ims : Fin m := ⟨m - s, by omega⟩
  have hσms : sigma P Q (m - s) = -1 := by rw [sigma_rev H hs0 hs_lt, hσs]
  have hts : tau P Pb s = 0 := by
    exact (sigma_disjoint_tau H s).resolve_left (by rw [hσs]; decide)
  have ht2s : tau P Pb (2 * s) = 0 := by
    by_contra hne; have := disc_bounds H (by omega : 0 < 2 * s) h2s_lt hne; omega
  have htms : tau P Pb (m - s) = 0 := by rw [tau_rev H hs0 hs_lt, hts, neg_zero]
  have hns_lt : ∀ {r : ℕ}, 0 < r → r < s → sigma P Q r = 0 ∧ tau P Pb r = 0 := by
    intro r hr0 hrs
    refine ⟨?_, ?_⟩
    · by_contra hne; have := minSwitch_le H (mem_switchSet_iff.mpr ⟨hr0, by omega, hne⟩); omega
    · by_contra hne; have := disc_bounds H hr0 (by omega) hne; omega
  by_cases heq_ab : A i0 = B i0
  · refine ⟨fun _ => ?_, fun ⟨ha, hb⟩ => by omega⟩
    set z := A i0; have haz : A i0 = z := rfl; have hbz : B i0 = z := heq_ab.symm
    have hz : z = 0 ∨ z = 1 := H.hA i0
    have hssw : sigma P Q s ≠ 0 := by rw [hσs]; decide
    have hmssw : sigma P Q (m - s) ≠ 0 := by rw [hσms]; decide
    have htable {k : ℕ} (hk0 : 0 < k) (hk : k < m) (htk : tau P Pb k = 0) :=
      zeta_table H haz hbz (i := ⟨k, hk⟩) hk0 htk
    have hBs : B is = z := by
      by_contra hjump
      have hζspos := (htable hs0 hs_lt hts).1.mpr hjump
      have hζs_switch := (htable hs0 hs_lt hts).2.2.2.2 hssw
      have hζs : zeta P Pb A B is = 1 := by
        rcases hζs_switch.1 with h | h <;> omega
      have hdi : (1 - 2 * z) * d P Q A B is = 1 := hζs_switch.2.symm.trans hζs
      have hq := switch_quadratic H (i := is) (j := is) (k := i2s)
        hs0 hs0 (by change 2 * s = s + s; omega)
      have his : is.val = s := rfl
      simp only [his, hσs, hts, mul_zero, add_zero] at hq
      have hr2 : rho P Pb A B i2s - rho P Pb A B is = d P Q A B is * omega A B i2s := by
        have hlin : 2 * (rho P Pb A B i2s - rho P Pb A B is - d P Q A B is * omega A B i2s) =
            0 := by linear_combination hq
        omega
      have hζ2s : zeta P Pb A B i2s = 1 + omega A B i2s := by
        unfold zeta at hζs ⊢
        rw [haz] at hζs ⊢
        linear_combination (1 - 2 * z) * hr2 + hζs + omega A B i2s * hdi
      let Good (k : ℕ) : Prop := ∃ hk : k < m, 0 < k ∧ tau P Pb k = 0 ∧
        sigma P Q k = 0 ∧ zeta P Pb A B ⟨k, hk⟩ = 1 + 2 * z ∧ omega A B ⟨k, hk⟩ = 2 * z
      let WeakGood (k : ℕ) : Prop := Good k ∨
        (∃ hk : k < m, 0 < k ∧ k < s ∧ tau P Pb k = 0 ∧ sigma P Q k = 0 ∧
          zeta P Pb A B ⟨k, hk⟩ = 1)
      have hgood {k : ℕ} (hk0 : 0 < k) (hk : k < m) (htk : tau P Pb k = 0)
          (hζ : zeta P Pb A B ⟨k, hk⟩ = 1 + omega A B ⟨k, hk⟩) : Good k := by
        obtain ⟨_, _, _, _, he, hω, hσ⟩ := (htable hk0 hk htk).2.2.1 hζ
        exact ⟨hk, hk0, htk, hσ, he, hω⟩
      have hnext_of_one {k : ℕ} (hk0 : 0 < k) (hk : k + s < m) (hσk : sigma P Q k = 0)
          (htk : tau P Pb k = 0) (hζk : zeta P Pb A B ⟨k, by omega⟩ = 1) :
          WeakGood ((k + s) % m) := by
        have hst := switch_step_nat H haz hbz hs0 hk0 hk (Nat.add_comm k s) hssw hσk htk
        rw [ite_eq_left hjump, one_mul, hζk] at hst
        rw [Nat.mod_eq_of_lt hk]
        exact Or.inl (hgood (by omega) hk hst.1 hst.2)
      have hstep_wg : ∀ k : ℕ, WeakGood k → WeakGood ((k + s) % m) := by
        intro k hk
        rcases hk with ⟨hkm, hk0, htk, hσk, hζk, hωk⟩ | ⟨hkm, hk0, hks, htk, hσk, hζk⟩
        · by_cases hlt : k + s < m
          · rcases hz with hz0 | hz1
            · exact hnext_of_one hk0 hlt hσk htk (by omega)
            · have hst := switch_step_nat H haz hbz hs0 hk0 hlt (Nat.add_comm k s) hssw hσk htk
              rw [ite_eq_left hjump, one_mul, hζk, hz1] at hst
              exfalso
              exact (htable (by omega) hlt hst.1).2.2.2.1 (by omega)
          · have hne_ms : k ≠ m - s := fun heq => hmssw (heq ▸ hσk)
            rw [wrap_sub H.hm hkm hs_lt (by omega)]
            let j := k - (m - s)
            have hj0 : 0 < j := by omega
            have hjs : j < s := by omega
            obtain ⟨hσj, hτj⟩ := hns_lt hj0 hjs
            have hst := switch_step_nat H haz hbz (by omega : 0 < m - s) hj0 hkm
              (by omega : k = (m - s) + j) hmssw hσj hτj
            rw [hζk, hωk] at hst
            have hζj : zeta P Pb A B ⟨j, by omega⟩ = 1 ∨
                zeta P Pb A B ⟨j, by omega⟩ = 3 := by
              have hval := hst.2
              split_ifs at hval <;> rcases hz with hz0 | hz1 <;> omega
            rcases hζj with h1 | h3
            · exact Or.inr ⟨by omega, hj0, hjs, hτj, hσj, h1⟩
            · have hlt' : s + j < m := by omega
              have hst' := switch_step_nat H haz hbz hs0 hj0 hlt' rfl hssw hσj hτj
              rw [ite_eq_left hjump, one_mul, h3] at hst'
              exact absurd hst'.2 (htable (by omega) hlt' hst'.1).2.2.2.1
        · exact hnext_of_one hk0 (by omega) hσk htk hζk
      have hall : ∀ t : ℕ, WeakGood (((t + 2) * s) % m) := by
        intro t
        induction t with
        | zero =>
          rw [Nat.zero_add, Nat.mod_eq_of_lt h2s_lt]
          exact Or.inl (hgood (by omega) h2s_lt ht2s hζ2s)
        | succ t ih =>
          have h := hstep_wg _ ih
          have heq : (t + 2) * s + s = (t + 1 + 2) * s := by ring
          simpa only [Nat.mod_add_mod, heq, Nat.succ_eq_add_one] using h
      have hm3 : 3 ≤ m := three_le_m H
      have hmod_ms : ((m - 3 + 2) * s) % m = m - s := by
        have hs₁ : (m - 1) * s + s = m * s := by
          calc
            _ = ((m - 1) + 1) * s := by ring
            _ = _ := by rw [Nat.sub_add_cancel H.hm]
        have hs₂ : (s - 1) * m + m = m * s := by
          calc
            _ = ((s - 1) + 1) * m := by ring
            _ = _ := by rw [Nat.sub_add_cancel hs0, Nat.mul_comm s m]
        have he : (m - 3 + 2) * s = (s - 1) * m + (m - s) := by
          rw [show m - 3 + 2 = m - 1 by omega]
          omega
        rw [he, Nat.add_comm ((s - 1) * m), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : m - s < m)]
      have hfin := hall (m - 3)
      rw [hmod_ms] at hfin
      rcases hfin with ⟨_, _, _, hσ, _, _⟩ | ⟨_, _, hlt, _, _, _⟩
      · exact hmssw hσ
      · omega
    have hBs_head : B is = B i0 := hBs.trans hbz.symm
    have hAs_head : A is = A i0 := by
      have heq := (switch_eq_at H (i := is) hs0 hssw).2
      change B is - B i0 = A is - A i0 at heq
      rw [hBs_head, sub_self] at heq
      exact sub_eq_zero.mp heq.symm
    have hB2s : B i2s = z := (center_slot_bits H hσs hBs_head hAs_head).1.trans hbz
    let Flag (k : ℕ) : Prop := ∃ hk : k < m, tau P Pb k = 0 ∧
      if z = 0 then zeta P Pb A B ⟨k, hk⟩ = 1 else B ⟨k, hk⟩ ≠ 1
    have hflag_not_zero : ¬ Flag 0 := by
      rintro ⟨hk, _, hf⟩
      rcases hz with hz0 | hz1
      · simp [hz0, zeta_zero] at hf
      · rw [ite_eq_right (by omega : z ≠ 0)] at hf
        exact hf (hbz.trans hz1)
    have hflag_dev {k : ℕ} (hf : Flag k) : ∃ hk : k < m, B ⟨k, hk⟩ ≠ z := by
      have hk0 : 0 < k := by
        by_contra hn
        have he : k = 0 := by omega
        exact hflag_not_zero (he ▸ hf)
      obtain ⟨hk, htk, hfl⟩ := hf
      refine ⟨hk, ?_⟩
      rcases hz with hz0 | hz1
      · rw [ite_eq_left hz0] at hfl
        exact (htable hk0 hk htk).2.1 hfl
      · rw [ite_eq_right (by omega : z ≠ 0)] at hfl
        simpa only [hz1] using hfl
    have hflag_switch {k : ℕ} (hk0 : 0 < k) (hk : k < m) (htk : tau P Pb k = 0)
        (hσk : sigma P Q k ≠ 0) (hBk : B ⟨k, hk⟩ ≠ z) : Flag k := by
      refine ⟨hk, htk, ?_⟩
      rcases hz with hz0 | hz1
      · rw [ite_eq_left hz0]
        have hp := (htable hk0 hk htk).1.mpr hBk
        rcases ((htable hk0 hk htk).2.2.2.2 hσk).1 with he | he <;> omega
      · rw [ite_eq_right (by omega : z ≠ 0)]
        simpa only [hz1] using hBk
    have hω_nonneg (i : Fin m) : 0 ≤ omega A B i := by
      unfold omega
      rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;> omega
    have hdev_fwd {j : ℕ} (hj0 : 0 < j) (hjm : j + s < m) (hBj : B ⟨j, by omega⟩ ≠ z) :
        B ⟨j + s, hjm⟩ ≠ z := by
      by_cases htj : tau P Pb j = 0
      · by_cases htjs : tau P Pb (j + s) = 0
        · by_cases hjs : j < s
          · obtain ⟨hσj, _⟩ := hns_lt hj0 hjs
            have hst := switch_step_nat H haz hbz hs0 hj0 hjm (Nat.add_comm j s) hssw hσj htj
            have heq := hst.2
            rw [ite_eq_right (not_not.mpr hBs), zero_mul, add_zero] at heq
            apply (htable (by omega) hjm hst.1).1.mp
            rw [heq]
            exact (htable hj0 (by omega) htj).1.mpr hBj
          · have hne : j ≠ s := fun heq => hBj (by subst j; exact hBs)
            have h6 := (six_slots H hσs hBs_head (j := j - s) (k := j) (l := j + s)
              (by omega) (by omega) (by omega) hjm).2 z haz hbz htj htjs
            exact h6.1 hBj
        · have hdb := disc_bounds H (by omega : 0 < j + s) hjm htjs
          have ⟨he, _⟩ := (six_slots H hσs hBs_head (j := j) (k := j + s) (l := j + 2 * s)
            hj0 rfl rfl (by omega)).1 htjs
          exact fun he' => hBj (he.trans he')
      · have hdb := disc_bounds H hj0 (by omega) htj
        have ⟨_, he⟩ := (six_slots H hσs hBs_head (j := j - s) (k := j) (l := j + s)
          (by omega) (by omega) (by omega) hjm).1 htj
        exact fun he' => hBj (he.trans he')
    have hflag_bwd {k : ℕ} (hks : s ≤ k) (hf : Flag k) :
        ∃ j : ℕ, j < k ∧ Flag j ∧ (∃ r : ℕ, k = j + r * s) := by
      obtain ⟨_, hdev⟩ := hflag_dev hf
      obtain ⟨hkm, htk, hfl⟩ := hf
      have hne_s : k ≠ s := fun he => by subst k; exact hdev hBs
      have hj0 : 0 < k - s := by omega
      have hjm : k - s < m := by omega
      by_cases hk2s : k < 2 * s
      · obtain ⟨hσj, hτj⟩ := hns_lt hj0 (by omega : k - s < s)
        have hst := switch_step_nat H haz hbz hs0 hj0 hkm
          (by omega : k = s + (k - s)) hssw hσj hτj
        have heq := hst.2
        rw [ite_eq_right (not_not.mpr hBs), zero_mul, add_zero] at heq
        refine ⟨k - s, by omega, ⟨hjm, hτj, ?_⟩, 1, by omega⟩
        rcases hz with hz0 | hz1
        · rw [ite_eq_left hz0] at hfl ⊢
          rwa [← heq]
        · rw [ite_eq_right (by omega : z ≠ 0)]
          have hpos := (htable (by omega) hkm htk).1.mpr hdev
          have hposj : 0 < zeta P Pb A B ⟨k - s, hjm⟩ := by rwa [← heq]
          exact fun he => (htable hj0 hjm hτj).1.mp hposj (he.trans hz1.symm)
      · have hne_2s : k ≠ 2 * s := fun he => by subst k; exact hdev hB2s
        have hjj0 : 0 < k - 2 * s := by omega
        have hjjm : k - 2 * s < m := by omega
        have h6 := six_slots H hσs hBs_head (j := k - 2 * s) (k := k - s) (l := k)
          hjj0 (by omega) (by omega) hkm
        by_cases htj : tau P Pb (k - s) = 0
        · have h6' := h6.2 z haz hbz htj htk
          refine ⟨k - s, by omega, ⟨hjm, htj, ?_⟩, 1, by omega⟩
          rcases hz with hz0 | hz1
          · rw [ite_eq_left hz0] at hfl ⊢
            exact h6'.2.1 hfl
          · rw [ite_eq_right (by omega : z ≠ 0)] at hfl ⊢
            rw [h6'.2.2 (Or.inl hz1)]
            exact hfl
        · have heq : k - 2 * s + minSwitch H = k - s := by
            change k - 2 * s + s = k - s
            omega
          have ht : tau P Pb (k - 2 * s + minSwitch H) ≠ 0 := by rwa [heq]
          have ⟨htjj, _, hσjj, _, _⟩ :=
            disc_neighbors H hσs (j := k - 2 * s) hjj0 (by omega) ht
          have ⟨he₁, he₂⟩ := h6.1 htj
          have hdev' : B ⟨k - 2 * s, hjjm⟩ ≠ z := fun he => hdev ((he₁.trans he₂).symm.trans he)
          have hsw : sigma P Q (k - 2 * s) ≠ 0 := by rw [hσjj]; decide
          exact ⟨k - 2 * s, by omega, hflag_switch hjj0 hjjm htjj hsw hdev', 2, by omega⟩
    have hdesc : ∀ k : ℕ, Flag k → ∃ r : ℕ, 0 < r ∧ r < s ∧ Flag r ∧ k % s = r % s := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hf
        by_cases hlt : k < s
        · have hk0 : 0 < k := by
            by_contra hn
            exact hflag_not_zero ((show k = 0 by omega) ▸ hf)
          exact ⟨k, hk0, hlt, hf, rfl⟩
        · obtain ⟨j, hj, hfj, n, he⟩ := hflag_bwd (by omega) hf
          obtain ⟨r, hr, hrs, hfr, hmod⟩ := ih j hj hfj
          exact ⟨r, hr, hrs, hfr, by rw [he, Nat.add_mul_mod_self_right, hmod]⟩
    have hBms : B ims = z := by
      by_contra hjump_ms
      have hflag_ms := hflag_switch (by omega : 0 < m - s) ims.isLt htms hmssw hjump_ms
      have hwrap_flag (r : ℕ) (hr0 : 0 < r) (hrs : r < s) (hf : Flag r) :
          Flag (r + (m - s)) := by
        obtain ⟨hrm, htr, hfr⟩ := hf
        have hlt : r + (m - s) < m := by omega
        have hst := switch_step_nat H haz hbz (by omega : 0 < m - s) hr0 hlt
          (Nat.add_comm r (m - s)) hmssw (hns_lt hr0 hrs).1 htr
        have hζ := hst.2
        rw [ite_eq_left hjump_ms, one_mul] at hζ
        refine ⟨hlt, hst.1, ?_⟩
        rcases hz with hz0 | hz1
        · rw [ite_eq_left hz0] at hfr ⊢
          have hg := (htable (by omega) hlt hst.1).2.2.1 (hζ.trans (by rw [hfr]))
          rw [hg.2.2.2.2.1, hz0]; norm_num
        · rw [ite_eq_right (by omega : z ≠ 0)] at hfr ⊢
          have hζr : 0 < zeta P Pb A B ⟨r, hrm⟩ :=
            (htable hr0 hrm htr).1.mpr (by simpa only [hz1] using hfr)
          have hn := hω_nonneg ⟨r + (m - s), hlt⟩
          have hpos : 0 < zeta P Pb A B ⟨r + (m - s), hlt⟩ := by omega
          simpa only [hz1] using (htable (by omega) hlt hst.1).1.mp hpos
      have hseq : ∀ t : ℕ, ∃ r : ℕ, 0 < r ∧ r < s ∧ Flag r ∧ r % s = ((t + 1) * m) % s := by
        intro t
        induction t with
        | zero =>
          obtain ⟨r, hr0, hrs, hfr, hmod⟩ := hdesc (m - s) hflag_ms
          have hm_eq : m = (m - s) + s := by omega
          refine ⟨r, hr0, hrs, hfr, ?_⟩
          rw [Nat.zero_add, Nat.one_mul, ← hmod]
          conv_rhs => rw [hm_eq, Nat.add_mod_right]
        | succ t ih =>
          obtain ⟨r, hr0, hrs, hfr, hmod⟩ := ih
          obtain ⟨r', hr0', hr's, hfr', hmod'⟩ := hdesc _ (hwrap_flag r hr0 hrs hfr)
          refine ⟨r', hr0', hr's, hfr', ?_⟩
          have he : r + m = (r + (m - s)) + s := by omega
          calc
            r' % s = (r + (m - s)) % s := hmod'.symm
            _ = (r + m) % s := by rw [he, Nat.add_mod_right]
            _ = ((t + 1) * m + m) % s := by
              rw [Nat.add_mod r m s, hmod, ← Nat.add_mod]
            _ = ((t + 1 + 1) * m) % s := by congr 1; ring
      obtain ⟨r, hr0, hrs, _, hmod⟩ := hseq (s - 1)
      rw [Nat.sub_add_cancel hs0, Nat.mod_eq_of_lt hrs, Nat.mul_mod, Nat.mod_self,
        zero_mul, Nat.zero_mod] at hmod
      omega
    have hdev_step (i : Fin m) (hBi : B i ≠ z) :
        B ⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ ≠ z := by
      by_cases hlt : i.val + s < m
      · rw [show (⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨i.val + s, hlt⟩
            from Fin.ext (Nat.mod_eq_of_lt hlt)]
        have hi0 : 0 < i.val := by
          by_contra h0
          have he : i = i0 := Fin.ext (show i.val = 0 by omega)
          exact hBi ((congrArg B he).trans hbz)
        exact hdev_fwd hi0 hlt hBi
      · have hne : i.val ≠ m - s := fun he => hBi ((congrArg B (Fin.ext he)).trans hBms)
        let j := i.val - (m - s)
        have hj : j < m := (Nat.sub_le _ _).trans_lt i.isLt
        rw [show (⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨j, hj⟩
              from Fin.ext (wrap_sub H.hm i.isLt hs_lt (by omega))]
        have hj0 : 0 < j := by omega
        have hjs : j < s := by omega
        obtain ⟨hσj, hτj⟩ := hns_lt hj0 hjs
        have hst := switch_step_nat H haz hbz (by omega : 0 < m - s) hj0 i.isLt
          (by omega : i.val = (m - s) + j) hmssw hσj hτj
        have heq := hst.2
        rw [ite_eq_right (not_not.mpr hBms), zero_mul, add_zero] at heq
        apply (htable hj0 (by omega) hτj).1.mp
        rw [← heq]
        exact (htable (by omega) i.isLt hst.1).1.mpr hBi
    have hB_eq {i j : Fin m} (hi : B i ≠ z) (hj : B j ≠ z) : B i = B j := by
      rcases hz with hz0 | hz1 <;> rcases H.hB i with hBi | hBi <;>
        rcases H.hB j with hBj | hBj <;> omega
    have hper_of_dev {p : ℕ}
        (hp : ∀ i : Fin m, B i ≠ z → B ⟨(i.val + p) % m, Nat.mod_lt _ H.hm⟩ ≠ z) :
        HasCyclicPeriod m B p := by
      have hd := period_of_nonbase_step H.hm (fun i => B i - z) 0 fun i hi =>
        have ht : B i ≠ z := by omega
        congrArg (· - z) (hB_eq (hp i ht) ht)
      intro hm i
      have he := hd hm i
      change B ⟨(i.val + p) % m, Nat.mod_lt _ hm⟩ - z = B i - z at he
      omega
    have hB_per_c := cyclic_period_of_step H.hm B (hper_of_dev hdev_step H.hm)
    let c := Nat.gcd m s
    have hc0 : 0 < c := Nat.gcd_pos_of_pos_left s H.hm
    have hcm : c ∣ m := Nat.gcd_dvd_left m s
    have hcs : c ≤ s := Nat.le_of_dvd hs0 (Nat.gcd_dvd_right m s)
    have hc_step {sw : ℕ} (hsw : sw ∈ switchSet P Q) (i : Fin m) (hBi : B i ≠ z) :
        B ⟨(i.val + sw) % m, Nat.mod_lt _ H.hm⟩ ≠ z := by
      have ⟨hsw0, hswm, hσsw⟩ := mem_switchSet_iff.mp hsw
      have hsw_le : sw ≤ m - s := by have := minSwitch_le H (m_sub_mem_switchSet H hsw); omega
      let j := i.val % c
      have hjm : j < m := (Nat.mod_le _ _).trans_lt i.isLt
      have hjs : j < s := (Nat.mod_lt _ hc0).trans_le hcs
      have hB_ij : B i = B ⟨j, hjm⟩ := period_eq_of_mod_eq H.hm hc0 hB_per_c
        (by simp only [j, Nat.mod_mod])
      have hBj : B ⟨j, hjm⟩ ≠ z := fun he => hBi (hB_ij.trans he)
      have hj0 : 0 < j := by
        by_contra hn
        exact hBj ((congrArg B (Fin.ext (show j = 0 by omega))).trans hbz)
      have hj_sw : sw + j < m := by omega
      obtain ⟨hσj, htj⟩ := hns_lt hj0 hjs
      have hst := switch_step_nat H haz hbz hsw0 hj0 hj_sw rfl hσsw hσj htj
      have hpos := (htable hj0 hjm htj).1.mpr hBj
      have hω := hω_nonneg ⟨sw + j, hj_sw⟩
      have hp : 0 < zeta P Pb A B ⟨sw + j, hj_sw⟩ := by
        have he := hst.2
        split_ifs at he <;> omega
      have hBsw := (htable (by omega) hj_sw hst.1).1.mp hp
      have hB_r : B ⟨(i.val + sw) % m, Nat.mod_lt _ H.hm⟩ = B ⟨sw + j, hj_sw⟩ := by
        apply period_eq_of_mod_eq H.hm hc0 hB_per_c
        change ((i.val + sw) % m) % c = (sw + i.val % c) % c
        rw [Nat.mod_mod_of_dvd _ hcm, Nat.add_comm sw, Nat.mod_add_mod]
      rwa [hB_r]
    exact cyclic_period_of_switches H.hm P Q B fun sw hsw => hper_of_dev (hc_step hsw) H.hm
  · have hsw_bits : ∀ {i : Fin m}, 0 < i.val → sigma P Q i.val ≠ 0 →
        B i = B i0 ∧ A i = A i0 ∧ d P Q A B i = 0 ∧ psi A B i = 0 ∧ rho P Pb A B i = 0 := by
      intro i hi0 hsw
      have hAB := (switch_eq_at H (i := i) hi0 hsw).2
      change B i - B i0 = A i - A i0 at hAB
      have hBi : B i = B i0 := by
        rcases H.hA i0 with ha | ha <;> rcases H.hB i0 with hb | hb <;>
          rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB <;> omega
      have hAi : A i = A i0 := by omega
      have hdi : d P Q A B i = 0 := by unfold d; split_ifs <;> [exact sub_eq_zero.mpr hBi; rfl]
      have hpsii : psi A B i = 0 := by unfold psi; rw [hAi, hBi, sub_self]
      have hphii : phi A B i = 0 := by unfold phi; rw [hBi, hAi, sub_self]
      have hrhoi : rho P Pb A B i = 0 := by
        unfold rho; rw [ite_eq_right hi0.ne', hBi, hAi, hphii, hpsii]; ring
      exact ⟨hBi, hAi, hdi, hpsii, hrhoi⟩
    have hρ_shift : ∀ {i j k : Fin m}, 0 < i.val → 0 < j.val → k.val = i.val + j.val →
        sigma P Q i.val ≠ 0 → sigma P Q j.val = 0 → rho P Pb A B k = rho P Pb A B j := by
      intro i j k hi0 hj0 hk_eq hsw_i hnsw_j
      obtain ⟨_, _, hdi, hpsii, hrhoi⟩ := hsw_bits hi0 hsw_i
      have hti : tau P Pb i.val = 0 := by
        exact (sigma_disjoint_tau H i.val).resolve_left hsw_i
      have hσk_ψk : sigma P Q k.val * psi A B k = 0 := by
        by_cases hsw_k : sigma P Q k.val = 0; · simp [hsw_k]
        · rw [(hsw_bits (i := k) (by omega) hsw_k).2.2.2.1, mul_zero]
      have hq := switch_quadratic H (i := i) (j := j) (k := k) hi0 hj0 hk_eq
      simp only [hnsw_j, hdi, hti, hσk_ψk, hpsii, add_zero, zero_mul, sub_zero, mul_zero] at hq
      have hmul : sigma P Q i.val * (rho P Pb A B k - rho P Pb A B j) = 0 := by
        linear_combination hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsw_i)
    have hρ_step_nz : ∀ i : Fin m, rho P Pb A B i ≠ 0 →
        rho P Pb A B ⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ = rho P Pb A B i := by
      intro i hρi
      have hi0 : 0 < i.val := by
        by_contra h0; have : i.val = 0 := by omega
        exact hρi (by rw [show i = i0 from Fin.ext this, rho_zero])
      have hnsw_i : sigma P Q i.val = 0 := by
        by_contra hsw; exact hρi (hsw_bits hi0 hsw).2.2.2.2
      by_cases hlt : i.val + s < m
      · rw [show (⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨i.val + s, hlt⟩
            from Fin.ext (Nat.mod_eq_of_lt hlt)]
        exact hρ_shift (i := is) (j := i) (k := ⟨i.val + s, hlt⟩)
          hs0 hi0 (Nat.add_comm _ _) (by rw [hσs]; decide) hnsw_i
      · have hne_ms : i.val ≠ m - s := fun heq => by rw [heq, hσms] at hnsw_i; omega
        let j := i.val - (m - s)
        have hj : j < m := (Nat.sub_le _ _).trans_lt i.isLt
        rw [show (⟨(i.val + s) % m, Nat.mod_lt _ H.hm⟩ : Fin m) = ⟨j, hj⟩
              from Fin.ext (wrap_sub H.hm i.isLt hs_lt (by omega))]
        have hj0 : 0 < j := by omega
        have hjs : j < s := by omega
        have hms0 : 0 < m - s := Nat.sub_pos_of_lt hs_lt
        have hsum : i.val = (m - s) + j :=
          (Nat.add_sub_of_le (by omega : m - s ≤ i.val)).symm
        have hms_sw : sigma P Q (m - s) ≠ 0 := by rw [hσms]; decide
        exact (hρ_shift (i := ims) (j := ⟨j, hj⟩) (k := i) hms0 hj0
          hsum hms_sw (hns_lt hj0 hjs).1).symm
    let D := rho P Pb A B
    have hρ_step := period_of_nonbase_step H.hm D 0 hρ_step_nz
    have hρ_per_c := cyclic_period_of_step H.hm D (hρ_step H.hm)
    let c := Nat.gcd m s
    have hc0 : 0 < c := Nat.gcd_pos_of_pos_left s H.hm
    have hcm : c ∣ m := Nat.gcd_dvd_left m s
    have hcs : c ≤ s := Nat.le_of_dvd hs0 (Nat.gcd_dvd_right m s)
    have hρ_per_g : HasCyclicPeriod m D g := by
      refine cyclic_period_of_switches H.hm P Q D fun sw hsw i => ?_
      have ⟨hsw0, hswm, hσsw⟩ := mem_switchSet_iff.mp hsw
      have hsw_le : sw ≤ m - s := by have := minSwitch_le H (m_sub_mem_switchSet H hsw); omega
      let j := i.val % c
      have hjm : j < m := (Nat.mod_le _ _).trans_lt i.isLt
      have hjs : j < s := (Nat.mod_lt _ hc0).trans_le hcs
      have hji : D ⟨j, hjm⟩ = D i := period_eq_of_mod_eq H.hm hc0 hρ_per_c
        (by simp only [j, Nat.mod_mod])
      have hj_sw : sw + j < m := by omega
      have hshift : D ⟨sw + j, hj_sw⟩ = D ⟨j, hjm⟩ := by
        by_cases hj0 : j = 0
        · -- The head and every switch have value zero.
          simp only [D, hj0, Nat.add_zero, rho_zero]
          exact (hsw_bits (i := ⟨sw, hswm⟩) hsw0 hσsw).2.2.2.2
        · have hj_pos := Nat.pos_of_ne_zero hj0
          exact hρ_shift (i := ⟨sw, hswm⟩) (j := ⟨j, hjm⟩) (k := ⟨sw + j, hj_sw⟩)
            hsw0 hj_pos rfl hσsw (hns_lt hj_pos hjs).1
      have he : D ⟨(i.val + sw) % m, Nat.mod_lt _ H.hm⟩ = D ⟨sw + j, hj_sw⟩ := by
        apply period_eq_of_mod_eq H.hm hc0 hρ_per_c
        change ((i.val + sw) % m) % c = (sw + i.val % c) % c
        rw [Nat.mod_mod_of_dvd _ hcm, Nat.add_comm sw, Nat.mod_add_mod]
      exact he.trans (hshift.trans hji)
    have hρ_grid0 (i : Fin m) (hi : g ∣ i.val) : rho P Pb A B i = 0 := by
      have he : D i = D i0 := period_eq_of_mod_eq H.hm (g_pos H) hρ_per_g
        (by change i.val % g = 0 % g; rw [Nat.mod_eq_zero_of_dvd hi, Nat.zero_mod])
      exact he.trans (rho_zero P Pb A B H.hm)
    rcases H.hA i0 with ha0 | ha1 <;> rcases H.hB i0 with hb0 | hb1
    · exact absurd (ha0.trans hb0.symm) heq_ab
    · refine ⟨fun _ hm' i => ?_, fun ⟨ha, _⟩ => by omega⟩
      have hB_grid : ∀ j : Fin m, g ∣ j.val → B j = 1 := by
        intro j hdvd
        by_cases hj0 : j.val = 0
        · rw [show j = i0 from Fin.ext hj0, hb1]
        · have hρ0 := hρ_grid0 j hdvd; unfold rho phi psi at hρ0
          rw [ite_eq_right hj0, ha0, hb1] at hρ0
          rcases H.hB j with hB | hB
          · exfalso; rcases H.hA j with hA | hA <;> rcases H.hP j with hP | hP <;>
              rcases H.hPb j with hPb | hPb <;> simp [hA, hB, hP, hPb] at hρ0
          · exact hB
      have hB_off : ∀ j : Fin m, ¬ g ∣ j.val → (B j = 0 ↔ rho P Pb A B j ≤ -2) := by
        intro j hnd
        have hj0 : j.val ≠ 0 := fun h => hnd (h ▸ dvd_zero g)
        have hτ0 := tau_eq_zero_of_not_g_dvd H (Nat.pos_of_ne_zero hj0) j.isLt hnd
        have hPbj : Pb j = P j := by
          rw [tau_of_lt j.isLt] at hτ0; simp only [Fin.eta] at hτ0; omega
        unfold rho phi psi; rw [ite_eq_right hj0, ha0, hb1, hPbj]
        rcases H.hB j with hB | hB <;> rcases H.hA j with hA | hA <;>
          rcases H.hP j with hP | hP <;> simp [hB, hA, hP]
      set j := (⟨(i.val + g) % m, Nat.mod_lt _ hm'⟩ : Fin m)
      have hdiv_iff : g ∣ j.val ↔ g ∣ i.val := by
        have hgm : g ∣ m := g_dvd_m P Q
        change g ∣ (i.val + g) % m ↔ g ∣ i.val
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hgm, Nat.add_mod_right,
          ← Nat.dvd_iff_mod_eq_zero]
      by_cases hdi : g ∣ i.val
      · rw [hB_grid i hdi, hB_grid j (hdiv_iff.mpr hdi)]
      · have hdj : ¬ g ∣ j.val := fun h => hdi (hdiv_iff.mp h)
        have hρeq : rho P Pb A B j = rho P Pb A B i := hρ_per_g hm' i
        have hiff : B j = 0 ↔ B i = 0 := by
          rw [hB_off j hdj, hB_off i hdi, hρeq]
        rcases H.hB i with hBi | hBi <;> rcases H.hB j with hBj | hBj <;> omega
    · refine ⟨fun h10 => absurd ⟨ha1, hb0⟩ h10, fun _ => ⟨?_, hρ_per_g, ?_⟩⟩
      · intro i hdvd
        by_cases hi0 : i.val = 0
        · simpa only [show i = i0 from Fin.ext hi0] using And.intro ha1 hb0
        · have hρ0 := hρ_grid0 i hdvd
          have hρ_val : rho P Pb A B i =
              B i - (A i - 1) + P i * (B i * (1 + A i)) - Pb i * (A i * (1 + B i) - 1) := by
            unfold rho phi psi; rw [ite_eq_right hi0, ha1, hb0]; ring
          rw [hρ_val] at hρ0
          rcases H.hA i with hA | hA <;> rcases H.hB i with hB | hB
          · exfalso; rcases H.hPb i with hPb | hPb <;> simp [hA, hB, hPb] at hρ0
          · exfalso; rcases H.hP i with hP | hP <;> rcases H.hPb i with hPb | hPb <;>
              simp [hA, hB, hP, hPb] at hρ0
          · exact ⟨hA, hB⟩
          · exfalso
            have hPb_1 : P i = 0 ∧ Pb i = 1 := by
              rcases H.hP i with hP | hP <;> rcases H.hPb i with hPb | hPb <;>
                simp [hA, hB, hP, hPb] at hρ0 ⊢
            have hτi : tau P Pb i.val ≠ 0 := by
              rw [tau_of_lt i.isLt]; simp only [Fin.eta]; rw [hPb_1.1, hPb_1.2]; decide
            obtain ⟨hlo, hhi⟩ := disc_bounds H (Nat.pos_of_ne_zero hi0) i.isLt hτi
            change 2 * s < i.val at hlo
            change i.val < m - 2 * s at hhi
            have hBs_head : B is = B i0 := (hsw_bits (i := is) hs0 (by rw [hσs]; decide)).1
            have h6 := (six_slots H hσs hBs_head
              (j := i.val - s) (k := i.val) (l := i.val + s)
              (by omega) (by omega) (by omega) (by omega)).1 hτi
            have he : i.val - s + minSwitch H = i.val := by
              change i.val - s + s = i.val
              omega
            have ht : tau P Pb (i.val - s + minSwitch H) ≠ 0 := by rwa [he]
            have hσ_im : sigma P Q (i.val - s) = -1 :=
              (disc_neighbors H hσs (j := i.val - s) (by omega) (by omega) ht).2.2.1
            have hjm : i.val - s < m := (Nat.sub_le _ _).trans_lt i.isLt
            have hsj : sigma P Q (i.val - s) ≠ 0 := by rw [hσ_im]; decide
            have hj0 : 0 < i.val - s := by omega
            have hB_im : B ⟨i.val - s, hjm⟩ = 0 :=
              (hsw_bits (i := ⟨i.val - s, hjm⟩) hj0 hsj).1.trans hb0
            simp only [Fin.eta] at h6
            rw [hB_im, hB] at h6
            exact absurd h6.1 (by decide)
      · intro i hnd
        have hi0 : i.val ≠ 0 := fun h => hnd (h ▸ dvd_zero g)
        have hτ0 := tau_eq_zero_of_not_g_dvd H (Nat.pos_of_ne_zero hi0) i.isLt hnd
        have hPbi : Pb i = P i := by
          rw [tau_of_lt i.isLt] at hτ0; simp only [Fin.eta] at hτ0; omega
        unfold rho phi psi; rw [ite_eq_right hi0, ha1, hb0, hPbi]; ring
    · exact absurd (ha1.trans hb1.symm) heq_ab

/-- `lem:switch-period` (`subsec:switches`). -/
theorem lem_switch_period {m : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) :
    let i0 : Fin m := ⟨0, H.hm⟩; let g := switchGcd m P Q
    (¬ (A i0 = 1 ∧ B i0 = 0) → HasCyclicPeriod m B g) ∧
    (A i0 = 1 ∧ B i0 = 0 →
      (∀ i : Fin m, g ∣ i.val → A i = 1 ∧ B i = 0) ∧
      HasCyclicPeriod m (rho P Pb A B) g ∧
      (∀ i : Fin m, ¬ g ∣ i.val → rho P Pb A B i = (1 + P i) * (1 + B i - A i))) := by
  by_cases hσs : sigma P Q (minSwitch H) = 1
  · exact lem_switch_period_pos H hσs
  · have hσs' : sigma Q P (minSwitch H.swap) = 1 := by
      have hS_eq : switchSet Q P = switchSet P Q := by
        ext i; simp only [mem_switchSet_iff, sigma]; split_ifs <;> omega
      have hs_eq : minSwitch H.swap = minSwitch H := by simp [minSwitch, hS_eq]
      rw [hs_eq]
      have hvals := sigma_vals H (minSwitch H)
      have hne : sigma P Q (minSwitch H) ≠ 0 := (mem_switchSet_iff.mp (minSwitch_mem H)).2.2
      have hneg1 : sigma P Q (minSwitch H) = -1 := by omega
      have hs_lt := (mem_switchSet_iff.mp (minSwitch_mem H)).2.1
      rw [sigma_of_lt hs_lt] at hneg1 ⊢; omega
    have hsw := lem_switch_period_pos H.swap hσs'
    have hg_eq : switchGcd m Q P = switchGcd m P Q := by
      have hS_eq : switchSet Q P = switchSet P Q := by
        ext i; simp only [mem_switchSet_iff, sigma]; split_ifs <;> omega
      simp [switchGcd, hS_eq]
    have hrho_eq : rho Q Qb A B = rho P Pb A B := by
      funext i
      by_cases hi0 : i.val = 0
      · simp [rho, hi0]
      · have hp := H.hpair i
        have hQb : Qb i = Q i + Pb i - P i := by omega
        have hlin := switch_linear H i (Nat.pos_of_ne_zero hi0)
        rw [sigma_of_lt i.isLt] at hlin
        simp only [Fin.eta] at hlin
        calc
          rho Q Qb A B i = rho P Pb A B i + (Q i - P i) * (phi A B i - psi A B i) := by
            simp only [rho, hi0, ite_false, hQb]
            ring
          _ = rho P Pb A B i := by rw [hlin, add_zero]
    dsimp only at hsw ⊢
    rw [hg_eq, hrho_eq] at hsw
    refine ⟨hsw.1, fun h10 => ?_⟩
    obtain ⟨hgrid, hper, hoff⟩ := hsw.2 h10
    refine ⟨hgrid, hper, fun i hnd => ?_⟩
    rw [hoff i hnd]
    have hσ0 : Q i = P i := by
      by_contra hne
      have hi0 : 0 < i.val := by
        by_contra h0; have : i.val = 0 := by omega
        have : i = ⟨0, H.hm⟩ := Fin.ext this
        rw [this, H.hP0, H.hQ0] at hne; exact hne rfl
      exact hnd (g_dvd_mem_switchSet (mem_switchSet_iff.mpr ⟨hi0, i.isLt, by
        rw [sigma_of_lt i.isLt]; simp only [Fin.eta]; omega⟩))
    rw [hσ0]

end SwitchPeriod

end SkewRibbonTensor.FirstColumn
