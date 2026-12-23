/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-fourier/lean/SkewRibbonFourier/Nonpalindromic.lean
-- (`inner_nonpal_of_bits` is the second half of `inner_nonpal`; the assembly of
-- `common_inner_fourier` follows `common_inner_nonpal`)
import SkewRibbonFourier.Grid.ColumnPeriod
import SkewRibbonFourier.Grid.GridDivisors
import SkewRibbonFourier.Grid.Data
import SkewRibbonFourier.Grid.GridLemma
import SkewRibbonFourier.Nonpalindromic

/-!
# The grid period and the common inner factor

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:joins` (the proof of
`thm:common-inner`).

`grid_period_T`: the bits of the rows off `Tℤ` have cyclic period `T`, the stable value of the chain
`Tseq`, by induction along the chain using `lem:grid` for each supported shift below `m - T_n`.
`per_of_columns_and_grid`: columns of period `T` off `dℤ` and rows of period `T` give a common word
of period `d T` off `d T ℤ` on `ℤ/N`.  `common_inner_fourier` assembles `thm:common-inner` with the
nonpalindromic clauses, conditional on `ColumnDiffConstantStmt` (`lem:column-comparison`).

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings SkewRibbonClock SkewRibbonAYB Finset

section Rows

variable {m p T : ℕ} {R : ℕ → K} {Fr : Finset ℕ}

/-- `Per` for a row set, in membership form. -/
theorem per_iff_mem {t : ℕ} :
    Per m Fr T t ↔ ∀ x, 0 < x → x < m → ¬ T ∣ x → ((x + t) % m ∈ Fr ↔ x ∈ Fr) := by
  unfold Per
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact sgn_eq_iff

theorem Tseq_dvd_of_le {n k : ℕ} (hkn : k ≤ n) : Tseq m p R n ∣ Tseq m p R k := by
  induction n, hkn using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => exact (Tseq_succ_dvd n).trans ih

/-- A shift `i` divisible by `T`, with both `i` and `m - i` comparing rows off `Tℤ` without
wrapping, preserves the rows cyclically. -/
theorem per_of_two_grid {i : ℕ} (hTm : T ∣ m) (hTi : T ∣ i) (him : i < m)
    (h1 : ∀ j, 0 < j → ¬ T ∣ j → j + i < m → (j ∈ Fr ↔ j + i ∈ Fr))
    (h2 : ∀ j, 0 < j → ¬ T ∣ j → j + (m - i) < m → (j ∈ Fr ↔ j + (m - i) ∈ Fr)) :
    Per m Fr T i := by
  rw [per_iff_mem]
  intro x hx0 hxm hTx
  by_cases hxi : x + i < m
  · rw [Nat.mod_eq_of_lt hxi]
    exact (h1 x hx0 hTx hxi).symm
  · have hy : (x + i) % m = x + i - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hTmi : T ∣ m - i := Nat.dvd_sub hTm hTi
    have hy0 : 0 < x + i - m := by
      by_contra h
      have : x = m - i := by omega
      exact hTx (this ▸ hTmi)
    have hTy : ¬ T ∣ x + i - m := by
      intro h
      apply hTx
      have := Nat.dvd_add h hTmi
      rwa [show x + i - m + (m - i) = x by omega] at this
    rw [hy]
    have := h2 (x + i - m) hy0 hTy (by omega)
    rw [show x + i - m + (m - i) = x by omega] at this
    exact this

/-- Comparing rows off `Tℤ` at the single shift `T` without wrapping gives period `T`. -/
theorem per_T_of_grid (hTm : T ∣ m) (hT0 : 0 < T)
    (h : ∀ j, 0 < j → ¬ T ∣ j → j + T < m → (j ∈ Fr ↔ j + T ∈ Fr)) : Per m Fr T T := by
  have hred : ∀ x, x < m → ¬ T ∣ x → (x ∈ Fr ↔ x % T ∈ Fr) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hxm hTx
      by_cases hxT : x < T
      · rw [Nat.mod_eq_of_lt hxT]
      · have hx0 : 0 < x - T := by
          by_contra hh
          exact hTx (by rw [show x = T by omega])
        have hTx' : ¬ T ∣ x - T := fun hd => hTx (by
          have := Nat.dvd_add hd (dvd_refl T)
          rwa [Nat.sub_add_cancel (by omega)] at this)
        have e := h (x - T) hx0 hTx' (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        have hmod : (x - T) % T = x % T := by
          conv_rhs => rw [show x = (x - T) + T by omega, Nat.add_mod_right]
        rw [← e, ih (x - T) (by omega) (by omega) hTx', hmod]
  rw [per_iff_mem]
  intro x hx0 hxm hTx
  obtain ⟨a0, aN, aT⟩ := Per.shift_mem hTm (dvd_refl T) hxm hTx
  rw [hred _ aN aT, hred x hxm hTx, Nat.mod_mod_of_dvd _ hTm, Nat.add_mod_right]

/-- The induction step along the chain: if the rows have period `t` (with `T ∣ t ∣ m`), every
supported shift `i < m - t` preserves them (by `lem:grid`, with the destinations reduced by `t`),
so the rows have the period `gcd(t, supported i < m - t)`. -/
theorem per_gcd_step (hm : 0 < m) (hTm : T ∣ m) {t : ℕ} (hTt : T ∣ t) (ht0 : 0 < t)
    (htm : t ∣ m) (hper : Per m Fr T t)
    (hgrid : ∀ i j, 0 < i → i < m - T → R i ≠ 0 → 0 < j → ¬ T ∣ j → j + i < m →
      (j ∈ Fr ↔ j + i ∈ Fr))
    (hstab : ∀ i, 1 ≤ i → i ≤ m - T → ¬ T ∣ i → R i = 0) :
    Per m Fr T (Nat.gcd t ((suppBelow m t R).gcd id)) := by
  obtain ⟨t₀, ht₀0, hTt₀, hP0, hmin⟩ := exists_least Fr hm hTm
  have hTle : T ≤ t := Nat.le_of_dvd ht0 hTt
  have hTi : ∀ i ∈ suppBelow m t R, T ∣ i := by
    intro i hi
    obtain ⟨hi0, hi1, hRi⟩ := mem_suppBelow.mp hi
    by_contra hnd
    exact hRi (hstab i hi0 (by omega) hnd)
  have key : ∀ i ∈ suppBelow m t R, Per m Fr T i := by
    intro i hi
    obtain ⟨hi0, hi1, hRi⟩ := mem_suppBelow.mp hi
    rw [per_iff_mem]
    intro x hx0 hxm hTx
    have hx'0 : 0 < x % t := by
      rcases Nat.eq_zero_or_pos (x % t) with h | h
      · exact absurd (hTt.trans (Nat.dvd_of_mod_eq_zero h)) hTx
      · exact h
    have hx't : x % t < t := Nat.mod_lt _ ht0
    have hTx' : ¬ T ∣ x % t := by
      intro h
      apply hTx
      have := Nat.dvd_add h (hTt.trans (Dvd.intro _ rfl : t ∣ t * (x / t)))
      rwa [Nat.mod_add_div] at this
    have g := hgrid i (x % t) hi0 (by omega) hRi hx'0 hTx' (by omega)
    have hxm' : x % t < m := by omega
    have e1 : sgn Fr x = sgn Fr (x % t) :=
      hper.eq_of_modEq hTm hTt hx0 hxm hx'0 hxm' hTx (Nat.mod_modEq x t).symm
    obtain ⟨a0, aN, aT⟩ := Per.shift_mem hTm (hTi i hi) hxm hTx
    have hab : (x + i) % m ≡ x % t + i [MOD t] :=
      ((Nat.mod_modEq (x + i) m).of_dvd htm).trans
        (((Nat.mod_modEq x t).symm).add_right i)
    have e2 : sgn Fr ((x + i) % m) = sgn Fr (x % t + i) :=
      hper.eq_of_modEq hTm hTt a0 aN (by omega) (by omega) aT hab
    have := (sgn_eq_iff.mp e2).trans g.symm
    exact this.trans (sgn_eq_iff.mp e1).symm
  have hdvd : t₀ ∣ Nat.gcd t ((suppBelow m t R).gcd id) :=
    Nat.dvd_gcd (hmin t hTt hper)
      (Finset.dvd_gcd_iff.mpr fun i hi => hmin i (hTi i hi) (key i hi))
  exact Per.of_dvd hTm hP0 hTt₀ hdvd

/-- The rows have period `p = gcd(m, S)`: the base of the induction along the chain, for a set `S`
of supported rows, closed under `i ↦ m - i`, all divisible by `T`, with `3 T ≤ m`. -/
theorem per_base (S : Finset ℕ) (hTm : T ∣ m) (hT0 : 0 < T) (h3 : 3 * T ≤ m)
    (hSlt : ∀ i ∈ S, 0 < i ∧ i < m) (hSsymm : ∀ i ∈ S, m - i ∈ S)
    (hSsupp : ∀ i ∈ S, R i ≠ 0) (hTS : ∀ i ∈ S, T ∣ i)
    (hgrid : ∀ i j, 0 < i → i < m - T → R i ≠ 0 → 0 < j → ¬ T ∣ j → j + i < m →
      (j ∈ Fr ↔ j + i ∈ Fr)) :
    Per m Fr T (Nat.gcd m (S.gcd id)) := by
  have hTp : T ∣ Nat.gcd m (S.gcd id) :=
    Nat.dvd_gcd hTm (Finset.dvd_gcd_iff.mpr hTS)
  by_cases hmem : m - T ∈ S
  · have hTS' : T ∈ S := by
      have := hSsymm _ hmem
      rwa [show m - (m - T) = T by omega] at this
    have hpT : Nat.gcd m (S.gcd id) ∣ T := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hTS')
    rw [Nat.dvd_antisymm hpT hTp]
    exact per_T_of_grid hTm hT0 fun j hj hTj hjT =>
      hgrid T j hT0 (by omega) (hSsupp T hTS') hj hTj hjT
  · have hm : 0 < m := by omega
    obtain ⟨t₀, ht₀0, hTt₀, hP0, hmin⟩ := exists_least Fr hm hTm
    have hPi : ∀ i ∈ S, Per m Fr T i := by
      intro i hi
      obtain ⟨hi0, him⟩ := hSlt i hi
      have hTmi : T ∣ m - i := Nat.dvd_sub hTm (hTS i hi)
      have hlt : ∀ i ∈ S, i < m - T := by
        intro i hi
        obtain ⟨hi0, him⟩ := hSlt i hi
        have h1 : T ∣ m - i := Nat.dvd_sub hTm (hTS i hi)
        have h2 : T ≤ m - i := Nat.le_of_dvd (by omega) h1
        have h3 : i ≠ m - T := fun h => hmem (h ▸ hi)
        omega
      have hmi := hSsymm i hi
      refine per_of_two_grid hTm (hTS i hi) him ?_ ?_
      · intro j hj hTj hji
        exact hgrid i j hi0 (hlt i hi) (hSsupp i hi) hj hTj hji
      · intro j hj hTj hji
        exact hgrid (m - i) j (by omega) (hlt _ hmi) (hSsupp _ hmi) hj hTj hji
    have hdvd : t₀ ∣ Nat.gcd m (S.gcd id) :=
      Nat.dvd_gcd (hmin m hTm Per.self_N)
        (Finset.dvd_gcd_iff.mpr fun i hi => hmin i (hTS i hi) (hPi i hi))
    exact Per.of_dvd hTm hP0 hTt₀ hdvd

/-- The rows off `Tℤ` have cyclic period `T`, the stable value of the chain `Tseq m p R` with
`p = gcd(m, S)` (`proof of thm:common-inner`, the common bits `c_{dj}` for `T ∤ j`). -/
theorem grid_period_T_abs (S : Finset ℕ) {n : ℕ} (hTn : Tseq m p R n = T)
    (hp : p = Nat.gcd m (S.gcd id))
    (hm : 0 < m) (hTm : T ∣ m) (hT0 : 0 < T) (h3 : 3 * T ≤ m)
    (hSlt : ∀ i ∈ S, 0 < i ∧ i < m) (hSsymm : ∀ i ∈ S, m - i ∈ S)
    (hSsupp : ∀ i ∈ S, R i ≠ 0) (hTS : ∀ i ∈ S, T ∣ i)
    (hpm : p ∣ m) (hp0 : 0 < p)
    (hstab : ∀ i, 1 ≤ i → i ≤ m - T → ¬ T ∣ i → R i = 0)
    (hgrid : ∀ i j, 0 < i → i < m - T → R i ≠ 0 → 0 < j → ¬ T ∣ j → j + i < m →
      (j ∈ Fr ↔ j + i ∈ Fr)) :
    Per m Fr T T := by
  have hall : ∀ k, k ≤ n → Per m Fr T (Tseq m p R k) := by
    intro k hk
    induction k with
    | zero => rw [Tseq_zero, hp]; exact per_base S hTm hT0 h3 hSlt hSsymm hSsupp hTS hgrid
    | succ k ih =>
      have hTk : T ∣ Tseq m p R k := hTn ▸ Tseq_dvd_of_le (by omega : k ≤ n)
      rw [Tseq_succ]
      exact per_gcd_step hm hTm hTk (Tseq_pos hp0 k) (Tseq_dvd_m hpm k) (ih (by omega)) hgrid hstab
  have := hall n le_rfl
  rwa [hTn] at this

end Rows

section Assemble

/-- The rows `0 < j < m` whose grid position `d j` is a cut of `F`. -/
def rowSet (d m : ℕ) (F : Finset ℕ) : Finset ℕ := (Ioo 0 m).filter fun j => d * j ∈ F

theorem mem_rowSet {d m : ℕ} {F : Finset ℕ} {j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    j ∈ rowSet d m F ↔ d * j ∈ F := by
  unfold rowSet
  simp [hj0, hjm]

/-- A multiple of a cyclic column period is a cyclic column period. -/
theorem colPeriodic_of_dvd {d m L t : ℕ} {F : Finset ℕ} (hm : 0 < m)
    (hL : ColPeriodic d m F L) (hLt : L ∣ t) : ColPeriodic d m F t := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [colPeriodic_iff] at hL ⊢
  have h := (natCast_mem_cycStab_iff (g := colBit d F) (Q := fun u => 0 < u ∧ u < d) L).mpr hL
  obtain ⟨c, rfl⟩ := hLt
  refine (natCast_mem_cycStab_iff (g := colBit d F) (Q := fun u => 0 < u ∧ u < d) _).mp ?_
  have e : ((L * c : ℕ) : ZMod m) = c • (L : ZMod m) := by
    rw [nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rw [e]
  exact nsmul_mem h c

/-- Reduction of a grid position modulo `N = d m`. -/
theorem mod_grid {d m u a : ℕ} (hm : 0 < m) (hu : u < d) :
    (u + d * a) % (d * m) = u + d * (a % m) := by
  have h1 : u + d * a = (u + d * (a % m)) + (a / m) * (d * m) := by
    conv_lhs => rw [← Nat.mod_add_div a m]
    ring
  rw [h1, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  have : a % m + 1 ≤ m := Nat.mod_lt a hm
  calc u + d * (a % m) < d + d * (a % m) := by omega
    _ = d * (a % m + 1) := by ring
    _ ≤ d * m := Nat.mul_le_mul_left d this

/-- Columns of period `T` off `dℤ` and rows of period `T` give a word of period `d T` off
`d T ℤ`, common to `F` and `H'`. -/
theorem per_of_columns_and_grid {N d m T : ℕ} {F H' : Finset ℕ} (hN : N = d * m) (hd : 0 < d)
    (hm : 0 < m) (hTm : T ∣ m)
    (hoff : ∀ k, 0 < k → k < N → ¬ d ∣ k → (k ∈ F ↔ k ∈ H'))
    (hgridoff : ∀ j, 0 < j → j < m → ¬ T ∣ j → (d * j ∈ F ↔ d * j ∈ H'))
    (hcol : ColPeriodic d m F T) (hrow : Per m (rowSet d m F) T T) :
    (∀ k, 0 < k → k < N → ¬ d * T ∣ k → sgn F k = sgn H' k) ∧ Per N F (d * T) (d * T) := by
  subst hN
  have hrow' := per_iff_mem.mp hrow
  constructor
  · intro k hk0 hkN hn
    rw [sgn_eq_iff]
    by_cases hdk : d ∣ k
    · obtain ⟨j, rfl⟩ := hdk
      have hj0 : 0 < j := Nat.pos_of_mul_pos_left hk0
      have hjm : j < m := (Nat.mul_lt_mul_left hd).mp hkN
      exact hgridoff j hj0 hjm fun h => hn (Nat.mul_dvd_mul_left d h)
    · exact hoff k hk0 hkN hdk
  · intro k hk0 hkN hn
    rw [sgn_eq_iff]
    obtain ⟨u, j, rfl, hu, hj⟩ : ∃ u j, k = u + d * j ∧ u < d ∧ j < m :=
      ⟨k % d, k / d, (Nat.mod_add_div k d).symm, Nat.mod_lt _ hd,
        (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm m d]; exact hkN)⟩
    have hshift : (u + d * j + d * T) % (d * m) = u + d * ((j + T) % m) := by
      rw [← mod_grid hm hu]
      congr 1
      rw [Nat.mul_add]; ring
    rw [hshift]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [zero_add] at hk0 hn ⊢
      have hj0 : 0 < j := Nat.pos_of_mul_pos_left hk0
      have hTj : ¬ T ∣ j := fun h => hn (Nat.mul_dvd_mul_left d h)
      obtain ⟨a0, aN, aT⟩ := Per.shift_mem hTm (dvd_refl T) hj hTj
      have := hrow' j hj0 hj hTj
      rwa [mem_rowSet a0 aN, mem_rowSet hj0 hj] at this
    · have hu0' : 0 < u := Nat.pos_of_ne_zero hu0
      have := hcol u j hu0' hu hj
      unfold colBit at this
      by_cases h1 : u + d * ((j + T) % m) ∈ F <;> by_cases h2 : u + d * j ∈ F <;>
        simp [h1, h2] at this ⊢

end Assemble

section Facts

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

theorem GridData.pos_N (hg : GridData N d m F H bt) : 0 < N := by
  rw [hg.N_eq]
  have := hg.three_d
  have := hg.three_m
  positivity

end Facts

section Input

/-- (S2) `lem:column-comparison` with `eq:first-diagonal`: at a supported shift `k` below which
every supported shift preserves the columns, the column bit differences at shift `k` are constant.
This is the one statement of the Fourier route that the closing argument takes as a hypothesis. -/
def ColumnDiffConstantStmt : Prop :=
  ∀ (N d m : ℕ) (F H : Finset ℕ) (bt : ZMod N → ℤ), GridData N d m F H bt →
    ∀ k, 0 < k → k < m → Rcoef d F H k ≠ 0 →
      (∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
        colBit d F u (j + i) = colBit d F u j) →
      ∀ u j j', 0 < u → u < d → j + k < m → j' + k < m →
        colBit d F u (j + k) - colBit d F u j = colBit d F u (j' + k) - colBit d F u j'

end Input

section Core

variable {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}

theorem cutInd_eq_iff {k : ℕ} (hk : k < N) {S S' : Finset ℕ} :
    cutInd N S (k : ZMod N) = cutInd N S' (k : ZMod N) ↔ (k ∈ S ↔ k ∈ S') := by
  rw [cutInd_natCast hk, cutInd_natCast hk]
  by_cases h1 : k ∈ S <;> by_cases h2 : k ∈ S' <;> simp [h1, h2]

/-- The agreement of `F` and `H` off `dℤ` and at the rows off the divisors of `S`. -/
theorem agree_off (hg : GridData N d m F H bt) {k : ℕ} (hkN : k < N)
    (hdk : ¬ d ∣ k) : (k ∈ F ↔ k ∈ H) := by
  have : NeZero N := ⟨hg.pos_N.ne'⟩
  have hv := hg.a_off (k : ZMod N) (by rwa [ZMod.val_natCast_of_lt hkN])
  exact (cutInd_eq_iff hkN).mp (by unfold vFun at hv; linarith)

theorem agree_row (hg : GridData N d m F H bt) {T : ℕ} (hTS : ∀ i ∈ Sset N d m F H, T ∣ i)
    {j : ℕ} (hj0 : 0 < j) (hjm : j < m) (hTj : ¬ T ∣ j) : (d * j ∈ F ↔ d * j ∈ H) := by
  have : NeZero N := ⟨hg.pos_N.ne'⟩
  have hdl : 0 < d := by have := hg.three_d; omega
  have hlt : d * j < N := by rw [hg.N_eq]; exact Nat.mul_lt_mul_of_pos_left hjm hdl
  have hv : vFun N F H ((d * j : ℕ) : ZMod N) = 0 := by
    by_contra hne
    exact hTj (hTS j (mem_Sset.mpr ⟨hj0, hjm, hne⟩))
  exact (cutInd_eq_iff hlt).mp (by unfold vFun at hv; linarith)

/-- The closing argument up to the common word: a stable `T` with the period `d T` off `d T ℤ`
on `ℤ/N`. -/
theorem joins_core (J : ColumnDiffConstantStmt) (hg : GridData N d m F H bt) (hne : H ≠ F) :
    ∃ T, 0 < T ∧ T ∣ m ∧ 3 * T ≤ m ∧
      (∀ k, 0 < k → k < N → ¬ d * T ∣ k → sgn F k = sgn H k) ∧ Per N F (d * T) (d * T) := by
  classical
  have hd0 : 0 < d := by have := hg.three_d; omega
  have hm0 : 0 < m := by have := hg.three_m; omega
  set S := Sset N d m F H with hSdef
  have hSne : S.Nonempty := Sset_nonempty hg hne
  have hSlt : ∀ i ∈ S, 0 < i ∧ i < m := fun i hi => by
    obtain ⟨a, b, _⟩ := mem_Sset.mp hi; exact ⟨a, b⟩
  have hSsupp : ∀ i ∈ S, Rcoef d F H i ≠ 0 := fun i hi => by
    exact Sset_supported hg hi
  have hSsymm : ∀ i ∈ S, m - i ∈ S := fun i hi => Sset_symm hg hi
  have hSfix : ∀ i ∈ S, 2 * i ≠ m := fun i hi => Sset_no_fixed hg hi
  set p := Nat.gcd m (S.gcd id) with hpdef
  have h3p : 3 * p ≤ m := three_mul_Sgcd_le hg hne
  have hp0 : 0 < p := Nat.gcd_pos_of_pos_left _ hm0
  have hpm : p ∣ m := Nat.gcd_dvd_left _ _
  have hpS : ∀ i ∈ S, p ∣ i := fun i hi => (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hi)
  obtain ⟨hCP, hL⟩ := column_period (N := N) (J N d m F H bt hg) hSsupp hSne hSsymm hSfix
  have hex : ∃ t, 0 < t ∧ ColPeriodic d m F t := ⟨p, hp0, hCP⟩
  have hLleast : IsLeast {t | 0 < t ∧ ColPeriodic d m F t} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩
  obtain ⟨hLp, hcut⟩ := hL _ hLleast
  have hLcol : ColPeriodic d m F (Nat.find hex) := (Nat.find_spec hex).2
  obtain ⟨T, n, hTn, -, hT0, hLT, hTp, hstab⟩ :=
    exists_stable_chain (R := Rcoef d F H) hpm hLp hp0
      hcut
  have hTm : T ∣ m := hTp.trans hpm
  have hTle : T ≤ p := Nat.le_of_dvd hp0 hTp
  have h3T : 3 * T ≤ m := by omega
  have hTS : ∀ i ∈ S, T ∣ i := fun i hi => hTp.trans (hpS i hi)
  have hgrid : ∀ i j, 0 < i → i < m - T → Rcoef d F H i ≠ 0 → 0 < j → ¬ T ∣ j → j + i < m →
      (j ∈ rowSet d m F ↔ j + i ∈ rowSet d m F) := by
    intro i j hi hiT hRi hj hTj hji
    rw [mem_rowSet hj (by omega), mem_rowSet (by omega) hji]
    exact lem_grid hg hT0 hTm h3T hTS hstab hi hiT hRi hj hTj hji
  have hrow : Per m (rowSet d m F) T T :=
    grid_period_T_abs S hTn rfl hm0 hTm hT0 h3T hSlt hSsymm hSsupp hTS hpm hp0 hstab hgrid
  have hcol : ColPeriodic d m F T := colPeriodic_of_dvd hm0 hLcol hLT
  obtain ⟨h1, h2⟩ := per_of_columns_and_grid hg.N_eq hd0 hm0 hTm
    (fun k hk0 hkN hdk => agree_off hg hkN hdk)
    (fun j hj0 hjm hTj => agree_row hg hTS hj0 hjm hTj) hcol hrow
  exact ⟨T, hT0, hTm, h3T, h1, h2⟩

end Core

section Final

/-- The inner ribbon is nonpalindromic when `F` has different bits at some `u < T` and `N - u`. -/
theorem inner_nonpal_of_bits {N m T u : ℕ} {F A E : Finset ℕ} (hm : 0 < m) (hu0 : 0 < u)
    (huT : u < T) (hmT : m * T = N) (hE : IsCutSet T E) (hFeq : F = compCuts m A T E)
    (hbits : ¬ (u ∈ F ↔ N - u ∈ F)) : revCuts T E ≠ E := by
  have hT0 : 0 < T := by omega
  have hTN : T ∣ N := hmT ▸ dvd_mul_left T m
  have hNT : T ≤ N := Nat.le_of_dvd (by rw [← hmT]; exact Nat.mul_pos hm hT0) hTN
  have huN : u < N := by omega
  have hTu : ¬ T ∣ u := fun h => absurd (Nat.le_of_dvd hu0 h) (by omega)
  have hTNu : ¬ T ∣ N - u := by
    intro h
    have := Nat.dvd_sub hTN h
    rw [show N - (N - u) = u by omega] at this
    exact hTu this
  have hmod : (N - u) % T = T - u := by
    obtain ⟨q, hq⟩ : ∃ q, q = T * (m - 1) := ⟨_, rfl⟩
    have hNq : N = q + T := by
      rw [hq, ← hmT]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have : N - u = (T - u) + T * (m - 1) := by omega
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : u ∈ F ↔ u ∈ E := by
    rw [hFeq, mem_compCuts_of_not_dvd hT0 hE hTu (by rw [← hmT] at huN; omega),
      Nat.mod_eq_of_lt huT]
  have h2 : N - u ∈ F ↔ T - u ∈ E := by
    rw [hFeq, mem_compCuts_of_not_dvd hT0 hE hTNu (by omega), hmod]
  intro hrev
  have h3 := mem_revCuts_iff (S := E) (N := T) hu0 huT.le
  rw [hrev] at h3
  exact hbits (h1.trans (h3.trans h2.symm))

/-- `thm:common-inner` with the nonpalindromic clauses, by the Fourier route, conditional on
`ColumnDiffConstantStmt` (`lem:column-comparison`). -/
theorem common_inner_fourier (J : ColumnDiffConstantStmt) : CommonInnerNonpalStatement := by
  intro N F H hF hH hG hne hrev
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      have h1 : F = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hF hx); omega)
      have h2 : H = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hH hx); omega)
      exact hne (h2.trans h1.symm)
    · exact h0
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨H', hH', d, m, bt, hg⟩ := gridData_of_G_eq hF hH hG hne hrev
  have hH'cut : IsCutSet N H' := by
    rcases hH' with h | h
    · rw [h]; exact hH
    · rw [h]; exact SkewRibbonClock.revCuts_isCutSet hH
  have hG' : G N F = G N H' := by
    rcases hH' with h | h
    · rw [h]; exact hG
    · rw [h]; exact hG.trans (G_rev N hH).symm
  have hH'F : H' ≠ F := by
    rcases hH' with h | h
    · rw [h]; exact hne
    · intro hHF
      apply hrev
      have := congrArg (revCuts N) (h.symm.trans hHF)
      rw [SkewRibbonClock.revCuts_revCuts hH] at this
      exact this
  have hN : 0 < N := hN0
  have hd3 := hg.three_d
  obtain ⟨T, hT0, hTm, h3T, ha, hper⟩ := joins_core J hg hH'F
  have he : 0 < d * T := Nat.mul_pos (by omega) hT0
  have he3 : 3 ≤ d * T := le_trans hd3 (Nat.le_mul_of_pos_right d hT0)
  have hen : d * T ∣ N := by
    obtain ⟨c, hc⟩ := hTm
    exact ⟨c, by rw [hg.N_eq, hc]; ring⟩
  obtain ⟨-, -, A, Z, E, hA, hZ, hE, hFeq, hHeq⟩ :=
    sharedInner_of_per hN hF hH'cut he hen ha hper
  have hmT : N / (d * T) * (d * T) = N := Nat.div_mul_cancel hen
  have h3N : 3 * (d * T) ≤ N := by
    rw [hg.N_eq]
    calc 3 * (d * T) = d * (3 * T) := by ring
      _ ≤ d * m := Nat.mul_le_mul_left d h3T
  have hm3 : 3 ≤ N / (d * T) := (Nat.le_div_iff_mul_le he).mpr (by linarith)
  have hm0 : 0 < N / (d * T) := by omega
  have heN : d * T < N := by omega
  have hmN : N / (d * T) < N := Nat.div_lt_self hN (by omega)
  have hAZ : A ≠ Z := by
    intro h
    apply hH'F
    rw [hFeq, hHeq, h]
  have hGAZ : G (N / (d * T)) A = G (N / (d * T)) Z := by
    have h1 := G_compCuts he hA hE
    have h2 := G_compCuts he hZ hE
    rw [hmT] at h1 h2
    rw [hFeq, hHeq, h1, h2] at hG'
    exact Psi_injective he hE hG'
  obtain ⟨hAn, hZn⟩ := outer_nonpal hF hH'cut hG' hmT he hE hA hZ hFeq hHeq hAZ
  -- the inner ribbon: an active residue `u` gives different bits at `u` and `N - u`
  have hB0 : bt 0 = 0 := by
    have := hg.bt_odd 0
    simp only [neg_zero] at this
    linarith
  have hbne : ∃ x, bt x ≠ 0 := by
    by_contra h
    push Not at h
    exact hg.bt_ne (funext h)
  obtain ⟨u, hu0, hud, hu⟩ := exists_small_nonzero hN (by omega) hB0 hbne hg.bt_least.1.2
  have huN : u < N := by nlinarith
  have hdu : ¬ d ∣ (u : ZMod N).val := by
    rw [ZMod.val_natCast_of_lt huN]
    intro h
    exact absurd (Nat.le_of_dvd hu0 h) (by omega)
  have hbu := hg.b_off (u : ZMod N) hdu
  rw [← hbu] at hu
  have hdvd : ¬ d ∣ N - u := fun h => by
    have := Nat.dvd_sub (hg.N_eq ▸ dvd_mul_right d m) h
    rw [show N - (N - u) = u by omega] at this
    exact absurd (Nat.le_of_dvd hu0 this) (by omega)
  have hbits : ¬ (u ∈ F ↔ N - u ∈ F) := by
    intro hiff
    apply hu
    unfold uFun
    rw [cutInd_neg_natCast hH'cut huN, cutInd_natCast huN]
    have := agree_off hg (by omega : N - u < N) hdvd
    by_cases h1 : u ∈ F
    · have h2 := hiff.mp h1
      have h3 := this.mp h2
      simp [h1, h3]
    · have h2 : N - u ∉ F := fun h => h1 (hiff.mpr h)
      have h3 : N - u ∉ H' := fun h => h2 (this.mpr h)
      simp [h1, h3]
  exact ⟨H', hH', N / (d * T), d * T, A, Z, E, hmT, hm3, hmN, he3, heN, hA, hZ, hE, hFeq, hHeq,
    hGAZ, hAn, hZn, inner_nonpal_of_bits hm0 hu0 (by nlinarith) hmT hE hFeq hbits⟩

end Final

end Grid

end SkewRibbonFourier
