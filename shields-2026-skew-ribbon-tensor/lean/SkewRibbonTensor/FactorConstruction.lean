/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Repetition

/-!
# Common inner factor construction

Formalizes the composition formulas (`eq:cuts`, `eq:substitution`) and the common
inner factor construction (`sec:factors`) when supported shifts preserve all columns.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial

/-! ### Cut-product and unsigned substitution bridges (`eq:cuts`, `eq:substitution`) -/

/-- `eq:cuts`: cut set of the composition product `A ∘ E`. -/
theorem eq_cuts (m : ℕ) (A : Finset ℕ) (q : ℕ) (E : Finset ℕ) :
    compCuts m A q E =
      A.image (q * ·) ∪ (Finset.range m).biUnion fun j => E.image (j * q + ·) :=
  rfl

/-- Associativity of the composition product `compCuts` (`sec:factors`). -/
theorem eq_cuts_assoc (m : ℕ) (A : Finset ℕ) (p : ℕ) (E : Finset ℕ) (q : ℕ) (F : Finset ℕ) :
    compCuts (m * p) (compCuts m A p E) q F = compCuts m A (p * q) (compCuts p E q F) :=
  compCuts_assoc m A p E q F

/-- Reversal of the composition product `compCuts`: `(A ∘ E)* = A* ∘ E*` (`sec:factors`). -/
theorem eq_cuts_rev (m : ℕ) (A : Finset ℕ) (q : ℕ) (E : Finset ℕ)
    (hA : IsCutSet m A) (hE : IsCutSet q E) :
    revCuts (m * q) (compCuts m A q E) = compCuts m (revCuts m A) q (revCuts q E) :=
  revCuts_compCuts m A q E hA hE

/-- `eq:substitution`: unsigned substitution `Ψ_E(G_A) = G_{A ∘ E}`, `Ψ_E(h_j) = G_{E^{⊙ j}}`,
and reversal invariance `Ψ_{E*} = Ψ_E`. -/
theorem eq_substitution {m q : ℕ} {A E : Finset ℕ} (hq : 0 < q)
    (hA : IsCutSet m A) (hE : IsCutSet q E) :
    Psi q E (SkewRibbonCoarsenings.G m A) =
        SkewRibbonCoarsenings.G (m * q) (compCuts m A q E) ∧
      (∀ j : ℕ, Psi q E (hgen j) = SkewRibbonCoarsenings.G (j * q) (nearPowerCuts q E j)) ∧
      Psi q (revCuts q E) = Psi q E :=
  ⟨Psi_G q E hq hE m A hA, Psi_hgen q E, Psi_revCuts hE⟩

/-- Equal outer ribbons yield equal ribbon Schur functions upon composition with a common inner
ribbon (`eq:substitution`). -/
theorem ribbon_compCuts_eq_of_ribbon_eq {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    {A A' E : Finset ℕ} (hA : IsCutSet m A) (hA' : IsCutSet m A') (hE : IsCutSet q E)
    (hrib : ribbon m A = ribbon m A') :
    ribbon (m * q) (compCuts m A q E) = ribbon (m * q) (compCuts m A' q E) := by
  rw [schur_eq_iff_G_eq (Nat.mul_pos hm hq) (compCuts_isCutSet hq hA hE)
    (compCuts_isCutSet hq hA' hE)]
  rw [← Psi_G q E hq hE m A hA, ← Psi_G q E hq hE m A' hA']
  rw [(schur_eq_iff_G_eq hm hA hA').mp hrib]

/-! ### Common inner factor when no supported change occurs -/

private theorem colBit_add_period {d m L : ℕ} {F : Finset ℕ}
    (hL : IsColPeriod d m F L) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    ∀ n j, j + L * n < m → colBit d F i (j + L * n) = colBit d F i j := by
  intro n
  induction n with
  | zero => intro j _; simp
  | succ n ih =>
    intro j hj
    have hprev : j + L * n < m := by rw [Nat.mul_succ] at hj; omega
    have hper := hL.2 i hi0 hid (j + L * n) hprev
    rw [Nat.mod_eq_of_lt (by rw [Nat.mul_succ, ← add_assoc] at hj; exact hj)] at hper
    rw [Nat.mul_succ, ← add_assoc, hper, ih j hprev]

private theorem proj_G_eq_of_allGridEq {N d q : ℕ} (hN : 0 < N) (hdq : d ∣ q)
    {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H) (hall : AllGridEq N d F H) :
    proj q (SkewRibbonCoarsenings.G N F) = proj q (SkewRibbonCoarsenings.G N H) := by
  rw [G_eq_sum_orderCount hN hF, G_eq_sum_orderCount hN hH, map_sum, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_mul, map_mul, map_natCast, map_natCast,
    ← mult_eq_orderCount hN hF P, ← mult_eq_orderCount hN hH P]
  by_cases hq : ∀ x ∈ P.parts, q ∣ x
  · rw [hall P.parts (fun x hx => ⟨P.parts_pos hx, hdq.trans (hq x hx)⟩) P.parts_sum]
  · push Not at hq
    obtain ⟨x, hxP, hxnd⟩ := hq
    have hzero : proj q (hMon P.parts) = 0 := by
      unfold hMon
      rw [map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hxP, ?_⟩)
      rw [Function.comp_apply, proj_hgen, ite_eq_right hxnd]
    rw [hzero, mul_zero, mul_zero]

private theorem mem_iff_of_cutBit_eq {S T : Finset ℕ} {x y : ℕ}
    (h : cutBit S x = cutBit T y) : x ∈ S ↔ y ∈ T := by
  unfold cutBit at h
  by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ T
  · exact iff_of_true h1 h2
  · exfalso; rw [ite_eq_left h1, ite_eq_right h2] at h; omega
  · exfalso; rw [ite_eq_right h1, ite_eq_left h2] at h; omega
  · exact iff_of_false h1 h2

private theorem not_reflected_of_pair_count {a b c d : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (hab : ¬ (a ↔ b))
    (h : (if a then 1 else 0 : ℤ) + (if c then 1 else 0) =
      (if b then 1 else 0) + (if d then 1 else 0)) :
    ¬ (a ↔ c) ∧ ¬ (b ↔ d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- Under `ProfileData N d m p F G' γ`, `AllGridEq N d F G'`, and assuming no supported
displacement fails to preserve all off-grid columns, `F` and `G'` share a nonpalindromic common
inner factor `E` of weight `q` (`d * L ∣ q ∣ p`), with nonpalindromic equal-Schur outers
`A, A'`, and `ribbon N F = ribbon N G'`. -/
theorem common_inner_of_no_supported_change {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hno : ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a →
      PreservesAllCols d m F a) :
    ∃ (q : ℕ) (A A' E : Finset ℕ),
      d * leastColPeriod d m F ∣ q ∧ q ∣ p ∧
      3 ≤ q ∧ q < N ∧ 3 ≤ N / q ∧ N / q < N ∧ N = (N / q) * q ∧
      IsCutSet (N / q) A ∧ IsCutSet (N / q) A' ∧ IsCutSet q E ∧
      A ≠ revCuts (N / q) A ∧ A' ≠ revCuts (N / q) A' ∧ E ≠ revCuts q E ∧
      F = compCuts (N / q) A q E ∧ G' = compCuts (N / q) A' q E ∧
      ribbon (N / q) A = ribbon (N / q) A' ∧ ribbon N F = ribbon N G' := by
  set P := sampleCuts d m F
  set Q := sampleCuts d m G'
  set L := leastColPeriod d m F
  have hnone : ¬ ∃ k, IsFirstSupportedChange d m F G' k := by
    rintro ⟨k, hk_supp, hk_np, _⟩
    exact hk_np (hno k hk_supp)
  obtain ⟨hLg, hcut⟩ := prop_cutoff hprof (Or.inl hnone)
  obtain ⟨e, hLe, heg, hF_res, hFG_res, hsupp⟩ := lem_joins hprof hall hLg hcut
  obtain ⟨hg_eq, hSne, _, hnomid, hgle⟩ := switchGcd_eq_p_div_d hprof
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hN : N = d * m := hprof.N_eq
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hp0 : 0 < p := by
    by_contra hpz
    have h0 : p = 0 := by omega
    have hNp := hprof.three_Np
    rw [h0, Nat.div_zero] at hNp
    omega
  have hg0 : 0 < switchGcd m P Q := Nat.gcd_pos_of_pos_left _ hm
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos heg hg0
  have hgm : switchGcd m P Q ∣ m := Nat.gcd_dvd_left _ _
  have hem : e ∣ m := heg.trans hgm
  have hp_eq : p = d * switchGcd m P Q := by
    rw [hg_eq, Nat.mul_div_cancel' hprof.d_dvd_p]
  set q := d * e
  have hq0 : 0 < q := Nat.mul_pos hd he0
  have hdLq : d * L ∣ q := Nat.mul_dvd_mul_left d hLe
  have hqp : q ∣ p := by rw [hp_eq]; exact Nat.mul_dvd_mul_left d heg
  have hqN : q ∣ N := hqp.trans hprof.p_dvd_N
  have hNq_eq : N / q = m / e := by rw [hN]; exact Nat.mul_div_mul_left m e hd
  have h3q : 3 ≤ q := le_trans hprof.three_d (Nat.le_mul_of_pos_right d he0)
  have h3Nq : 3 ≤ N / q := by
    rw [hNq_eq]
    have he_le_g : e ≤ switchGcd m P Q := Nat.le_of_dvd hg0 heg
    change switchGcd m P Q ≤ m / 3 at hgle
    have h3e : 3 * e ≤ m := by omega
    have hmul := Nat.div_mul_cancel hem
    nlinarith
  have hNq_mul : N = (N / q) * q := (Nat.div_mul_cancel hqN).symm
  have hNq_pos : 0 < N / q := by omega
  have hq_lt_N : q < N := by rw [hNq_mul]; exact lt_mul_of_one_lt_left hq0 (by omega)
  have hNq_lt_N : N / q < N := by
    nth_rw 2 [hNq_mul]
    exact lt_mul_of_one_lt_right hNq_pos (by omega)
  have hFG_off_q : ∀ x, x < N → ¬ q ∣ x → (x ∈ F ↔ x ∈ G') := by
    intro x hxN hxnq
    by_cases hdx : d ∣ x
    · set j := x / d
      have hxj : x = d * j := (Nat.mul_div_cancel' hdx).symm
      have hej : ¬ e ∣ j := fun h => hxnq (by rw [hxj]; exact Nat.mul_dvd_mul_left d h)
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hej (h.symm ▸ dvd_zero e)
      have hjm : j < m := (Nat.mul_lt_mul_left hd).mp (by rw [← hxj, ← hN]; exact hxN)
      rw [hxj]
      exact mem_iff_of_cutBit_eq (hFG_res j hj0 hjm hej)
    · set i := x % d
      set j := x / d
      have hxij : x = i + d * j := (Nat.mod_add_div x d).symm
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => hdx (Nat.dvd_of_mod_eq_zero h0)
      have hid : i < d := Nat.mod_lt x hd
      have hjm : j < m := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm, ← hN]; exact hxN)
      have hcb := hprof.colBit_eq hi0 hid hjm
      unfold colBit at hcb
      rw [← hxij] at hcb
      exact mem_iff_of_cutBit_eq hcb
  have hLper : IsColPeriod d m F L := leastColPeriod_isColPeriod F hm
  have hperF : OffGridPeriodic N F q := by
    intro x hxq hxnq
    have hxN : x < N := by omega
    by_cases hdx : d ∣ x
    · set j := x / d
      have hxj : x = d * j := (Nat.mul_div_cancel' hdx).symm
      have hej : ¬ e ∣ j := fun h => hxnq (by rw [hxj]; exact Nat.mul_dvd_mul_left d h)
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hej (h.symm ▸ dvd_zero e)
      have hjm : j < m := (Nat.mul_lt_mul_left hd).mp (by rw [← hxj, ← hN]; exact hxN)
      have hxqe : x + q = d * (j + e) := by rw [hxj]; ring
      have hjem : j + e < m := (Nat.mul_lt_mul_left hd).mp (by rw [← hxqe, ← hN]; exact hxq)
      have hcb := hF_res j (j + e) hj0 hjm (by omega) hjem hej (Nat.add_mod_right j e).symm
      rw [← hxqe, ← hxj] at hcb
      exact mem_iff_of_cutBit_eq hcb
    · set i := x % d
      set j := x / d
      have hxij : x = i + d * j := (Nat.mod_add_div x d).symm
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => hdx (Nat.dvd_of_mod_eq_zero h0)
      have hid : i < d := Nat.mod_lt x hd
      have hxqe : x + q = i + d * (j + e) := by rw [hxij]; ring
      have hjem : j + e < m := by
        by_contra hge
        have h1 : d * m ≤ d * (j + e) := Nat.mul_le_mul_left d (by omega)
        rw [← hN] at h1
        omega
      obtain ⟨t, ht⟩ := hLe
      have hcb := colBit_add_period hLper hi0 hid t j (by rw [← ht]; exact hjem)
      unfold colBit at hcb
      rw [← ht, ← hxqe, ← hxij] at hcb
      exact mem_iff_of_cutBit_eq hcb.symm
  have hperG' : OffGridPeriodic N G' q := by
    intro x hxq hxnq
    have hxq_nd : ¬ q ∣ (x + q) := fun hd' => hxnq ((Nat.dvd_add_left (dvd_refl q)).mp hd')
    exact (hFG_off_q x (by omega) hxnq).symm.trans
      ((hperF x hxq hxnq).trans (hFG_off_q (x + q) hxq hxq_nd))
  have hFG_all_off : ∀ x, ¬ q ∣ x → (x ∈ F ↔ x ∈ G') := by
    intro x hxnq
    by_cases hxN : x < N
    · exact hFG_off_q x hxN hxnq
    · have h1 : x ∉ F := fun hx => hxN (Finset.mem_Ioo.mp (hprof.hF hx)).2
      have h2 : x ∉ G' := fun hx => hxN (Finset.mem_Ioo.mp (hprof.hG' hx)).2
      exact iff_of_false h1 h2
  obtain ⟨A, E, hA, hE, hFeq⟩ := (literal_factor_iff hq0 hqN hprof.hF).mpr hperF
  obtain ⟨A', E', hA', hE', hGeq⟩ := (literal_factor_iff hq0 hqN hprof.hG').mpr hperG'
  have hE_eq : E = E' := by
    obtain ⟨h1, _⟩ := literal_factor_unique hq0 hNq_pos hA hE hFeq
    obtain ⟨h2, _⟩ := literal_factor_unique hq0 hNq_pos hA' hE' hGeq
    rw [h1, h2]
    exact (literal_factor_same_inner hq0 hprof.hF hprof.hG' hperF hperG').mpr hFG_all_off
  subst hE_eq
  have hE_nonpal : E ≠ revCuts q E := by
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨x, hxγ⟩ := hprof.γ_ne
    have hx0 : x ≠ 0 := by rintro rfl; exact hxγ hprof.γ_zero
    set i := x.val
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
    have hid : i < d := ZMod.val_lt x
    have hiq : i < q := lt_of_lt_of_le hid (Nat.le_mul_of_pos_right d he0)
    have hiN : i < N := lt_trans hiq hq_lt_N
    have hdp : d ≤ p := Nat.le_of_dvd hp0 hprof.d_dvd_p
    have hinp : ¬ p ∣ i := fun hdvd => by have := Nat.le_of_dvd hi0 hdvd; omega
    have hdiff := hprof.off_p_diff i hiN hinp
    rw [show (i : ZMod d) = x from ZMod.natCast_zmod_val x] at hdiff
    have hinq : ¬ q ∣ i := fun hdvd => by have := Nat.le_of_dvd hi0 hdvd; omega
    have hni_nq : ¬ q ∣ (N - i) := fun hdvd => hinq (by
      have := Nat.dvd_sub hqN hdvd
      rwa [Nat.sub_sub_self hiN.le] at this)
    have hmod_ni : (N - i) % q = q - i := by
      have h1 : (N / q - 1) * q + q = N := by
        calc (N / q - 1) * q + q = (N / q - 1 + 1) * q := by ring
          _ = (N / q) * q := by congr 1; omega
          _ = N := hNq_mul.symm
      rw [show N - i = (q - i) + (N / q - 1) * q by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have h1 : i ∈ F ↔ i ∈ E := by
      rw [hFeq, mem_compCuts_of_not_dvd hq0 hE hinq (by rw [← hNq_mul]; exact hiN),
        Nat.mod_eq_of_lt hiq]
    have h2 : N - i ∈ F ↔ i ∈ revCuts q E := by
      rw [hFeq, mem_compCuts_of_not_dvd hq0 hE hni_nq (by rw [← hNq_mul]; omega), hmod_ni,
        revCuts_mem]
      constructor
      · intro h; exact ⟨q - i, h, by omega⟩
      · rintro ⟨y, hy, hyi⟩
        have := Finset.mem_Ioo.mp (hE hy)
        rwa [show q - i = y by omega]
    intro heq
    rw [← heq] at h2
    have hcb : cutBit F i = cutBit F (N - i) := by
      unfold cutBit
      by_cases hiE : i ∈ E
      · rw [ite_eq_left (h1.mpr hiE), ite_eq_left (h2.mpr hiE)]
      · rw [ite_eq_right (fun hiF => hiE (h1.mp hiF)),
          ite_eq_right (fun hniF => hiE (h2.mp hniF))]
    rw [hcb, sub_self] at hdiff
    exact hxγ hdiff.symm
  have hAA'_nonpal : A ≠ revCuts (N / q) A ∧ A' ≠ revCuts (N / q) A' := by
    obtain ⟨a, ha⟩ := hSne
    obtain ⟨ha0, ham, hPQ⟩ := mem_switchSet.mp ha
    obtain ⟨b, rfl⟩ := hsupp a (isSupported_of_mem_switchSet ha)
    have hb0 : 0 < b := by
      by_contra hbz
      have : b = 0 := by omega
      subst this
      simp at ha0
    have hme : m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
    have hbNq : b < N / q := by
      rw [hNq_eq]
      exact (Nat.mul_lt_mul_left he0).mp (by rwa [← hme])
    have hqbN : q * b < N := by
      rw [hNq_mul, mul_comm (N / q) q]
      exact Nat.mul_lt_mul_of_pos_left hbNq hq0
    have hqb_eq : q * b = d * (e * b) := by ring
    have hne_FG : (q * b ∈ F) ≠ (q * b ∈ G') := by
      rw [hqb_eq]
      intro heq
      apply hPQ
      simp only [mem_sampleCuts, ha0, ham, true_and]
      exact heq
    have hpair := hprof.eq_pair ((q * b : ℕ) : ZMod N)
    rw [cutInd_natCast hqbN, cutInd_natCast hqbN, cutInd_neg_natCast hprof.hF hqbN,
      cutInd_neg_natCast hprof.hG' hqbN] at hpair
    have hsub : N - q * b = q * (N / q - b) := calc
      N - q * b = q * (N / q) - q * b :=
        congrArg (· - q * b) (hNq_mul.trans (Nat.mul_comm _ _))
      _ = q * (N / q - b) := (Nat.mul_sub_left_distrib q (N / q) b).symm
    rw [hsub] at hpair
    have hA_b : q * b ∈ F ↔ b ∈ A := by
      rw [hFeq]; exact mem_compCuts_of_dvd hq0 hE b
    have hA'_b : q * b ∈ G' ↔ b ∈ A' := by
      rw [hGeq]; exact mem_compCuts_of_dvd hq0 hE b
    have hA_rev : q * (N / q - b) ∈ F ↔ b ∈ revCuts (N / q) A := by
      rw [hFeq, mem_compCuts_of_dvd hq0 hE (N / q - b), revCuts_mem]
      constructor
      · intro h; exact ⟨N / q - b, h, by omega⟩
      · rintro ⟨y, hy, hyb⟩
        have := Finset.mem_Ioo.mp (hA hy)
        rwa [show N / q - b = y by omega]
    have hA'_rev : q * (N / q - b) ∈ G' ↔ b ∈ revCuts (N / q) A' := by
      rw [hGeq, mem_compCuts_of_dvd hq0 hE (N / q - b), revCuts_mem]
      constructor
      · intro h; exact ⟨N / q - b, h, by omega⟩
      · rintro ⟨y, hy, hyb⟩
        have := Finset.mem_Ioo.mp (hA' hy)
        rwa [show N / q - b = y by omega]
    have hne_AA' : ¬ (b ∈ A ↔ b ∈ A') := by
      intro heq
      exact hne_FG (propext (hA_b.trans (heq.trans hA'_b.symm)))
    simp only [hA_b, hA'_b, hA_rev, hA'_rev] at hpair
    obtain ⟨hnA, hnA'⟩ := not_reflected_of_pair_count hne_AA' hpair
    exact ⟨fun heq => hnA (by rw [← heq]), fun heq => hnA' (by rw [← heq])⟩
  have hproj := proj_G_eq_of_allGridEq hNpos (dvd_mul_right d e) hprof.hF hprof.hG' hall
  have hGA : SkewRibbonCoarsenings.G (N / q) A = SkewRibbonCoarsenings.G (N / q) A' := by
    have h1 := congrArg (· (SkewRibbonCoarsenings.G (N / q) A)) (proj_Psi hq0 hE)
    have h2 := congrArg (· (SkewRibbonCoarsenings.G (N / q) A')) (proj_Psi hq0 hE)
    simp only [RingHom.comp_apply, RingHom.id_apply] at h1 h2
    rw [Psi_G q E hq0 hE (N / q) A hA, ← hNq_mul, ← hFeq] at h1
    rw [Psi_G q E hq0 hE (N / q) A' hA', ← hNq_mul, ← hGeq] at h2
    rw [← h1, ← h2, hproj]
  have hribA : ribbon (N / q) A = ribbon (N / q) A' :=
    (schur_eq_iff_G_eq hNq_pos hA hA').mpr hGA
  have hribF : ribbon N F = ribbon N G' := by
    have h := ribbon_compCuts_eq_of_ribbon_eq hNq_pos hq0 hA hA' hE hribA
    rwa [← hNq_mul, ← hFeq, ← hGeq] at h
  exact ⟨q, A, A', E, hdLq, hqp, h3q, hq_lt_N, h3Nq, hNq_lt_N, hNq_mul,
    hA, hA', hE, hAA'_nonpal.1, hAA'_nonpal.2, hE_nonpal, hFeq, hGeq, hribA, hribF⟩

end SkewRibbonTensor
