/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/PrivatePeriod.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.PrivatePeriodCore
import SkewRibbonAYB.PrivatePeriodNat

/-!
# Private period

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`
(`prop:private-period`, with `lem:subgroup`, `eq:cyclic`, `eq:linear`, `eq:transport`,
`eq:edge-difference`).

`private_period` is `prop:private-period` for cut sets `S, S'` of weight `N`: from the identities
`AybIdentities N S S'` (the output of the matrix computation) it concludes
`PrivatePeriodConclusion N S S'` or, after turning `S'` (replacing it by `revCuts N S'`, which
exchanges the two contrasts), `PrivatePeriodConclusion N S (revCuts N S')`.  The proof is the
paper's: `lem:subgroup` (`SkewRibbonAYB.subgroup_lemma_sub`) gives `p > 1` and the
descent of `b`; `eq:transport` and `eq:edge-difference` (`PPFacts.transport`, `PPFacts.edge`)
and the Cayley-graph argument (`PPFacts.prog_const`) make `v` constant along residue
progressions; the last step is `2 c_i = 1 + b_i - v_i`.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings

section Direct

variable {N : ℕ} {c d : ZMod N → ℤ}

theorem natCast_sub_eq_neg {x : ℕ} (hx : x ≤ N) : ((N - x : ℕ) : ZMod N) = -(x : ZMod N) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self]; ring

theorem vBit_neg (c : ZMod N → ℤ) (x : ZMod N) : vBit c (-x) = vBit c x := by
  simp only [vBit, neg_neg]; ring

/-- `2 c_x = 1 + b_x - v_x` when the two cut words agree at `-x`. -/
theorem two_mul_cut (c d : ZMod N → ℤ) {x : ZMod N} (hx : c (-x) = d (-x)) :
    2 * c x = 1 + contrB c d x - vBit c x := by
  simp only [contrB, vBit]
  linarith

variable [NeZero N]

/-- The identities of `AybFun` read on the representatives `0, …, N` give `PPFacts`. -/
theorem ppFacts_of (h : AybFun c d) {p : ℕ} (hpdef : p = supportGcd (contrA c d))
    (hbt : ∀ g : ZMod N, p ∣ g.val → ∀ x : ZMod N, ¬ p ∣ x.val →
      contrB c d (x + g) = contrB c d x) :
    PPFacts N p (fun x : ℕ => contrA c d (x : ZMod N)) (fun x : ℕ => contrB c d (x : ZMod N))
      (fun x : ℕ => vBit c (x : ZMod N)) := by
  have hpN : p ∣ N := hpdef ▸ supportGcd_dvd _
  have hnd : ∀ n : ℕ, ¬ p ∣ n → ¬ supportGcd (contrA c d) ∣ (n : ZMod N).val := by
    intro n hn
    rw [← hpdef, natCast_val_dvd_iff hpN]
    exact hn
  refine
    { N_pos := natPos
      p_pos := hpdef ▸ supportGcd_pos natPos _
      p_dvd := hpN
      a_0 := ?_
      a_zero := fun x hx => a_eq_zero_of_not_dvd (hnd x hx)
      b_per_field := ?_
      a_refl := ?_
      b_refl := ?_
      w_refl := ?_
      w_b := fun x hx => vBit_b h hx
      w_pm := fun x ha hb => vBit_pm h ha hb
      lin := ?_ }
  · show contrA c d ((0 : ℕ) : ZMod N) = 0
    rw [Nat.cast_zero]; exact h.a_zero
  · intro x hx
    have := hbt (p : ZMod N) (by rw [natCast_val_dvd_iff hpN]) (x : ZMod N)
      (by rw [natCast_val_dvd_iff hpN]; exact hx)
    change contrB c d ((x + p : ℕ) : ZMod N) = contrB c d (x : ZMod N)
    rw [Nat.cast_add]; exact this
  · intro x hx
    show contrA c d ((N - x : ℕ) : ZMod N) = - contrA c d (x : ZMod N)
    rw [natCast_sub_eq_neg hx]; exact h.odd_a _
  · intro x hx
    show contrB c d ((N - x : ℕ) : ZMod N) = - contrB c d (x : ZMod N)
    rw [natCast_sub_eq_neg hx]; exact h.odd_b _
  · intro x hx
    show vBit c ((N - x : ℕ) : ZMod N) = vBit c (x : ZMod N)
    rw [natCast_sub_eq_neg hx]; exact vBit_neg c _
  · intro t i j k h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact h.linear t i j k h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem exists_witness {p : ℕ} [NeZero p] {B : ZMod p → ℤ} {ℓ : ℕ} (hBo : IsOdd B)
    (hℓ : IsLeastPeriod B ℓ) {y : ZMod p} (hyℓ : ¬ ℓ ∣ y.val) :
    ∃ z : ZMod p, B z ≠ 0 ∧ B (z + y) ≠ B z := by
  obtain ⟨y0, hy0⟩ := exists_shift_ne hℓ hyℓ
  rw [ZMod.natCast_zmod_val] at hy0
  by_cases h0 : B y0 = 0
  · refine ⟨-(y0 + y), ?_, ?_⟩
    · rw [hBo]; intro h; apply hy0; rw [h0]; linarith [neg_eq_zero.mp h]
    · have e : -(y0 + y) + y = -y0 := by ring
      rw [e, hBo, hBo, h0, neg_zero]
      intro h; apply hy0; rw [h0]; linarith
  · exact ⟨y0, h0, hy0⟩

/-- `eq:edge-difference` and the Cayley-graph argument make `v` constant on the class of a residue
`y ≠ 0` of `ℤ/p` that is not divisible by the least period `ℓ` of the descended contrast `B`:
either `B(y) ≠ 0` and `v` vanishes there, or `B(y) = 0` and a witness `z` with `B(z) ≠ 0` and
`B(z + y) ≠ B(z)` makes `v` constant along `y + pℤ` (`PPFacts.prog_const`). -/
theorem vBit_const_on_class {p m ℓ : ℕ} [NeZero p] (h : AybFun c d)
    (hpN : p ∣ N)
    (hF : PPFacts N p (fun x : ℕ => contrA c d (x : ZMod N)) (fun x : ℕ => contrB c d (x : ZMod N))
      (fun x : ℕ => vBit c (x : ZMod N)))
    (hm : N = p * m) (hm3 : 3 ≤ m)
    (hgen : AddSubgroup.closure {g : ZMod m | contrA c d ((p * g.val : ℕ) : ZMod N) ≠ 0} = ⊤)
    {B : ZMod p → ℤ}
    (hBcast : ∀ x : ZMod N, ¬ p ∣ x.val → contrB c d x = B (ZMod.castHom hpN (ZMod p) x))
    (hBo : IsOdd B) (hℓ : IsLeastPeriod B ℓ) {y : ZMod p} (hy : y ≠ 0) (hyℓ : ¬ ℓ ∣ y.val) :
    ∃ V : ℤ, ∀ x : ZMod N, ZMod.castHom hpN (ZMod p) x = y → vBit c x = V := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hbN : ∀ n : ℕ, ¬ p ∣ n → contrB c d (n : ZMod N) = B (n : ZMod p) := by
    intro n hn
    rw [hBcast _ (by rwa [natCast_val_dvd_iff hpN]), castHom_natCast hpN]
  by_cases hBy : B y = 0
  · have hr0 : 0 < y.val := Nat.pos_of_ne_zero (fun h0 => hy ((ZMod.val_eq_zero y).mp h0))
    have hrp : y.val < p := ZMod.val_lt y
    have hrnd : ¬ p ∣ y.val := Nat.not_dvd_of_pos_of_lt hr0 hrp
    obtain ⟨z, hzB, hzne⟩ := exists_witness hBo hℓ hyℓ
    have hz0 : z ≠ 0 := fun h0 => hzB (h0 ▸ odd_zero' hBo)
    have ht0 : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz0 ((ZMod.val_eq_zero z).mp h0))
    have htp : z.val < p := ZMod.val_lt z
    have htnd : ¬ p ∣ z.val := Nat.not_dvd_of_pos_of_lt ht0 htp
    have hyz : y + z ≠ 0 := by
      intro h0
      have : z = -y := by linear_combination h0
      apply hzB; rw [this, hBo, hBy, neg_zero]
    have hrtnd : ¬ p ∣ y.val + z.val := by
      intro hd
      apply hyz
      have := (ZMod.natCast_eq_zero_iff (y.val + z.val) p).mpr hd
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    have hbr : contrB c d ((y.val : ℕ) : ZMod N) = 0 := by
      rw [hbN _ hrnd, ZMod.natCast_zmod_val, hBy]
    have hbt0 : contrB c d ((z.val : ℕ) : ZMod N) ≠ 0 := by
      rw [hbN _ htnd, ZMod.natCast_zmod_val]; exact hzB
    have hne : contrB c d ((y.val + z.val : ℕ) : ZMod N) ≠ contrB c d ((z.val : ℕ) : ZMod N) := by
      rw [hbN _ hrtnd, hbN _ htnd, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        add_comm]
      exact hzne
    obtain ⟨-, hconst⟩ := PPFacts.prog_const hF hm hm3 hr0 hrp hbr ht0 htp hbt0 hrtnd hne hgen
    refine ⟨vBit c ((y.val : ℕ) : ZMod N), fun x hx => ?_⟩
    have hxv : x.val % p = y.val := by rw [← castHom_val hpN, hx]
    have hxlt : x.val < N := ZMod.val_lt x
    have hj : x.val / p < m := by
      rw [Nat.div_lt_iff_lt_mul hp0]; have : x.val < p * m := by rw [← hm]; exact hxlt
      linarith
    have hxe : x.val = y.val + p * (x.val / p) := by
      have := Nat.mod_add_div x.val p
      omega
    have hxx : x = ((y.val + p * (x.val / p) : ℕ) : ZMod N) := by
      rw [← hxe, ZMod.natCast_zmod_val]
    rw [hxx]
    exact hconst (x.val / p) hj
  · refine ⟨0, fun x hx => ?_⟩
    have hxn : ¬ p ∣ x.val := fun hd => hy (hx.symm.trans ((grid_iff hpN x).mp hd))
    apply vBit_b h
    rw [hBcast x hxn, hx]
    exact hBy

/-- `prop:private-period` for the direct reading, on cut words: when the support gcd of the
contrast `a` is at least that of `b`. -/
theorem private_period_direct (h : AybFun c d)
    (hge : supportGcd (contrB c d) ≤ supportGcd (contrA c d)) : PrivatePeriodWords N c d := by
  classical
  have hsw := h.switch
  obtain ⟨m, hm, hm3⟩ := three_le h.odd_a h.a_ne
  obtain ⟨x0, hx0b, hx0p⟩ := exists_off_grid hsw h.a_ne hge
  have hbt : ∀ g : ZMod N, supportGcd (contrA c d) ∣ g.val → ∀ x : ZMod N,
      ¬ supportGcd (contrA c d) ∣ x.val → contrB c d (x + g) = contrB c d x :=
    fun g hg => b_translate hsw hg
  generalize hpg : supportGcd (contrA c d) = p at hm hx0p hbt
  have hpdef' : p = supportGcd (contrA c d) := hpg.symm
  have hpN : p ∣ N := hpdef' ▸ supportGcd_dvd _
  have hp0 : 0 < p := hpdef' ▸ supportGcd_pos natPos _
  have : NeZero p := ⟨hp0.ne'⟩
  have : NeZero m := ⟨by omega⟩
  set B := descB (contrB c d) p with hBdef
  have hBcast : ∀ x : ZMod N, ¬ p ∣ x.val →
      contrB c d x = B (ZMod.castHom hpN (ZMod p) x) := fun x hx => descB_cast hpN hbt x hx
  have hBo : IsOdd B := descB_odd hpN hbt h.odd_b
  have hBne : B ≠ 0 := by
    intro hB0
    apply hx0b
    have := hBcast x0 hx0p
    rw [hB0] at this
    exact this
  obtain ⟨ℓ, hℓ, hℓ3⟩ := exists_least B hBo hBne
  have hℓp : ℓ ∣ p := hℓ.2.1
  have hcd : ∀ x : ZMod N, ¬ p ∣ x.val → c x = d x := by
    intro x hx
    have := a_eq_zero_of_not_dvd (a := contrA c d) (by rw [hpg]; exact hx)
    simp only [contrA] at this
    linarith
  have hnegp : ∀ x : ZMod N, ¬ p ∣ x.val → ¬ p ∣ (-x).val := fun x hx h' =>
    hx ((grid_neg hpN x).mp h')
  have hbc : ∀ x : ZMod N, ¬ p ∣ x.val → c x - c (-x) = contrB c d x := by
    intro x hx
    have := hcd (-x) (hnegp x hx)
    simp only [contrB]
    linarith
  have hgen := closure_restrict_eq_top (a := contrA c d) hm hpdef'
  have hF := ppFacts_of h hpdef' hbt
  have hℓx : ∀ x : ZMod N, ℓ ∣ x.val ↔ ℓ ∣ (ZMod.castHom hpN (ZMod p) x).val := by
    intro x
    rw [castHom_val hpN]
    exact (Nat.dvd_mod_iff hℓp).symm
  have hBN : 3 ≤ N / p := by
    rw [hm, Nat.mul_div_cancel_left _ hp0]; exact hm3
  refine ⟨p, ℓ, hpN, B, hpdef', hBN, hBo, hBne, hBcast, hℓ, hℓ3, hcd, ?_, ?_, ?_⟩
  · intro x hxℓ
    have hxp : ¬ p ∣ x.val := fun hd => hxℓ (dvd_trans hℓp hd)
    have hy : ZMod.castHom hpN (ZMod p) x ≠ 0 := fun h0 => hxp ((grid_iff hpN x).mpr h0)
    have hyℓ : ¬ ℓ ∣ (ZMod.castHom hpN (ZMod p) x).val := fun h' => hxℓ ((hℓx x).mpr h')
    obtain ⟨V, hV⟩ := vBit_const_on_class h hpN hF hm hm3 hgen hBcast hBo hℓ hy hyℓ
    have hcp : ZMod.castHom hpN (ZMod p) (x + (p : ZMod N)) = ZMod.castHom hpN (ZMod p) x := by
      rw [map_add, castHom_natCast hpN, ZMod.natCast_self, add_zero]
    have hxp' : ¬ p ∣ (x + (p : ZMod N)).val := by
      intro hd
      apply hxp
      exact (grid_add_iff_left hpN (by rw [natCast_val_dvd_iff hpN])).mp hd
    have v1 := hV x rfl
    have v2 := hV (x + (p : ZMod N)) hcp
    have b1 : contrB c d (x + (p : ZMod N)) = contrB c d x :=
      hbt _ (by rw [natCast_val_dvd_iff hpN]) x hxp
    have e1 := two_mul_cut c d (x := x) (hcd _ (hnegp x hxp))
    have e2 := two_mul_cut c d (x := x + (p : ZMod N)) (hcd _ (hnegp _ hxp'))
    omega
  · intro x hxℓ
    have hxp : ¬ p ∣ x.val := fun hd => hxℓ (dvd_trans hℓp hd)
    rw [hbc x hxp, hBcast x hxp]
  · intro x hxℓ hxp
    have := hbc x hxp
    rw [hBcast x hxp, period_grid hℓ.2.2.1 ((hℓx x).mp hxℓ), odd_zero' hBo] at this
    linarith

end Direct

section Final

variable {N : ℕ} {S S' : Finset ℕ}

theorem aybFun_of (h : AybIdentities N S S') :
    AybFun (cutInd N S) (cutInd N S') :=
  { c01 := fun x => cutInd_eq_zero_or_one x
    d01 := fun x => cutInd_eq_zero_or_one x
    odd_a := h.odd_a
    odd_b := h.odd_b
    a_ne := h.a_ne
    b_ne := h.b_ne
    disj := h.disj
    cyclic := h.cyclic
    linear := h.linear }

/-- `prop:private-period`.  For cut sets `S, S'` of weight `N` whose cut words satisfy the
identities `AybIdentities` (odd nonzero disjointly supported contrasts, `eq:cyclic`,
`eq:linear`), the conclusion holds for `S, S'` or, after turning `S'` into its reversal `S'^*`,
for `S, S'^*`.  The two cases are the choice of the larger of the two support gcds for the
direct reading. -/
theorem private_period (hN : 0 < N) (hS' : IsCutSet N S') (h : AybIdentities N S S') :
    PrivatePeriodConclusion N S S' ∨ PrivatePeriodConclusion N S (revCuts N S') := by
  have : NeZero N := ⟨hN.ne'⟩
  have hF := aybFun_of h
  rcases le_total (supportGcd (contrB (cutInd N S) (cutInd N S')))
    (supportGcd (contrA (cutInd N S) (cutInd N S'))) with hle | hle
  · exact Or.inl (private_period_direct hF hle)
  · right
    have hrev : cutInd N (revCuts N S') = fun x => cutInd N S' (-x) :=
      funext fun x => cutInd_revCuts hN hS' x
    unfold PrivatePeriodConclusion
    rw [hrev]
    apply private_period_direct hF.swap
    rw [contrA_swap, contrB_swap]
    exact hle

end Final

end SkewRibbonAYB
