/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/ProfileExists.lean (the mixed-derivative route to the profile, repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Support
import SkewRibbonClock.Core.Profile

/-!
# Existence of the profile

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:support` (`lem:signed-support`,
`prop:profile`).

For consistent, distinct non-rotated cut sets `F, H` there is an orientation `H' ∈ {H, H*}` for
which `Profile` holds (`exists_profile`).  With `p` and `q` the generators of the subgroups of
`ℤ/N` spanned by the level sets `{α = 1}` and `{β = 1}`, the orientation with `q ≤ p` has
`p > 1` by `lem:signed-support`, and `β` is invariant under translation by the switch positions
off `pℤ`; this gives the odd function `B0` modulo `p` and its least period.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

section Divisibility

variable {N p : ℕ} [NeZero N]

/-- Reduction modulo a divisor `p` of `N`, as a homomorphism. -/
theorem dvd_val_iff_cast (hp : p ∣ N) (x : ZMod N) :
    p ∣ x.val ↔ ZMod.castHom hp (ZMod p) x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem dvd_val_add (hp : p ∣ N) {u : ZMod N} (hu : p ∣ u.val) (x : ZMod N) :
    p ∣ (x + u).val ↔ p ∣ x.val := by
  rw [dvd_val_iff_cast hp, dvd_val_iff_cast hp, map_add, (dvd_val_iff_cast hp u).mp hu, add_zero]

theorem dvd_val_neg (hp : p ∣ N) (x : ZMod N) : p ∣ (-x).val ↔ p ∣ x.val := by
  rw [dvd_val_iff_cast hp, dvd_val_iff_cast hp, map_neg, neg_eq_zero]

end Divisibility

section Aux

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

theorem mem_PZ {x : ZMod N} : x ∈ PZ N F H ↔ alphaZ N F H x = 1 := by simp [PZ]

theorem mem_QZ {x : ZMod N} : x ∈ QZ N F H ↔ betaZ N F H x = 1 := by simp [QZ]

theorem mem_closure_PZ (hc : Consistent N F H) {x : ZMod N} (hx : alphaZ N F H x ≠ 0) :
    x ∈ AddSubgroup.closure (PZ N F H : Set (ZMod N)) := by
  rcases alphaZ_cases (N := N) (F := F) (H := H) x with h | h | h
  · exact absurd h hx
  · exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (mem_PZ.mpr h))
  · have h1 : -x ∈ PZ N F H := mem_PZ.mpr (by rw [alphaZ_neg hc, h]; rfl)
    have h2 := (AddSubgroup.closure (PZ N F H : Set (ZMod N))).neg_mem
      (AddSubgroup.subset_closure (Finset.mem_coe.mpr h1))
    simpa using h2

theorem mem_closure_QZ (hc : Consistent N F H) {x : ZMod N} (hx : betaZ N F H x ≠ 0) :
    x ∈ AddSubgroup.closure (QZ N F H : Set (ZMod N)) := by
  rcases betaZ_cases (N := N) (F := F) (H := H) x with h | h | h
  · exact absurd h hx
  · exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (mem_QZ.mpr h))
  · have h1 : -x ∈ QZ N F H := mem_QZ.mpr (by rw [betaZ_neg hc, h]; rfl)
    have h2 := (AddSubgroup.closure (QZ N F H : Set (ZMod N))).neg_mem
      (AddSubgroup.subset_closure (Finset.mem_coe.mpr h1))
    simpa using h2

/-- The generators of the two subgroups, with their divisibility descriptions. -/
structure GcdData (N : ℕ) [NeZero N] (F H : Finset ℕ) (p q : ℕ) : Prop where
  p_dvd : p ∣ N
  q_dvd : q ∣ N
  p_spec : ∀ x : ZMod N, x ∈ AddSubgroup.closure (PZ N F H : Set (ZMod N)) ↔ p ∣ x.val
  q_spec : ∀ x : ZMod N, x ∈ AddSubgroup.closure (QZ N F H : Set (ZMod N)) ↔ q ∣ x.val

theorem exists_gcdData (N : ℕ) [NeZero N] (F H : Finset ℕ) :
    ∃ p q, GcdData N F H p q := by
  obtain ⟨p, hp, hpS⟩ := zmod_subgroup_eq N (AddSubgroup.closure (PZ N F H : Set (ZMod N)))
  obtain ⟨q, hq, hqS⟩ := zmod_subgroup_eq N (AddSubgroup.closure (QZ N F H : Set (ZMod N)))
  exact ⟨p, q, hp, hq, hpS, hqS⟩

variable {p q : ℕ}

theorem GcdData.p_pos (h : GcdData N F H p q) : 0 < p :=
  Nat.pos_of_dvd_of_pos h.p_dvd (NeZero.pos N)

theorem GcdData.q_pos (h : GcdData N F H p q) : 0 < q :=
  Nat.pos_of_dvd_of_pos h.q_dvd (NeZero.pos N)

theorem GcdData.dvd_of_alpha (h : GcdData N F H p q) (hc : Consistent N F H) {x : ZMod N}
    (hx : alphaZ N F H x ≠ 0) : p ∣ x.val :=
  (h.p_spec x).mp (mem_closure_PZ hc hx)

theorem GcdData.dvd_of_beta (h : GcdData N F H p q) (hc : Consistent N F H) {x : ZMod N}
    (hx : betaZ N F H x ≠ 0) : q ∣ x.val :=
  (h.q_spec x).mp (mem_closure_QZ hc hx)

/-- If `q ≤ p`, then `p > 1`: one of the two subgroups is proper (`lem:signed-support`). -/
theorem GcdData.one_lt (h : GcdData N F H p q) (hc : Consistent N F H)
    (hA : ∃ x, alphaZ N F H x ≠ 0) (hB : ∃ x, betaZ N F H x ≠ 0) (hqp : q ≤ p) : 1 < p := by
  have hp0 := h.p_pos
  have hq0 := h.q_pos
  rcases closure_ne_top hc hA hB with h1 | h1
  · by_contra hp1
    have : p = 1 := by omega
    apply h1
    rw [eq_top_iff]
    intro x _
    exact (h.p_spec x).mpr (by rw [this]; exact one_dvd _)
  · by_contra hp1
    have hq1 : q = 1 := by omega
    apply h1
    rw [eq_top_iff]
    intro x _
    exact (h.q_spec x).mpr (by rw [hq1]; exact one_dvd _)

theorem GcdData.beta_step_ne (h : GcdData N F H p q) (hc : Consistent N F H) {a x : ZMod N}
    (ha : alphaZ N F H a ≠ 0) (hx : ¬ p ∣ x.val) (hbx : betaZ N F H x ≠ 0) :
    betaZ N F H (x + a) = betaZ N F H x := by
  have hpa := h.dvd_of_alpha hc ha
  rcases sum_rule hc ha hbx with h1 | h1
  · exfalso
    have h2 : alphaZ N F H (a + x) ≠ 0 := by rw [h1]; exact ha
    have h3 := h.dvd_of_alpha hc h2
    rw [add_comm a x] at h3
    exact hx ((dvd_val_add h.p_dvd hpa x).mp h3)
  · rw [add_comm]; exact h1

/-- Translation by a switch position preserves `β` off `pℤ`. -/
theorem GcdData.beta_step (h : GcdData N F H p q) (hc : Consistent N F H) {a x : ZMod N}
    (ha : alphaZ N F H a ≠ 0) (hx : ¬ p ∣ x.val) : betaZ N F H (x + a) = betaZ N F H x := by
  have hpa := h.dvd_of_alpha hc ha
  by_cases hbx : betaZ N F H x = 0
  · by_contra hne
    have hy : ¬ p ∣ (x + a).val := fun hh => hx ((dvd_val_add h.p_dvd hpa x).mp hh)
    have hna : alphaZ N F H (-a) ≠ 0 := by rw [alphaZ_neg hc]; exact neg_ne_zero.mpr ha
    have hb' : betaZ N F H (x + a) ≠ 0 := fun h0 => hne (by rw [h0, hbx])
    have := h.beta_step_ne hc hna hy hb'
    rw [add_neg_cancel_right] at this
    exact hne this.symm
  · exact h.beta_step_ne hc ha hx hbx

/-- Translation by any element of `pℤ/N` preserves `β` off `pℤ`. -/
theorem GcdData.beta_inv (h : GcdData N F H p q) (hc : Consistent N F H) {u : ZMod N}
    (hu : p ∣ u.val) (x : ZMod N) (hx : ¬ p ∣ x.val) : betaZ N F H (x + u) = betaZ N F H x := by
  have key : ∀ u ∈ AddSubgroup.closure (PZ N F H : Set (ZMod N)),
      p ∣ u.val ∧ ∀ x : ZMod N, ¬ p ∣ x.val → betaZ N F H (x + u) = betaZ N F H x := by
    refine closure_induction_fin (M := fun u => p ∣ u.val ∧ ∀ x : ZMod N, ¬ p ∣ x.val →
      betaZ N F H (x + u) = betaZ N F H x) ?_ ?_ ?_
    · exact ⟨by simp, fun x _ => by simp⟩
    · rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      refine ⟨?_, fun x hx => ?_⟩
      · rw [dvd_val_iff_cast h.p_dvd, map_add, (dvd_val_iff_cast h.p_dvd u).mp hu1,
          (dvd_val_iff_cast h.p_dvd v).mp hv1, add_zero]
      · have hxu : ¬ p ∣ (x + u).val := fun hh => hx ((dvd_val_add h.p_dvd hu1 x).mp hh)
        rw [← add_assoc, hv2 _ hxu, hu2 x hx]
    · intro s hs
      have hs1 : alphaZ N F H s ≠ 0 := by
        rw [Finset.mem_coe, mem_PZ] at hs
        rw [hs]; exact one_ne_zero
      exact ⟨h.dvd_of_alpha hc hs1, fun x hx => h.beta_step hc hs1 hx⟩
  exact (key u ((h.p_spec u).mpr hu)).2 x hx

/-- `β` is determined modulo `p` on the positions off `pℤ`. -/
theorem GcdData.beta_congr (h : GcdData N F H p q) (hc : Consistent N F H) {k k' : ℕ}
    (hk : 0 < k) (hkN : k < N) (hk' : 0 < k') (hk'N : k' < N) (hpk : ¬ p ∣ k)
    (hmod : k ≡ k' [MOD p]) : beta N F H k = beta N F H k' := by
  have hu : p ∣ ((k' : ZMod N) - (k : ZMod N)).val := by
    rw [dvd_val_iff_cast h.p_dvd, map_sub, map_natCast, map_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm, sub_self]
  have hx : ¬ p ∣ (k : ZMod N).val := by rw [ZMod.val_natCast_of_lt hkN]; exact hpk
  have := h.beta_inv hc hu (k : ZMod N) hx
  rw [add_sub_cancel, betaZ_natCast hk' hk'N, betaZ_natCast hk hkN] at this
  exact this.symm

theorem GcdData.p_le (h : GcdData N F H p q) : p ≤ N := Nat.le_of_dvd (NeZero.pos N) h.p_dvd

theorem GcdData.three_le_quot (h : GcdData N F H p q) (hc : Consistent N F H)
    (hA : ∃ x, alphaZ N F H x ≠ 0) : 3 ≤ N / p := by
  obtain ⟨x, hx⟩ := hA
  have hp0 := h.p_pos
  have hx0 : x ≠ 0 := by rintro rfl; exact hx alphaZ_zero
  have hxv0 : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
  have hxN := ZMod.val_lt x
  obtain ⟨c, hcx⟩ := h.dvd_of_alpha hc hx
  obtain ⟨m, hm⟩ := h.p_dvd
  have hdiv : N / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp0
  rw [hdiv]
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h'
    · rw [mul_zero] at hcx; omega
    · exact h'
  have hcm : c < m := by
    by_contra hh
    push Not at hh
    have := Nat.mul_le_mul_left p hh
    omega
  by_contra h3
  push Not at h3
  have hc1 : c = 1 := by omega
  have hm2 : m = 2 := by omega
  subst hc1 hm2
  have hneg : -x = x := by
    apply ZMod.val_injective
    rw [ZMod.neg_val, if_neg hx0]
    omega
  have h1 := alphaZ_neg hc x
  rw [hneg] at h1
  omega

theorem GcdData.dvd_switch (h : GcdData N F H p q) (hc : Consistent N F H) {E : ℕ}
    (hE : E ∈ switches N F H) : p ∣ E := by
  unfold switches at hE
  rw [Finset.mem_filter, Finset.mem_Ioo] at hE
  obtain ⟨⟨h0, hN⟩, hne⟩ := hE
  have hα : alphaZ N F H (E : ZMod N) ≠ 0 := by
    rw [alphaZ_natCast h0 hN]
    exact alpha_ne_zero_iff.mpr hne
  have := h.dvd_of_alpha hc hα
  rwa [ZMod.val_natCast_of_lt hN] at this

theorem GcdData.greatest (h : GcdData N F H p q) {d : ℕ} (hd : d ∣ N)
    (hsw : ∀ E ∈ switches N F H, d ∣ E) : d ∣ p := by
  have hle : AddSubgroup.closure (PZ N F H : Set (ZMod N)) ≤
      AddMonoidHom.ker (ZMod.castHom hd (ZMod d) : ZMod N →+* ZMod d).toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro x hx
    rw [Finset.mem_coe, mem_PZ] at hx
    have hx0 : x ≠ 0 := by rintro rfl; rw [alphaZ_zero] at hx; exact zero_ne_one hx
    have hv0 : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
    have hvN := ZMod.val_lt x
    have hα : alpha F H x.val ≠ 0 := by
      have : alphaZ N F H x = alpha F H x.val := by
        unfold alphaZ; rw [if_neg hv0.ne']
      rw [← this, hx]; exact one_ne_zero
    have hmem : x.val ∈ switches N F H := by
      unfold switches
      rw [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨hv0, hvN⟩, alpha_ne_zero_iff.mp hα⟩
    have := hsw _ hmem
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    exact (dvd_val_iff_cast hd x).mp this
  have hpmem : (p : ZMod N) ∈ AddSubgroup.closure (PZ N F H : Set (ZMod N)) := by
    rw [h.p_spec, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff h.p_dvd).mpr dvd_rfl
  have := (dvd_val_iff_cast hd _).mpr (hle hpmem)
  rw [ZMod.val_natCast] at this
  exact (Nat.dvd_mod_iff hd).mp this

theorem GcdData.agree (h : GcdData N F H p q) (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) (hpk : ¬ p ∣ k) : sgn F k = sgn H k := by
  by_contra hne
  apply hpk
  have hα : alphaZ N F H (k : ZMod N) ≠ 0 := by
    rw [alphaZ_natCast hk hkN]
    exact alpha_ne_zero_iff.mpr hne
  have := h.dvd_of_alpha hc hα
  rwa [ZMod.val_natCast_of_lt hkN] at this

/-- Both supports cannot lie in the subgroup `pℤ/N` when `q ≤ p`: `β` is nonzero at some position
off `pℤ`. -/
theorem GcdData.exists_beta_off (h : GcdData N F H p q) (hc : Consistent N F H)
    (hA : ∃ x, alphaZ N F H x ≠ 0) (hB : ∃ x, betaZ N F H x ≠ 0) (hqp : q ≤ p) :
    ∃ k, 0 < k ∧ k < N ∧ ¬ p ∣ k ∧ beta N F H k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hQ : ∀ y : ZMod N, betaZ N F H y ≠ 0 → p ∣ y.val := by
    intro y hy
    by_contra hpy
    have hy0 : y.val ≠ 0 := fun h0 => hpy (h0 ▸ dvd_zero p)
    have hlt := ZMod.val_lt y
    apply hy
    unfold betaZ
    rw [if_neg hy0]
    exact hcon _ (Nat.pos_of_ne_zero hy0) hlt hpy
  have hle : AddSubgroup.closure (QZ N F H : Set (ZMod N)) ≤
      AddSubgroup.closure (PZ N F H : Set (ZMod N)) := by
    rw [AddSubgroup.closure_le]
    intro y hy
    rw [Finset.mem_coe, mem_QZ] at hy
    exact (h.p_spec y).mpr (hQ y (by rw [hy]; exact one_ne_zero))
  have hqmem : (q : ZMod N) ∈ AddSubgroup.closure (QZ N F H : Set (ZMod N)) := by
    rw [h.q_spec, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff h.q_dvd).mpr dvd_rfl
  have hpq : p ∣ q := by
    have := (h.p_spec _).mp (hle hqmem)
    rw [ZMod.val_natCast] at this
    exact (Nat.dvd_mod_iff h.p_dvd).mp this
  have hpeq : p = q := le_antisymm (Nat.le_of_dvd h.q_pos hpq) hqp |>.symm ▸ rfl
  have hK : AddSubgroup.closure (PZ N F H : Set (ZMod N)) =
      AddSubgroup.closure (QZ N F H : Set (ZMod N)) := by
    ext x
    rw [h.p_spec, h.q_spec, hpeq]
  rcases closure_ne_of_sum_rule (AddSubgroup.closure (PZ N F H : Set (ZMod N)))
      (alphaZ N F H) (betaZ N F H) (alphaZ_eq_zero_or_betaZ_eq_zero hc) (alphaZ_neg hc)
      (betaZ_neg hc) (fun _ _ hx hy => sum_rule hc hx hy) alphaZ_cases betaZ_cases
      (fun x hx => mem_closure_PZ hc hx) (fun x hx => hK ▸ mem_closure_QZ hc hx) hA hB
    with h1 | h1
  · exact h1 rfl
  · exact h1 hK.symm

/-- The odd function `B0` modulo `p`, carrying `β` off `pℤ`. -/
def profileB0 (N : ℕ) (F H : Finset ℕ) (p : ℕ) (y : ZMod p) : ℤ :=
  if y.val = 0 then 0 else beta N F H y.val

theorem GcdData.B0_natCast (h : GcdData N F H p q) (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) (hpk : ¬ p ∣ k) : profileB0 N F H p (k : ZMod p) = beta N F H k := by
  have hp0 := h.p_pos
  have hle := h.p_le
  have hr : k % p ≠ 0 := fun h0 => hpk (Nat.dvd_of_mod_eq_zero h0)
  have hrp : k % p < p := Nat.mod_lt _ hp0
  unfold profileB0
  rw [ZMod.val_natCast, if_neg hr]
  exact h.beta_congr hc (Nat.pos_of_ne_zero hr) (by omega) hk hkN
    (fun hd => hr (Nat.eq_zero_of_dvd_of_lt hd hrp)) (Nat.mod_modEq k p)

omit [NeZero N] in
theorem profileB0_zero : profileB0 N F H p 0 = 0 := by simp [profileB0]

theorem GcdData.B0_odd (h : GcdData N F H p q) (hc : Consistent N F H) (y : ZMod p) :
    profileB0 N F H p (-y) = -profileB0 N F H p y := by
  have hp0 := h.p_pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hle := h.p_le
  by_cases hy : y = 0
  · subst hy; simp [profileB0_zero]
  · have hj0 : y.val ≠ 0 := fun h0 => hy ((ZMod.val_eq_zero y).mp h0)
    have hjp := ZMod.val_lt y
    have hn : (-y).val = p - y.val := by rw [ZMod.neg_val, if_neg hy]
    unfold profileB0
    rw [hn, if_neg (by omega), if_neg hj0]
    have hmod : (p - y.val) ≡ (N - y.val) [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_sub hjp.le, Nat.cast_sub (by omega), ZMod.natCast_self,
        (ZMod.natCast_eq_zero_iff N p).mpr h.p_dvd]
    have hnd : ¬ p ∣ p - y.val := fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [h.beta_congr hc (by omega) (by omega) (by omega) (by omega) hnd hmod]
    exact beta_odd hc (Nat.pos_of_ne_zero hj0) (by omega)

theorem GcdData.B0_ne (h : GcdData N F H p q) (hc : Consistent N F H)
    (hA : ∃ x, alphaZ N F H x ≠ 0) (hB : ∃ x, betaZ N F H x ≠ 0) (hqp : q ≤ p) :
    ∃ y, profileB0 N F H p y ≠ 0 := by
  obtain ⟨k, hk, hkN, hpk, hb⟩ := h.exists_beta_off hc hA hB hqp
  exact ⟨(k : ZMod p), by rw [h.B0_natCast hc hk hkN hpk]; exact hb⟩

theorem GcdData.B0_profile (h : GcdData N F H p q) (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) (hpk : ¬ p ∣ k) :
    (sgn F k - sgn F (N - k)) / 2 = profileB0 N F H p (k : ZMod p) := by
  rw [h.B0_natCast hc hk hkN hpk]
  have hnk : ¬ p ∣ N - k := fun hd => hpk (by
    have := Nat.dvd_sub h.p_dvd hd
    rwa [Nat.sub_sub_self hkN.le] at this)
  have := h.agree hc (k := N - k) (by omega) (by omega) hnk
  unfold beta
  rw [sgn_rev N H hk hkN.le, ← this]

end Aux

section Periods

variable {p : ℕ}

/-- The least period `ℓ` of a nonzero odd function modulo `p`: it divides `p` and is at least
three. -/
theorem exists_least_period (hp0 : 0 < p) (B0 : ZMod p → ℤ) (hzero : B0 0 = 0)
    (hodd : ∀ x, B0 (-x) = -B0 x) (hne : ∃ x, B0 x ≠ 0) :
    ∃ ℓ : ℕ, IsLeast {q : ℕ | 0 < q ∧ ∀ x : ZMod p, B0 (x + q) = B0 x} ℓ ∧ ℓ ∣ p ∧ 3 ≤ ℓ := by
  classical
  have : NeZero p := ⟨hp0.ne'⟩
  set S : Set ℕ := {q : ℕ | 0 < q ∧ ∀ x : ZMod p, B0 (x + q) = B0 x} with hS
  have hpS : p ∈ S := ⟨hp0, fun x => by simp⟩
  have hex : ∃ n, n ∈ S := ⟨p, hpS⟩
  have hℓS : Nat.find hex ∈ S := Nat.find_spec hex
  have hmin : ∀ m ∈ S, Nat.find hex ≤ m := fun m hm => Nat.find_min' hex hm
  set ℓ := Nat.find hex with hℓ
  have hper : ∀ x : ZMod p, B0 (x + ℓ) = B0 x := hℓS.2
  have hpermul : ∀ c : ℕ, ∀ x : ZMod p, B0 (x + ((ℓ * c : ℕ) : ZMod p)) = B0 x := by
    intro c
    induction c with
    | zero => intro x; simp
    | succ c ih =>
      intro x
      have : x + ((ℓ * (c + 1) : ℕ) : ZMod p) = (x + ((ℓ * c : ℕ) : ZMod p)) + ℓ := by
        push_cast; ring
      rw [this, hper, ih]
  refine ⟨ℓ, ⟨hℓS, hmin⟩, ?_, ?_⟩
  · by_contra hnd
    have hr : p % ℓ ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hrS : p % ℓ ∈ S := by
      refine ⟨Nat.pos_of_ne_zero hr, fun x => ?_⟩
      have e : x + ((p % ℓ : ℕ) : ZMod p) + ((ℓ * (p / ℓ) : ℕ) : ZMod p) = x := by
        have : ((ℓ * (p / ℓ) + p % ℓ : ℕ) : ZMod p) = 0 := by
          rw [Nat.div_add_mod]; exact ZMod.natCast_self p
        push_cast at this ⊢
        linear_combination this
      calc B0 (x + ((p % ℓ : ℕ) : ZMod p)) = B0 (x + ((p % ℓ : ℕ) : ZMod p)
            + ((ℓ * (p / ℓ) : ℕ) : ZMod p)) := (hpermul _ _).symm
        _ = B0 x := by rw [e]
    have := hmin _ hrS
    have := Nat.mod_lt p hℓS.1
    omega
  · have hℓ0 := hℓS.1
    by_contra h3
    push Not at h3
    have h2 : ∀ x : ZMod p, B0 (x + 2) = B0 x := by
      intro x
      have : ℓ = 1 ∨ ℓ = 2 := by omega
      rcases this with h1 | h1
      · have e : x + 2 = (x + 1) + 1 := by ring
        have h1' : ∀ y : ZMod p, B0 (y + 1) = B0 y := by
          intro y; have := hper y; rw [h1] at this; simpa using this
        rw [e, h1', h1']
      · have := hper x; rw [h1] at this; simpa using this
    have hB1 : B0 1 = 0 := by
      have e1 := h2 (-1)
      have e2 : (-1 : ZMod p) + 2 = 1 := by ring
      rw [e2, hodd] at e1
      omega
    have hall : ∀ n : ℕ, B0 (n : ZMod p) = 0 ∧ B0 ((n + 1 : ℕ) : ZMod p) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using hzero, by simpa using hB1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have : ((n + 1 + 1 : ℕ) : ZMod p) = ((n : ZMod p)) + 2 := by push_cast; ring
        rw [this, h2]
        exact ih.1
    obtain ⟨y, hy⟩ := hne
    apply hy
    have : y = ((y.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val y).symm
    rw [this]
    exact (hall _).1

end Periods

section Assembly

variable {N p q : ℕ} [NeZero N] {F H : Finset ℕ}

/-- `prop:profile` for the orientation with `q ≤ p`. -/
theorem GcdData.exists_profile (h : GcdData N F H p q) (hc : Consistent N F H)
    (hA : ∃ x, alphaZ N F H x ≠ 0) (hB : ∃ x, betaZ N F H x ≠ 0) (hqp : q ≤ p) :
    ∃ (ℓ : ℕ) (B0 : ZMod p → ℤ), Profile N F H p ℓ B0 := by
  obtain ⟨ℓ, hl, hdvd, h3⟩ := exists_least_period h.p_pos (profileB0 N F H p) profileB0_zero
    (h.B0_odd hc) (h.B0_ne hc hA hB hqp)
  exact ⟨ℓ, profileB0 N F H p,
    { p_dvd := h.p_dvd
      one_lt := h.one_lt hc hA hB hqp
      three_le_quot := h.three_le_quot hc hA
      p_dvd_switch := fun E hE => h.dvd_switch hc hE
      p_greatest := fun d hd hsw => h.greatest hd hsw
      agree := fun k hk hkN hpk => h.agree hc hk hkN hpk
      B0_zero := profileB0_zero
      B0_odd := h.B0_odd hc
      B0_ne := h.B0_ne hc hA hB hqp
      profile := fun k hk hkN hpk => h.B0_profile hc hk hkN hpk
      least_period := hl
      ell_dvd := hdvd
      three_le_ell := h3 }⟩

end Assembly

section Orientation

theorem revCuts_isCutSet {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) : IsCutSet N (revCuts N S) := by
  intro x hx
  rw [revCuts, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := Finset.mem_Ioo.mp (hS hy)
  exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩

/-- Cut sets with the same step words at the proper positions are equal. -/
theorem eq_of_sgn_eq {N : ℕ} {S T : Finset ℕ} (hS : IsCutSet N S) (hT : IsCutSet N T)
    (h : ∀ k, 0 < k → k < N → sgn S k = sgn T k) : S = T := by
  ext x
  by_cases hx : 0 < x ∧ x < N
  · have := h x hx.1 hx.2
    unfold sgn at this
    constructor
    · intro hxS
      by_contra hxT
      rw [if_pos hxS, if_neg hxT] at this
      omega
    · intro hxT
      by_contra hxS
      rw [if_pos hxT, if_neg hxS] at this
      omega
  · constructor
    · intro hxS
      exact absurd (Finset.mem_Ioo.mp (hS hxS)) hx
    · intro hxT
      exact absurd (Finset.mem_Ioo.mp (hT hxT)) hx

variable {N : ℕ} [NeZero N] {F H : Finset ℕ}

omit [NeZero N] in
theorem alphaZ_rev : alphaZ N F (revCuts N H) = betaZ N F H := rfl

omit [NeZero N] in
theorem betaZ_rev (hH : IsCutSet N H) : betaZ N F (revCuts N H) = alphaZ N F H := by
  funext x
  unfold betaZ alphaZ beta alpha
  rw [revCuts_revCuts hH]

theorem PZ_rev : PZ N F (revCuts N H) = QZ N F H := rfl

theorem QZ_rev (hH : IsCutSet N H) : QZ N F (revCuts N H) = PZ N F H := by
  unfold QZ PZ
  rw [betaZ_rev hH]

end Orientation

/-- `prop:profile`: after at most one half-turn of `H`, the gcd `p` of `N` and the switch positions
exceeds one, `N / p ≥ 3`, the two step words agree off `pℤ`, and `β` is carried there by a nonzero
odd function `B0` modulo `p` with least period `ℓ ≥ 3` dividing `p`. -/
theorem exists_profile {N : ℕ} {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hc : Consistent N F H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    ∃ H' : Finset ℕ, (H' = H ∨ H' = revCuts N H) ∧ Consistent N F H' ∧
      ∃ (p ℓ : ℕ) (B0 : ZMod p → ℤ), Profile N F H' p ℓ B0 := by
  have hN : N ≠ 0 := by
    rintro rfl
    apply hne
    have h1 : F = ∅ := by
      have := hF; unfold IsCutSet at this; simpa using this
    have h2 : H = ∅ := by
      have := hH; unfold IsCutSet at this; simpa using this
    rw [h1, h2]
  have : NeZero N := ⟨hN⟩
  have hA : ∃ x, alphaZ N F H x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    symm
    refine eq_of_sgn_eq hF hH fun k hk hkN => ?_
    have := hcon (k : ZMod N)
    rw [alphaZ_natCast hk hkN] at this
    by_contra hh
    exact alpha_ne_zero_iff.mpr hh this
  have hB : ∃ x, betaZ N F H x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hFeq : F = revCuts N H := by
      refine eq_of_sgn_eq hF (revCuts_isCutSet hH) fun k hk hkN => ?_
      have := hcon (k : ZMod N)
      rw [betaZ_natCast hk hkN] at this
      by_contra hh
      exact beta_ne_zero_iff.mpr hh this
    apply hrev
    rw [hFeq, revCuts_revCuts hH]
  obtain ⟨p, q, hg⟩ := exists_gcdData N F H
  by_cases hqp : q ≤ p
  · obtain ⟨ℓ, B0, hP⟩ := hg.exists_profile hc hA hB hqp
    exact ⟨H, Or.inl rfl, hc, p, ℓ, B0, hP⟩
  · have hc' := consistent_rev hH hc
    have hg' : GcdData N F (revCuts N H) q p :=
      { p_dvd := hg.q_dvd
        q_dvd := hg.p_dvd
        p_spec := fun x => by rw [PZ_rev]; exact hg.q_spec x
        q_spec := fun x => by rw [QZ_rev hH]; exact hg.p_spec x }
    have hA' : ∃ x, alphaZ N F (revCuts N H) x ≠ 0 := by rw [alphaZ_rev]; exact hB
    have hB' : ∃ x, betaZ N F (revCuts N H) x ≠ 0 := by rw [betaZ_rev hH]; exact hA
    obtain ⟨ℓ, B0, hP⟩ := hg'.exists_profile hc' hA' hB' (by omega)
    exact ⟨revCuts N H, Or.inr rfl, hc', q, ℓ, B0, hP⟩

end SkewRibbonClock

