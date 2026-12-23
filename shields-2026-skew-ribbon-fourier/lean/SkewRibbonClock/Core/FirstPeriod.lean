/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/FirstPeriod.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Propagation

/-!
# The first partial period

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:propagation`
(`lem:propagation`, `prop:first-period`).

For a switch `E`, the one-entry list `(E)` satisfies the hypotheses of `lem:propagation`
(`single_ctx`).  A position off `ℓℤ` where `f_u ≠ f_{E+u}` is then a defect (`defect_of_ne`).  For
`2E < N` there is none (`small_switch`); for `2E > N` the switch `N - E` is small and the
translation by `E` is reduced to it (`large_switch`); no switch is the midpoint
(`switch_ne_half`).  Every switch therefore translates the word off `ℓℤ` (`switch_inv`), and the
subgroup of `ℤ/Nℤ` of translations preserving the word off `ℓℤ` contains `p` (`first_period`).

Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

section Switch

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}

theorem mem_switches {E : ℕ} (hE : E ∈ switches N F H) :
    0 < E ∧ E < N ∧ sgn F E ≠ sgn H E := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hE
  have := Finset.mem_Ioo.mp h1
  exact ⟨this.1, this.2, h2⟩

/-- The one-entry list `(E)` of a switch `E` satisfies the hypotheses of `lem:propagation`. -/
theorem single_ctx (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) : Ctx N F H p ℓ B0 [E] := by
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have hpE := hp.p_dvd_switch E hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans hpE
  have hℓp : ℓ ≤ p := Nat.le_of_dvd (by have := hp.one_lt; omega) hp.ell_dvd
  refine ⟨hc, hp, ⟨by simp, by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]; exact ⟨hE0, hEN⟩
  · intro a ha
    rw [List.head?_cons, Option.mem_def, Option.some_inj] at ha
    rw [← ha]; exact hE
  · intro b hb; simp at hb
  · have h1 : p ∣ N - E := (Nat.dvd_sub_iff_right hEN.le hp.p_dvd).mpr hpE
    have h2 := Nat.le_of_dvd (by omega) h1
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  · intro u hu y hy hB hlt
    simp only [List.sum_cons, List.sum_nil, add_zero] at hlt hu
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      intro j hj
      simp only [List.toFinset_cons, List.toFinset_nil, List.take_zero, List.sum_nil,
        zero_add, Finset.sdiff_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, List.getD_cons_zero] at hj ⊢
      have hyl : ¬ ℓ ∣ y := fun h => hB (hp.B0_of_dvd h)
      rcases hj with (rfl | h) | (rfl | rfl)
      · simpa using hEsw
      · simp at h
      · have hag := hu.1.1
        constructor
        · intro h; exact absurd hag h
        · intro h; exact absurd (h ▸ hℓE) hu.2.1
      · have hag := hp.agree j hy (by omega) (hp.not_dvd_p hyl)
        constructor
        · intro h; exact absurd hag h
        · intro h; exact absurd (h ▸ hℓE) hyl
    · intro i hi1 hi2
      simp at hi2
      omega

/-- A position off `ℓℤ` where the translation by a switch `E` changes the sign is a defect. -/
theorem defect_of_ne (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) {u : ℕ} (hu0 : 0 < u) (huE : u < N - E) (hl : ¬ ℓ ∣ u)
    (hne : sgn F u ≠ sgn F (E + u)) : IsDefect N F H ℓ E u := by
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have hpE := hp.p_dvd_switch E hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans hpE
  have hpu : ¬ p ∣ u := hp.not_dvd_p hl
  have hpEu : ¬ p ∣ E + u := fun h => hpu ((Nat.dvd_add_right hpE).mp h)
  have hB0 : B0 (u : ZMod p) = 0 := by
    by_contra hB
    apply hne
    have h1 := hp.B0_eq_sgn hu0 (by omega) hpu hB
    have h2 : B0 ((E + u : ℕ) : ZMod p) = B0 (u : ZMod p) := hp.B0_add_dvd hℓE u
    have h3 := hp.B0_eq_sgn (x := E + u) (by omega) (by omega) hpEu (by rw [h2]; exact hB)
    rw [← h1, ← h3, h2]
  exact ⟨(hp.neutral_iff hu0 (by omega) hpu).mpr hB0, hl, hu0, huE, hne⟩

/-- The one-entry list `(E)` gives `lem:propagation` for the defects of `E`. -/
theorem single_prop (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) {u : ℕ} (hu : IsDefect N F H ℓ E u) :
    ∀ v, 0 < v → v < N - E → v ≡ u [MOD ℓ] →
      sgn F v = sgn F u ∧ sgn F u ≠ sgn F (E + v) := by
  have := Ctx.main (single_ctx hc hp hE) (u := u) (by simpa using hu)
  simpa using this

theorem not_dvd_mod_add {E k : ℕ} (hN : ℓ ∣ N) (hE : ℓ ∣ E) :
    ℓ ∣ (k + E) % N ↔ ℓ ∣ k := by
  rw [Nat.dvd_mod_iff hN]
  exact Nat.dvd_add_left hE

/-- A switch below the midpoint translates the word off `ℓℤ` (`prop:first-period`, `E < N/2`). -/
theorem small_switch (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) (h2 : 2 * E < N) :
    ∀ u, 0 < u → u < N - E → ¬ ℓ ∣ u → sgn F u = sgn F (E + u) := by
  intro u hu0 huE hl
  by_contra hne
  have hdef := defect_of_ne hp hE hu0 huE hl hne
  have hpE := hp.p_dvd_switch E hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans hpE
  have hℓp : ℓ ≤ p := Nat.le_of_dvd (by have := hp.one_lt; omega) hp.ell_dvd
  have hℓ0 : 0 < ℓ := by have := hp.three_le_ell; omega
  have hp2 : p ∣ N - 2 * E := (Nat.dvd_sub_iff_right h2.le hp.p_dvd).mpr (Dvd.dvd.mul_left hpE 2)
  have hpN := Nat.le_of_dvd (by omega) hp2
  set v := u % ℓ with hv
  have hvl : v < ℓ := Nat.mod_lt _ hℓ0
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hvu : v ≡ u [MOD ℓ] := (Nat.mod_modEq u ℓ)
  have hvE : v + E ≡ u [MOD ℓ] := by
    have : E ≡ 0 [MOD ℓ] := (Nat.modEq_zero_iff_dvd).mpr hℓE
    simpa using hvu.add this
  have a1 := single_prop hc hp hE hdef v hv0 (by omega) hvu
  have a2 := single_prop hc hp hE hdef (v + E) (by omega) (by omega) hvE
  exact a1.2 (by rw [add_comm, a2.1])

theorem switch_symm (hc : Consistent N F H) {E : ℕ} (hE : E ∈ switches N F H) :
    N - E ∈ switches N F H := by
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have lin := linear_rel hc hE0 hEN
  rw [sgn_rev N F hE0 hEN.le, sgn_rev N H hE0 hEN.le] at lin
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
  rcases sgn_eq_or F E with h1 | h1 <;> rcases sgn_eq_or H E with h2 | h2 <;>
    rcases sgn_eq_or F (N - E) with h3 | h3 <;> rcases sgn_eq_or H (N - E) with h4 | h4 <;>
    omega

theorem switch_ne_half (hc : Consistent N F H) {E : ℕ} (hE : E ∈ switches N F H) :
    2 * E ≠ N := by
  intro h
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have lin := linear_rel hc hE0 hEN
  rw [sgn_rev N F hE0 hEN.le, sgn_rev N H hE0 hEN.le, show N - E = E by omega] at lin
  omega

theorem chain_of_inv {h : ℕ} (hℓh : ℓ ∣ h)
    (hinv : ∀ x, 0 < x → x < N - h → ¬ ℓ ∣ x → sgn F x = sgn F (h + x)) :
    ∀ q r, 0 < r → ¬ ℓ ∣ r → r + q * h < N → sgn F (r + q * h) = sgn F r := by
  intro q
  induction q with
  | zero => intro r _ _ _; simp
  | succ q ih =>
    intro r hr hl hlt
    have e : r + (q + 1) * h = h + (r + q * h) := by ring
    have hlq : ¬ ℓ ∣ r + q * h := fun hd =>
      hl ((Nat.dvd_add_left (Dvd.dvd.mul_left hℓh q)).mp hd)
    have hb : r + q * h < N - h := by
      have e2 : (q + 1) * h = q * h + h := by ring
      rw [e2] at hlt
      omega
    rw [e, ← hinv (r + q * h) (by omega) hb hlq]
    exact ih r hr hl (by omega)

/-- A switch above the midpoint translates the word off `ℓℤ`, through the small switch
`N - E` (`prop:first-period`, `E > N/2`). -/
theorem large_switch (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) (h2 : N < 2 * E) :
    ∀ u, 0 < u → u < N - E → ¬ ℓ ∣ u → sgn F u = sgn F (E + u) := by
  intro u hu0 huE hl
  by_contra hne
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have hdef := defect_of_ne hp hE hu0 huE hl hne
  have hpE := hp.p_dvd_switch E hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans hpE
  have hhsw := switch_symm hc hE
  have hph : p ∣ N - E := (Nat.dvd_sub_iff_right hEN.le hp.p_dvd).mpr hpE
  have hℓh : ℓ ∣ N - E := hp.ell_dvd.trans hph
  have hsmall := small_switch hc hp hhsw (by omega)
  have hinv : ∀ x, 0 < x → x < N - (N - E) → ¬ ℓ ∣ x → sgn F x = sgn F ((N - E) + x) := hsmall
  have hℓ0 : 0 < N - E := by omega
  set r := (u + E) % (N - E) with hr
  have hrl : ¬ ℓ ∣ u + E := fun h => hl ((Nat.dvd_add_left hℓE).mp h)
  have hr0 : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hrl (hℓh.trans (Nat.dvd_of_mod_eq_zero h))
  have hrlt : r < N - E := Nat.mod_lt _ hℓ0
  have hrℓ : ¬ ℓ ∣ r := by
    intro h
    apply hrl
    have := (Nat.dvd_mod_iff hℓh).mp h
    exact this
  have hdiv : r + (u + E) / (N - E) * (N - E) = u + E := by
    have := Nat.mod_add_div (u + E) (N - E)
    rw [hr]; nlinarith
  have hch := chain_of_inv hℓh hinv ((u + E) / (N - E)) r hr0 hrℓ (by omega)
  rw [hdiv] at hch
  have hvu : r ≡ u [MOD ℓ] := by
    have h1 : r ≡ u + E [MOD ℓ] :=
      ((Nat.mod_modEq (u + E) (N - E)).of_dvd hℓh)
    have h2 : u + E ≡ u [MOD ℓ] := by
      simpa using (Nat.ModEq.refl u).add ((Nat.modEq_zero_iff_dvd).mpr hℓE)
    exact h1.trans h2
  have := (single_prop hc hp hE hdef r hr0 hrlt hvu).1
  apply hne
  rw [add_comm, hch, this]

theorem switch_inv (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) :
    ∀ u, 0 < u → u < N - E → ¬ ℓ ∣ u → sgn F u = sgn F (E + u) := by
  rcases lt_trichotomy (2 * E) N with h | h | h
  · exact small_switch hc hp hE h
  · exact absurd h (switch_ne_half hc hE)
  · exact large_switch hc hp hE h

/-- Every switch translates the word off `ℓℤ`, cyclically modulo `N`. -/
theorem switch_cyclic (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) {E : ℕ}
    (hE : E ∈ switches N F H) {k : ℕ} (hk0 : 0 < k) (hkN : k < N) (hl : ¬ ℓ ∣ k) :
    sgn F ((k + E) % N) = sgn F k := by
  obtain ⟨hE0, hEN, hEsw⟩ := mem_switches hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans (hp.p_dvd_switch E hE)
  have hNℓ := hp.ell_dvd_N
  by_cases hlt : k + E < N
  · rw [Nat.mod_eq_of_lt hlt, add_comm]
    exact (switch_inv hc hp hE k hk0 (by omega) hl).symm
  · have hne : k + E ≠ N := by
      intro h
      apply hl
      have : ℓ ∣ k + E := h ▸ hNℓ
      exact (Nat.dvd_add_left hℓE).mp this
    have hmod : (k + E) % N = k + E - N := by
      rw [show k + E = (k + E - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hhsw := switch_symm hc hE
    have hℓh : ℓ ∣ N - E := Nat.dvd_sub hNℓ hℓE
    have hk' : ¬ ℓ ∣ k + E - N := by
      intro h
      apply hl
      have e : k = (k + E - N) + (N - E) := by omega
      rw [e]; exact Nat.dvd_add h hℓh
    have := switch_inv hc hp hhsw (k + E - N) (by omega) (by omega) hk'
    rw [hmod, this, show N - E + (k + E - N) = k by omega]

end Switch

/-! ### The subgroup of translations -/

section Subgroup

variable (N : ℕ) [NeZero N] (F : Finset ℕ) (ℓ : ℕ)

/-- The word `f` on `ℤ/Nℤ`, set to zero on `ℓℤ`. -/
def phi (x : ZMod N) : ℤ := if ℓ ∣ x.val then 0 else sgn F x.val

/-- The translations of `ℤ/Nℤ` preserving the word off `ℓℤ`. -/
def invSubgroup : AddSubgroup (ZMod N) where
  carrier := {m | ∀ x : ZMod N, phi N F ℓ (x + m) = phi N F ℓ x}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    simp only [Set.mem_setOf_eq] at ha ⊢
    have := ha (x + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

variable {N}

theorem exists_gen (P : AddSubgroup (ZMod N)) :
    ∃ g : ℕ, 0 < g ∧ (g : ZMod N) ∈ P ∧ ∀ a : ℕ, (a : ZMod N) ∈ P → g ∣ a := by
  have hex : ∃ m : ℕ, 0 < m ∧ (m : ZMod N) ∈ P :=
    ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), by rw [ZMod.natCast_self]; exact P.zero_mem⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun a ha => ?_⟩
  set g := Nat.find hex with hg
  have hg0 := (Nat.find_spec hex).1
  have hgP := (Nat.find_spec hex).2
  have hr : ((a % g : ℕ) : ZMod N) ∈ P := by
    have e : ((a % g : ℕ) : ZMod N) = (a : ZMod N) - (a / g) • (g : ZMod N) := by
      have := Nat.mod_add_div a g
      have h2 := congrArg (Nat.cast : ℕ → ZMod N) this
      push_cast at h2
      rw [nsmul_eq_mul]
      linear_combination h2
    rw [e]
    exact P.sub_mem ha (P.nsmul_mem hgP _)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hpos : 0 < a % g := Nat.pos_of_ne_zero hne
  exact Nat.find_min hex (Nat.mod_lt a hg0) ⟨hpos, hr⟩

end Subgroup

/-- `prop:first-period`: the common word of `F` and `H` off `ℓℤ` is `p`-periodic, the positions
being read cyclically modulo `N`. -/
theorem first_period {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}
    (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) :
    ∀ k, 0 < k → k < N → ¬ ℓ ∣ k → sgn F ((k + p) % N) = sgn F k := by
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have := hp.three_le_quot
      rw [h0] at this
      simp at this
    · exact h0
  have : NeZero N := ⟨hNpos.ne'⟩
  have hℓN := hp.ell_dvd_N
  -- every switch lies in the subgroup of translations
  have hsw : ∀ E ∈ switches N F H, (E : ZMod N) ∈ invSubgroup N F ℓ := by
    intro E hE x
    obtain ⟨hE0, hEN, _⟩ := mem_switches hE
    have hℓE : ℓ ∣ E := hp.ell_dvd.trans (hp.p_dvd_switch E hE)
    have hv : (x + (E : ZMod N)).val = (x.val + E) % N := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hEN]
    unfold phi
    rw [hv]
    by_cases hl : ℓ ∣ x.val
    · rw [if_pos hl, if_pos ((not_dvd_mod_add hℓN hℓE).mpr hl)]
    · have hlt := ZMod.val_lt x
      have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun h => hl (h ▸ dvd_zero ℓ)
      rw [if_neg hl, if_neg (fun h => hl ((not_dvd_mod_add hℓN hℓE).mp h))]
      exact switch_cyclic hc hp hE hx0 hlt hl
  obtain ⟨g, hg0, hgP, hgmin⟩ := exists_gen (invSubgroup N F ℓ)
  have hgN : g ∣ N := hgmin N (by rw [ZMod.natCast_self]; exact AddSubgroup.zero_mem _)
  have hgsw : ∀ E ∈ switches N F H, g ∣ E := fun E hE => hgmin E (hsw E hE)
  have hgp : g ∣ p := hp.p_greatest g hgN hgsw
  have hpP : (p : ZMod N) ∈ invSubgroup N F ℓ := by
    obtain ⟨t, ht⟩ := hgp
    rw [ht]
    push_cast
    have := AddSubgroup.nsmul_mem (invSubgroup N F ℓ) hgP t
    rwa [nsmul_eq_mul, mul_comm] at this
  intro k hk0 hkN hl
  have hpN : p ≤ N := Nat.le_of_dvd hNpos hp.p_dvd
  have hvk : ((k : ZMod N)).val = k := ZMod.val_natCast_of_lt hkN
  have hv : ((k : ZMod N) + (p : ZMod N)).val = (k + p) % N := by
    rw [← Nat.cast_add, ZMod.val_natCast]
  have h := hpP (k : ZMod N)
  unfold phi at h
  rw [hv, hvk] at h
  have hℓp : ℓ ∣ p := hp.ell_dvd
  rw [if_neg hl, if_neg (fun hd => hl ((not_dvd_mod_add hℓN hℓp).mp hd))] at h
  exact h

end SkewRibbonClock
