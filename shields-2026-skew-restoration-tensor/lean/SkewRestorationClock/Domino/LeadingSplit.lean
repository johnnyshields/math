/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingSplit.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.LeadingStrict

/-!
# Fourier inversion for the level list

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:leading`, `eq:split-leading`): inversion of `eq:transform` on the leading level.

For a list `Θ` (the row list `Θ_r = Z(0)_{r, r+h}` of the leading level) and `F(u) = Σ_r Θ_r ζ^{ur}`
(the Fourier coefficient `f_h`), `inversion`: `Σ_u F(u) ζ^{-ur} = p Θ_r` for `0 ≤ r < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {p : ℕ} [NeZero p] {L : Type*} [Field L] {ζ : L}

/-- Sums over `ℤ/pℤ` are sums over `range p`. -/
theorem sum_zmod_eq_sum_range (H : ZMod p → L) :
    ∑ u : ZMod p, H u = ∑ n ∈ Finset.range p, H (n : ZMod p) := by
  refine Finset.sum_nbij' (fun u : ZMod p => u.val) (fun n : ℕ => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
  · intro n _; exact Finset.mem_univ _
  · intro u _; exact ZMod.natCast_zmod_val u
  · intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  · intro u _; rw [ZMod.natCast_zmod_val]

/-- The Fourier coefficient of a list. -/
def fourierCoeff (ζ : L) (Θ : ℕ → L) (u : ZMod p) : L :=
  ∑ n ∈ Finset.range p, Θ n * ζ ^ (u.val * n)

theorem geom_zpow (hζ : IsPrimitiveRoot ζ p) (k : ℤ) :
    ∑ n ∈ Finset.range p, ζ ^ (k * (n : ℤ)) = if (p : ℤ) ∣ k then (p : L) else 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hterm : ∀ n : ℕ, ζ ^ (k * (n : ℤ)) = (ζ ^ k) ^ n := fun n => by
    rw [← zpow_natCast, ← zpow_mul]
  simp only [hterm]
  by_cases hk : (p : ℤ) ∣ k
  · have : ζ ^ k = 1 := (hζ.zpow_eq_one_iff_dvd k).mpr hk
    simp [this, hk]
  · have h1 : ζ ^ k ≠ 1 := fun h => hk ((hζ.zpow_eq_one_iff_dvd k).mp h)
    have h2 : (ζ ^ k) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]
    simp [hk]

/-- **Fourier inversion of the level list.** -/
theorem inversion (hζ : IsPrimitiveRoot ζ p) (Θ : ℕ → L) {r : ℕ} (hr : r < p) :
    ∑ u : ZMod p, fourierCoeff ζ Θ u * ζ ^ (-(r : ℤ) * (u.val : ℤ)) = (p : L) * Θ r := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  rw [sum_zmod_eq_sum_range]
  simp only [fourierCoeff, ZMod.val_natCast]
  have e : ∀ m ∈ Finset.range p,
      (∑ n ∈ Finset.range p, Θ n * ζ ^ (m * n)) * ζ ^ (-(r : ℤ) * (m : ℤ)) =
      ∑ n ∈ Finset.range p, Θ n * ζ ^ (((n : ℤ) - r) * (m : ℤ)) := by
    intro m _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← zpow_natCast ζ (m * n), ← zpow_add₀ hζ0]
    congr 2
    push_cast; ring
  rw [Finset.sum_congr rfl fun m hm => by
    simp only [Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]; exact e m hm, Finset.sum_comm]
  have e2 : ∀ n ∈ Finset.range p, ∑ m ∈ Finset.range p, Θ n * ζ ^ (((n : ℤ) - r) * (m : ℤ)) =
      Θ n * (if n = r then (p : L) else 0) := by
    intro n hn
    rw [← Finset.mul_sum, geom_zpow hζ]
    have : ((p : ℤ) ∣ (n : ℤ) - r) ↔ n = r := by
      constructor
      · intro h
        have hn' := Finset.mem_range.mp hn
        have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
        omega
      · intro h; rw [h]; simp
    simp only [this]
  rw [Finset.sum_congr rfl e2, Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

section Split

open Classical in
/-- The inside part of the level: `Σ_{u ∈ G} f(u) ζ^{-ur}`. -/
noncomputable def sumIn (ζ : L) (F : ZMod p → L) (G : AddSubgroup (ZMod p)) (r : ℤ) : L :=
  ∑ u : ZMod p, if u ∈ G then F u * eps ζ (-r) u else 0

open Classical in
/-- The outside part: `Σ_{u ∉ G} f(u) ζ^{-ur}`. -/
noncomputable def sumOut (ζ : L) (F : ZMod p → L) (G : AddSubgroup (ZMod p)) (r : ℤ) : L :=
  ∑ u : ZMod p, if u ∈ G then 0 else F u * eps ζ (-r) u

theorem fourier_split (ζ : L) (F : ZMod p → L) (G : AddSubgroup (ZMod p)) (r : ℤ) :
    ∑ u : ZMod p, F u * eps ζ (-r) u = sumIn ζ F G r + sumOut ζ F G r := by
  classical
  unfold sumIn sumOut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ G <;> simp [hu]

/-- **The outside part vanishes at rows not divisible by `q`.**  If `F` is invariant under the
translation by `g₀ ∈ G` outside `G` and `ζ^{-r g₀} ≠ 1`, then `Σ_{u ∉ G} F(u) ζ^{-ur} = 0`. -/
theorem sumOut_eq_zero (hζ : IsPrimitiveRoot ζ p) (F : ZMod p → L) (G : AddSubgroup (ZMod p))
    (hinv : ∀ u, u ∉ G → ∀ g ∈ G, F (u + g) = F u) {g₀ : ZMod p} (hg₀ : g₀ ∈ G) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ r * (g₀.val : ℤ)) : sumOut ζ F G r = 0 := by
  classical
  have e1 : sumOut ζ F G r = eps ζ (-r) g₀ * sumOut ζ F G r := by
    have hs := Equiv.sum_comp (Equiv.addRight g₀)
      (fun u => if u ∈ G then (0 : L) else F u * eps ζ (-r) u)
    unfold sumOut
    nth_rewrite 1 [← hs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmem : (u + g₀ ∈ G) ↔ u ∈ G := by
      constructor
      · intro h; simpa using G.sub_mem h hg₀
      · intro h; exact G.add_mem h hg₀
    simp only [Equiv.coe_addRight]
    by_cases hu : u ∈ G
    · simp only [hu, hmem.mpr hu, ite_true, mul_zero]
    · have h2 : u + g₀ ∉ G := fun h => hu (hmem.mp h)
      simp only [hu, h2, ite_false]
      rw [hinv u hu g₀ hg₀, eps_add hζ]
      ring
  have hne : eps ζ (-r) g₀ ≠ 1 := by
    intro h
    unfold eps at h
    exact hr (by simpa using (hζ.zpow_eq_one_iff_dvd _).mp h |>.neg_right)
  have : (1 - eps ζ (-r) g₀) * sumOut ζ F G r = 0 := by linear_combination e1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

theorem eps_neg_arg (hζ : IsPrimitiveRoot ζ p) (c : ℤ) (u : ZMod p) :
    eps ζ c (-u) = eps ζ (-c) u := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have h1 := eps_neg hζ c u
  have h2 : eps ζ (-c) u * eps ζ c u = 1 := by
    unfold eps; rw [← zpow_add₀ hζ0]; simp
  exact mul_right_cancel₀ (eps_ne_zero hζ c u) (h1.trans h2.symm)

theorem sumIn_add (hζ : IsPrimitiveRoot ζ p) (F : ZMod p → L) (G : AddSubgroup (ZMod p)) (r c : ℤ)
    (hc : ∀ u ∈ G, eps ζ (-c) u = 1) : sumIn ζ F G (r + c) = sumIn ζ F G r := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  unfold sumIn
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ G
  · simp only [hu, ite_true]
    have : eps ζ (-(r + c)) u = eps ζ (-r) u * eps ζ (-c) u := by
      unfold eps; rw [← zpow_add₀ hζ0]; congr 1; ring
    rw [this, hc u hu, mul_one]
  · simp [hu]

theorem sumIn_neg (hζ : IsPrimitiveRoot ζ p) (F : ZMod p → L) (G : AddSubgroup (ZMod p)) (r : ℤ)
    (hodd : ∀ u ∈ G, F (-u) = -F u) : sumIn ζ F G (-r) = -sumIn ζ F G r := by
  classical
  unfold sumIn
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.neg_apply]
  by_cases hu : u ∈ G
  · have hu' : -u ∈ G := G.neg_mem hu
    simp only [hu, hu', ite_true]
    rw [hodd u hu, eps_neg_arg hζ, neg_neg]
    ring
  · have hu' : -u ∉ G := fun h => hu (by simpa using G.neg_mem h)
    simp [hu, hu']

end Split

section Skew

theorem eps_congr (hζ : IsPrimitiveRoot ζ p) {c c' : ℤ} (h : (p : ℤ) ∣ c - c') (u : ZMod p) :
    eps ζ c u = eps ζ c' u := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  unfold eps
  have h1 : ζ ^ ((c - c') * (u.val : ℤ)) = 1 :=
    (hζ.zpow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left h _)
  rw [sub_mul, zpow_sub₀ hζ0, div_eq_one_iff_eq (zpow_ne_zero _ hζ0)] at h1
  exact h1

/-- **The skew relation of the row list.**  If `f(-u) = -ζ^{c u} f(u)` for the Fourier coefficient
`f` of the list `Θ`, then `Θ_r = -Θ_{(-r-c) mod p}` for `0 ≤ r < p`. -/
theorem row_skew (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0) (Θ : ℕ → L) (c : ℤ)
    (twF : ∀ u : ZMod p, fourierCoeff ζ Θ (-u) = -(eps ζ c u * fourierCoeff ζ Θ u)) {r : ℕ}
    (hr : r < p) :
    Θ r = -Θ ((-(r : ℤ) - c) % (p : ℤ)).toNat := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set t := ((-(r : ℤ) - c) % (p : ℤ)).toNat with ht
  have htz : (t : ℤ) = (-(r : ℤ) - c) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have htp : t < p := by
    have := Int.emod_lt_of_pos (-(r : ℤ) - c) (by exact_mod_cast hp : (0 : ℤ) < p)
    omega
  have e1 := inversion hζ Θ hr
  have e2 := inversion hζ Θ htp
  set F := fourierCoeff ζ Θ with hF
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have emul : ∀ (a b : ℤ) (u : ZMod p), eps ζ a u * eps ζ b u = eps ζ (a + b) u := by
    intro a b u; unfold eps; rw [← zpow_add₀ hζ0]; congr 1; ring
  have hdiv : (p : ℤ) ∣ (c + (r : ℤ)) - (-(t : ℤ)) := by
    have : (p : ℤ) ∣ (-(r : ℤ) - c) - (t : ℤ) := by
      rw [htz]
      exact ⟨(-(r : ℤ) - c) / p, by have := Int.mul_ediv_add_emod (-(r : ℤ) - c) p; omega⟩
    have h2 := this.neg_right
    convert h2 using 1; ring
  have step : ∑ u : ZMod p, F u * eps ζ (-(r : ℤ)) u =
      -∑ u : ZMod p, F u * eps ζ (-(t : ℤ)) u := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun u => F u * eps ζ (-(r : ℤ)) u),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.neg_apply]
    rw [twF u, eps_neg_arg hζ, neg_neg, ← eps_congr hζ hdiv u, ← emul]
    ring
  have step' : ∑ u : ZMod p, F u * ζ ^ (-(r : ℤ) * (u.val : ℤ)) =
      -∑ u : ZMod p, F u * ζ ^ (-(t : ℤ) * (u.val : ℤ)) := step
  have : (p : L) * Θ r = -((p : L) * Θ t) := by
    rw [← e1, ← e2, step']
  exact mul_left_cancel₀ hpL (by rw [this]; ring)

end Skew

section Assembly

/-- **`eq:split-leading`.**  Let `Θ` be the row list of the red leading level, `F = f_h` its
Fourier coefficient, `G` the blue-generated subgroup of order `q`, and
`α(r) = p⁻¹ Σ_{u ∈ G} f_h(u) ζ^{-ur}`.  Then
* `Θ_r = α(r)` for `0 ≤ r < p` with `q ∤ r` (the outside cosets contribute only at rows divisible
  by `q`);
* `α` is `q`-periodic and odd, hence vanishes at multiples of `q`.
In particular `θ_r = Θ_r` at multiples of `q` is the whole simultaneous row list. -/
theorem split_leading (hL2 : (2 : L) ≠ 0) (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0)
    (cd : ColorData p) (F Gf : ZMod p → L) (ch cb : ℤ)
    (hF : ∀ u, F u ≠ 0 ↔ u ∈ cd.red) (hG : ∀ u, Gf u ≠ 0 ↔ u ∈ cd.blue)
    (negR : ∀ u ∈ cd.red, -u ∈ cd.red) (negB : ∀ u ∈ cd.blue, -u ∈ cd.blue)
    (twF : ∀ u, F (-u) = -(eps ζ ch u * F u)) (twG : ∀ u, Gf (-u) = -(eps ζ cb u * Gf u))
    (Rs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.red → F u = F (u - v))
    (Bs : ∀ u v, u ∈ cd.red → v ∈ cd.blue → v - u ∈ cd.blue → Gf v = Gf (v - u))
    {m₀ : ℕ} (hm₀ : ∃ x ∈ cd.red, addOrderOf x = m₀ ∧ ∀ y ∈ cd.red ∪ cd.blue, addOrderOf y ≤ m₀)
    (Θ : ℕ → L) (hΘ : ∀ u, F u = fourierCoeff ζ Θ u) :
    (∀ r : ℕ, r < p → ¬ (blueOrder cd : ℤ) ∣ (r : ℤ) →
        Θ r = (p : L)⁻¹ * sumIn ζ F (AddSubgroup.closure cd.blue) r) ∧
      (∀ r : ℤ, (p : L)⁻¹ * sumIn ζ F (AddSubgroup.closure cd.blue) (r + blueOrder cd) =
        (p : L)⁻¹ * sumIn ζ F (AddSubgroup.closure cd.blue) r) ∧
      (∀ r : ℤ, (p : L)⁻¹ * sumIn ζ F (AddSubgroup.closure cd.blue) (-r) =
        -((p : L)⁻¹ * sumIn ζ F (AddSubgroup.closure cd.blue) r)) ∧
      (∀ r : ℤ, (blueOrder cd : ℤ) ∣ r →
        sumIn ζ F (AddSubgroup.closure cd.blue) r = 0) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hlt := blueOrder_lt hL2 hζ cd F Gf ch cb hF hG negR negB twF twG Rs Bs hm₀
  obtain ⟨hq1, hqm, hmp⟩ := leading_arith cd hm₀
  have hqp : blueOrder cd ∣ p := hqm.trans hmp
  have hq0 : 0 < blueOrder cd := by omega
  have trivG := eps_trivial_G hL2 hζ cd F Gf ch cb hF hG negR negB twF twG Rs Bs hm₀
  set G := AddSubgroup.closure cd.blue with hGdef
  obtain ⟨hrange, -⟩ := closure_blue_eq_range cd hqp rfl
  -- translation invariance outside G
  have hinv : ∀ u, u ∉ G → ∀ g ∈ G, F (u + g) = F u := by
    intro u hu g hg
    by_cases hur : u ∈ cd.red
    · exact (coset_red cd F negB Rs negR hur hu hg).2
    · have hF0 : F u = 0 := by by_contra h; exact hur ((hF u).mp h)
      by_cases h1 : F (u + g) = 0
      · rw [h1, hF0]
      · exfalso
        have hr : u + g ∈ cd.red := (hF _).mp h1
        have hnG : u + g ∉ G := fun h => hu (by simpa using G.sub_mem h hg)
        have := (coset_red cd F negB Rs negR hr hnG (G.neg_mem hg)).2
        rw [add_neg_cancel_right] at this
        exact h1 (this.symm.trans hF0)
  -- oddness on G
  have hodd : ∀ u ∈ G, F (-u) = -F u := by
    intro u hu
    rw [twF u, trivG u hu, one_mul]
  -- periodicity
  have hper : ∀ u ∈ G, eps ζ (-(blueOrder cd : ℤ)) u = 1 := by
    intro u hu
    have h1 : addOrderOf (⟨u, hu⟩ : G) ∣ blueOrder cd := by
      unfold blueOrder; exact addOrderOf_dvd_natCard _
    have h2 : addOrderOf u ∣ blueOrder cd := (AddSubgroup.addOrderOf_coe ⟨u, hu⟩).symm ▸ h1
    have h3 : blueOrder cd • u = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp h2
    have h4 : ((blueOrder cd * u.val : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact h3
    rw [ZMod.natCast_eq_zero_iff] at h4
    unfold eps
    rw [hζ.zpow_eq_one_iff_dvd]
    have : (-(blueOrder cd : ℤ)) * (u.val : ℤ) = -((blueOrder cd * u.val : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]
    exact (Int.natCast_dvd_natCast.mpr h4).neg_right
  -- the generator
  have hNZ : NeZero (blueOrder cd) := neZero_of_dvd hqp
  have hg0 : iota hqp (((1 : ℕ) : ZMod (blueOrder cd))) ∈ G := by
    rw [hGdef, hrange]; exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hqp
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => NeZero.ne p (by rw [hd, h0, mul_zero]))
  have hpd : p / blueOrder cd = d := by
    have := Nat.mul_div_cancel_left d hq0
    rw [← hd] at this; exact this
  have hdlt : d < p := calc d < blueOrder cd * d := by nlinarith
    _ = p := hd.symm
  have hgval : (iota ⟨d, hd⟩ (((1 : ℕ) : ZMod (blueOrder cd)))).val = d := by
    rw [iota_natCast, hpd, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt]
  have hout : ∀ r : ℤ, ¬ (blueOrder cd : ℤ) ∣ r → sumOut ζ F G r = 0 := by
    intro r hr
    refine sumOut_eq_zero hζ F G hinv hg0 r ?_
    rw [hgval]
    intro h
    apply hr
    rw [hd] at h
    have : ((blueOrder cd : ℤ) * d) ∣ r * d := by exact_mod_cast h
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hdpos.ne') this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr hrq
    have h1 := inversion hζ Θ hr
    simp only [← hΘ] at h1
    have h2 := fourier_split ζ F G (r : ℤ)
    have h3 : ∑ u : ZMod p, F u * eps ζ (-(r : ℤ)) u = (p : L) * Θ r := h1
    rw [h2, hout r hrq, add_zero] at h3
    rw [h3]; field_simp
  · intro r
    rw [sumIn_add hζ F G r _ hper]
  · intro r
    rw [sumIn_neg hζ F G r hodd]; ring
  · intro r hr
    obtain ⟨k, rfl⟩ := hr
    have h0 := sumIn_neg hζ F G 0 hodd
    simp only [neg_zero] at h0
    have h00 : sumIn ζ F G 0 = 0 := by
      have : (2 : L) * sumIn ζ F G 0 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left hL2
    have hnat : ∀ n : ℕ, sumIn ζ F G ((blueOrder cd : ℤ) * n) = 0 := by
      intro n
      induction n with
      | zero => simpa using h00
      | succ n ih =>
        rw [show (blueOrder cd : ℤ) * ((n + 1 : ℕ) : ℤ) = (blueOrder cd : ℤ) * n + blueOrder cd by
          push_cast; ring, sumIn_add hζ F G _ _ hper, ih]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact hnat n
    · rw [mul_neg, sumIn_neg hζ F G _ hodd, hnat n, neg_zero]

end Assembly

end SkewRestorationClock.Domino
