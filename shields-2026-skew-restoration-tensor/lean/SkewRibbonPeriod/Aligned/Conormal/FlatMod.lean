-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/FlatMod.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/FlatMod.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/FlatMod.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.FactorFlat
import SkewRibbonPeriod.Aligned.Conormal.PrimeReduction

/-!
# Degree additivity modulo a high prime

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`):
"The source is a connected prime of larger span, so its residue is nonzero.  Polynomial degree
additivity in each spectator therefore makes every complete link in
`eq:ordered-conormal-chain` spectator-flat."

The source residue is read modulo a high prime `P`.  `flat_mod_of_mul` is degree additivity in a
ring `S` with a prime `I` stable under a derivation `D`, with `ℚ`-integers outside `I`: if `x`, `y`
are locally nilpotent modulo `I`, `x y ∉ I` and `D (x y) ∈ I`, then `D x ∈ I`.

For a pivot system, a spectator `s ≥ q` and a prime `P` of `Λ` killed by the compensator, the ring
is the localization `S_P` of `Λ` at the flat polynomials prime to `P` (`locSet`), inside the
fraction field; the compensator maps it to itself and is locally nilpotent there
(`locSet_der`, `locSet_isLN`), and `P S_P` is a prime with the required properties
(`flat_mod_prime`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

section Generic

variable {K : Type*} [Field K] {_inst : Algebra ℚ K} (D : Derivation ℚ K K)

/-- **Degree additivity modulo a prime.** -/
theorem flat_mod_of_mul (S : Subring K) (I : Set K) (hSD : ∀ x ∈ S, D x ∈ S)
    (hIadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hImul : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hID : ∀ x ∈ I, D x ∈ I)
    (hprime : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ I → x ∈ I ∨ y ∈ I)
    (hchar : ∀ n : ℕ, 0 < n → (n : K) ∉ I) (h0 : (0 : K) ∈ I)
    {x y : K} (hx : x ∈ S) (hy : y ∈ S) (hxn : ∃ n, D^[n] x ∈ I) (hyn : ∃ n, D^[n] y ∈ I)
    (hxy : D (x * y) ∈ I) (hxy0 : x * y ∉ I) : D x ∈ I := by
  have hiterS : ∀ n, ∀ z ∈ S, D^[n] z ∈ S := by
    intro n; induction n with
    | zero => intro z hz; exact hz
    | succ n ih => intro z hz; rw [Function.iterate_succ_apply']; exact hSD _ (ih z hz)
  have hiterI : ∀ n, ∀ z ∈ I, D^[n] z ∈ I := by
    intro n; induction n with
    | zero => intro z hz; exact hz
    | succ n ih => intro z hz; rw [Function.iterate_succ_apply']; exact hID _ (ih z hz)
  have hle : ∀ {z : K} {m n : ℕ}, D^[m] z ∈ I → m ≤ n → D^[n] z ∈ I := by
    intro z m n hm hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm, Function.iterate_add_apply]; exact hiterI k _ hm
  have hneg : ∀ z ∈ I, -z ∈ I := fun z hz => by
    rw [neg_eq_neg_one_mul]; exact hImul _ (S.neg_mem S.one_mem) _ hz
  have hsum : ∀ (t : Finset (ℕ × ℕ)) (f : ℕ × ℕ → K), (∀ i ∈ t, f i ∈ I) → ∑ i ∈ t, f i ∈ I := by
    intro t f hf
    classical
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hIadd _ (hf i (Finset.mem_insert_self _ _)) _
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hx0 : x ∉ I := fun h => hxy0 (by rw [mul_comm]; exact hImul y hy x h)
  have hy0 : y ∉ I := fun h => hxy0 (hImul x hx y h)
  have hxn' : ∃ n, D^[n + 1] x ∈ I := by
    obtain ⟨n, hn⟩ := hxn; exact ⟨n, hle hn (Nat.le_succ n)⟩
  have hyn' : ∃ n, D^[n + 1] y ∈ I := by
    obtain ⟨n, hn⟩ := hyn; exact ⟨n, hle hn (Nat.le_succ n)⟩
  classical
  set a := Nat.find hxn' with ha
  set b := Nat.find hyn' with hb
  have ha1 : D^[a + 1] x ∈ I := Nat.find_spec hxn'
  have hb1 : D^[b + 1] y ∈ I := Nat.find_spec hyn'
  have hmin : ∀ {z : K} (hz0 : z ∉ I) (hz : ∃ n, D^[n + 1] z ∈ I), D^[Nat.find hz] z ∉ I := by
    intro z hz0 hz
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hz) with h | h
    · rw [h]; exact hz0
    · rw [h]; exact Nat.find_min hz (by omega)
  have hfa : D^[a] x ∉ I := hmin hx0 hxn'
  have hgb : D^[b] y ∉ I := hmin hy0 hyn'
  by_contra hDx
  have ha0 : a ≠ 0 := by
    intro h; apply hDx; have := ha1; rw [h] at this; exact this
  have hrest : D^[a + b] (x * y) -
      (((a + b).choose a : ℕ) : K) * (D^[a] x * D^[b] y) ∈ I := by
    rw [iterate_leibniz, ← Finset.sum_erase_add _ _
      (a := (a, b)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl), add_sub_cancel_right]
    refine hsum _ _ fun ij hij => ?_
    obtain ⟨hne, hij⟩ := Finset.mem_erase.mp hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hcS : (((a + b).choose ij.1 : ℕ) : K) ∈ S := natCast_mem S _
    rcases lt_or_ge a ij.1 with h | h
    · have hI1 := hle ha1 h
      have e : (((a + b).choose ij.1 : ℕ) : K) * (D^[ij.1] x * D^[ij.2] y) =
          ((((a + b).choose ij.1 : ℕ) : K) * D^[ij.2] y) * D^[ij.1] x := by ring
      rw [e]
      exact hImul _ (S.mul_mem hcS (hiterS _ _ hy)) _ hI1
    · have hbj : b < ij.2 := by
        by_contra hc
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      have hI2 := hle hb1 hbj
      have e : (((a + b).choose ij.1 : ℕ) : K) * (D^[ij.1] x * D^[ij.2] y) =
          ((((a + b).choose ij.1 : ℕ) : K) * D^[ij.1] x) * D^[ij.2] y := by ring
      rw [e]
      exact hImul _ (S.mul_mem hcS (hiterS _ _ hx)) _ hI2
  have hfull : D^[a + b] (x * y) ∈ I := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show a + b ≠ 0 by omega)
    rw [hm, Function.iterate_succ_apply]
    exact hiterI m _ hxy
  have hprod : (((a + b).choose a : ℕ) : K) * (D^[a] x * D^[b] y) ∈ I := by
    have := hIadd _ hfull _ (hneg _ hrest)
    simpa using this
  rcases hprime _ (natCast_mem S _) _ (S.mul_mem (hiterS _ _ hx) (hiterS _ _ hy)) hprod with h | h
  · exact hchar _ (Nat.choose_pos (Nat.le_add_right a b)) h
  · rcases hprime _ (hiterS _ _ hx) _ (hiterS _ _ hy) h with h | h
    · exact hfa h
    · exact hgb h

end Generic

namespace PivotSystem

attribute [local instance high] OreLocalization.instAlgebra

variable (P : PivotSystem)

/-- Induction over the generators occurring in a polynomial. -/
theorem induction_on_vars (p : Lambda → Prop) (hC : ∀ a : ℚ, p (C a))
    (hadd : ∀ f g, p f → p g → p (f + g)) (hmul : ∀ f g, p f → p g → p (f * g)) (g : Lambda)
    (hX : ∀ k ∈ g.vars, p (X k)) : p g := by
  have key : ∀ S : Set ℕ+, (∀ k ∈ S, p (X k)) → ∀ f ∈ Algebra.adjoin ℚ (X '' S), p f := by
    intro S hS f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact hS k hk
    | algebraMap a => exact hC a
    | add f g _ _ hf hg => exact hadd f g hf hg
    | mul f g _ _ hf hg => exact hmul f g hf hg
  refine key _ hX g ?_
  rw [← supported_eq_adjoin_X]; exact mem_supported_vars g

/-- A nonzero polynomial below the period. -/
def IsLowUnit (c : Lambda) : Prop := c ≠ 0 ∧ c ∈ supported ℚ {k : ℕ+ | (k : ℕ) < P.q}

theorem isLowUnit_mul {c c' : Lambda} (hc : P.IsLowUnit c) (hc' : P.IsLowUnit c') :
    P.IsLowUnit (c * c') := ⟨mul_ne_zero hc.1 hc'.1, Subalgebra.mul_mem _ hc.2 hc'.2⟩

theorem isLowUnit_one : P.IsLowUnit 1 := ⟨one_ne_zero, Subalgebra.one_mem _⟩

theorem iota_ne_zero {c : Lambda} (hc : c ≠ 0) : iota c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hc

/-- The low localization `Λ[low⁻¹]` inside the fraction field. -/
def lowLoc : Subring LamK where
  carrier := {x | ∃ f c, P.IsLowUnit c ∧ x = iota f * (iota c)⁻¹}
  mul_mem' := by
    rintro _ _ ⟨f, c, hc, rfl⟩ ⟨g, c', hc', rfl⟩
    refine ⟨f * g, c * c', P.isLowUnit_mul hc hc', ?_⟩
    rw [map_mul, map_mul, mul_inv]; ring
  one_mem' := ⟨1, 1, P.isLowUnit_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, c, hc, rfl⟩ ⟨g, c', hc', rfl⟩
    refine ⟨f * c' + g * c, c * c', P.isLowUnit_mul hc hc', ?_⟩
    have h1 := iota_ne_zero hc.1
    have h2 := iota_ne_zero hc'.1
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  zero_mem' := ⟨0, 1, P.isLowUnit_one, by simp⟩
  neg_mem' := by
    rintro _ ⟨f, c, hc, rfl⟩
    exact ⟨-f, c, hc, by rw [map_neg]; ring⟩

theorem iota_mem_lowLoc (f : Lambda) : iota f ∈ P.lowLoc := ⟨f, 1, P.isLowUnit_one, by simp⟩

/-- The extension `Q · Λ[low⁻¹]` of a polynomial `Q`. -/
def primeExt (Q : Lambda) : Set LamK :=
  {x | ∃ p c, Q ∣ p ∧ P.IsLowUnit c ∧ x = iota p * (iota c)⁻¹}

variable {P}

theorem lowLoc_mul_primeExt {Q : Lambda} {x y : LamK} (hx : x ∈ P.lowLoc)
    (hy : y ∈ P.primeExt Q) : x * y ∈ P.primeExt Q := by
  obtain ⟨f, c, hc, rfl⟩ := hx
  obtain ⟨p, c', hp, hc', rfl⟩ := hy
  refine ⟨f * p, c * c', Dvd.dvd.mul_left hp f, P.isLowUnit_mul hc hc', ?_⟩
  rw [map_mul, map_mul, mul_inv]; ring

theorem primeExt_add {Q : Lambda} {x y : LamK} (hx : x ∈ P.primeExt Q)
    (hy : y ∈ P.primeExt Q) : x + y ∈ P.primeExt Q := by
  obtain ⟨f, c, hf, hc, rfl⟩ := hx
  obtain ⟨g, c', hg, hc', rfl⟩ := hy
  refine ⟨f * c' + g * c, c * c', dvd_add (Dvd.dvd.mul_right hf _) (Dvd.dvd.mul_right hg _),
    P.isLowUnit_mul hc hc', ?_⟩
  have h1 := iota_ne_zero hc.1
  have h2 := iota_ne_zero hc'.1
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp

theorem primeExt_subset {Q : Lambda} {x : LamK} (hx : x ∈ P.primeExt Q) : x ∈ P.lowLoc := by
  obtain ⟨p, c, -, hc, rfl⟩ := hx
  exact ⟨p, c, hc, rfl⟩

/-- A prime with a high generator divides no nonzero low polynomial. -/
theorem not_dvd_low {Q : Lambda} {d : ℕ+} (hd : d ∈ Q.vars) (hdq : P.q ≤ (d : ℕ)) {c : Lambda}
    (hc : P.IsLowUnit c) : ¬ Q ∣ c := fun h =>
  hc.1 (eq_zero_of_dvd_of_fresh hd (by simp only [Set.mem_ofPred_eq]; omega) hc.2 h)

/-- Membership of a polynomial in the extension is divisibility. -/
theorem iota_mem_primeExt {Q : Lambda} (hQ : Prime Q) {d : ℕ+} (hd : d ∈ Q.vars)
    (hdq : P.q ≤ (d : ℕ)) {f : Lambda} : iota f ∈ P.primeExt Q ↔ Q ∣ f := by
  constructor
  · rintro ⟨p, c, hp, hc, he⟩
    have hc0 := iota_ne_zero hc.1
    have e : iota (f * c) = iota p := by
      rw [map_mul, he]; field_simp
    have e' := IsFractionRing.injective Lambda LamK e
    have hdiv : Q ∣ f * c := e' ▸ hp
    rcases hQ.dvd_or_dvd hdiv with h | h
    · exact h
    · exact absurd h (not_dvd_low hd hdq hc)
  · intro h; exact ⟨f, 1, h, P.isLowUnit_one, by simp⟩

theorem primeExt_prime {Q : Lambda} (hQ : Prime Q) {d : ℕ+} (hd : d ∈ Q.vars)
    (hdq : P.q ≤ (d : ℕ)) {x y : LamK} (hx : x ∈ P.lowLoc) (hy : y ∈ P.lowLoc)
    (hxy : x * y ∈ P.primeExt Q) : x ∈ P.primeExt Q ∨ y ∈ P.primeExt Q := by
  obtain ⟨f, c, hc, rfl⟩ := hx
  obtain ⟨g, c', hc', rfl⟩ := hy
  have hfg : iota (f * g) ∈ P.primeExt Q := by
    have e : iota (f * g) = iota (c * c') * ((iota f * (iota c)⁻¹) * (iota g * (iota c')⁻¹)) := by
      have h1 := iota_ne_zero hc.1
      have h2 := iota_ne_zero hc'.1
      rw [map_mul, map_mul]; field_simp
    rw [e]; exact lowLoc_mul_primeExt (P.iota_mem_lowLoc _) hxy
  rw [iota_mem_primeExt hQ hd hdq] at hfg
  rcases hQ.dvd_or_dvd hfg with h | h
  · exact Or.inl ⟨f, c, h, hc, rfl⟩
  · exact Or.inr ⟨g, c', h, hc', rfl⟩

theorem compDer_inv_low {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) {c : Lambda}
    (hc : P.IsLowUnit c) : P.compDer s J (iota c)⁻¹ = 0 := by
  refine der_inv_eq_zero (D := P.compDer s J) (iota_ne_zero hc.1) ?_
  rw [compDer_iota]
  refine Dlt_low hsq J fun k hk => ?_
  have := (mem_supported.mp hc.2) (Finset.mem_coe.mpr hk)
  exact this

/-- The compensator maps polynomials into the low localization. -/
theorem compDer_iota_mem {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) (g : Lambda) :
    P.compDer s J (iota g) ∈ P.lowLoc := by
  have hX : ∀ m : ℕ, ∀ k : ℕ+, (k : ℕ) = m → P.compDer s J (iota (X k)) ∈ P.lowLoc := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro k hk
    rw [compDer_iota]
    unfold Dlt
    rw [gradK_X]
    refine P.lowLoc.add_mem (by split_ifs <;> simp [P.lowLoc.one_mem, P.lowLoc.zero_mem])
      (P.lowLoc.sum_mem fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [gradK_X]
    split_ifs with hki
    · rw [mul_one, aCoef_eq P h1, Dlt_low hsq i (P.c_vars i h1), zero_mul, zero_add,
        Dlt_eq_of_vars h1 h2.le (P.d_vars i h1), ← compDer_iota]
      refine P.lowLoc.mul_mem ?_ ?_
      · refine P.lowLoc.neg_mem ⟨1, P.c i, ⟨P.c_ne i h1, ?_⟩, by simp⟩
        rw [mem_supported]; intro k hk; exact P.c_vars i h1 k hk
      · have hcl : ∀ f : Lambda, (∀ v ∈ f.vars, (v : ℕ) < m) →
            P.compDer s J (iota f) ∈ P.lowLoc := by
          intro f hf
          refine induction_on_vars (fun f => P.compDer s J (iota f) ∈ P.lowLoc) ?_ ?_ ?_ f
            (fun v hv => ih v (hf v hv) v rfl)
          · intro a
            rw [compDer_iota]
            have : P.Dlt s J (C a) = 0 := Dlt_C _ _ _
            rw [this]; exact P.lowLoc.zero_mem
          · intro f g hf hg; rw [map_add, map_add]; exact P.lowLoc.add_mem hf hg
          · intro f g hf hg
            rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
            exact P.lowLoc.add_mem (P.lowLoc.mul_mem (P.iota_mem_lowLoc f) hg)
              (P.lowLoc.mul_mem (P.iota_mem_lowLoc g) hf)
        refine hcl _ fun v hv => ?_
        have := P.d_vars i h1 v hv
        rw [hki] at hk
        omega
    · rw [mul_zero]; exact P.lowLoc.zero_mem
  refine induction_on_vars (fun f => P.compDer s J (iota f) ∈ P.lowLoc) ?_ ?_ ?_ g
    (fun k _ => hX k k rfl)
  · intro a
    rw [compDer_iota]
    have : P.Dlt s J (C a) = 0 := Dlt_C _ _ _
    rw [this]; exact P.lowLoc.zero_mem
  · intro f g hf hg; rw [map_add, map_add]; exact P.lowLoc.add_mem hf hg
  · intro f g hf hg
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact P.lowLoc.add_mem (P.lowLoc.mul_mem (P.iota_mem_lowLoc f) hg)
      (P.lowLoc.mul_mem (P.iota_mem_lowLoc g) hf)

theorem compDer_lowLoc {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) {x : LamK} (hx : x ∈ P.lowLoc) :
    P.compDer s J x ∈ P.lowLoc := by
  obtain ⟨f, c, hc, rfl⟩ := hx
  rw [Derivation.leibniz, compDer_inv_low hsq J hc, smul_zero, zero_add, smul_eq_mul]
  exact P.lowLoc.mul_mem ⟨1, c, hc, by simp⟩ (compDer_iota_mem hsq J f)

theorem compDer_primeExt {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) {Q : Lambda}
    (hQD : P.Dlt s J Q = 0) {x : LamK} (hx : x ∈ P.primeExt Q) :
    P.compDer s J x ∈ P.primeExt Q := by
  obtain ⟨p, c, ⟨r, rfl⟩, hc, rfl⟩ := hx
  rw [Derivation.leibniz, compDer_inv_low hsq J hc, smul_zero, zero_add, smul_eq_mul, map_mul,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, compDer_iota P s J Q, hQD, mul_zero, add_zero]
  have hm : iota Q ∈ P.primeExt Q := ⟨Q, 1, dvd_rfl, P.isLowUnit_one, by simp⟩
  have := lowLoc_mul_primeExt (P.lowLoc.mul_mem (show (iota c)⁻¹ ∈ P.lowLoc from
    ⟨1, c, hc, by simp⟩) (compDer_iota_mem hsq J r)) hm
  convert this using 1; ring

/-- **Degree additivity modulo a flat high prime.**  If `Q` is a prime with a high generator,
killed by the compensator `Δ_s^{<J}` at a spectator `s ≥ q`, and `f g ∉ (Q)` has
`Δ_s (f g) ∈ Q Λ[low⁻¹]`, then `Δ_s f ∈ Q Λ[low⁻¹]`. -/
theorem Dlt_factor_mod {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) {Q : Lambda} (hQ : Prime Q)
    {d : ℕ+} (hd : d ∈ Q.vars) (hdq : P.q ≤ (d : ℕ)) (hQD : P.Dlt s J Q = 0) {f g : Lambda}
    (hfg0 : ¬ Q ∣ f * g) (hfg' : P.Dlt s J (f * g) ∈ P.primeExt Q) :
    P.Dlt s J f ∈ P.primeExt Q := by
  have h0 : (0 : LamK) ∈ P.primeExt Q := ⟨0, 1, dvd_zero _, P.isLowUnit_one, by simp⟩
  rw [← compDer_iota] at hfg' ⊢
  rw [map_mul] at hfg'
  refine flat_mod_of_mul (P.compDer s J) P.lowLoc (P.primeExt Q)
    (fun x hx => compDer_lowLoc hsq J hx) (fun x hx y hy => primeExt_add hx hy)
    (fun x hx y hy => lowLoc_mul_primeExt hx hy) (fun x hx => compDer_primeExt hsq J hQD hx)
    (fun x hx y hy hxy => primeExt_prime hQ hd hdq hx hy hxy) ?_ h0 (P.iota_mem_lowLoc f)
    (P.iota_mem_lowLoc g) ?_ ?_ hfg' ?_
  · intro n hn h
    have : ((n : Lambda) : Lambda) = n := rfl
    rw [show ((n : LamK)) = iota (n : Lambda) by simp, iota_mem_primeExt hQ hd hdq] at h
    have hlow : P.IsLowUnit (n : Lambda) := ⟨by exact_mod_cast hn.ne', by
      rw [show ((n : Lambda)) = C (n : ℚ) by simp]; exact (supported ℚ _).algebraMap_mem _⟩
    exact not_dvd_low hd hdq hlow h
  · obtain ⟨n, hn⟩ := isLN_iota hsq J f; exact ⟨n, hn ▸ h0⟩
  · obtain ⟨n, hn⟩ := isLN_iota hsq J g; exact ⟨n, hn ▸ h0⟩
  · rw [← map_mul, iota_mem_primeExt hQ hd hdq]; exact hfg0

theorem primeExt_neg {Q : Lambda} {z : LamK} (hz : z ∈ P.primeExt Q) : -z ∈ P.primeExt Q := by
  rw [neg_eq_neg_one_mul]; exact lowLoc_mul_primeExt (P.lowLoc.neg_mem P.lowLoc.one_mem) hz

/-- Flatness modulo `Q` passes along a congruence modulo `Q`. -/
theorem Dlt_mem_of_dvd_sub {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (J : ℕ) {Q : Lambda}
    (hQD : P.Dlt s J Q = 0) {h x : Lambda} (hh : P.Dlt s J h ∈ P.primeExt Q) (hx : Q ∣ h - x) :
    P.Dlt s J x ∈ P.primeExt Q := by
  obtain ⟨r, hr⟩ := hx
  have e : x = h - Q * r := by rw [← hr]; ring
  have hQr : P.compDer s J (iota (Q * r)) ∈ P.primeExt Q :=
    compDer_primeExt hsq J hQD ⟨Q * r, 1, Dvd.intro r rfl, P.isLowUnit_one, by simp⟩
  rw [← compDer_iota] at hh ⊢
  rw [e, map_sub, map_sub, sub_eq_add_neg]
  exact primeExt_add hh (primeExt_neg hQr)

/-- **Aligned span modulo a flat high prime.**  Let `Q` be a prime with a high generator dividing a
nonzero flat polynomial, and `N` a factor of a residue `h ≡ N M (mod Q)` of a flat `h`, with
`Q ∤ N M`.  If the top label `h_d` of `N`, `d ≥ q`, has `Q ∤ ∂_{h_d} N`, then `d` is a pivot. -/
theorem aligned_span_mod {d : ℕ+} (hdq : P.q ≤ (d : ℕ)) {J : ℕ} {Q G₀ h N M : Lambda}
    (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : P.q ≤ (e : ℕ)) (hG₀ : G₀ ∈ P.flatAlg J)
    (hG₀0 : G₀ ≠ 0) (hQG : Q ∣ G₀) (hh : h ∈ P.flatAlg J) (hres : Q ∣ h - N * M)
    (hNM : ¬ Q ∣ N * M) (hvars : ∀ k ∈ N.vars, (k : ℕ) ≤ d) (htop : ¬ Q ∣ pderiv d N) :
    ∃ i, 1 ≤ i ∧ d = P.x i := by
  by_contra hno
  push Not at hno
  have hpiv : ∀ i, 1 ≤ i → d ≠ P.x i := fun i hi e => hno i hi e
  have hQD : P.Dlt d J Q = 0 := by
    obtain ⟨R, rfl⟩ := hQG
    exact Dlt_factor hdq (Dlt_flat hdq hpiv J hG₀) hG₀0
  have h0 : (0 : LamK) ∈ P.primeExt Q := ⟨0, 1, dvd_zero _, P.isLowUnit_one, by simp⟩
  have hhD : P.Dlt d J h ∈ P.primeExt Q := by rw [Dlt_flat hdq hpiv J hh]; exact h0
  have hNMD := Dlt_mem_of_dvd_sub hdq J hQD hhD hres
  have hND := Dlt_factor_mod hdq J hQ he heq hQD hNM hNMD
  unfold Dlt at hND
  have hsum : ∑ i ∈ Finset.Ico 1 J, P.aCoef d i * gradK (P.x i) (iota N) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h1, -⟩ := Finset.mem_Ico.mp hi
    rcases lt_or_gt_of_ne (fun e : (P.x i : ℕ) = d => hno i h1 (PNat.coe_injective e.symm))
      with hlt | hgt
    · rw [aCoef_eq_zero_of_lt i h1 hlt, zero_mul]
    · rw [gradK_iota, pderiv_eq_zero_of_lt (n := (d : ℕ) + 1)
        (fun k hk => by have := hvars k hk; omega) (by omega), map_zero, mul_zero]
  rw [hsum, add_zero, gradK_iota, iota_mem_primeExt hQ he heq] at hND
  exact htop hND

end PivotSystem

end SkewRibbonPeriod.Response
