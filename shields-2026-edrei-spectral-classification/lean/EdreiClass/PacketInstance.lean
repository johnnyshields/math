/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PacketUniform
import EdreiClass.MixedRatio

/-!
# `prop:app-local-extraction` at the actual residue terms

`PacketUniform` collapses the constants on a compact parameter set and reads the collapsed bound as
a uniform limit; what it takes as data is a family `f`, a scale `E`, a constant `C`, a base `P` and
a dominant scale `Sc`.  This module supplies them from `eq:root-subset` itself, so the statement is
about `LocalFactor.rootTerm` rather than about an abstract family.

Two things fix the shapes.

`MixedRatio.norm_rootTerm_eq` gives the modulus exactly, as an amplitude times
`(∏_ν ‖ζ_{v(ν)}‖)^{-n-k}`; at `n = m - k` that exponent is `-m`, so the base is the selection's
root product and the exponent is the module's `m`.  That is `norm_rootTerm_eq_amp`.

The amplitude is **not** parameter-free — it carries `‖Δ(ζ∘v)‖²` and the residue denominators, both
moving with the parameter — so the constant `C` can only be a *bound* on it.  That is why
`local_geometric_of_gap_le` exists: `local_geometric_of_gap`'s equality is the wrong shape here, and
noticing that is the whole difference between the abstract statement and this one.

* `rootAmp` — the amplitude, named.
* `norm_rootTerm_eq_amp` — the modulus in the shape the collapse consumes.
* `exists_rem_tendstoUniformlyOn_rootTerm` — **the instantiation.**  On a compact parameter set with
  a local gap ratio and a local bound on the amplitude, the head splits into two distinguished
  selections plus a remainder negligible against the scale, uniformly.

Sorry-free.
-/

open scoped BigOperators
open Filter Topology

namespace EdreiClass

/-- The amplitude of `eq:root-subset`'s residue term at a parameter: the squared Vandermonde over
the selection against the residue denominators. -/
noncomputable def rootAmp {k N : ℕ} (p : ℂ) (A C : Polynomial ℂ) (ζ : Fin N → ℂ)
    (v : Fin k → Fin N) : ℝ :=
  ‖vandermondeProd (ζ ∘ v)‖ ^ 2 * ∏ ν, (‖p‖ * ‖symbolDeriv A C (ζ (v ν))‖)⁻¹

theorem rootAmp_nonneg {k N : ℕ} (p : ℂ) (A C : Polynomial ℂ) (ζ : Fin N → ℂ)
    (v : Fin k → Fin N) : 0 ≤ rootAmp p A C ζ v := by
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun ν _ => ?_)
  positivity

/-- **The modulus in the shape the collapse consumes.**  `MixedRatio.norm_rootTerm_eq` at
`n = m - k`, where the exponent `-n-k` becomes `-m` and the base is the selection's root product. -/
theorem norm_rootTerm_eq_amp {k N : ℕ} (m : ℕ) {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin N → ℂ}
    (v : Fin k → Fin N) :
    ‖LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) p A C ζ v‖
      = rootAmp p A C ζ v * (∏ ν, ‖ζ (v ν)‖) ^ (-(m : ℤ)) := by
  have hexp : -((m : ℤ) - (k : ℤ)) - (k : ℤ) = -(m : ℤ) := by ring
  rw [MixedRatio.norm_rootTerm_eq ((m : ℤ) - (k : ℤ)) v, hexp, rootAmp]

/-- **`prop:app-local-extraction` at packet size `k+1` with a `λ`-uniform remainder, at the actual
residue terms.**  The head sums `rootTerm` over the selections; two are distinguished and the rest
are subdominant by the gap ratio, so the remainder is negligible against the scale uniformly on the
compact parameter set.

Every hypothesis is about the concrete objects: the gap ratio compares the selection's root product
with the dominant scale, and the constant is a bound on `rootAmp`, which is what a compact parameter
set supplies and what the amplitude's parameter dependence forces it to be. -/
theorem exists_rem_tendstoUniformlyOn_rootTerm {k N : ℕ} {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    (Sel : Finset (Fin k → Fin N)) {s₁ s₂ : Fin k → Fin N}
    (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {A Cp : Polynomial ℂ} {p : X → ℂ} {ζ : X → Fin N → ℂ} {Sc : X → ℝ} {E : ℕ → X → ℂ}
    {Cb : (Fin k → Fin N) → ℝ} (hCb0 : ∀ s, 0 ≤ Cb s)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ q Cmax : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ Cmax ∧
      (∀ s ∈ (Sel.erase s₁).erase s₂, Cb s ≤ Cmax) ∧
      (∀ y ∈ U, 0 < Sc y) ∧
      (∀ y ∈ U, ∀ m : ℕ, ‖E m y‖ = Sc y ^ (-(m : ℤ))) ∧
      (∀ y ∈ U, ∀ s ∈ (Sel.erase s₁).erase s₂, Sc y / q ≤ ∏ ν, ‖ζ y (s ν)‖) ∧
      ∀ y ∈ U, ∀ s ∈ (Sel.erase s₁).erase s₂, rootAmp (p y) A Cp (ζ y) s ≤ Cb s) :
    ∃ rem : ℕ → X → ℂ,
      (∀ (m : ℕ) (y : X),
          ∑ s ∈ Sel, LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s
            = LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s₁
              + LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s₂ + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / E m y) (fun _ => 0) atTop K := by
  classical
  refine exists_rem_tendstoUniformlyOn_of_gap_le hK Sel h1 h2 hne
    (f := fun m y s => LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s)
    (E := E) (C := Cb) (P := fun y s => ∏ ν, ‖ζ y (s ν)‖) (Sc := Sc) hCb0 fun x hx => ?_
  obtain ⟨U, hU, q, Cmax, hq0, hq1, hCmax, hCble, hS, hE, hP, hamp⟩ := hloc x hx
  refine ⟨U, hU, q, Cmax, hq0, hq1, hCmax, hCble, hS, hE, hP, fun y hy m s hs => ?_⟩
  rw [norm_rootTerm_eq_amp m s]
  refine mul_le_mul_of_nonneg_right (hamp y hy s hs) (zpow_nonneg ?_ _)
  exact Finset.prod_nonneg fun ν _ => norm_nonneg _

/-! ### Non-vacuity

At a two-element selection set the rest is empty, so the three clauses about the rest are vacuous
and the remainder is identically zero — the split degenerates to the two distinguished terms.  What
the witness checks is that the *other* clauses are jointly satisfiable at the concrete `rootTerm`s:
the scale identity, the positivity, and the two constants.  It is not a statement about the gap,
which the abstract `exists_rem_tendstoUniformlyOn_of_gap_nonvacuous` exercises with a genuinely
subdominant third selection. -/

theorem exists_rem_tendstoUniformlyOn_rootTerm_pair {k N : ℕ}
    {A Cp : Polynomial ℂ} {p : Unit → ℂ} {ζ : Unit → Fin N → ℂ}
    {s₁ s₂ : Fin k → Fin N} (hne : s₁ ≠ s₂) :
    ∃ rem : ℕ → Unit → ℂ,
      (∀ (m : ℕ) (y : Unit),
          ∑ s ∈ ({s₁, s₂} : Finset (Fin k → Fin N)),
              LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s
            = LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s₁
              + LocalFactor.rootTerm ((m : ℤ) - (k : ℤ)) (p y) A Cp (ζ y) s₂ + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / (fun (_ : ℕ) (_ : Unit) => (1 : ℂ)) m y)
        (fun _ => 0) atTop Set.univ := by
  classical
  have hempty : ∀ s : Fin k → Fin N,
      s ∉ ((({s₁, s₂} : Finset (Fin k → Fin N)).erase s₁).erase s₂) := by
    intro s hs
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with ⟨hs₂, hs₁, h | h⟩
    · exact hs₁ h
    · exact hs₂ h
  refine exists_rem_tendstoUniformlyOn_rootTerm isCompact_univ {s₁, s₂}
    (by simp) (by simp) hne (Cb := fun _ => 0) (Sc := fun _ => 1)
    (E := fun _ _ => 1) (fun _ => le_rfl) fun x _ => ?_
  exact ⟨Set.univ, Filter.univ_mem, 1 / 2, 0, by norm_num, by norm_num, le_rfl,
    fun s hs => absurd hs (hempty s), fun _ _ => one_pos, fun _ _ m => by simp,
    fun _ _ s hs => absurd hs (hempty s), fun _ _ s hs => absurd hs (hempty s)⟩

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.norm_rootTerm_eq_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_rootTerm_eq_amp

/-- info: 'EdreiClass.exists_rem_tendstoUniformlyOn_rootTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rem_tendstoUniformlyOn_rootTerm

end EdreiClass
