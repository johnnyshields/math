/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniform convergence of the derivatives

`ZeroCounting`'s index matching needs more than `hunif`: uniform convergence of a family alone
does not control the number of zeros — its own docstring gives the example of a family tending
to `0` uniformly on `[-1,1]` with arbitrarily many zeros there — and what does control it is
uniform convergence of the **derivatives**.  That is carried there as a typed hypothesis.

It need not be.  For a family that is holomorphic on a complex neighborhood, derivative
convergence is not an extra assumption but a consequence: `TendstoLocallyUniformlyOn.deriv`
upgrades locally uniform convergence to locally uniform convergence of the derivatives, and on a
compact subset locally uniform convergence *is* uniform convergence
(`tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact`).  This module packages the two
steps, and adds the transfer to real parts, which is the form the real edge family takes.

* `tendstoUniformlyOn_deriv_of_locallyUniform` — the packaging.
* `tendstoUniformlyOn_re` — uniform convergence passes to real parts, since `|Re w| ≤ ‖w‖`.

Sorry-free.
-/

open Filter Topology Set

namespace EdreiClass

/-- **Uniform convergence of the derivatives on a compact set**, from locally uniform
convergence of holomorphic approximants on an open neighborhood of it.  This is the input
`ZeroCounting`'s index matching takes as a hypothesis. -/
theorem tendstoUniformlyOn_deriv_of_locallyUniform {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U K : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hFd : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoUniformlyOn (fun n => deriv (F n)) (deriv f) atTop K := by
  have hd : TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop U :=
    h.deriv (.of_forall hFd) hU
  have hres : TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop K := hd.mono hKU
  have := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hres
  simpa only [Function.comp_def] using this

/-- Uniform convergence passes to real parts. -/
theorem tendstoUniformlyOn_re {α : Type*} {F : ℕ → α → ℂ} {f : α → ℂ} {s : Set α}
    (h : TendstoUniformlyOn F f atTop s) :
    TendstoUniformlyOn (fun n x => (F n x).re) (fun x => (f x).re) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  have := hn x hx
  rw [Complex.dist_eq] at this
  rw [Real.dist_eq, ← Complex.sub_re]
  exact lt_of_le_of_lt (Complex.abs_re_le_norm _) this

/-- **The two combined**: for a holomorphic family on a complex neighborhood, the real parts of
the derivatives converge uniformly on a compact subset. -/
theorem tendstoUniformlyOn_re_deriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U K : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hFd : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoUniformlyOn (fun n x => (deriv (F n) x).re) (fun x => (deriv f x).re) atTop K :=
  tendstoUniformlyOn_re (tendstoUniformlyOn_deriv_of_locallyUniform hU hK hKU hFd h)

/-! ### Non-vacuity

The hypotheses are satisfiable by a constant family, where the derivatives are `0` and the
convergence is trivial. -/

theorem tendstoUniformlyOn_deriv_const {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun _ : ℕ => deriv g) (deriv g) atTop K :=
  tendstoUniformlyOn_deriv_of_locallyUniform (U := univ) isOpen_univ hK (subset_univ K)
    (fun _ => hg.differentiableOn)
    (fun _u hu _ _ => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩)

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.tendstoUniformlyOn_deriv_of_locallyUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_deriv_of_locallyUniform

/-- info: 'EdreiClass.tendstoUniformlyOn_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_re

/-- info: 'EdreiClass.tendstoUniformlyOn_re_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendstoUniformlyOn_re_deriv

end EdreiClass
