/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketDeform

/-!
# The packet's residue selection, without distinctness

`ClusterResidue.permPairSum_residue` performs the residue selection of §6 `thm:exterior-cluster`
(iii): resumming the two permutations against an assignment of poles to slots returns
`Δ(a∘φ)²`, so a repeated pole is annihilated and the injective assignments each contribute
`Δ(a)²∏_i b_i a_i^e`.  That argument **divides by differences of nodes**, so it is available only
where the selected solutions are distinct.

`PacketDeform` already makes the *deformation* collision-safe: one slot costs
`2πi·dslope(V z^m)(α,β)` whether or not the packet's two nodes have merged.  What this module
supplies is the matching *selection* at the packet — the two-slot determinant

\[
  [\alpha,\beta](Vz^{e})\;[\alpha,\beta](Vz^{e+2})-[\alpha,\beta](Vz^{e+1})^2
    \;=\;-\,V(\alpha)V(\beta)\,\alpha^{e}\beta^{e},
\]

**with no distinctness hypothesis**.  The right side carries no difference of nodes at all, which
is what makes it the collision-safe form: at `α = β` it reads `-V(α)²α^{2e}`, and the identity
holds there as a statement about derivatives rather than as a limit.

Two things are worth saying about the shape.

* **It is the packet's `Δ(a)²∏b_ia_i^e`.**  For distinct nodes `[α,β]f = (f(α)-f(β))/(α-β)`, and
  expanding the determinant leaves `-V(α)V(β)α^eβ^e(α-β)^2/(α-β)^2`.  The `(α-β)^2` of the
  Vandermonde and the `(α-β)^{-1}` from each residue cancel exactly, which is why the
  collision-safe statement can be free of node differences while `permPairSum_residue` is not.
* **The two cases are proved separately and neither is a limit of the other.**  Off the diagonal
  it is field algebra.  On it, `dslope` is the derivative, and the identity is the vanishing of
  two coefficients: `(e+2) + e - 2(e+1) = 0` kills the `V'V` term and `e(e+2) - (e+1)^2 = -1`
  produces the `-V^2`.  That second cancellation is the whole content — it is the discriminant of
  the three-term window, and it is what a proof by continuity would leave unexamined.

This closes the packet's slot pair in the residue selection.  The remaining step toward
`thm:exterior-cluster` (iii) at a collision is the `k`-fold assembly: rebuilding
`ClusterResidue.circleIntegralPow_cluster_split` with one slot pair treated as this determinant
and the other `k-2` slots as ordinary residues.

## Main results

* `dslope_zpow_mul_of_ne` — the divided difference off the diagonal.
* `deriv_mul_zpow` — and its value on the diagonal.
* `packetSelection` — **the two-slot determinant, with no distinctness hypothesis**.
* `packetSelection_of_eq` — its diagonal reading, `-V(α)²α^{2e}`.
* `packetSelection_ne_zero` — **the packet's contribution is nonzero through the collision**,
  which is `thm:exterior-cluster` (iii)'s "finite nonzero continuation" at the packet.
* `packetAnnihilation` — **and three slots at one packet contribute nothing**, which is
  `permPairSum_residue`'s "a repeated pole is annihilated" in collision-safe form.

Sorry-free.
-/

open Complex

namespace ExtSinc

variable {V : ℂ → ℂ} {α β : ℂ}

/-! ### The two evaluations of the divided difference -/

/-- Off the diagonal the divided difference is the difference quotient. -/
theorem dslope_zpow_mul_of_ne (V : ℂ → ℂ) (hne : α ≠ β) (m : ℤ) :
    dslope (fun z => V z * z ^ m) α β
      = (V α * α ^ m - V β * β ^ m) / (α - β) := by
  rw [dslope_of_ne _ hne.symm, slope_def_field]
  field_simp
  ring

/-- On the diagonal it is the derivative, `V'(α)α^m + mV(α)α^{m-1}`. -/
theorem deriv_mul_zpow (hV : DifferentiableAt ℂ V α) (hα : α ≠ 0) (m : ℤ) :
    deriv (fun z => V z * z ^ m) α = deriv V α * α ^ m + (m : ℂ) * V α * α ^ (m - 1) := by
  have hz : HasDerivAt (fun z : ℂ => z ^ m) ((m : ℂ) * α ^ (m - 1)) α :=
    hasDerivAt_zpow m α (Or.inl hα)
  have h : HasDerivAt (fun z : ℂ => V z * z ^ m)
      (deriv V α * α ^ m + V α * ((m : ℂ) * α ^ (m - 1))) α := hV.hasDerivAt.mul hz
  rw [h.deriv]
  ring

theorem dslope_zpow_mul_of_eq (hV : DifferentiableAt ℂ V α) (hα : α ≠ 0) (m : ℤ) :
    dslope (fun z => V z * z ^ m) α α = deriv V α * α ^ m + (m : ℂ) * V α * α ^ (m - 1) := by
  rw [dslope_same, deriv_mul_zpow hV hα]

/-! ### The determinant -/

/-- **The packet's residue selection, collision-safe.**  The two-slot determinant of divided
differences carries no difference of nodes:

    [α,β](Vz^e) · [α,β](Vz^{e+2}) − [α,β](Vz^{e+1})²  =  −V(α)V(β)α^e β^e.

This is `ClusterResidue.permPairSum_residue`'s `Δ(a)²∏b_ia_i^e` at the packet, written so that
nothing divides by `α − β`.  No distinctness is assumed: the diagonal case is proved from the
derivative, not obtained as a limit. -/
theorem packetSelection (V : ℂ → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hV : DifferentiableAt ℂ V α) (e : ℤ) :
    dslope (fun z => V z * z ^ e) α β * dslope (fun z => V z * z ^ (e + 2)) α β
        - dslope (fun z => V z * z ^ (e + 1)) α β ^ 2
      = -(V α * V β * α ^ e * β ^ e) := by
  rcases eq_or_ne α β with rfl | hne
  · -- the diagonal: two coefficient cancellations
    have h0 := dslope_zpow_mul_of_eq hV hα e
    have h1 := dslope_zpow_mul_of_eq hV hα (e + 1)
    have h2 := dslope_zpow_mul_of_eq hV hα (e + 2)
    rw [h0, h1, h2]
    have hp1 : α ^ (e + 1) = α ^ e * α := zpow_add_one₀ hα e
    have hp2 : α ^ (e + 2) = α ^ e * α * α := by
      rw [show e + 2 = e + 1 + 1 by ring, zpow_add_one₀ hα, zpow_add_one₀ hα]
    have hm0 : α ^ (e + 1 - 1) = α ^ e := by norm_num
    have hm2 : α ^ (e + 2 - 1) = α ^ e * α := by
      rw [show e + 2 - 1 = e + 1 by ring, zpow_add_one₀ hα]
    have hm1 : α ^ (e - 1) = α ^ e / α := zpow_sub_one₀ hα e
    rw [hp1, hp2, hm0, hm2, hm1]
    push_cast
    field_simp
    ring
  · -- off the diagonal: field algebra
    rw [dslope_zpow_mul_of_ne V hne, dslope_zpow_mul_of_ne V hne,
      dslope_zpow_mul_of_ne V hne]
    have hd : α - β ≠ 0 := sub_ne_zero.mpr hne
    have hp1 : α ^ (e + 1) = α ^ e * α := zpow_add_one₀ hα e
    have hp2 : α ^ (e + 2) = α ^ e * α * α := by
      rw [show e + 2 = e + 1 + 1 by ring, zpow_add_one₀ hα, zpow_add_one₀ hα]
    have hq1 : β ^ (e + 1) = β ^ e * β := zpow_add_one₀ hβ e
    have hq2 : β ^ (e + 2) = β ^ e * β * β := by
      rw [show e + 2 = e + 1 + 1 by ring, zpow_add_one₀ hβ, zpow_add_one₀ hβ]
    rw [hp1, hp2, hq1, hq2]
    field_simp
    ring

/-- The diagonal reading, where the paper's `Δ(a)²∏b_ia_i^e` would be `0/0`. -/
theorem packetSelection_of_eq (V : ℂ → ℂ) (hα : α ≠ 0) (hV : DifferentiableAt ℂ V α) (e : ℤ) :
    dslope (fun z => V z * z ^ e) α α * dslope (fun z => V z * z ^ (e + 2)) α α
        - dslope (fun z => V z * z ^ (e + 1)) α α ^ 2
      = -(V α ^ 2 * α ^ (2 * e)) := by
  have h := packetSelection V hα hα hV e
  rw [h, two_mul, zpow_add₀ hα]
  ring

/-! ### The continuation is nonzero

`thm:exterior-cluster` (iii) says the amplitude "has a finite nonzero continuation through every
collision contained wholly inside `E_k(z)`".  At the packet that is this determinant, and the
identity makes both halves immediate: it is finite because nothing divides by `α - β`, and it is
nonzero exactly when the weight is. -/

/-- **The packet's contribution is nonzero through the collision.**  It equals
`-V(α)V(β)α^eβ^e`, a product of nonzero factors, and the nodes' difference never appears. -/
theorem packetSelection_ne_zero (V : ℂ → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hV : DifferentiableAt ℂ V α) (hVα : V α ≠ 0) (hVβ : V β ≠ 0) (e : ℤ) :
    dslope (fun z => V z * z ^ e) α β * dslope (fun z => V z * z ^ (e + 2)) α β
        - dslope (fun z => V z * z ^ (e + 1)) α β ^ 2 ≠ 0 := by
  rw [packetSelection V hα hβ hV e]
  simp only [ne_eq, neg_eq_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hVα hVβ) (zpow_ne_zero e hα)) (zpow_ne_zero e hβ)


/-! ### The annihilation: a packet cannot fill three slots

`permPairSum_residue`'s other half is that an assignment repeating a pole is annihilated, because
`Δ(a∘φ)²` then has two equal entries.  At a packet the corresponding statement is that **three**
slots taking the packet contribute nothing: the slots' contribution is the `3×3` Hankel
determinant of the divided differences, and the sequence `m ↦ [α,β](Vz^m)` lies in a
two-dimensional space — spanned by `α^m` and `β^m` when the nodes are distinct, and by `α^m` and
`mα^m` when they have merged.  A Hankel matrix built from such a sequence has rank at most two,
so every `3×3` minor vanishes.

Both cases reduce to a polynomial identity, so neither is a limit of the other and neither needs
the nodes separated. -/

/-- The `3×3` Hankel determinant of `m ↦ P a^m − Q b^m` vanishes: the matrix is
`P·uuᵀ − Q·vvᵀ` with `u = (1,a,a²)`, `v = (1,b,b²)`, hence of rank at most two. -/
theorem det3_geom_eq_zero (P Q a b : ℂ) :
    (P - Q) * ((P * a ^ 2 - Q * b ^ 2) * (P * a ^ 4 - Q * b ^ 4)
        - (P * a ^ 3 - Q * b ^ 3) ^ 2)
      - (P * a - Q * b) * ((P * a - Q * b) * (P * a ^ 4 - Q * b ^ 4)
        - (P * a ^ 3 - Q * b ^ 3) * (P * a ^ 2 - Q * b ^ 2))
      + (P * a ^ 2 - Q * b ^ 2) * ((P * a - Q * b) * (P * a ^ 3 - Q * b ^ 3)
        - (P * a ^ 2 - Q * b ^ 2) ^ 2) = 0 := by
  ring

/-- The same at a merged packet, where the sequence is `m ↦ a^m(c + m d)`: the rows lie in the
span of `(1,1,1)` and `(0,1,2)`, so again the rank is at most two. -/
theorem det3_confluent_eq_zero (c d a : ℂ) :
    c * ((a ^ 2 * (c + 2 * d)) * (a ^ 4 * (c + 4 * d)) - (a ^ 3 * (c + 3 * d)) ^ 2)
      - (a * (c + d)) * ((a * (c + d)) * (a ^ 4 * (c + 4 * d))
        - (a ^ 3 * (c + 3 * d)) * (a ^ 2 * (c + 2 * d)))
      + (a ^ 2 * (c + 2 * d)) * ((a * (c + d)) * (a ^ 3 * (c + 3 * d))
        - (a ^ 2 * (c + 2 * d)) ^ 2) = 0 := by
  ring

/-- The packet's divided differences, indexed by the exponent. -/
noncomputable def packetDiff (V : ℂ → ℂ) (α β : ℂ) (m : ℤ) : ℂ :=
  dslope (fun z => V z * z ^ m) α β

/-- **Three slots at one packet contribute nothing**, with no distinctness hypothesis.  This is
`permPairSum_residue`'s "a repeated pole is annihilated" in collision-safe form: the `3×3` Hankel
determinant of the packet's divided differences vanishes, because a packet carries only two
degrees of freedom whichever side of the collision it is on. -/
theorem packetAnnihilation (V : ℂ → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hV : DifferentiableAt ℂ V α) (e : ℤ) :
    packetDiff V α β e
        * (packetDiff V α β (e + 2) * packetDiff V α β (e + 4)
          - packetDiff V α β (e + 3) ^ 2)
      - packetDiff V α β (e + 1)
        * (packetDiff V α β (e + 1) * packetDiff V α β (e + 4)
          - packetDiff V α β (e + 3) * packetDiff V α β (e + 2))
      + packetDiff V α β (e + 2)
        * (packetDiff V α β (e + 1) * packetDiff V α β (e + 3)
          - packetDiff V α β (e + 2) ^ 2) = 0 := by
  have hpow : ∀ (x : ℂ), x ≠ 0 → ∀ k : ℕ, x ^ (e + (k : ℤ)) = x ^ e * x ^ k := by
    intro x hx k
    rw [zpow_add₀ hx, zpow_natCast]
  rcases eq_or_ne α β with rfl | hne
  · -- merged: the sequence is `α^m(c + m d)`
    set c : ℂ := deriv V α * α ^ e + (e : ℂ) * V α * α ^ (e - 1) with hc
    set d : ℂ := V α * α ^ (e - 1) with hd
    have hval : ∀ k : ℕ, packetDiff V α α (e + (k : ℤ)) = α ^ k * (c + (k : ℂ) * d) := by
      intro k
      rw [packetDiff, dslope_zpow_mul_of_eq hV hα, hpow α hα k, hc, hd]
      have hk : α ^ (e + (k : ℤ) - 1) = α ^ (e - 1) * α ^ k := by
        rw [show e + (k : ℤ) - 1 = (e - 1) + (k : ℤ) by ring, zpow_add₀ hα, zpow_natCast]
      rw [hk]
      push_cast
      ring
    have h0 := hval 0
    have h1 := hval 1
    have h2 := hval 2
    have h3 := hval 3
    have h4 := hval 4
    push_cast at h0 h1 h2 h3 h4
    rw [add_zero] at h0
    rw [h0, h1, h2, h3, h4]
    have := det3_confluent_eq_zero c d α
    linear_combination this
  · -- distinct: the sequence is `P α^m - Q β^m`
    set P : ℂ := V α * α ^ e / (α - β) with hP
    set Q : ℂ := V β * β ^ e / (α - β) with hQ
    have hval : ∀ k : ℕ,
        packetDiff V α β (e + (k : ℤ)) = P * α ^ k - Q * β ^ k := by
      intro k
      rw [packetDiff, dslope_zpow_mul_of_ne V hne, hpow α hα k, hpow β hβ k, hP, hQ]
      field_simp
    have h0 := hval 0
    have h1 := hval 1
    have h2 := hval 2
    have h3 := hval 3
    have h4 := hval 4
    push_cast at h0 h1 h2 h3 h4
    rw [add_zero] at h0
    rw [h0, h1, h2, h3, h4]
    have := det3_geom_eq_zero P Q α β
    linear_combination this

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.dslope_zpow_mul_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dslope_zpow_mul_of_ne

/--
info: 'ExtSinc.deriv_mul_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deriv_mul_zpow

/--
info: 'ExtSinc.packetSelection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packetSelection

/--
info: 'ExtSinc.packetSelection_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packetSelection_of_eq

/--
info: 'ExtSinc.packetSelection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packetSelection_ne_zero

/--
info: 'ExtSinc.packetAnnihilation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms packetAnnihilation

end ExtSinc
