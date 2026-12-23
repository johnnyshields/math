/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PacketExtraction
import Shields.Analysis.Asymptotics.UniformGeometric

/-!
# The packet extraction with a remainder uniform in the microscopic parameter

`PacketExtraction.head_eq_two_add_rem` splits the head of the Andréief expansion into two
dominant selections plus a remainder, at **one** value of the parameter.  What
`SincEdge`'s `hunif` consumes is the same split with the remainder negligible **uniformly** on
compact sets of the parameter, and that is this module.

The constants are the whole of the difference, and they are not chosen globally.  A gap ratio
`q < 1` and an amplitude constant `C` exist near each parameter — `PacketGap`'s
`exists_nhd_packet_gap_ratio` for the first, `MixedRatio`'s split bounds for the second — but
neither is produced once and for all.  What closes the distance is that the bound *weakens* under
increase of either constant while `q < 1` survives a maximum over finitely many, so a finite
subcover of a compact parameter set collapses to one pair.  That step is
`Shields.exists_forall_of_isCompact_of_directedOn`, and the negligibility that follows is
`Shields.tendstoUniformlyOn_div_of_local_geometric`.

The scale is carried as an abstract `E`, not as `S ^ (-n)`: the ratio `rem / E` is what the
uniform statement is about, and reading `‖E‖` as a power of the packet product is the separate
identification `PacketNegligible` names as `hE`.  Nothing here needs `E` to be nonzero — where it
vanishes the geometric bound forces the remainder to vanish with it.

* `norm_sum_le_card_mul` — finitely many terms under one bound, against an arbitrary scale.
* `exists_rem_tendstoUniformlyOn_of_local` — **the uniform split.**  The identity holds at every
  index and parameter; the remainder is negligible against the scale, uniformly on the compact
  set.

The identification of the two distinguished selections with `𝒜_±(θ)·P(±θ)` is not made here, for
the same reason it is not made in `PacketExtraction`: it is a definitional link between the
root-subset representation and the edge parametrization.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

/-- Finitely many terms under one bound, against an arbitrary scale.  The count multiplies the
constant and the scale is untouched, which is what keeps the assembled estimate `n`-free in
form. -/
theorem norm_sum_le_card_mul {ι : Type*} (T : Finset ι) (f : ι → ℂ) {C B : ℝ}
    (hbd : ∀ s ∈ T, ‖f s‖ ≤ C * B) :
    ‖∑ s ∈ T, f s‖ ≤ (T.card * C) * B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s ∈ T, ‖f s‖ ≤ ∑ _s ∈ T, C * B := Finset.sum_le_sum hbd
    _ = (T.card : ℝ) * (C * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (T.card * C) * B := by ring

/-- **The packet split with a uniformly negligible remainder.**  A geometric bound on the
subdominant selections holding *near* each parameter of a compact set gives one bound on the
whole set, and with it uniform negligibility of the remainder against the scale `E`.

The hypothesis is local because that is how the two constants arise: the gap ratio is a
neighborhood statement (`PacketGap.exists_nhd_packet_gap_ratio`) and the amplitude bound is a
compact-set statement whose contour radius cannot be chosen globally. -/
theorem exists_rem_tendstoUniformlyOn_of_local {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {ι : Type*} [DecidableEq ι] (Sel : Finset ι) {s₁ s₂ : ι}
    (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {f : ℕ → X → ι → ℂ} {E : ℕ → X → ℂ}
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ y ∈ U, ∀ m, ∀ s ∈ (Sel.erase s₁).erase s₂, ‖f m y s‖ ≤ C * q ^ m * ‖E m y‖) :
    ∃ rem : ℕ → X → ℂ,
      (∀ m y, ∑ s ∈ Sel, f m y s = f m y s₁ + f m y s₂ + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / E m y) (fun _ => 0) atTop K := by
  classical
  refine ⟨fun m y => ∑ s ∈ (Sel.erase s₁).erase s₂, f m y s,
    fun m y => sum_eq_two_add_rest Sel (f m y) h1 h2 hne, ?_⟩
  refine Shields.tendstoUniformlyOn_div_of_local_geometric hK ?_
  intro x hx
  obtain ⟨U, hU, C, q, hC, hq, hq1, hbd⟩ := hloc x hx
  refine ⟨U, hU, (((Sel.erase s₁).erase s₂).card : ℝ) * C, q,
    mul_nonneg (Nat.cast_nonneg _) hC, hq, hq1, fun y hy m => ?_⟩
  have := norm_sum_le_card_mul ((Sel.erase s₁).erase s₂) (f m y)
    (C := C * q ^ m) (B := ‖E m y‖) fun s hs => hbd y hy m s hs
  calc ‖∑ s ∈ (Sel.erase s₁).erase s₂, f m y s‖
      ≤ (((Sel.erase s₁).erase s₂).card * (C * q ^ m)) * ‖E m y‖ := this
    _ = ((((Sel.erase s₁).erase s₂).card : ℝ) * C) * q ^ m * ‖E m y‖ := by ring

/-- **The local hypothesis, from a gap ratio and a bounded constant.**  This is the packet side of
`exists_rem_tendstoUniformlyOn_of_local`, in the shape `PacketExtraction` produces: a subdominant
selection's term has modulus `C_s · P_s(y)^{-m}`, its product `P_s` exceeds the dominant scale by
the gap factor `1/q`, and the scale itself is `S(y)^{-m}`.  Raising the gap to `-m` is what turns
it into the rate, which is `zpow_neg_le_of_gap`.

The constant is a maximum over the finitely many subdominant selections, and the gap ratio is one
`q` for all of them — which is what `PacketGap.exists_nhd_packet_gap_ratio` supplies on a
neighborhood.  Nothing here is uniform in `y` beyond that: `S` and `P` both move with the
parameter, and only their *ratio* is held. -/
theorem local_geometric_of_gap {X : Type*} {U : Set X} {ι : Type*} (T : Finset ι)
    {f : ℕ → X → ι → ℂ} {E : ℕ → X → ℂ} {C : ι → ℝ} {P : X → ι → ℝ} {Sc : X → ℝ} {q Cmax : ℝ}
    (hq0 : 0 < q) (hC : ∀ s, 0 ≤ C s) (hCb : ∀ s ∈ T, C s ≤ Cmax)
    (hS : ∀ y ∈ U, 0 < Sc y)
    (hE : ∀ y ∈ U, ∀ m : ℕ, ‖E m y‖ = Sc y ^ (-(m : ℤ)))
    (hP : ∀ y ∈ U, ∀ s ∈ T, Sc y / q ≤ P y s)
    (hf : ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ T, ‖f m y s‖ = C s * P y s ^ (-(m : ℤ))) :
    ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ T, ‖f m y s‖ ≤ Cmax * q ^ m * ‖E m y‖ := by
  intro y hy m s hs
  have hbase := norm_rootTerm_le_of_gap (hS y hy) hq0 (hC s) (hP y hy s hs) m
    (hf y hy m s hs)
  have hscale : Sc y ^ (-(m : ℤ)) = ‖E m y‖ := (hE y hy m).symm
  rw [hscale] at hbase
  refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (hCb s hs) (pow_nonneg hq0.le m)

/-- The same with the modulus **bounded** rather than computed, which is what the concrete
`rootTerm`s supply: their amplitude constant moves with the parameter, so only a bound on it can be
`y`-free.  `local_geometric_of_gap` is the equality case. -/
theorem local_geometric_of_gap_le {X : Type*} {U : Set X} {ι : Type*} (T : Finset ι)
    {f : ℕ → X → ι → ℂ} {E : ℕ → X → ℂ} {C : ι → ℝ} {P : X → ι → ℝ} {Sc : X → ℝ} {q Cmax : ℝ}
    (hq0 : 0 < q) (hC : ∀ s, 0 ≤ C s) (hCb : ∀ s ∈ T, C s ≤ Cmax)
    (hS : ∀ y ∈ U, 0 < Sc y)
    (hE : ∀ y ∈ U, ∀ m : ℕ, ‖E m y‖ = Sc y ^ (-(m : ℤ)))
    (hP : ∀ y ∈ U, ∀ s ∈ T, Sc y / q ≤ P y s)
    (hf : ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ T, ‖f m y s‖ ≤ C s * P y s ^ (-(m : ℤ))) :
    ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ T, ‖f m y s‖ ≤ Cmax * q ^ m * ‖E m y‖ := by
  intro y hy m s hs
  refine (hf y hy m s hs).trans ?_
  have hstep : P y s ^ (-(m : ℤ)) ≤ q ^ m * Sc y ^ (-(m : ℤ)) :=
    zpow_neg_le_of_gap (hS y hy) hq0 (hP y hy s hs) m
  have hSnn : (0 : ℝ) ≤ Sc y ^ (-(m : ℤ)) := zpow_nonneg (hS y hy).le _
  calc C s * P y s ^ (-(m : ℤ)) ≤ C s * (q ^ m * Sc y ^ (-(m : ℤ))) :=
        mul_le_mul_of_nonneg_left hstep (hC s)
    _ = C s * q ^ m * Sc y ^ (-(m : ℤ)) := by ring
    _ ≤ Cmax * q ^ m * Sc y ^ (-(m : ℤ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCb s hs) (pow_nonneg hq0.le m)) hSnn
    _ = Cmax * q ^ m * ‖E m y‖ := by rw [hE y hy m]

/-- **The uniform split from a bounded modulus.**  `exists_rem_tendstoUniformlyOn_of_gap` with
`local_geometric_of_gap_le` in place of the equality, which is the form the concrete `rootTerm`s
meet. -/
theorem exists_rem_tendstoUniformlyOn_of_gap_le {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {ι : Type*} [DecidableEq ι] (Sel : Finset ι) {s₁ s₂ : ι}
    (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {f : ℕ → X → ι → ℂ} {E : ℕ → X → ℂ} {C : ι → ℝ} {P : X → ι → ℝ} {Sc : X → ℝ}
    (hC : ∀ s, 0 ≤ C s)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ q Cmax : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ Cmax ∧
      (∀ s ∈ (Sel.erase s₁).erase s₂, C s ≤ Cmax) ∧
      (∀ y ∈ U, 0 < Sc y) ∧
      (∀ y ∈ U, ∀ m : ℕ, ‖E m y‖ = Sc y ^ (-(m : ℤ))) ∧
      (∀ y ∈ U, ∀ s ∈ (Sel.erase s₁).erase s₂, Sc y / q ≤ P y s) ∧
      ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ (Sel.erase s₁).erase s₂,
        ‖f m y s‖ ≤ C s * P y s ^ (-(m : ℤ))) :
    ∃ rem : ℕ → X → ℂ,
      (∀ m y, ∑ s ∈ Sel, f m y s = f m y s₁ + f m y s₂ + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / E m y) (fun _ => 0) atTop K := by
  refine exists_rem_tendstoUniformlyOn_of_local hK Sel h1 h2 hne fun x hx => ?_
  obtain ⟨U, hU, q, Cmax, hq0, hq1, hCmax, hCb, hS, hE, hP, hf⟩ := hloc x hx
  exact ⟨U, hU, Cmax, q, hCmax, hq0.le, hq1,
    local_geometric_of_gap_le _ hq0 hC hCb hS hE hP hf⟩

/-- **The uniform split, assembled.**  `local_geometric_of_gap` at each point of a compact
parameter set, fed to `exists_rem_tendstoUniformlyOn_of_local`.  The data are exactly what the
packet supplies: a neighborhood carrying one gap ratio `q < 1`, one bound on the finitely many
subdominant constants, and the two modulus identities. -/
theorem exists_rem_tendstoUniformlyOn_of_gap {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {ι : Type*} [DecidableEq ι] (Sel : Finset ι) {s₁ s₂ : ι}
    (h1 : s₁ ∈ Sel) (h2 : s₂ ∈ Sel) (hne : s₁ ≠ s₂)
    {f : ℕ → X → ι → ℂ} {E : ℕ → X → ℂ} {C : ι → ℝ} {P : X → ι → ℝ} {Sc : X → ℝ}
    (hC : ∀ s, 0 ≤ C s)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝[K] x, ∃ q Cmax : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ Cmax ∧
      (∀ s ∈ (Sel.erase s₁).erase s₂, C s ≤ Cmax) ∧
      (∀ y ∈ U, 0 < Sc y) ∧
      (∀ y ∈ U, ∀ m : ℕ, ‖E m y‖ = Sc y ^ (-(m : ℤ))) ∧
      (∀ y ∈ U, ∀ s ∈ (Sel.erase s₁).erase s₂, Sc y / q ≤ P y s) ∧
      ∀ y ∈ U, ∀ m : ℕ, ∀ s ∈ (Sel.erase s₁).erase s₂,
        ‖f m y s‖ = C s * P y s ^ (-(m : ℤ))) :
    ∃ rem : ℕ → X → ℂ,
      (∀ m y, ∑ s ∈ Sel, f m y s = f m y s₁ + f m y s₂ + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / E m y) (fun _ => 0) atTop K := by
  refine exists_rem_tendstoUniformlyOn_of_local hK Sel h1 h2 hne fun x hx => ?_
  obtain ⟨U, hU, q, Cmax, hq0, hq1, hCmax, hCb, hS, hE, hP, hf⟩ := hloc x hx
  exact ⟨U, hU, Cmax, q, hCmax, hq0.le, hq1,
    local_geometric_of_gap _ hq0 hC hCb hS hE hP hf⟩

/-! ### Non-vacuity

Two witnesses, and the second is the one that matters.  A two-element selection set has an empty
rest, so the hypothesis is vacuous and the remainder is identically zero — the split degenerates to
the two dominant terms, as it should.  That says nothing about the gap, so
`exists_rem_tendstoUniformlyOn_of_gap_nonvacuous` runs three selections with a genuinely
subdominant third, whose product exceeds the scale by the factor `2`.  An eight-clause hypothesis
bundle is where an unsatisfiable combination hides. -/

theorem exists_rem_tendstoUniformlyOn_pair {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℕ → X → Bool → ℂ} {E : ℕ → X → ℂ} :
    ∃ rem : ℕ → X → ℂ,
      (∀ m y, ∑ s ∈ (Finset.univ : Finset Bool), f m y s
          = f m y true + f m y false + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / E m y) (fun _ => 0) atTop K :=
  exists_rem_tendstoUniformlyOn_of_local hK Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp) fun x _ => ⟨Set.univ, Filter.univ_mem, 0, 0, le_rfl, le_rfl, one_pos,
      fun _ _ _ s hs => by simp at hs⟩

/-- Non-vacuity of the gap bundle, at a genuine gap: three selections, two distinguished and one
subdominant whose product exceeds the scale by the factor `2`, so the remainder is `2^{-m}`
against the scale `1` and tends to `0` at that rate. -/
theorem exists_rem_tendstoUniformlyOn_of_gap_nonvacuous :
    ∃ rem : ℕ → Unit → ℂ,
      (∀ (m : ℕ) (y : Unit),
        ∑ s ∈ (Finset.univ : Finset (Fin 3)),
            (fun (m : ℕ) (_ : Unit) (s : Fin 3) =>
              if s = 2 then (2 : ℂ) ^ (-(m : ℤ)) else 0) m y s
          = (fun (m : ℕ) (_ : Unit) (s : Fin 3) =>
                if s = 2 then (2 : ℂ) ^ (-(m : ℤ)) else 0) m y 0
            + (fun (m : ℕ) (_ : Unit) (s : Fin 3) =>
                if s = 2 then (2 : ℂ) ^ (-(m : ℤ)) else 0) m y 1 + rem m y) ∧
      TendstoUniformlyOn (fun m y => rem m y / (fun (_ : ℕ) (_ : Unit) => (1 : ℂ)) m y)
        (fun _ => 0) atTop Set.univ := by
  refine exists_rem_tendstoUniformlyOn_of_gap isCompact_univ Finset.univ
    (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (1 : Fin 3)) (by decide)
    (C := fun _ => 1) (P := fun _ _ => 2) (Sc := fun _ => 1) (fun _ => zero_le_one) ?_
  intro x _
  refine ⟨Set.univ, Filter.univ_mem, 1 / 2, 1, by norm_num, by norm_num, zero_le_one,
    fun s _ => le_rfl, fun _ _ => one_pos, fun _ _ m => by simp,
    fun _ _ _ _ => by norm_num, fun y _ m s hs => ?_⟩
  have hs2 : s = 2 := by
    have h0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have h1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
    revert h0 h1
    fin_cases s <;> simp
  subst hs2
  simp

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.norm_sum_le_card_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_sum_le_card_mul

/-- info: 'EdreiClass.exists_rem_tendstoUniformlyOn_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rem_tendstoUniformlyOn_of_local

/-- info: 'EdreiClass.local_geometric_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_geometric_of_gap

/-- info: 'EdreiClass.exists_rem_tendstoUniformlyOn_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_rem_tendstoUniformlyOn_of_gap

end EdreiClass
