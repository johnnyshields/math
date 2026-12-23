/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.SturmEdge

/-!
# The edge exists, and confinement below it is automatic

Formalizes the confinement paragraph of §7 `thm:hierarchy` of
`../shields-2026-exterior-sinc-hierarchies.tex` — the one beginning "Write `ℓ_n = ρ^{(k)}_{n,1}`
for the largest zero of `P_{n,k}`" — and the corollary `cor:staircase-critical-positive` that
reads off it.

The paper argues that `ℓ_n` is strictly increasing, that its limit is `p_r`, and that a strictly
increasing sequence does not attain its finite limit, so every zero of every `P_{n,k}` lies
strictly below `p_r`.  Only the middle step is analysis.  The other two are consequences of the
interlacing alone, and they are proved here:

* the largest zero `ℓ_n` is strictly increasing, because interlacing puts a zero of the next
  member above the top zero of this one;
* `ℓ_n` is bounded above by `v`, so it converges, and its limit `edge` exists **unconditionally**;
* every zero of every member lies strictly below `edge`, and no smaller number does — `edge` is
  the least bound on the zeros that is uniform in `n`, which is what the paper's closing sentence
  claims for `p_r`.

So `thm:hierarchy`'s confinement is not a statement that has to be established zero by zero.  The
number `edge` is there whatever the analysis says, the confinement below it is free, and the
entire analytic content of the paragraph is the single inequality `edge ≤ p_r` — equivalently,
by `confinement_iff` below, the identification of the limit.  `SturmEdge.staircase_edge_iff`
then turns that one inequality into `cor:staircase-critical-positive` at every degree.

The corresponding upgrade in the hypothesis is `roots_lt_of_roots_le`: a **non-strict** bound on
every zero at every level already forces the strict one.  This is what makes the reduction usable,
since a limit only ever delivers `ℓ_n ≤ p_r`, never `ℓ_n < p_r` directly.

## Main results

* `exists_root_gt` — interlacing, in the form the monotonicity consumes.
* `roots_lt_of_roots_le` — a non-strict uniform bound is automatically strict.
* `strictMono_topRoot` — `ℓ_n` is strictly increasing.
* `edge`, `tendsto_topRoot_edge`, `roots_lt_edge`, `lt_edge_imp_exists_root_gt` — the edge exists,
  confines, and is least.
* `confinement_iff` — confinement below `p` is the single inequality `edge ≤ p`.
* `exists_staircase_edge` — all of it for `P_{n,k}` at odd rank, with the endpoint positivity.

Sorry-free.
-/

open Filter Set Topology

namespace ExtSinc

namespace SturmArray

open Polynomial

variable {Q : ℕ → Polynomial ℝ} {u v : ℝ}

/-! ### Interlacing, in the form monotonicity consumes -/

/-- **Above every zero of `Q m` sits a zero of `Q (m+1)`.**  This is the half of the strict
interlacing `exists_strict_interlacing` that the paper's monotone argument uses: the zero of the
next member lying immediately above a given zero. -/
theorem exists_root_gt (h : IsSturmFamily Q u v) {m : ℕ} {t : ℝ} (ht : (Q m).eval t = 0) :
    ∃ s : ℝ, (Q (m + 1)).eval s = 0 ∧ t < s := by
  obtain ⟨x, hx⟩ := exists_isSturmRoots h m
  obtain ⟨i, rfl⟩ := hx.exhaust t ht
  obtain ⟨z, hz, hint⟩ := hx.step h
  exact ⟨z i.succ, hz.isRoot _, (hint i).2⟩

/-- **A non-strict uniform bound on the zeros is automatically strict.**  This is the paper's
"a strictly increasing sequence does not attain its finite limit", with no limit in sight: were a
zero to sit at `p`, the next member would have one above it, exceeding the bound.

The upgrade is what makes the analytic input usable.  Identifying `lim_n ℓ_n = p_r` delivers
`ℓ_n ≤ p_r`; the strict confinement that `Main.main_endpoint_pos` needs follows from it here. -/
theorem roots_lt_of_roots_le (h : IsSturmFamily Q u v) {p : ℝ}
    (hle : ∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t ≤ p) :
    ∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < p := by
  intro m t ht
  obtain ⟨s, hs, hts⟩ := exists_root_gt h ht
  exact hts.trans_le (hle (m + 1) s hs)

/-! ### The largest zero -/

/-- The increasing enumeration of the zeros of `Q m`, chosen once. -/
noncomputable def sturmRoots (h : IsSturmFamily Q u v) (m : ℕ) : Fin m → ℝ :=
  Classical.choose (exists_isSturmRoots h m)

theorem sturmRoots_spec (h : IsSturmFamily Q u v) (m : ℕ) :
    IsSturmRoots Q u v m (sturmRoots h m) :=
  Classical.choose_spec (exists_isSturmRoots h m)

/-- The largest zero of `Q (m+1)`, the paper's `ℓ_n` at `n = m + 1 + k`.  Indexing starts at
`m = 0` because `Q 0` is a nonvanishing constant and has no largest zero. -/
noncomputable def topRoot (h : IsSturmFamily Q u v) (m : ℕ) : ℝ :=
  sturmRoots h (m + 1) (Fin.last m)

theorem topRoot_isRoot (h : IsSturmFamily Q u v) (m : ℕ) :
    (Q (m + 1)).eval (topRoot h m) = 0 :=
  (sturmRoots_spec h (m + 1)).isRoot _

theorem topRoot_mem (h : IsSturmFamily Q u v) (m : ℕ) : topRoot h m ∈ Set.Ioo u v :=
  (sturmRoots_spec h (m + 1)).mem _

/-- `topRoot` deserves its name: it dominates every zero of its member. -/
theorem le_topRoot (h : IsSturmFamily Q u v) {m : ℕ} {t : ℝ} (ht : (Q (m + 1)).eval t = 0) :
    t ≤ topRoot h m := by
  obtain ⟨i, rfl⟩ := (sturmRoots_spec h (m + 1)).exhaust t ht
  exact (sturmRoots_spec h (m + 1)).mono.monotone (Fin.le_last i)

/-- **The largest zero strictly increases**, the paper's `ℓ_{k+1} < ℓ_{k+2} < ⋯`.  Interlacing
puts a zero of the next member above this one's top zero, and that zero is at most the next top. -/
theorem strictMono_topRoot (h : IsSturmFamily Q u v) : StrictMono (topRoot h) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  obtain ⟨s, hs, hts⟩ := exists_root_gt h (topRoot_isRoot h m)
  exact hts.trans_le (le_topRoot h hs)

theorem bddAbove_topRoot (h : IsSturmFamily Q u v) : BddAbove (Set.range (topRoot h)) := by
  refine ⟨v, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (topRoot_mem h m).2.le

/-! ### The edge -/

/-- **The edge of the array.**  The supremum of the largest zeros — which exists for any Sturm
family, the sequence being increasing and bounded above by `v`.  It is the paper's `p_r` once the
analysis identifies the limit, but its existence needs none of that. -/
noncomputable def edge (h : IsSturmFamily Q u v) : ℝ := ⨆ m, topRoot h m

/-- The largest zeros converge to the edge — the paper's `ℓ_n ↑ p_r`, with the limit unnamed. -/
theorem tendsto_topRoot_edge (h : IsSturmFamily Q u v) :
    Tendsto (topRoot h) atTop (𝓝 (edge h)) :=
  tendsto_atTop_ciSup (strictMono_topRoot h).monotone (bddAbove_topRoot h)

theorem topRoot_lt_edge (h : IsSturmFamily Q u v) (m : ℕ) : topRoot h m < edge h :=
  (strictMono_topRoot h (Nat.lt_succ_self m)).trans_le
    (le_ciSup (bddAbove_topRoot h) (m + 1))

theorem edge_le (h : IsSturmFamily Q u v) : edge h ≤ v :=
  ciSup_le fun m => (topRoot_mem h m).2.le

theorem lt_edge (h : IsSturmFamily Q u v) : u < edge h :=
  (topRoot_mem h 0).1.trans (topRoot_lt_edge h 0)

/-- **Every zero lies strictly below the edge.**  No analytic input: the strictness is the
monotonicity, exactly as in the paper. -/
theorem roots_lt_edge (h : IsSturmFamily Q u v) :
    ∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < edge h := by
  intro m t ht
  match m with
  | 0 =>
    obtain ⟨i, -⟩ := (sturmRoots_spec h 0).exhaust t ht
    exact i.elim0
  | j + 1 => exact (le_topRoot h ht).trans_lt (topRoot_lt_edge h j)

/-- **The edge is the least uniform bound**, the paper's "no smaller bound serves". -/
theorem lt_edge_imp_exists_root_gt (h : IsSturmFamily Q u v) {a : ℝ} (ha : a < edge h) :
    ∃ (m : ℕ) (t : ℝ), (Q m).eval t = 0 ∧ a < t := by
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup ha
  exact ⟨m + 1, topRoot h m, topRoot_isRoot h m, hm⟩

/-- **Confinement below `p` is the single inequality `edge ≤ p`.**  Everything in the paper's
confinement paragraph other than the identification of the limit is on the left; the whole of the
analytic content is on the right. -/
theorem confinement_iff (h : IsSturmFamily Q u v) (p : ℝ) :
    (∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < p) ↔ edge h ≤ p := by
  refine ⟨fun hlt => ciSup_le fun m => (hlt (m + 1) _ (topRoot_isRoot h m)).le,
    fun hle m t ht => ?_⟩
  exact (roots_lt_edge h m t ht).trans_le hle

/-- The limit form, as the paper states it: identifying `lim_n ℓ_n` identifies the edge, and the
confinement follows. -/
theorem roots_lt_of_tendsto (h : IsSturmFamily Q u v) {p : ℝ}
    (hp : Tendsto (topRoot h) atTop (𝓝 p)) :
    ∀ m : ℕ, ∀ t : ℝ, (Q m).eval t = 0 → t < p := by
  rw [confinement_iff h p, tendsto_nhds_unique (tendsto_topRoot_edge h) hp]

/-! ### The two analytic inputs, isolated

Locating the edge is the whole of what the Sturm structure cannot do.  The two bounds it splits
into are each consumed through one statement, and those two statements are the following. -/

/-- **The upper bound on the edge, from eventual zero-freeness above `p`.**  This is how
`lem:staircase-supercritical` enters `thm:hierarchy`: it gives, for each compact `J ⊂ (p_r, 1]`,
zero-freeness of `D_{n,k}` on `J` for all large `n`, which is the hypothesis here. -/
theorem edge_le_of_eventually_no_root (h : IsSturmFamily Q u v) {p : ℝ}
    (hfree : ∀ a : ℝ, p < a → ∀ᶠ m in atTop, ∀ t : ℝ, (Q m).eval t = 0 → t ∉ Set.Ioo a v) :
    edge h ≤ p := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨a, hpa, hae⟩ := exists_between hcon
  have hfree' : ∀ᶠ m in atTop, ∀ t : ℝ, (Q (m + 1)).eval t = 0 → t ∉ Set.Ioo a v :=
    (tendsto_add_atTop_nat 1).eventually (hfree a hpa)
  have habove : ∀ᶠ m in atTop, a < topRoot h m :=
    (tendsto_topRoot_edge h).eventually (eventually_gt_nhds hae)
  obtain ⟨m, hm₁, hm₂⟩ := (hfree'.and habove).exists
  exact hm₁ (topRoot h m) (topRoot_isRoot h m) ⟨hm₂, (topRoot_mem h m).2⟩

/-- **The lower bound on the edge, from zeros approaching `p`.**  This is how the locally selected
edge zeros `σ_{n,j}` of `thm:hierarchy` enter: they are zeros, they tend to `p_r`, and the edge
dominates every zero. -/
theorem le_edge_of_tendsto_root (h : IsSturmFamily Q u v) {p : ℝ} {σ : ℕ → ℝ} {N : ℕ → ℕ}
    (hσ : ∀ i, (Q (N i)).eval (σ i) = 0) (hlim : Tendsto σ atTop (𝓝 p)) :
    p ≤ edge h :=
  le_of_tendsto hlim (Eventually.of_forall fun i => (roots_lt_edge h _ _ (hσ i)).le)

/-- **The edge is located by the two bounds together**, and `confinement_iff` then delivers
`thm:hierarchy`'s confinement.  Nothing else in the paragraph is outstanding. -/
theorem edge_eq (h : IsSturmFamily Q u v) {p : ℝ} {σ : ℕ → ℝ} {N : ℕ → ℕ}
    (hfree : ∀ a : ℝ, p < a → ∀ᶠ m in atTop, ∀ t : ℝ, (Q m).eval t = 0 → t ∉ Set.Ioo a v)
    (hσ : ∀ i, (Q (N i)).eval (σ i) = 0) (hlim : Tendsto σ atTop (𝓝 p)) :
    edge h = p :=
  le_antisymm (edge_le_of_eventually_no_root h hfree) (le_edge_of_tendsto_root h hσ hlim)

end SturmArray

/-! ### The staircase array -/

open Polynomial in
/-- **§7 `thm:hierarchy`, the confinement paragraph, and `cor:staircase-critical-positive`.**

At odd rank the staircase array has an edge `pe`: every parameter zero of every `P_{n,k}` lies
strictly below it, no smaller number bounds them all, and the confinement below any `p` is
equivalent to the single inequality `pe ≤ p`.  Under that inequality every `D_{n,k}(p)` is
positive at every degree, which is `cor:staircase-critical-positive`.

What `thm:hierarchy` supplies, and what nothing here supplies, is the value: that `pe` is the
critical parameter `p_r`.  By `SturmEdge.staircase_edge_iff` that identification cannot come from
the Sturm structure, and by the fourth clause below it is all that is missing. -/
theorem exists_staircase_edge {d : ℕ → ℝ} (hd0 : d 0 = 1) {k : ℕ} (hodd : Odd k)
    (hTN : ∀ j n : ℕ, ∀ r, MinorsNonneg r (symbolWindow d j n))
    (hposw : ∀ j n : ℕ, 0 < (symbolWindow d j n).det) :
    ∃ pe : ℝ, 0 < pe ∧ pe ≤ 1 ∧
      (∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < pe) ∧
      (∀ a : ℝ, a < pe → ∃ n, k ≤ n ∧ ∃ x ∈ (staircaseReduced d k n).roots, a < x) ∧
      (∀ p : ℝ, (∀ n, k ≤ n → ∀ x ∈ (staircaseReduced d k n).roots, x < p) ↔ pe ≤ p) ∧
      (∀ p : ℝ, pe ≤ p → p < 1 → ∀ n, k ≤ n → 0 < staircaseMinor p d k n) := by
  have hfam := (isStaircaseArray_of_staircase hd0 hodd hTN hposw).isSturmFamily hodd
  -- Translate between membership in the root multiset and vanishing of the shifted family.
  have hmem : ∀ n, k ≤ n → ∀ x : ℝ,
      x ∈ (staircaseReduced d k n).roots ↔ (staircaseReduced d k (n - k + k)).eval x = 0 := by
    intro n hn x
    rw [Nat.sub_add_cancel hn]
    exact ⟨fun hx => Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots hx),
      fun hx => Polynomial.mem_roots'.mpr
        ⟨staircaseReduced_ne_zero hd0 hn (hposw k n), by rwa [Polynomial.IsRoot.def]⟩⟩
  have hshift : ∀ m : ℕ, ∀ x : ℝ,
      (staircaseReduced d k (m + k)).eval x = 0 → x ∈ (staircaseReduced d k (m + k)).roots := by
    intro m x hx
    exact (hmem (m + k) (Nat.le_add_left k m) x).mpr (by rwa [Nat.add_sub_cancel])
  refine ⟨SturmArray.edge hfam, SturmArray.lt_edge hfam, SturmArray.edge_le hfam, ?_, ?_, ?_, ?_⟩
  · intro n hn x hx
    exact SturmArray.roots_lt_edge hfam (n - k) x ((hmem n hn x).mp hx)
  · intro a ha
    obtain ⟨m, t, ht, hat⟩ := SturmArray.lt_edge_imp_exists_root_gt hfam ha
    exact ⟨m + k, Nat.le_add_left k m, t, hshift m t ht, hat⟩
  · intro p
    rw [← SturmArray.confinement_iff hfam p]
    exact ⟨fun hlt m t ht => hlt (m + k) (Nat.le_add_left k m) t (hshift m t ht),
      fun hlt n hn x hx => hlt (n - k) x ((hmem n hn x).mp hx)⟩
  · intro p hpe hp1 n hn
    have hp0 : 0 < p := lt_of_lt_of_le (SturmArray.lt_edge hfam) hpe
    refine (staircase_edge_iff hd0 hodd hTN hposw hp0 hp1).mp ?_ n hn
    intro m hm x hx
    exact lt_of_lt_of_le (SturmArray.roots_lt_edge hfam (m - k) x ((hmem m hm x).mp hx)) hpe

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.SturmArray.roots_lt_of_roots_le' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.roots_lt_of_roots_le

/--
info: 'ExtSinc.SturmArray.roots_lt_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.roots_lt_edge

/--
info: 'ExtSinc.SturmArray.confinement_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.confinement_iff

/--
info: 'ExtSinc.SturmArray.edge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SturmArray.edge_eq

/--
info: 'ExtSinc.exists_staircase_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_staircase_edge

end ExtSinc
