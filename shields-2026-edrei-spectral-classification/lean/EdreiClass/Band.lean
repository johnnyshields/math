/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib
import EdreiClass.Potential
import EdreiClass.Switching

/-!
# Generic bi-infinite bands

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`sec:bands`, `thm:principal-pair`, `lem:edge-zeros`,
`thm:compact-band`).

The three targets are analytic theorems whose proofs run through the two-cluster expansion
`prop:two-cluster` and the edge normal form `lem:edge-normal-form`.  What this file isolates
and proves is everything in them that is set-theoretic, order-theoretic or topological, with
the analytic inputs appearing in the types.

* **`eq:sigma-band` in full.**  `BandData` bundles the ten structural facts the proof of
  `thm:principal-pair` establishes about the real switching locus `Σ_k`: relative closedness
  in `(0,1)` (`lem:no-escape`), relative openness away from the two coalescence parameters
  (`lem:pick-rigidity`, `lem:radial-rank`, `lem:rank-critical-points`), the two half-band
  neighborhoods, and the non-equimodularity of both ends of `(0,1)`.  From these,
  `BandData.pm_lt_pp` is the ordering `p_{k,-} < p_{k,+}` and `BandData.sigma_band` is
  `Σ_k ∩ (0,1) = [p_{k,-},p_{k,+}]`, both proved, by the paper's own connectedness argument
  (`Ioo_subset_of_relatively_clopen`).  `BandData.Icc_subset_Ioo` is the compact containment
  `[p_{k,-},p_{k,+}] ⋐ (0,1)` of `thm:compact-band`.  `bandModel` witnesses that the bundle
  is satisfiable.
* **The activity clause of `thm:principal-pair`.**  Its last paragraph is a topological
  argument and is proved here without hypotheses beyond the ones it names: for `d` continuous
  on a disc centered on the real axis, odd under conjugation, and nonvanishing off the axis
  (`lem:real-switching`), `dominance_exchange` gives `d(z) d(w) < 0` for `z` above and `w`
  below the axis — the two exponentials exchange dominance across the band.  The half-disc is
  convex, which is what replaces the paper's appeal to connectedness of a half-disc.
* **`lem:edge-zeros`.**  Its two steps are separated: `mul_neg_of_dominant` is the domination
  of the `O(q^n |R_+|^{-n})` remainder of `eq:edge-sine` by the divided sine at the two phase
  points, and `exists_zero_near_of_sign_change` is the intermediate value theorem together
  with the `O(n^{-2})` distance bound that `eq:edge-morse` supplies.
  `eventually_exists_zero_near` is the two combined at the rate `C/n²`.
* **`thm:compact-band`.**  `edge_limit_of_strictMono` and `edge_limit_of_strictAnti` prove the
  squeeze: a strictly monotone extreme-zero sequence bounded below by the edge zeros of
  `lem:edge-zeros` and above by the zero-free interval `[p_{k,+}+ε,1]` converges to the
  endpoint and stays strictly on the band side of it, which is the paper's "a strictly
  increasing sequence with limit `p_{k,+}` satisfies `ρ < p_{k,+}` for every `n`".
  `BandData.zeros_mem_Ioo` closes the confinement clause by interlacing, and
  `BandData.support_subset_of_zeros` carries the confinement to the weak limit through
  `Potential.support_subset_of_tendsto`, giving `eq:band-support` without the paper's Rouché
  argument at the endpoints; `BandData.support_subset_of_riesz` is the route that does use it.

What is **not** proved is anything consuming `prop:two-cluster` or `lem:edge-normal-form`:
the sign change at the two phase points, the `O(n^{-2})` localization of those points, the
strict interlacing that makes the extreme zeros monotone, and the zero-free interval beyond
the band.  Each of these enters as a hypothesis in the type of the theorem that uses it,
never as a `sorry`.  Likewise the density clause of `thm:compact-band` — positivity and real
analyticity in the interior — needs `cor:phase-density`, which is not formalized, and is
absent here rather than assumed.

Sorry-free.
-/

open Set Filter Topology MeasureTheory

namespace EdreiClass

/-! ## Relatively clopen subsets of an interval

The proof of `thm:principal-pair` runs the same connectedness argument four times, on the
four intervals `(0,p_{k,+})`, `(p_{k,-},p_{k,+})`, `(0,p_{k,-})` and `(p_{k,+},1)`.  It is
isolated once here. -/

/-- A set that is relatively open and relatively closed in an open interval and meets it
fills it.

Both hypotheses are read off `Σ_k`: the ordered moduli are continuous by `lem:no-escape`, so
`Σ_k ∩ (0,1)` is closed in `(0,1)`; and a nonreal conjugate pair persists under a real
perturbation of the parameter, so away from the two coalescence parameters `Σ_k ∩ (0,1)` is
open. -/
theorem Ioo_subset_of_relatively_clopen {S : Set ℝ} {a b : ℝ}
    (hopen : IsOpen (S ∩ Ioo a b))
    (hclosed : ∀ x ∈ Ioo a b, x ∈ closure (S ∩ Ioo a b) → x ∈ S)
    (hne : (S ∩ Ioo a b).Nonempty) : Ioo a b ⊆ S := by
  obtain ⟨z, hz⟩ := hne
  intro x hx
  refine hclosed x hx ?_
  by_contra hxc
  have hcover : Ioo a b ⊆ S ∩ Ioo a b ∪ (closure (S ∩ Ioo a b))ᶜ := by
    intro w hw
    by_cases hw' : w ∈ closure (S ∩ Ioo a b)
    · exact Or.inl ⟨hclosed w hw hw', hw⟩
    · exact Or.inr hw'
  obtain ⟨y, -, hyu, hyv⟩ :=
    isPreconnected_Ioo (a := a) (b := b) _ _ hopen isClosed_closure.isOpen_compl hcover
      ⟨z, hz.2, hz⟩ ⟨x, hx, hxc⟩
  exact hyv (subset_closure hyu)

/-! ## `thm:principal-pair`: the band is a single interval -/

/-- The structural input to `thm:principal-pair` at a fixed odd rank `k` with `a ≥ k+1`,
`b ≥ k+1` and the two rank-`k` gaps nondegenerate, `x_k < x_{k+1}` and `y_k < y_{k+1}`.
Parameters may repeat below rank `k` and above rank `k+1`.

`switchingSet` is the real trace of the equimodular locus `Σ_k` of `eq:Sigma-k`, which for
odd `k` is all of `Σ_k` by `lem:real-switching` with `lem:switching-parity`; `pm` and `pp`
are the coalescence parameters `p_{k,-}` and `p_{k,+}` of `eq:pkpm`.

Each field is one step of the paper's proof.  The conclusions of that proof — the ordering
`p_{k,-} < p_{k,+}` and the identity `eq:sigma-band` — are theorems below, not fields. -/
structure BandData where
  /-- The real equimodular locus `Σ_k` of `eq:Sigma-k` at the fixed odd rank. -/
  switchingSet : Set ℝ
  /-- The lower coalescence parameter `p_{k,-}` of `eq:pkpm`. -/
  pm : ℝ
  /-- The upper coalescence parameter `p_{k,+}` of `eq:pkpm`. -/
  pp : ℝ
  /-- `f(τ_{k,-}) < 0` by `lem:rank-critical-points`, so `p_{k,-} ∈ (0,1)`. -/
  pm_mem : pm ∈ Ioo (0 : ℝ) 1
  /-- `f(τ_{k,+}) < 0` by `lem:rank-critical-points`, so `p_{k,+} ∈ (0,1)`. -/
  pp_mem : pp ∈ Ioo (0 : ℝ) 1
  /-- The two parameters are distinct.  A common critical value would make both `τ_{k,±}`
  double zeros of `A - cC` of radial rank `k`, forcing `|τ_{k,+}| = |τ_{k,-}|`, and
  `lem:circular-rigidity` would then identify the two critical points, against
  `τ_{k,+} > 0 > τ_{k,-}`. -/
  pm_ne_pp : pm ≠ pp
  /-- At `p_{k,-}` the level root at `τ_{k,-}` is a real double root, so the parameter is
  equimodular. -/
  pm_mem_switchingSet : pm ∈ switchingSet
  /-- At `p_{k,+}` the level root at `τ_{k,+}` is a real double root, so the parameter is
  equimodular. -/
  pp_mem_switchingSet : pp ∈ switchingSet
  /-- `lem:switching-parity` with `lem:real-switching` confines an odd-rank switching locus to
  the closed unit segment; this is `EdreiClass.sigma_subset_Icc_of_odd`. -/
  switchingSet_subset : switchingSet ⊆ Icc (0 : ℝ) 1
  /-- `Σ_k ∩ (0,1)` is closed in `(0,1)`, the ordered moduli being continuous by
  `lem:no-escape`. -/
  closed_in : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ closure (switchingSet ∩ Ioo (0 : ℝ) 1) → x ∈ switchingSet
  /-- Away from `p_{k,±}` the locus is relatively open in `(0,1)`.  A relative boundary point
  carries a double root, hence a real critical point of `f` with negative critical value
  (`lem:pick-rigidity`) of radial rank `k` (`lem:radial-rank`), and `lem:rank-critical-points`
  leaves only `τ_{k,±}`. -/
  open_off : IsOpen ((switchingSet ∩ Ioo (0 : ℝ) 1) \ {pm, pp})
  /-- Neither end of `(0,1)` is equimodular: as `p → 0⁺` the zeros of `H_p` converge to those
  of `C`, and any `s ∈ (y_k, y_{k+1})` — a gap `b ≥ k+1` and `y_k < y_{k+1}` supply — carries
  exactly `k` zeros of `C` in `|t| < s` counted with multiplicity and none on `|t| = s`
  (`RadialRank.sum_analyticOrder_denomC_eq_poleCount`), so Rouché separates the moduli of
  ranks `k` and `k+1` for `p` near `0`. -/
  avoid_zero : ∃ ε > 0, switchingSet ∩ Ioo 0 ε = ∅
  /-- Neither end of `(0,1)` is equimodular: as `p → 1⁻` the zeros of `H_p` converge to those
  of `A`, and any `r ∈ (x_k, x_{k+1})` carries exactly `k` zeros of `A` in `|t| < r` counted
  with multiplicity and none on `|t| = r`
  (`RadialRank.sum_analyticOrder_numerA_eq_zeroCount`), so Rouché separates the same two
  moduli for `p` near `1`. -/
  avoid_one : ∃ ε > 0, switchingSet ∩ Ioo (1 - ε) 1 = ∅
  /-- The band side of `p_{k,+}`.  Since `c = 1 - 1/p` increases with `p` and
  `f''(τ_{k,+}) > 0`, a level `c'` with `(c'-c)f''(τ_{k,+}) < 0` splits the double root into
  an equimodular conjugate pair of ranks `k, k+1`, so a left half-neighborhood of `p_{k,+}`
  lies in `Σ_k`. -/
  band_below_pp : ∃ δ > 0, Ioo (pp - δ) pp ⊆ switchingSet
  /-- The band side of `p_{k,-}`.  There `f''(τ_{k,-}) < 0`, so it is a right
  half-neighborhood that lies in `Σ_k`. -/
  band_above_pm : ∃ δ > 0, Ioo pm (pm + δ) ⊆ switchingSet

namespace BandData

variable (B : BandData)

theorem pm_pos : 0 < B.pm := B.pm_mem.1
theorem pm_lt_one : B.pm < 1 := B.pm_mem.2
theorem pp_pos : 0 < B.pp := B.pp_mem.1
theorem pp_lt_one : B.pp < 1 := B.pp_mem.2

variable {B}

/-- The connectedness step of `thm:principal-pair`, specialized to `Σ_k`: on a subinterval of
`(0,1)` avoiding both coalescence parameters, `Σ_k` is relatively clopen, so meeting the
subinterval means filling it. -/
theorem Ioo_subset_switchingSet {c d : ℝ} (hsub : Ioo c d ⊆ Ioo (0 : ℝ) 1)
    (hpm : B.pm ∉ Ioo c d) (hpp : B.pp ∉ Ioo c d)
    (hne : (B.switchingSet ∩ Ioo c d).Nonempty) : Ioo c d ⊆ B.switchingSet := by
  refine Ioo_subset_of_relatively_clopen ?_ ?_ hne
  · have hrw : B.switchingSet ∩ Ioo c d
        = ((B.switchingSet ∩ Ioo (0 : ℝ) 1) \ {B.pm, B.pp}) ∩ Ioo c d := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨hx, hxcd⟩
        exact ⟨⟨⟨hx, hsub hxcd⟩, fun h => hpm (h ▸ hxcd), fun h => hpp (h ▸ hxcd)⟩, hxcd⟩
      · rintro ⟨⟨⟨hx, -⟩, -⟩, hxcd⟩
        exact ⟨hx, hxcd⟩
    rw [hrw]
    exact B.open_off.inter isOpen_Ioo
  · intro x hx hxcl
    refine B.closed_in x (hsub hx) (closure_mono ?_ hxcl)
    exact fun y hy => ⟨hy.1, hsub hy.2⟩

/-- A nonempty relatively clopen piece of `(0,c)` reaches the origin, which
`BandData.avoid_zero` forbids. -/
theorem not_nonempty_Ioo_zero {c : ℝ} (hc : c ≤ 1) (hpm : B.pm ∉ Ioo 0 c)
    (hpp : B.pp ∉ Ioo 0 c) : ¬ (B.switchingSet ∩ Ioo 0 c).Nonempty := by
  intro hne
  obtain ⟨ε, hε, hzero⟩ := B.avoid_zero
  obtain ⟨y, hy⟩ := hne
  have hcpos : 0 < c := hy.2.1.trans hy.2.2
  have hfill : Ioo 0 c ⊆ B.switchingSet :=
    Ioo_subset_switchingSet (fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hc⟩) hpm hpp ⟨y, hy⟩
  have hmin : 0 < min ε c := lt_min hε hcpos
  have hmem : min ε c / 2 ∈ B.switchingSet ∩ Ioo 0 ε := by
    refine ⟨hfill ⟨by linarith, ?_⟩, by linarith, ?_⟩
    · linarith [min_le_right ε c]
    · linarith [min_le_left ε c]
  rw [hzero] at hmem
  simp at hmem

/-- A nonempty relatively clopen piece of `(c,1)` reaches `1`, which `BandData.avoid_one`
forbids. -/
theorem not_nonempty_Ioo_one {c : ℝ} (hc : 0 ≤ c) (hpm : B.pm ∉ Ioo c 1)
    (hpp : B.pp ∉ Ioo c 1) : ¬ (B.switchingSet ∩ Ioo c 1).Nonempty := by
  intro hne
  obtain ⟨ε, hε, hone⟩ := B.avoid_one
  obtain ⟨y, hy⟩ := hne
  have hclt : c < 1 := hy.2.1.trans hy.2.2
  have hfill : Ioo c 1 ⊆ B.switchingSet :=
    Ioo_subset_switchingSet (fun x hx => ⟨lt_of_le_of_lt hc hx.1, hx.2⟩) hpm hpp ⟨y, hy⟩
  have hmax : max (1 - ε) c < 1 := max_lt (by linarith) hclt
  have hmem : (max (1 - ε) c + 1) / 2 ∈ B.switchingSet ∩ Ioo (1 - ε) 1 := by
    refine ⟨hfill ⟨?_, by linarith⟩, ?_, by linarith⟩
    · linarith [le_max_right (1 - ε) c]
    · linarith [le_max_left (1 - ε) c]
  rw [hone] at hmem
  simp at hmem

/-- **`thm:principal-pair`, the ordering.**  `p_{k,-} < p_{k,+}`.

If `p_{k,+} < p_{k,-}`, then `Σ_k ∩ (0,p_{k,+})` is nonempty by the left half-band at
`p_{k,+}` and is relatively clopen in the connected `(0,p_{k,+})`, the relative boundary
meeting that interval nowhere; it is therefore all of `(0,p_{k,+})` and `Σ_k` reaches `0`,
which `BandData.avoid_zero` excludes. -/
theorem pm_lt_pp : B.pm < B.pp := by
  rcases lt_or_gt_of_ne B.pm_ne_pp with h | h
  · exact h
  refine absurd ?_ (not_nonempty_Ioo_zero (B := B) B.pp_lt_one.le ?_ ?_)
  · obtain ⟨δ, hδ, hband⟩ := B.band_below_pp
    set y := (max 0 (B.pp - δ) + B.pp) / 2 with hy
    have hmax : max 0 (B.pp - δ) < B.pp := max_lt B.pp_pos (by linarith)
    have hylt : y < B.pp := by simp only [hy]; linarith
    have hygt : max 0 (B.pp - δ) < y := by simp only [hy]; linarith
    exact ⟨y, hband ⟨lt_of_le_of_lt (le_max_right _ _) hygt, hylt⟩,
      lt_of_le_of_lt (le_max_left _ _) hygt, hylt⟩
  · exact fun hmem => absurd hmem.2 (not_lt.mpr h.le)
  · exact fun hmem => absurd hmem.2 (lt_irrefl _)

/-- The band interval is contained in the switching locus: `Σ_k ∩ (p_{k,-},p_{k,+})` is
relatively clopen in the connected `(p_{k,-},p_{k,+})` and nonempty by the right half-band at
`p_{k,-}`, so it is everything. -/
theorem Icc_subset_switchingSet : Icc B.pm B.pp ⊆ B.switchingSet := by
  have hlt := pm_lt_pp (B := B)
  have hopen : Ioo B.pm B.pp ⊆ B.switchingSet := by
    obtain ⟨δ, hδ, hband⟩ := B.band_above_pm
    set y := (B.pm + min (B.pm + δ) B.pp) / 2 with hy
    have hmin : B.pm < min (B.pm + δ) B.pp := lt_min (by linarith) hlt
    have hygt : B.pm < y := by simp only [hy]; linarith
    have hylt : y < min (B.pm + δ) B.pp := by simp only [hy]; linarith
    refine Ioo_subset_switchingSet
      (fun x hx => ⟨B.pm_pos.trans hx.1, hx.2.trans B.pp_lt_one⟩)
      (fun hmem => absurd hmem.1 (lt_irrefl _)) (fun hmem => absurd hmem.2 (lt_irrefl _))
      ⟨y, hband ⟨hygt, hylt.trans_le (min_le_left _ _)⟩,
        hygt, hylt.trans_le (min_le_right _ _)⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · exact B.pm_mem_switchingSet
  rcases eq_or_lt_of_le hx.2 with rfl | h2
  · exact B.pp_mem_switchingSet
  · exact hopen ⟨h1, h2⟩

/-- The switching locus does not leave the band inside `(0,1)`.  A point of
`Σ_k ∩ (0,p_{k,-})` would make that interval relatively clopen and nonempty, hence all of it,
and `Σ_k` would reach `0`; a point of `Σ_k ∩ (p_{k,+},1)` likewise makes `Σ_k` reach `1`. -/
theorem inter_Ioo_subset_Icc : B.switchingSet ∩ Ioo (0 : ℝ) 1 ⊆ Icc B.pm B.pp := by
  have hlt := pm_lt_pp (B := B)
  rintro x ⟨hx, hx01⟩
  refine ⟨?_, ?_⟩
  · by_contra hcon
    exact absurd ⟨x, hx, hx01.1, not_le.mp hcon⟩ (not_nonempty_Ioo_zero (B := B) B.pm_lt_one.le
      (fun hmem => absurd hmem.2 (lt_irrefl _))
      (fun hmem => absurd hmem.2 (not_lt.mpr hlt.le)))
  · by_contra hcon
    exact absurd ⟨x, hx, not_le.mp hcon, hx01.2⟩ (not_nonempty_Ioo_one (B := B) B.pp_pos.le
      (fun hmem => absurd hmem.1 (not_lt.mpr hlt.le))
      (fun hmem => absurd hmem.1 (lt_irrefl _)))

/-- **`eq:sigma-band`.**  `Σ_k ∩ (0,1) = [p_{k,-},p_{k,+}]`.

Every component of `Σ_k ∩ (0,1)` is nondegenerate with both endpoints in
`{p_{k,-},p_{k,+}}`, which leaves the single component `[p_{k,-},p_{k,+}]`. -/
theorem sigma_band : B.switchingSet ∩ Ioo (0 : ℝ) 1 = Icc B.pm B.pp := by
  refine Subset.antisymm inter_Ioo_subset_Icc fun x hx => ⟨Icc_subset_switchingSet hx, ?_⟩
  exact ⟨lt_of_lt_of_le B.pm_pos hx.1, lt_of_le_of_lt hx.2 B.pp_lt_one⟩

/-- **The containment clause of `thm:compact-band`**: `[p_{k,-},p_{k,+}] ⋐ (0,1)`.  The
interval is compact by `isCompact_Icc`, and both endpoints are interior by `eq:pkpm`. -/
theorem Icc_subset_Ioo : Icc B.pm B.pp ⊆ Ioo (0 : ℝ) 1 :=
  Set.Icc_subset_Ioo B.pm_pos B.pp_lt_one

end BandData

/-- `BandData` is satisfiable: the interval `[1/3,2/3]` with its own endpoints meets every
field.  Without this the theorems of this section could be vacuous. -/
noncomputable def bandModel : BandData where
  switchingSet := Icc (1 / 3 : ℝ) (2 / 3)
  pm := 1 / 3
  pp := 2 / 3
  pm_mem := by constructor <;> norm_num
  pp_mem := by constructor <;> norm_num
  pm_ne_pp := by norm_num
  pm_mem_switchingSet := by constructor <;> norm_num
  pp_mem_switchingSet := by constructor <;> norm_num
  switchingSet_subset := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  closed_in := by
    intro x _ hx
    have hsub : Icc (1 / 3 : ℝ) (2 / 3) ∩ Ioo (0 : ℝ) 1 = Icc (1 / 3 : ℝ) (2 / 3) := by
      refine Subset.antisymm inter_subset_left fun y hy => ⟨hy, ?_, ?_⟩ <;>
        [linarith [hy.1]; linarith [hy.2]]
    rw [hsub, isClosed_Icc.closure_eq] at hx
    exact hx
  open_off := by
    have hrw : (Icc (1 / 3 : ℝ) (2 / 3) ∩ Ioo (0 : ℝ) 1) \ {1 / 3, 2 / 3}
        = Ioo (1 / 3 : ℝ) (2 / 3) := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Icc, mem_Ioo, mem_insert_iff,
        mem_singleton_iff, not_or]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩
        exact ⟨h1.lt_of_ne (Ne.symm h3), h2.lt_of_ne h4⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨h1.le, h2.le⟩, by linarith, by linarith⟩, h1.ne', h2.ne⟩
    rw [hrw]
    exact isOpen_Ioo
  avoid_zero := ⟨1 / 4, by norm_num, by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, -⟩, -, h2⟩
    linarith⟩
  avoid_one := ⟨1 / 4, by norm_num, by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, h1⟩, h2, -⟩
    linarith⟩
  band_below_pp := ⟨1 / 4, by norm_num, fun x hx => ⟨by linarith [hx.1], hx.2.le⟩⟩
  band_above_pm := ⟨1 / 4, by norm_num, fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩⟩

/-! ## `thm:principal-pair`: the pair is active throughout the band

Equality of moduli along an interval does not by itself force an exchange of dominance.  The
paper's last paragraph supplies it: on a disc about a band point the two branches are
analytic, `d = log‖R_+‖ - log‖R_-‖` is odd under conjugation because `f` has real
coefficients, and `d` is nonvanishing off the real axis by `lem:real-switching`.  Each open
half-disc is convex, hence connected, so `d` has one sign above the axis and the opposite
sign below. -/

/-- A continuous nowhere-vanishing real function on a preconnected set keeps one sign; the
intermediate value theorem forbids the crossing. -/
theorem pos_iff_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X} {d : X → ℝ}
    (hs : IsPreconnected s) (hc : ContinuousOn d s) (hne : ∀ x ∈ s, d x ≠ 0)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : 0 < d a ↔ 0 < d b := by
  have key : ∀ x ∈ s, ∀ y ∈ s, 0 < d x → 0 < d y := by
    intro x hx y hy hxpos
    by_contra hy'
    have hyneg : d y < 0 := lt_of_le_of_ne (not_lt.mp hy') (hne y hy)
    obtain ⟨w, hw, hw0⟩ := hs.intermediate_value hy hx hc ⟨hyneg.le, hxpos.le⟩
    exact hne w hw hw0
  exact ⟨key a ha b hb, key b hb a ha⟩

/-- The open upper half of a disc is convex, hence preconnected. -/
theorem isPreconnected_ball_inter_upper (c : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball c r ∩ {z : ℂ | 0 < z.im}) :=
  ((convex_ball c r).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- Conjugation preserves a disc centered on the real axis. -/
theorem conj_mem_ball_of_im_eq_zero {c : ℂ} (hc : c.im = 0) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball c r) : (starRingEnd ℂ) z ∈ Metric.ball c r := by
  have hcc : (starRingEnd ℂ) c = c := Complex.conj_eq_iff_im.mpr hc
  rw [Metric.mem_ball] at hz ⊢
  calc dist ((starRingEnd ℂ) z) c
      = dist ((starRingEnd ℂ) z) ((starRingEnd ℂ) c) := by rw [hcc]
    _ = dist z c := Complex.dist_conj_conj z c
    _ < r := hz

/-- **`thm:principal-pair`, the activity of the pair.**  The two exponentials exchange
dominance across the band: `d` has strictly opposite signs at a point above the real axis and
a point below it.

`d` is `log‖R_+‖ - log‖R_-‖` of the paper, `hodd` is `d(z̄) = -d(z)`, which holds because `f`
has real coefficients and conjugation exchanges the two branches, and `hne` is
`lem:real-switching`.  The two branches are chosen analytically on the disc, which is possible
because `t_+ ≠ t_-` at an interior point of the band. -/
theorem dominance_exchange {c : ℂ} (hc : c.im = 0) {r : ℝ} {d : ℂ → ℝ}
    (hcont : ContinuousOn d (Metric.ball c r))
    (hodd : ∀ z ∈ Metric.ball c r, d ((starRingEnd ℂ) z) = -d z)
    (hne : ∀ z ∈ Metric.ball c r, z.im ≠ 0 → d z ≠ 0)
    {z w : ℂ} (hz : z ∈ Metric.ball c r) (hw : w ∈ Metric.ball c r)
    (hzim : 0 < z.im) (hwim : w.im < 0) : d z * d w < 0 := by
  have hwc : (starRingEnd ℂ) w ∈ Metric.ball c r := conj_mem_ball_of_im_eq_zero hc hw
  have hwcim : 0 < ((starRingEnd ℂ) w).im := by
    rw [Complex.conj_im]; linarith
  have hiff : 0 < d z ↔ 0 < d ((starRingEnd ℂ) w) :=
    pos_iff_pos_of_isPreconnected (isPreconnected_ball_inter_upper c r)
      (hcont.mono inter_subset_left)
      (fun x hx => hne x hx.1 (ne_of_gt hx.2)) ⟨hz, hzim⟩ ⟨hwc, hwcim⟩
  rw [hodd w hw] at hiff
  have hzne : d z ≠ 0 := hne z hz (ne_of_gt hzim)
  have hwne : d w ≠ 0 := hne w hw (ne_of_lt hwim)
  rcases lt_or_gt_of_ne hzne with hzneg | hzpos
  · have : ¬ (0 < -d w) := fun h => absurd (hiff.mpr h) (not_lt.mpr hzneg.le)
    have hwpos : 0 < d w := lt_of_le_of_ne (by linarith [not_lt.mp this]) (Ne.symm hwne)
    exact mul_neg_of_neg_of_pos hzneg hwpos
  · have hwneg : d w < 0 := by linarith [hiff.mp hzpos]
    exact mul_neg_of_pos_of_neg hzpos hwneg

/-- The hypothesis set of `dominance_exchange` is satisfiable, so the theorem is not vacuous:
the imaginary part is continuous, odd under conjugation, and vanishes exactly on the axis. -/
theorem dominance_exchange_nonvacuous :
    ContinuousOn Complex.im (Metric.ball (0 : ℂ) 4) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 4, ((starRingEnd ℂ) z).im = -z.im) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 4, z.im ≠ 0 → z.im ≠ 0) ∧
      Complex.I ∈ Metric.ball (0 : ℂ) 4 ∧ -Complex.I ∈ Metric.ball (0 : ℂ) 4 ∧
      0 < Complex.I.im ∧ (-Complex.I).im < 0 := by
  refine ⟨Complex.continuous_im.continuousOn, fun z _ => Complex.conj_im z,
    fun _ _ h => h, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num
  · rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_I]; norm_num
  · rw [Complex.I_im]; norm_num
  · simp

/-! ## `lem:edge-zeros`

The proof takes two parameters `p_1, p_2` on the band side of the endpoint at which the phase
`nθ - δ(θ)` of `eq:edge-sine` equals `π/2` and `3π/2`.  There the divided sine has modulus
`≍ n` and opposite signs, while the additive remainder is `O(q^n)` relative to the same
prefactor; the principal term therefore fixes the sign at each point, and `P_{n,k}` vanishes
in between.  Both `p_i` lie within `O(n^{-2})` of the endpoint by `eq:edge-morse`. -/

/-- A remainder smaller in modulus than a positive principal term leaves the sum positive. -/
theorem add_pos_of_abs_lt {s r : ℝ} (h : |r| < |s|) (hs : 0 < s) : 0 < s + r := by
  rw [abs_of_pos hs] at h
  linarith [(abs_lt.mp h).1]

/-- **The domination step of `lem:edge-zeros`.**  At two points where the principal term has
opposite signs and dominates the additive remainder in modulus, the sum has opposite signs. -/
theorem mul_neg_of_dominant {s₁ s₂ r₁ r₂ : ℝ} (h₁ : |r₁| < |s₁|) (h₂ : |r₂| < |s₂|)
    (hs : s₁ * s₂ < 0) : (s₁ + r₁) * (s₂ + r₂) < 0 := by
  rcases mul_neg_iff.mp hs with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · have hs₂ : s₂ + r₂ < 0 := by
      have : 0 < -s₂ + -r₂ := add_pos_of_abs_lt (by rwa [abs_neg, abs_neg]) (by linarith)
      linarith
    exact mul_neg_of_pos_of_neg (add_pos_of_abs_lt h₁ hp) hs₂
  · have hs₁ : s₁ + r₁ < 0 := by
      have : 0 < -s₁ + -r₁ := add_pos_of_abs_lt (by rwa [abs_neg, abs_neg]) (by linarith)
      linarith
    exact mul_neg_of_neg_of_pos hs₁ (add_pos_of_abs_lt h₂ hp)

/-- **`lem:edge-zeros`, the intermediate value step.**  A sign change between two parameters
both within `bound` of the endpoint produces a zero within `bound` of the endpoint. -/
theorem exists_zero_near_of_sign_change {D : ℝ → ℝ} {p₁ p₂ pstar bound : ℝ}
    (h₁₂ : p₁ ≤ p₂) (hcont : ContinuousOn D (Icc p₁ p₂)) (hsign : D p₁ * D p₂ < 0)
    (hd₁ : |p₁ - pstar| ≤ bound) (hd₂ : |p₂ - pstar| ≤ bound) :
    ∃ p ∈ Icc p₁ p₂, D p = 0 ∧ |p - pstar| ≤ bound := by
  have hmem : (0 : ℝ) ∈ uIcc (D p₁) (D p₂) := by
    rw [mem_uIcc]
    rcases mul_neg_iff.mp hsign with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact Or.inr ⟨hn.le, hp.le⟩
    · exact Or.inl ⟨hn.le, hp.le⟩
  have huIcc : uIcc p₁ p₂ = Icc p₁ p₂ := uIcc_of_le h₁₂
  obtain ⟨p, hp, hp0⟩ := intermediate_value_uIcc (by rwa [huIcc]) hmem
  rw [huIcc] at hp
  refine ⟨p, hp, hp0, ?_⟩
  rw [abs_le] at hd₁ hd₂ ⊢
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- **`lem:edge-zeros`.**  For all large `n`, `P_{n,k}` has a zero at distance `C/n²` from the
endpoint `p_*`.

The three hypotheses are what `lem:edge-normal-form` supplies and this file does not prove:
the two phase points, their `O(n^{-2})` localization by `eq:edge-morse`, and the sign change
of the principal term of `eq:edge-sine` there together with the domination of the remainder,
already reduced by `mul_neg_of_dominant` to a sign change of `D_{n,k}` itself. -/
theorem eventually_exists_zero_near {D : ℕ → ℝ → ℝ} {p₁ p₂ : ℕ → ℝ} {pstar C : ℝ}
    (hle : ∀ᶠ n in atTop, p₁ n ≤ p₂ n)
    (hcont : ∀ᶠ n in atTop, ContinuousOn (D n) (Icc (p₁ n) (p₂ n)))
    (hsign : ∀ᶠ n in atTop, D n (p₁ n) * D n (p₂ n) < 0)
    (hnear : ∀ᶠ n in atTop, |p₁ n - pstar| ≤ C / (n : ℝ) ^ 2 ∧
      |p₂ n - pstar| ≤ C / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∃ p, p₁ n ≤ p ∧ D n p = 0 ∧ |p - pstar| ≤ C / (n : ℝ) ^ 2 := by
  filter_upwards [hle, hcont, hsign, hnear] with n h1 h2 h3 h4
  obtain ⟨p, hp, hp0, hpd⟩ := exists_zero_near_of_sign_change h1 h2 h3 h4.1 h4.2
  exact ⟨p, hp.1, hp0, hpd⟩

/-! ## `thm:compact-band`

The extreme zeros are monotone by strict interlacing, are pushed out to the endpoint by
`lem:edge-zeros`, and are held inside it by the one-cluster expansion of `thm:cluster` on
`[p_{k,+}+ε,1]`.  A strictly increasing sequence with limit `p_{k,+}` stays strictly below
it, which is the confinement clause. -/

/-- `C/n² → 0`: the rate at which `lem:edge-zeros` places a zero near the endpoint. -/
theorem tendsto_const_div_sq_nat (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) |C|)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hnpos]
  gcongr
  nlinarith

/-- The lower squeeze of `thm:compact-band`: a zero within `b n` of the endpoint, dominated by
the extreme zero, pushes the extreme zero to the endpoint when `b n → 0`. -/
theorem eventually_sub_le_of_zero_near {ρ b : ℕ → ℝ} {L : ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ y, y ≤ ρ n ∧ |y - L| ≤ b n) :
    ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ ρ n := by
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, b n < ε := by
    have := hb.eventually (eventually_lt_nhds hε)
    simpa using this
  filter_upwards [h, hsmall] with n ⟨y, hy, hyd⟩ hbn
  have := (abs_le.mp hyd).1
  linarith

/-- **`thm:compact-band`, the upper extreme zero.**  A strictly increasing sequence squeezed
onto `L` converges to `L` and stays strictly below it.

`hlow` is `lem:edge-zeros` through `eventually_sub_le_of_zero_near`; `hup` is the zero-free
interval `[p_{k,+}+ε,1]`, on which `thm:cluster` gives a nonvanishing one-cluster expansion;
`hmono` is strict interlacing. -/
theorem edge_limit_of_strictMono {ρ : ℕ → ℝ} {L : ℝ} (hmono : StrictMono ρ)
    (hlow : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ ρ n)
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, ρ n ≤ L + ε) :
    Tendsto ρ atTop (𝓝 L) ∧ ∀ n, ρ n < L := by
  have htend : Tendsto ρ atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := hlow (ε / 2) (by linarith)
    have h2 := hup (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
    exact ⟨N, fun n hn => by
      obtain ⟨ha, hb⟩ := hN n hn
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith⟩
  refine ⟨htend, fun n => ?_⟩
  exact lt_of_lt_of_le (hmono (Nat.lt_succ_self n))
    (hmono.monotone.ge_of_tendsto htend (n + 1))

/-- **`thm:compact-band`, the lower extreme zero.**  The mirror of
`edge_limit_of_strictMono`, which exterior duality supplies at `p_{k,-}`. -/
theorem edge_limit_of_strictAnti {ρ : ℕ → ℝ} {L : ℝ} (hanti : StrictAnti ρ)
    (hlow : ∀ ε > 0, ∀ᶠ n in atTop, L - ε ≤ ρ n)
    (hup : ∀ ε > 0, ∀ᶠ n in atTop, ρ n ≤ L + ε) :
    Tendsto ρ atTop (𝓝 L) ∧ ∀ n, L < ρ n := by
  obtain ⟨htend, hlt⟩ := edge_limit_of_strictMono (ρ := fun n => -ρ n) (L := -L)
    (fun m n h => neg_lt_neg (hanti h))
    (fun ε hε => by filter_upwards [hup ε hε] with n hn; linarith)
    (fun ε hε => by filter_upwards [hlow ε hε] with n hn; linarith)
  refine ⟨?_, fun n => by linarith [hlt n]⟩
  simpa using htend.neg

namespace BandData

/-- **`thm:compact-band`, the confinement clause.**  Interlacing places every zero between the
two extreme ones, and the extreme ones are strictly inside the band, so every finite zero of
`P_{n,k}` lies strictly in `(p_{k,-},p_{k,+})`. -/
theorem zeros_mem_Ioo {B : BandData} {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {ρbot ρtop : ℕ → ℝ}
    (hbot : ∀ n, B.pm < ρbot n) (htop : ∀ n, ρtop n < B.pp)
    (hlo : ∀ n j, ρbot n ≤ ρ n j) (hhi : ∀ n j, ρ n j ≤ ρtop n) :
    ∀ n j, ρ n j ∈ Ioo B.pm B.pp := fun n j =>
  ⟨lt_of_lt_of_le (hbot n) (hlo n j), lt_of_le_of_lt (hhi n j) (htop n)⟩

/-- **`eq:band-support`, the containment, from the finite side.**  If every zero of every
`P_{n,k}` lies in the closed band, the weak limit is supported there.

This is the route the confinement clause opens: it needs no Rouché argument at `z = 0` and
`z = 1`, because the finite zeros already avoid both endpoints.  `hμ` names the empirical
measures of `thm:riesz`, and `hlim` is the weak convergence `eq:weak-exterior`. -/
theorem support_subset_of_zeros {B : BandData} {ι : Type*} {L : Filter ι} [L.NeBot]
    {m : ι → ℕ} {ρ : ∀ i, Fin (m i) → ℝ} {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hm : ∀ i, m i ≠ 0)
    (hμ : ∀ i, (μs i : Measure ℝ) = empirical (ρ i))
    (hρ : ∀ i j, ρ i j ∈ Icc B.pm B.pp) (hlim : Tendsto μs L (𝓝 μ)) :
    (μ : Measure ℝ).support ⊆ Icc B.pm B.pp := by
  refine support_subset_of_tendsto hlim isClosed_Icc fun i => ?_
  rw [hμ i]
  haveI : IsProbabilityMeasure (empirical (ρ i)) := isProbabilityMeasure_empirical (hm i) _
  have hcompl : empirical (ρ i) (Icc B.pm B.pp)ᶜ = 0 :=
    empirical_compl_eq_zero measurableSet_Icc fun j => hρ i j
  have hsub := measure_compl (μ := empirical (ρ i)) (s := Icc B.pm B.pp) measurableSet_Icc
    (measure_ne_top _ _)
  rw [hcompl, measure_univ] at hsub
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hsub.symm)

/-- **`eq:band-support`, the containment, from `thm:riesz`.**  The paper's route: the
containment `eq:support-switching` puts the support in `Σ_k ∪ {0,1}`, `eq:sigma-band`
identifies the inner part with the band, and the two Rouché arguments at `z → 0` and `z → 1`
— `H_z → C` and `H_1 = A`, which need `b ≥ k` and `a ≥ k` and so are automatic on the generic
bi-infinite stratum — remove the endpoints. -/
theorem support_subset_of_riesz {B : BandData} {μ : Measure ℝ}
    (hsupp : μ.support ⊆ B.switchingSet ∪ {0, 1})
    (hzero : (0 : ℝ) ∉ μ.support) (hone : (1 : ℝ) ∉ μ.support) :
    μ.support ⊆ Icc B.pm B.pp := by
  intro x hx
  have hxS : x ∈ B.switchingSet := by
    rcases hsupp hx with h | h
    · exact h
    · simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact absurd hx hzero
      · exact absurd hx hone
  have hx01 : x ∈ Icc (0 : ℝ) 1 := B.switchingSet_subset hxS
  have hne0 : x ≠ 0 := by rintro rfl; exact hzero hx
  have hne1 : x ≠ 1 := by rintro rfl; exact hone hx
  rw [← sigma_band]
  exact ⟨hxS, hx01.1.lt_of_ne (Ne.symm hne0), hx01.2.lt_of_ne hne1⟩

/-- **`eq:band-support`.**  `supp μ_{f,k} = [p_{k,-},p_{k,+}]`.

The reverse inclusion `hband` is the mass computation of the paper's proof: the pair is
active at every point of the band by `thm:principal-pair`, `cor:phase-density` gives
`μ' = -ϑ_k'/π` there, and integrating a positive density between the endpoint values `0` and
`π` of `ϑ_k` accounts for the whole mass.  That step needs `cor:phase-density` and is not
formalized. -/
theorem support_eq_of_zeros {B : BandData} {ι : Type*} {L : Filter ι} [L.NeBot]
    {m : ι → ℕ} {ρ : ∀ i, Fin (m i) → ℝ} {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hm : ∀ i, m i ≠ 0)
    (hμ : ∀ i, (μs i : Measure ℝ) = empirical (ρ i))
    (hρ : ∀ i j, ρ i j ∈ Icc B.pm B.pp) (hlim : Tendsto μs L (𝓝 μ))
    (hband : Icc B.pm B.pp ⊆ (μ : Measure ℝ).support) :
    (μ : Measure ℝ).support = Icc B.pm B.pp :=
  Subset.antisymm (support_subset_of_zeros hm hμ hρ hlim) hband

end BandData

end EdreiClass
