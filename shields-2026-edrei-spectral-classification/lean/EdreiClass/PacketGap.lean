/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Switching

/-!
# `eq:packet-gaps`: the rank-`k` pair is insulated from its neighbors

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands and
two sinc edges» (`thm:principal-pair`, `eq:packet-gaps`, `prop:two-cluster`) and §7's
`eq:Sigma-k`.

`Switching.HasEquimodularPair` is `eq:Sigma-k` with **no reference to a rank**, and
`Band.BandData` carries one opaque switching set, so `eq:packet-gaps` — the clause of
`thm:principal-pair` that the active pair never exchanges a member with `t_{k-1}` or with
`t_{k+2}` — had no counterpart.  This file supplies one.

## The design choice

A *rank-indexed refinement of `HasEquimodularPair`* would need an enumeration of the level-root
set by modulus, which is the packet-**selection** object the modulus-minimal packet is blocked
on and which the finite-parameter model of `eq:fAC` cannot carry.  It is not needed:
`eq:packet-gaps` says nothing about roots that a monotone family of *moduli* does not already
say, and the tree produces such a family from any finite root family already
(`Switching.orderStat`, `1`-Lipschitz and continuous).  So `switchingSetAt` reads `Σ_j` off a
family `m : ℕ → ℂ → ℝ`, and the rank-free predicate is reached by a **bridge theorem**
(`hasEquimodularPair_of_mem_switchingSetAt`) rather than by refining the predicate.  Nothing in
`Band` changes.

The family is indexed by `ℕ` and carries no existence claim: a symbol with finitely many level
roots is described by an eventually constant family, for which the gaps below simply fail.

## What is proved

* `switchingSetAt` and the two bridges.  `hasEquimodularPair_of_mem_switchingSetAt`: a
  parameter of `Σ_j` carries two distinct level roots of equal modulus, which is
  `HasEquimodularPair`.  `switchingSetAt_subset_real`: hence every `Σ_j` lies on the real axis,
  which is the paper's "`Σ_{k±1}` are contained in `ℝ` by `lem:real-switching`".
* `lt_of_notMem_switchingSetAt` and `packet_gaps` — **`eq:packet-gaps`.**  The ordered moduli
  are nondecreasing and `Σ_j` is where two consecutive ones agree, so off `Σ_j` the inequality
  is strict.  For odd `k` the two neighboring ranks are even and `lem:switching-parity` empties
  their loci on `(0,1)` (`EdreiClass.sigma_inter_Ioo_eq_empty_of_even`).
* `rank_mem_pair` — **the no-exchange clause.**  With both gaps strict, every rank whose modulus
  lies in the pair's modulus window is one of the pair's two ranks.
* `exists_nhd_packet_gap_ratio` — **the form `prop:two-cluster` consumes.**  On an open `V ⊇ K`
  the two ratios are bounded by one `q < 1`.  The paper reaches `V` through `Σ_{k±1} ⊆ ℝ`,
  closedness and a positive-distance argument; continuity of the ordered moduli gives it
  directly, and off the real axis as well.
* `prod_erase_mul_eq`, `prod_erase_le_mul_prod_erase`, `prod_erase_lt_of_gap` — **two competing
  subsets, and no more.**  `prop:two-cluster` expands over the `k`-subsets of a `k+1`-root
  packet, each omitting one member; omitting a member of larger modulus gives a smaller
  product, so the two smallest products omit the pair's ranks, and the lower gap separates
  every other subset by a definite factor.  This is what makes the exterior potential a maximum
  of exactly **two** harmonic sheets near the interface, the local model of
  `EdreiClass.InterfaceCharge`.

Ranks are `0`-based throughout: the active pair occupies `k+1` and `k+2`, its lower neighbor
is `k` and its upper neighbor is `k+3`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace PacketGap

/-! ## The rank-indexed switching locus -/

/-- **`eq:Sigma-k` at a rank.**  `Switching.HasEquimodularPair` is `eq:Sigma-k` with no
reference to a rank; `Σ_j` is the rank-`j` refinement, read off the ordered moduli
`m 0 z ≤ m 1 z ≤ ⋯` of the level roots as the parameters at which ranks `j` and `j+1` tie.

The moduli are a family `ℕ → ℂ → ℝ` rather than an enumeration of the level-root set, so the
definition carries no claim that a level root of every rank exists; a symbol with finitely
many level roots is described by a family that is eventually constant, for which the gaps
below simply fail. -/
def switchingSetAt (m : ℕ → ℂ → ℝ) (j : ℕ) : Set ℂ := {z : ℂ | m j z = m (j + 1) z}

theorem mem_switchingSetAt_iff {m : ℕ → ℂ → ℝ} {j : ℕ} {z : ℂ} :
    z ∈ switchingSetAt m j ↔ m j z = m (j + 1) z := Iff.rfl

namespace SwitchingData

variable {S : EdreiClass.SwitchingData}

/-- **The rank-indexed locus refines the rank-free predicate.**  At a parameter of `Σ_j` the
branches of ranks `j` and `j+1` are two distinct level roots of equal modulus, which is
`HasEquimodularPair`.  Distinctness is a hypothesis rather than a consequence: two ranks may
be occupied by one root of multiplicity two, which is `HasMultipleRoot` instead. -/
theorem hasEquimodularPair_of_mem_switchingSetAt {m : ℕ → ℂ → ℝ} {t : ℕ → ℂ → ℂ}
    (hmem : ∀ j z, t j z ∈ S.levelRoots z) (hnorm : ∀ j z, m j z = ‖t j z‖)
    {j : ℕ} {z : ℂ} (hne : t j z ≠ t (j + 1) z) (hz : z ∈ switchingSetAt m j) :
    S.HasEquimodularPair z := by
  refine ⟨t j z, hmem j z, t (j + 1) z, hmem (j + 1) z, hne, ?_⟩
  rw [← hnorm j z, ← hnorm (j + 1) z]
  exact hz

/-- **`lem:real-switching` at a rank.**  Every `Σ_j` lies on the real axis: off it the
modulus separates the level roots, by `SwitchingData.norm_ne_norm_of_im_ne_zero`. -/
theorem switchingSetAt_subset_real {m : ℕ → ℂ → ℝ} {t : ℕ → ℂ → ℂ}
    (hmem : ∀ j z, t j z ∈ S.levelRoots z) (hnorm : ∀ j z, m j z = ‖t j z‖)
    {j : ℕ} (hne : ∀ z, t j z ≠ t (j + 1) z) :
    switchingSetAt m j ⊆ {z : ℂ | z.im = 0} := by
  intro z hz
  by_contra him
  exact EdreiClass.SwitchingData.not_hasEquimodularPair (S := S) him
    (hasEquimodularPair_of_mem_switchingSetAt hmem hnorm (hne z) hz)

end SwitchingData

/-! ## `eq:packet-gaps` -/

/-- **`eq:packet-gaps`, one gap.**  The ordered moduli are nondecreasing by construction, and
`Σ_j` is exactly where two consecutive ones agree, so off `Σ_j` the inequality is strict. -/
theorem lt_of_notMem_switchingSetAt {m : ℕ → ℂ → ℝ} {j : ℕ} {z : ℂ}
    (hmono : Monotone fun i => m i z) (hz : z ∉ switchingSetAt m j) :
    m j z < m (j + 1) z :=
  lt_of_le_of_ne (hmono (Nat.le_succ j)) hz

/-- **`eq:packet-gaps`.**  For odd `k` the two neighboring ranks are even, so
`lem:switching-parity` empties `Σ_{k-1}` and `Σ_{k+1}` on `(0,1)` and both gaps are strict
there.  Ranks are `0`-based here: the active pair occupies `k+1` and `k+2`, its lower
neighbor is `k` and its upper neighbor is `k+3`. -/
theorem packet_gaps {m : ℕ → ℂ → ℝ} {k : ℕ} {z : ℂ} (hmono : Monotone fun i => m i z)
    (hlow : z ∉ switchingSetAt m k) (hhigh : z ∉ switchingSetAt m (k + 2)) :
    m k z < m (k + 1) z ∧ m (k + 2) z < m (k + 3) z :=
  ⟨lt_of_notMem_switchingSetAt hmono hlow, lt_of_notMem_switchingSetAt hmono hhigh⟩

/-- **The no-exchange clause of `eq:packet-gaps`.**  With both gaps strict, every rank whose
modulus lies in the pair's modulus window is one of the two ranks of the pair: the pair never
exchanges a member with the rank below or the rank above.  This is the statement the paper
uses in place of an appeal to `lem:circular-rigidity`, and it holds at every parameter of the
interval rather than pointwise off a bad set. -/
theorem rank_mem_pair {m : ℕ → ℂ → ℝ} {k : ℕ} {z : ℂ} (hmono : Monotone fun i => m i z)
    (hlow : m k z < m (k + 1) z) (hhigh : m (k + 2) z < m (k + 3) z) {j : ℕ}
    (hj : m j z ∈ Icc (m (k + 1) z) (m (k + 2) z)) :
    j = k + 1 ∨ j = k + 2 := by
  rcases lt_trichotomy j (k + 1) with h | h | h
  · exact absurd hj.1 (not_le.mpr (lt_of_le_of_lt (hmono (by omega : j ≤ k)) hlow))
  · exact Or.inl h
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · exact Or.inr h'.symm
    · exact absurd hj.2 (not_le.mpr (lt_of_lt_of_le hhigh (hmono (by omega : k + 3 ≤ j))))

/-- The moduli `0,1,1,2,2,…`, a smallest instance of a family with the pair of ranks `1,2`
insulated.  It witnesses that `packet_gaps` and `rank_mem_pair` are not vacuous, and that the
conclusion of `rank_mem_pair` is sharp: both ranks of the pair do occur in the window. -/
private noncomputable def sampleModuli : ℕ → ℂ → ℝ := fun i _ => (((i + 1) / 2 : ℕ) : ℝ)

private theorem monotone_sampleModuli (z : ℂ) : Monotone fun i => sampleModuli i z :=
  fun _ _ h => Nat.cast_le.mpr (Nat.div_le_div_right (by omega))

example (z : ℂ) {j : ℕ} (hj : sampleModuli j z ∈ Icc (sampleModuli 1 z) (sampleModuli 2 z)) :
    j = 1 ∨ j = 2 :=
  rank_mem_pair (k := 0) (monotone_sampleModuli z) (by norm_num [sampleModuli])
    (by norm_num [sampleModuli]) hj

/-! ## The gaps, uniformly on a neighborhood of a compact set

`prop:two-cluster` does not consume `eq:packet-gaps` pointwise but as a *ratio bounded away
from `1`* on an open `V ⊇ K`.  The paper reaches that `V` through `Σ_{k±1} ⊆ ℝ` and a
positive-distance argument; continuity of the ordered moduli (`lem:no-escape`, whose sorting
half is `Switching.continuous_orderStat`) gives it directly, and off the real axis as well. -/

/-- A continuous ratio strictly below `1` on a compact set is bounded by some `q < 1` on an
open neighborhood of it. -/
theorem exists_nhd_ratio_le {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (hvpos : ∀ z, 0 < v z)
    (hlt : ∀ z ∈ K, u z < v z) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∃ q : ℝ, q < 1 ∧ ∀ z ∈ V, u z / v z ≤ q := by
  have hratio : Continuous fun z => u z / v z := hu.div hv fun z => (hvpos z).ne'
  obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMaxOn hne hratio.continuousOn
  have hq₀ : u z₀ / v z₀ < 1 := (div_lt_one (hvpos z₀)).mpr (hlt z₀ hz₀K)
  refine ⟨{z | u z / v z < (u z₀ / v z₀ + 1) / 2}, hratio.isOpen_preimage _ isOpen_Iio,
    fun z hz => ?_, (u z₀ / v z₀ + 1) / 2, by linarith, fun z hz => le_of_lt hz⟩
  have hmax : u z / v z ≤ u z₀ / v z₀ := hz₀ hz
  simp only [Set.mem_ofPred_eq]
  linarith

/-- **`eq:packet-gaps` in the form `prop:two-cluster` consumes it.**  On an open `V ⊇ K` the
two ratios `|t_{k-1}/t_k|` and `|t_{k+1}/t_{k+2}|` are bounded by one `q < 1`, so the only
modulus coincidence across the boundaries of the selected packet is the pair's own. -/
theorem exists_nhd_packet_gap_ratio {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {m : ℕ → ℂ → ℝ} {k : ℕ} (hcont : ∀ j, Continuous (m j)) (hpos : ∀ j z, 0 < m j z)
    (hgap : ∀ z ∈ K, m k z < m (k + 1) z ∧ m (k + 2) z < m (k + 3) z) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∃ q : ℝ, q < 1 ∧
      ∀ z ∈ V, m k z / m (k + 1) z ≤ q ∧ m (k + 2) z / m (k + 3) z ≤ q := by
  obtain ⟨V₁, hV₁o, hKV₁, q₁, hq₁, hb₁⟩ :=
    exists_nhd_ratio_le hK hne (hcont k) (hcont (k + 1)) (fun z => hpos (k + 1) z)
      fun z hz => (hgap z hz).1
  obtain ⟨V₂, hV₂o, hKV₂, q₂, hq₂, hb₂⟩ :=
    exists_nhd_ratio_le hK hne (hcont (k + 2)) (hcont (k + 3)) (fun z => hpos (k + 3) z)
      fun z hz => (hgap z hz).2
  refine ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, subset_inter hKV₁ hKV₂, max q₁ q₂, max_lt hq₁ hq₂,
    fun z hz => ⟨(hb₁ z hz.1).trans (le_max_left _ _), (hb₂ z hz.2).trans (le_max_right _ _)⟩⟩

/-! ## Two competing subsets, and no more

`prop:two-cluster` expands `𝒟_{n,k}` over the `k`-subsets of a packet of `k+1` roots, each
subset omitting one member, and needs the two smallest product moduli to be those omitting the
pair's two ranks — with every other subset separated from them by a factor bounded away from
`1`.  That separation *is* the lower gap of `eq:packet-gaps`, and the whole statement is a
ratio identity: omitting a member of larger modulus gives a smaller product.

This is also what makes the exterior potential a maximum of exactly **two** harmonic sheets
near the interface, which is the local model `EdreiClass.InterfaceCharge` runs on. -/

/-- Omitting `a` from the packet rather than `b` rescales the product by `m b / m a`, written
without division. -/
theorem prod_erase_mul_eq {P : Finset ℕ} {m : ℕ → ℝ} {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) :
    (∏ j ∈ P.erase a, m j) * m a = (∏ j ∈ P.erase b, m j) * m b := by
  rw [Finset.prod_erase_mul _ _ ha, Finset.prod_erase_mul _ _ hb]

/-- A packet member whose modulus exceeds another's by the factor `q⁻¹` makes the subset
omitting it smaller by the factor `q`. -/
theorem prod_erase_le_mul_prod_erase {P : Finset ℕ} {m : ℕ → ℝ} {a b : ℕ} {q : ℝ}
    (hpos : ∀ j, 0 < m j) (ha : a ∈ P) (hb : b ∈ P) (hq : m b ≤ q * m a) :
    ∏ j ∈ P.erase a, m j ≤ q * ∏ j ∈ P.erase b, m j := by
  have hprodb : 0 < ∏ j ∈ P.erase b, m j := Finset.prod_pos fun j _ => hpos j
  have hkey := prod_erase_mul_eq (m := m) ha hb
  have hle : (∏ j ∈ P.erase a, m j) * m a ≤ (q * ∏ j ∈ P.erase b, m j) * m a := by
    rw [hkey]
    calc (∏ j ∈ P.erase b, m j) * m b ≤ (∏ j ∈ P.erase b, m j) * (q * m a) :=
          mul_le_mul_of_nonneg_left hq hprodb.le
      _ = (q * ∏ j ∈ P.erase b, m j) * m a := by ring
  exact le_of_mul_le_mul_right hle (hpos a)

/-- **The two-sheet statement.**  The packet is a finite set of ranks containing the pair
`s, s+1` and its lower neighbor `i`; by the lower gap of `eq:packet-gaps` the subset omitting
`i` — which is any subset other than the pair's two — has product modulus exceeding the larger
of the pair's two by the factor `m s / m i > 1`.  Only two subsets therefore compete. -/
theorem prod_erase_lt_of_gap {P : Finset ℕ} {m : ℕ → ℝ} {s i : ℕ}
    (hpos : ∀ j, 0 < m j) (hs : s ∈ P) (hi : i ∈ P) (hgap : m i < m s) :
    ∏ j ∈ P.erase s, m j ≤ (m i / m s) * ∏ j ∈ P.erase i, m j ∧ m i / m s < 1 := by
  refine ⟨prod_erase_le_mul_prod_erase hpos hs hi ?_, (div_lt_one (hpos s)).mpr hgap⟩
  rw [div_mul_cancel₀ _ (hpos s).ne']

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.PacketGap.SwitchingData.hasEquimodularPair_of_mem_switchingSetAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.hasEquimodularPair_of_mem_switchingSetAt

/-- info: 'EdreiClass.PacketGap.SwitchingData.switchingSetAt_subset_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.switchingSetAt_subset_real

/-- info: 'EdreiClass.PacketGap.packet_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packet_gaps

/-- info: 'EdreiClass.PacketGap.rank_mem_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_mem_pair

/-- info: 'EdreiClass.PacketGap.exists_nhd_packet_gap_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_nhd_packet_gap_ratio

/-- info: 'EdreiClass.PacketGap.prod_erase_lt_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_erase_lt_of_gap

end PacketGap

end EdreiClass
