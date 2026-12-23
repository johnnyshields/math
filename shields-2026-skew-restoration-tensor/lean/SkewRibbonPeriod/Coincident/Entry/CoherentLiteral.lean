-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CoherentLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CoherentLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CoherentLiteral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.ShiftedGraph

/-!
# The graph sums at the coherent specialization

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The contact calculation of `thm:contact-rigidity`,
with coherent `h_0 = ν`, gives endpoint products `P_z > 0` ... Thus each of the three complete graph
sums has one sign at its own first coherent coefficient.  Every edge is literal."

The residue congruences live on the label sets of the blocks themselves, with one generator `h'`
that agrees with the residue generator off the contact `u`, and on the blocks normalized with
`h_0 = 1`.  `shifted_graph_literal` reads them on the union label sets of each edge and on the
generator `hSeries hr` with `h_0 = ν`.  Three bridges:

* the pairings and the balanced current do not see the labels outside the supports of the
  coframes (`pairing_superset`, `balanced_superset`);
* contact data and both currents are homogeneous of degree one in the generator, so a nonzero
  multiple `c · hSeries hr` (the generator `h_d = hr_d / ν` with `h_0 = 1`, at `c = ν⁻¹`) carries
  the same contact data and the same vanishing graph sums (`ContactData.of_smul`,
  `pairing_smul`, `balanced_smul`);
* contact data at the contacts `(u, 0)` on rows `≤ u` and columns `≥ 0` do not see the generator
  at `u` (`ContactData.update`), which is where `h'` differs from the residue generator.

`graph_literal_scaled` is `shifted_graph_literal` on the own label sets of each edge and on the
generator `c · hSeries hr`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

section Generic

variable {G : Type*} [Field G]

/-- The pairing on a superset of labels, for coframes supported on the labels. -/
theorem pairing_superset {h : ℤ → G} {rows cols rows' cols' : Finset ℤ} (hr : rows ⊆ rows')
    (hc : cols ⊆ cols') {L R : ℤ → G} (hL : ∀ i, i ∉ rows → L i = 0)
    (hR : ∀ j, j ∉ cols → R j = 0) :
    pairing h rows' cols' L R = pairing h rows cols L R := by
  unfold pairing
  rw [← sum_subset hr fun i _ hi => sum_eq_zero fun j _ => by rw [hL i hi, zero_mul, zero_mul]]
  refine sum_congr rfl fun i _ => ?_
  exact (sum_subset hc fun j _ hj => by rw [hR j hj, mul_zero]).symm

theorem balanced_superset {h : ℤ → G} {rows cols rows' cols' : Finset ℤ} (hr : rows ⊆ rows')
    (hc : cols ⊆ cols') {r t : ℤ} {L R : ℤ → G} (hL : ∀ i, i ∉ rows → L i = 0)
    (hR : ∀ j, j ∉ cols → R j = 0) :
    balanced h rows' cols' r t L R = balanced h rows cols r t L R := by
  unfold balanced
  rw [← sum_subset hr fun i _ hi => sum_eq_zero fun j _ => by rw [hL i hi, zero_mul, zero_mul]]
  refine sum_congr rfl fun i _ => ?_
  exact (sum_subset hc fun j _ hj => by rw [hR j hj, mul_zero]).symm

theorem pairing_smul (c : G) (h : ℤ → G) (rows cols : Finset ℤ) (L R : ℤ → G) :
    pairing (fun d => c * h d) rows cols L R = c * pairing h rows cols L R := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem balanced_smul (c : G) (h : ℤ → G) (rows cols : Finset ℤ) (r t : ℤ) (L R : ℤ → G) :
    balanced (fun d => c * h d) rows cols r t L R = c * balanced h rows cols r t L R := by
  unfold balanced
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- **Contact data are homogeneous in the generator.** -/
theorem Contacts.ContactData.of_smul {c : G} (hc : c ≠ 0) {h : ℤ → G}
    {rowsE rowsF colsE colsF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → G}
    (d : ContactData (fun x => c * h x) rowsE rowsF colsE colsF r t RE LE RF LF) :
    ContactData h rowsE rowsF colsE colsF r t RE LE RF LF := by
  have hR : ∀ cols R i, rightImage (fun x => c * h x) cols R i = c * rightImage h cols R i :=
    fun cols R i => by
      unfold rightImage; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hL : ∀ rows L j, leftImage (fun x => c * h x) rows L j = c * leftImage h rows L j :=
    fun rows L j => by
      unfold leftImage; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  exact
    { r_mem_E := d.r_mem_E, r_mem_F := d.r_mem_F, t_mem_E := d.t_mem_E, t_mem_F := d.t_mem_F
      RE_supp := d.RE_supp, RF_supp := d.RF_supp, LE_supp := d.LE_supp, LF_supp := d.LF_supp
      RE_row := fun i hi hir =>
        (mul_eq_zero.mp (by rw [← hR]; exact d.RE_row i hi hir)).resolve_left hc
      RF_row := fun i hi hir =>
        (mul_eq_zero.mp (by rw [← hR]; exact d.RF_row i hi hir)).resolve_left hc
      LE_col := fun j hj hjt =>
        (mul_eq_zero.mp (by rw [← hL]; exact d.LE_col j hj hjt)).resolve_left hc
      LF_col := fun j hj hjt =>
        (mul_eq_zero.mp (by rw [← hL]; exact d.LF_col j hj hjt)).resolve_left hc
      RE_t := d.RE_t, RF_t := d.RF_t, LE_r := d.LE_r, LF_r := d.LF_r }

/-- **Contact data at `(u, 0)` do not see the generator at `u`.** -/
theorem Contacts.ContactData.update {h h' : ℤ → G} {u : ℤ} (hh : ∀ d, d ≠ u → h' d = h d)
    {rowsE rowsF colsE colsF : Finset ℤ} {RE LE RF LF : ℤ → G}
    (hrE : ∀ i ∈ rowsE, i ≤ u) (hrF : ∀ i ∈ rowsF, i ≤ u)
    (hcE : ∀ j ∈ colsE, 0 ≤ j) (hcF : ∀ j ∈ colsF, 0 ≤ j)
    (d : ContactData h rowsE rowsF colsE colsF u 0 RE LE RF LF) :
    ContactData h' rowsE rowsF colsE colsF u 0 RE LE RF LF := by
  have hR : ∀ cols R i, (∀ j ∈ cols, 0 ≤ j) → i ≠ u → i ≤ u →
      rightImage h' cols R i = rightImage h cols R i := fun cols R i hc hiu hi => by
    unfold rightImage
    exact sum_congr rfl fun j hj => by rw [hh _ (by have := hc j hj; omega)]
  have hL : ∀ rows L j, (∀ i ∈ rows, i ≤ u) → j ≠ 0 → 0 ≤ j →
      leftImage h' rows L j = leftImage h rows L j := fun rows L j hr hj0 hj => by
    unfold leftImage
    exact sum_congr rfl fun i hi => by rw [hh _ (by have := hr i hi; omega)]
  exact
    { r_mem_E := d.r_mem_E, r_mem_F := d.r_mem_F, t_mem_E := d.t_mem_E, t_mem_F := d.t_mem_F
      RE_supp := d.RE_supp, RF_supp := d.RF_supp, LE_supp := d.LE_supp, LF_supp := d.LF_supp
      RE_row := fun i hi hir => by rw [hR _ _ _ hcE hir (hrE i hi)]; exact d.RE_row i hi hir
      RF_row := fun i hi hir => by rw [hR _ _ _ hcF hir (hrF i hi)]; exact d.RF_row i hi hir
      LE_col := fun j hj hjt => by rw [hL _ _ _ hrE hjt (hcE j hj)]; exact d.LE_col j hj hjt
      LF_col := fun j hj hjt => by rw [hL _ _ _ hrF hjt (hcF j hj)]; exact d.LF_col j hj hjt
      RE_t := d.RE_t, RF_t := d.RF_t, LE_r := d.LE_r, LF_r := d.LF_r }

end Generic

/-- **The three graph sums on own label sets and a scaled coherent generator.**  Over a common
zero-free core `(X, Y)` with contacts `(u, 0)`, let a finite family of edges have restored sets
`Z_E`, `Z_F` differing only inside `(0, u)`.  There is one generator specialization `hr` such that,
for every nonzero `c` and every contact data on the generator `c · hSeries hr`, a vanishing
positive-clock graph sum (`θ ≥ 0`), negative-clock graph sum (`θ = -R - u`, `R ≥ u - 1`, equal
self kernels) or Hall graph sum (equal restored-set sizes), each read on the own label sets of the
edge, makes every edge literal. -/
theorem graph_literal_scaled {ι : Type*} [Fintype ι] {X Y : Finset ℤ} {m u : ℤ}
    {ZE ZF : ι → Finset ℤ} (S : ∀ k, StandingF X Y (ZE k) (ZF k) m u 0)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 0 < z ∧ z < u) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ (c : HahnSeries ℤ ℝ), c ≠ 0 → ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (fun d => c * hSeries hr d) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k)
          u 0 (RE k) (LE k) (RF k) (LF k)) →
        ((∃ θ : ℤ, 0 ≤ θ ∧ ∑ k, (balanced (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) u 0
              (LF k) (RE k) +
            (θ : HahnSeries ℤ ℝ) * (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k)
              (LF k) (RE k) -
              pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) = 0) ∨
          (∃ R : ℤ, u - 1 ≤ R ∧
            (∀ k, pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k) =
              pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZF k) (LF k) (RF k)) ∧
            ∑ k, (balanced (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) +
              ((-R - u : ℤ) : HahnSeries ℤ ℝ) *
                (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
                  pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) = 0) ∨
          ((∀ k, (ZE k).card = (ZF k).card) ∧
            ∑ k, (pairing (fun d => c * hSeries hr d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
              pairing (fun d => c * hSeries hr d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k)) = 0)) →
        ∀ k, ZE k = ZF k := by
  obtain ⟨hr, hneg, H⟩ := shifted_graph_literal S hint
  refine ⟨hr, hneg, fun c hc RE LE RF LF hd hsum => ?_⟩
  have hd' := fun k => (hd k).of_smul hc
  refine H RE LE RF LF hd' ?_
  -- the union label sets and the generator `hSeries hr`
  set hs := hSeries hr
  have rE : ∀ k, X ∪ ZE k ⊆ RigidSetup.rows X (ZE k) (ZF k) := fun k => subset_union_left
  have rF : ∀ k, X ∪ ZF k ⊆ RigidSetup.rows X (ZE k) (ZF k) := fun k => subset_union_right
  have cE : ∀ k, Y ∪ ZE k ⊆ RigidSetup.cols Y (ZE k) (ZF k) := fun k => subset_union_left
  have cF : ∀ k, Y ∪ ZF k ⊆ RigidSetup.cols Y (ZE k) (ZF k) := fun k => subset_union_right
  have pFE : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LF k) (RE k) = pairing hs (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) := fun k =>
    pairing_superset (rF k) (cE k) (hd' k).LF_supp (hd' k).RE_supp
  have pEE : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LE k) (RE k) = pairing hs (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k) := fun k =>
    pairing_superset (rE k) (cE k) (hd' k).LE_supp (hd' k).RE_supp
  have pFF : ∀ k, pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      (LF k) (RF k) = pairing hs (X ∪ ZF k) (Y ∪ ZF k) (LF k) (RF k) := fun k =>
    pairing_superset (rF k) (cF k) (hd' k).LF_supp (hd' k).RF_supp
  have bFE : ∀ k, balanced hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
      u 0 (LF k) (RE k) = balanced hs (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) := fun k =>
    balanced_superset (rF k) (cE k) (hd' k).LF_supp (hd' k).RE_supp
  have sc : ∀ θ : ℤ, ∑ k, (balanced (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) u 0 (LF k) (RE k) +
      (θ : HahnSeries ℤ ℝ) * (pairing (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
        pairing (fun d => c * hs d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k))) =
      c * ∑ k, shiftedCurrent hs (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) u 0 θ (LE k) (LF k) (RE k) := fun θ => by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold shiftedCurrent
    rw [pFE, pEE, bFE, balanced_smul, pairing_smul, pairing_smul]
    ring
  rcases hsum with ⟨θ, hθ, h0⟩ | ⟨R, hR, hf, h0⟩ | ⟨hcard, h0⟩
  · left
    refine ⟨θ, hθ, ?_⟩
    rw [sc] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  · right; left
    refine ⟨R, hR, fun k => ?_, ?_⟩
    · have := hf k
      rw [pairing_smul, pairing_smul] at this
      rw [pEE, pFF]
      exact mul_left_cancel₀ hc this
    · rw [sc] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc
  · right; right
    refine ⟨hcard, ?_⟩
    have e : ∑ k, (pairing (fun d => c * hs d) (X ∪ ZF k) (Y ∪ ZE k) (LF k) (RE k) -
        pairing (fun d => c * hs d) (X ∪ ZE k) (Y ∪ ZE k) (LE k) (RE k)) =
        c * ∑ k, (pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
            (LF k) (RE k) -
          pairing hs (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k))
            (LE k) (RE k)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pFE, pEE, pairing_smul, pairing_smul]
      ring
    rw [e] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc

end SkewRibbonPeriod
