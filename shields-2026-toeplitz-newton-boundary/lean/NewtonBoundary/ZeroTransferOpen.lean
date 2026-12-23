/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ZeroTransferCompact

/-!
# The zero count on a bounded open set: `cor:appNF-zero-transfer` in full

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
counting clause of `cor:appNF-zero-transfer`:

> For every Jordan domain `G ⋐ Ω₀` whose boundary contains no profile zero, the finite and
> limiting functions have the same number of zeros in `G`, counted with multiplicity, for all
> sufficiently large `n`.

This was recorded here as blocked on the Jordan curve theorem.  **It is not.**  The count is over
an open *set*, not along a curve: what "Jordan domain" contributes is that `G` is a bounded open
set whose topological boundary carries no zero of the limit, and nothing in the argument
integrates along `∂G` or needs it to be a curve.  The hypothesis is therefore taken as what it
does — `IsOpen G`, `IsCompact (closure G)`, and no zero of the limit on `closure G \ G` — and
the conclusion is the corollary's, with no Jordan curve theorem anywhere.

The proof: the limit's zeros in `closure G` are finitely many and all lie in `G`, so a single
radius `δ/3` — a third of the least of the separations between distinct zeros and of the radii
of balls around them inside `G` — gives pairwise disjoint closed discs inside `G`, one per zero.
`ZeroTransferCompact.card_rootsIn_eq_of_disjoint_cover` matches the counts disc by disc and
leaves the approximants zero-free on the rest of `closure G`, and both multisets of roots
partition over the discs: every root of an approximant lying in `G` has nowhere else to be.

`Shields.zero_transfer_disc` remains the special case `G = ball c R`.

Sorry-free.
-/

open Complex Metric Filter Polynomial

namespace NewtonBoundary

open scoped Classical in
/-- The roots of `P` lying in a set, with multiplicity. -/
noncomputable def rootsInSet (P : Polynomial ℂ) (S : Set ℂ) : Multiset ℂ :=
  P.roots.filter (· ∈ S)

open scoped Classical in
theorem mem_rootsInSet {P : Polynomial ℂ} {S : Set ℂ} {z : ℂ} :
    z ∈ rootsInSet P S ↔ z ∈ P.roots ∧ z ∈ S := by
  simp [rootsInSet, Multiset.mem_filter]

open scoped Classical in
theorem rootsInSet_congr {P : Polynomial ℂ} {S T : Set ℂ}
    (h : ∀ z ∈ P.roots, (z ∈ S ↔ z ∈ T)) : rootsInSet P S = rootsInSet P T :=
  Multiset.filter_congr fun z hz => by simpa using h z hz

open scoped Classical in
/-- A multiset filtered by membership in a pairwise-disjoint finite union of balls splits as the
sum of the pieces. -/
theorem filter_ball_sum (s : Multiset ℂ) (Z : Finset ℂ) (r : ℝ)
    (hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (ball z r) (ball z' r)) :
    s.filter (fun w => ∃ z ∈ Z, w ∈ ball z r)
      = ∑ z ∈ Z, s.filter (fun w => w ∈ ball z r) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a Z ha ih =>
      have hdisj' : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (ball z r) (ball z' r) :=
        fun z hz z' hz' hzz' =>
          hdisj z (Finset.mem_insert_of_mem hz) z' (Finset.mem_insert_of_mem hz') hzz'
      have hempty : s.filter (fun w => w ∈ ball a r ∧ ∃ z ∈ Z, w ∈ ball z r) = 0 := by
        rw [Multiset.filter_eq_nil]
        rintro w _ ⟨hwa, z, hz, hwz⟩
        exact Set.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self a Z) z (Finset.mem_insert_of_mem hz)
            (fun h => ha (h ▸ hz))) hwa hwz
      have hor : ∀ w : ℂ, (∃ z ∈ insert a Z, w ∈ ball z r)
          ↔ (w ∈ ball a r ∨ ∃ z ∈ Z, w ∈ ball z r) := by
        intro w
        constructor
        · rintro ⟨z, hz, hwz⟩
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Or.inl hwz
          · exact Or.inr ⟨z, hz', hwz⟩
        · rintro (h | ⟨z, hz, hwz⟩)
          · exact ⟨a, Finset.mem_insert_self a Z, h⟩
          · exact ⟨z, Finset.mem_insert_of_mem hz, hwz⟩
      have hfe : s.filter (fun w => ∃ z ∈ insert a Z, w ∈ ball z r)
          = s.filter (fun w => w ∈ ball a r ∨ ∃ z ∈ Z, w ∈ ball z r) :=
        Multiset.filter_congr fun w _ => hor w
      calc s.filter (fun w => ∃ z ∈ insert a Z, w ∈ ball z r)
          = s.filter (fun w => w ∈ ball a r ∨ ∃ z ∈ Z, w ∈ ball z r) := hfe
        _ = s.filter (fun w => w ∈ ball a r ∨ ∃ z ∈ Z, w ∈ ball z r)
              + s.filter (fun w => w ∈ ball a r ∧ ∃ z ∈ Z, w ∈ ball z r) := by
              rw [hempty, add_zero]
        _ = s.filter (fun w => w ∈ ball a r) + s.filter (fun w => ∃ z ∈ Z, w ∈ ball z r) :=
              (Multiset.filter_add_filter _ _ _).symm
        _ = s.filter (fun w => w ∈ ball a r) + ∑ z ∈ Z, s.filter (fun w => w ∈ ball z r) := by
              rw [ih hdisj']
        _ = ∑ z ∈ insert a Z, s.filter (fun w => w ∈ ball z r) := (Finset.sum_insert ha).symm

/-- **`cor:appNF-zero-transfer`, the counting clause**  A uniformly
convergent family of polynomials on `closure G`, whose limit has no zero on `closure G \ G`,
eventually has exactly as many zeros in `G` as the limit does, counted with multiplicity.  A
Jordan domain compactly contained in the parameter domain is an instance; the Jordan curve is
never used. -/
theorem card_rootsInSet_eq_of_isOpen {G : Set ℂ} (hG : IsOpen G) (hGc : IsCompact (closure G))
    {f : ℕ → Polynomial ℂ} {f₀ : Polynomial ℂ} (hf₀ : f₀ ≠ 0)
    (hunif : TendstoUniformlyOn (fun n z => (f n).eval z) (fun z => f₀.eval z) atTop (closure G))
    (hbd : ∀ z ∈ closure G \ G, f₀.eval z ≠ 0) :
    ∀ᶠ n in atTop, (rootsInSet (f n) G).card = (rootsInSet f₀ G).card := by
  classical
  set Z : Finset ℂ := (rootsInSet f₀ G).toFinset with hZdef
  have hZmem : ∀ z, z ∈ Z ↔ (z ∈ f₀.roots ∧ z ∈ G) := by
    intro z; rw [hZdef, Multiset.mem_toFinset, mem_rootsInSet]
  have hzeroG : ∀ w ∈ closure G, w ∈ f₀.roots → w ∈ Z := by
    intro w hw hwr
    rcases Classical.em (w ∈ G) with hwG | hwG
    · exact (hZmem w).mpr ⟨hwr, hwG⟩
    · exact absurd (Polynomial.mem_roots'.mp hwr).2 (hbd w ⟨hw, hwG⟩)
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · have hns : ∀ w ∈ closure G, f₀.eval w ≠ 0 := by
      intro w hw hzero
      have hwr : w ∈ f₀.roots := (Polynomial.mem_roots hf₀).mpr hzero
      rw [hZe] at hzeroG
      exact absurd (hzeroG w hw hwr) (Finset.notMem_empty w)
    have hzero₀ : rootsInSet f₀ G = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
      obtain ⟨hzr, hzG⟩ := mem_rootsInSet.mp hz
      exact hns z (subset_closure hzG) (Polynomial.mem_roots'.mp hzr).2
    filter_upwards [eventually_eval_ne_zero_of_compact hGc hunif hns] with n hn
    rw [hzero₀, Multiset.card_zero]
    refine Multiset.card_eq_zero.mpr (Multiset.eq_zero_of_forall_notMem fun z hz => ?_)
    obtain ⟨hzr, hzG⟩ := mem_rootsInSet.mp hz
    exact hn z (subset_closure hzG) (Polynomial.mem_roots'.mp hzr).2
  -- a common radius: a third of the least separation and of the least room inside `G`
  have hroom : ∀ z : ℂ, ∃ e : ℝ, 0 < e ∧ (z ∈ G → ball z e ⊆ G) := by
    intro z
    rcases Classical.em (z ∈ G) with hz | hz
    · obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hG z hz
      exact ⟨e, he, fun _ => hsub⟩
    · exact ⟨1, one_pos, fun h => absurd h hz⟩
  choose e hepos hesub using hroom
  set S : Finset ℝ := Z.image e ∪
    ((Z ×ˢ Z).filter fun p => p.1 ≠ p.2).image (fun p => dist p.1 p.2) with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    exact ⟨e z, Finset.mem_union_left _ (Finset.mem_image_of_mem e hz)⟩
  set δ : ℝ := S.min' hSne with hδdef
  have hδpos : 0 < δ := by
    refine (Finset.lt_min'_iff _ _).mpr fun x hx => ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact hepos z
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact dist_pos.mpr (Finset.mem_filter.mp hq).2
  have hδe : ∀ z ∈ Z, δ ≤ e z := fun z hz =>
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem e hz))
  have hδsep : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → δ ≤ dist z z' := by
    intro z hz z' hz' hne
    refine Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z, z'), ?_, rfl⟩))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hz'⟩, hne⟩
  set r : ℝ := δ / 3 with hrdef
  have hrpos : 0 < r := by positivity
  have hsub : ∀ z ∈ Z, closedBall z r ⊆ G := by
    intro z hz w hw
    refine hesub z ((hZmem z).mp hz).2 ?_
    rw [mem_closedBall] at hw
    rw [mem_ball]
    calc dist w z ≤ r := hw
      _ < δ := by rw [hrdef]; linarith
      _ ≤ e z := hδe z hz
  have hdisjC : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (closedBall z r) (closedBall z' r) := by
    intro z hz z' hz' hne
    refine Metric.closedBall_disjoint_closedBall ?_
    have hsep := hδsep z hz z' hz' hne
    rw [hrdef]; linarith
  have hdisjB : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (ball z r) (ball z' r) :=
    fun z hz z' hz' hne =>
      (hdisjC z hz z' hz' hne).mono ball_subset_closedBall ball_subset_closedBall
  have hout : ∀ w ∈ closure G \ ⋃ z ∈ Z, ball z r, f₀.eval w ≠ 0 := by
    rintro w ⟨hw, hwout⟩ hzero
    exact hwout (Set.mem_iUnion₂.mpr
      ⟨w, hzeroG w hw ((Polynomial.mem_roots hf₀).mpr hzero), mem_ball_self hrpos⟩)
  have hcover := card_rootsIn_eq_of_disjoint_cover Z hGc (fun z _ => hrpos)
    (fun z hz z' hz' hne => hdisjC z hz z' hz' hne) hunif
    (fun z hz => (hsub z hz).trans subset_closure) hout
  -- both root multisets partition over the discs
  have hpart : ∀ P : Polynomial ℂ,
      (∀ w ∈ closure G, w ∈ P.roots → ∃ z ∈ Z, w ∈ ball z r) →
      (rootsInSet P G).card = ∑ z ∈ Z, (Shields.rootsIn P z r).card := by
    intro P hin
    have hEq : rootsInSet P G = P.roots.filter (fun w => ∃ z ∈ Z, w ∈ ball z r) := by
      refine Multiset.filter_congr fun w hw => ?_
      constructor
      · intro hwG
        exact hin w (subset_closure hwG) hw
      · rintro ⟨z, hz, hwz⟩
        exact hsub z hz (ball_subset_closedBall hwz)
    rw [hEq, filter_ball_sum _ Z r hdisjB, Multiset.card_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
  have hpart₀ : (rootsInSet f₀ G).card = ∑ z ∈ Z, (Shields.rootsIn f₀ z r).card :=
    hpart f₀ fun w hw hwr => ⟨w, hzeroG w hw hwr, mem_ball_self hrpos⟩
  filter_upwards [hcover] with n hn
  obtain ⟨hcards, hzeroout⟩ := hn
  have hinn : ∀ w ∈ closure G, w ∈ (f n).roots → ∃ z ∈ Z, w ∈ ball z r := by
    intro w hw hwr
    by_contra hcon
    refine hzeroout w ⟨hw, fun hmem => ?_⟩ (Polynomial.mem_roots'.mp hwr).2
    obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp hmem
    exact hcon ⟨z, hz, hwz⟩
  rw [hpart (f n) hinn, hpart₀]
  exact Finset.sum_congr rfl fun z hz => hcards z hz

end NewtonBoundary
