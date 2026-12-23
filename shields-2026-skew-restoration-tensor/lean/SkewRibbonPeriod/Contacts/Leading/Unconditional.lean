-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Unconditional.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Unconditional.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Unconditional.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Assembly
import SkewRibbonPeriod.Contacts.ContactGraph

/-!
# Same-core contact rigidity and its graph form, unconditionally

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `thm:contact-rigidity`, `eq:contact-rigidity-conclusions`,
`eq:contact-reverse-rigidity`, `cor:contact-graph`).

The conclusions of `ContactRigidity.lean` and `ContactGraph.lean` there rest on `RigidSetup`; by
`contact_setup_family` that structure holds, for one real generator function `hr` with
`h_0 = ν` and `h_k = hr k`, for every contact datum on a connected zero-free core with
restored sets whose symmetric difference lies between the contacts.  The only hypotheses are the
paper's: the heights of the core, the disjointness and contact membership of the restored sets,
and `Z_E Δ Z_F ⊂ (t, r)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

theorem sortSign_of_between {z : ℤ} (h1 : t < z) (h2 : z < r) : sortSign r t z = 1 := by
  unfold sortSign
  have a : ¬ z < t := by omega
  have b : ¬ r < z := by omega
  simp [a, b]

/-- `lem:contact-leading` and the hypotheses of `thm:contact-rigidity`, for a finite family of
pairs of restored sets with `Z_E Δ Z_F ⊂ (t, r)`: one generator function for which every contact
datum satisfies `RigidSetup`. -/
theorem contact_setup_family {ι : Type*} [Fintype ι] {ZE ZF : ι → Finset ℤ}
    (S : ∀ k, StandingF X Y (ZE k) (ZF k) m r t)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, t < z ∧ z < r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) r t
          (RE k) (LE k) (RF k) (LF k)) →
        ∃ (A G : ι → ℤ → ℝ) (εr εt : ℤ),
          (∀ k, RigidSetup (hSeries hr) X Y (ZE k) (ZF k) r t (RE k) (LE k) (RF k) (LF k)
            (A k) (G k) εr εt) ∧
          ((∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
            (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0)) := by
  have hint' : ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, t < z ∧ z < r := fun k z hz =>
    hint k z (by rwa [Finset.union_comm])
  obtain ⟨hr, hneg, H⟩ := contact_setup_general S (fun k z hz =>
    ⟨by have := (S k).t0; have := (hint' k z hz).1; omega,
     by have := (S k).rm; have := (hint' k z hz).2; omega,
     by have := (hint' k z hz).1; omega, by have := (hint' k z hz).2; omega⟩)
  refine ⟨hr, hneg, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, lt, σ, hσ, hsg⟩ := H RE LE RF LF c
  have sg : (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
      (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0) := by
    rcases hσ with rfl | rfl
    · left
      intro k z hz
      have := hsg k z hz
      rw [sortSign_of_between (hint' k z hz).1 (hint' k z hz).2] at this
      linarith
    · right
      intro k z hz
      have := hsg k z hz
      rw [sortSign_of_between (hint' k z hz).1 (hint' k z hz).2] at this
      linarith
  refine ⟨A, G, εr, εt, fun k => ?_, sg⟩
  exact
    { disjE := (S k).dE
      disjF := (S k).dF
      contact := c k
      interior := hint k
      leading :=
        { toLeadingTerms := lt k
          sign := by
            rcases sg with h | h
            · exact Or.inl (h k)
            · exact Or.inr (h k) } }

/-- `lem:contact-leading` and the hypotheses of `thm:contact-rigidity`, for a finite family of
pairs of restored sets with `Z_E Δ Z_F ⊂ (t, r)`: one generator function for which every contact
datum satisfies `RigidSetup`. -/
theorem contact_setup_family_ex {ι : Type*} [Fintype ι] [Nonempty ι] {ZE ZF : ι → Finset ℤ}
    (S : ∀ k, StandingF X Y (ZE k) (ZF k) m r t)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, t < z ∧ z < r)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) r t
          (RE k) (LE k) (RF k) (LF k)) →
        ∃ (A G : ι → ℤ → ℝ) (εr εt : ℤ),
          εr = (if r ∈ X then 0 else 1) ∧ εt = (if t ∈ Y then 0 else 1) ∧
          (∀ k, RigidSetup (hSeries hr) X Y (ZE k) (ZF k) r t (RE k) (LE k) (RF k) (LF k)
            (A k) (G k) εr εt) ∧
          ((∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
            (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0)) := by
  have hint' : ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, t < z ∧ z < r := fun k z hz =>
    hint k z (by rwa [Finset.union_comm])
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_general_ex S (fun k z hz =>
    ⟨by have := (S k).t0; have := (hint' k z hz).1; omega,
     by have := (S k).rm; have := (hint' k z hz).2; omega,
     by have := (hint' k z hz).1; omega, by have := (hint' k z hz).2; omega⟩) Ex hEx
  refine ⟨hr, hneg, hExnz, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, hεr, hεt, lt, σ, hσ, hsg⟩ := H RE LE RF LF c
  have sg : (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
      (∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0) := by
    rcases hσ with rfl | rfl
    · left
      intro k z hz
      have := hsg k z hz
      rw [sortSign_of_between (hint' k z hz).1 (hint' k z hz).2] at this
      linarith
    · right
      intro k z hz
      have := hsg k z hz
      rw [sortSign_of_between (hint' k z hz).1 (hint' k z hz).2] at this
      linarith
  refine ⟨A, G, εr, εt, hεr, hεt, fun k => ?_, sg⟩
  exact
    { disjE := (S k).dE
      disjF := (S k).dF
      contact := c k
      interior := hint k
      leading :=
        { toLeadingTerms := lt k
          sign := by
            rcases sg with h | h
            · exact Or.inl (h k)
            · exact Or.inr (h k) } }

/-- `thm:contact-rigidity`, with the leading terms derived. -/
theorem contact_rigidity (S : StandingF X Y ZE ZF m r t)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
            ↔ ZE = ZF) ∧
          (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE =
              pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE
            ↔ ZF ⊆ ZE) ∧
          (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE =
              pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RF
            ↔ ZE ⊆ ZF) ∧
          (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE
              - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) *
                pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE
              + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
                (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE +
                  pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RF)
              = 0 ↔ ZE = ZF) := by
  obtain ⟨hr, hneg, H⟩ := contact_setup_family (ι := Unit) (ZE := fun _ => ZE) (ZF := fun _ => ZF)
    (fun _ => S) (fun _ => hint)
  refine ⟨hr, hneg, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, hs, -⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF) (fun _ => LF)
    (fun _ => c)
  have s := hs ()
  exact ⟨s.balanced_eq_zero_iff, s.crossK_eq_fE_iff, s.crossK_eq_fF_iff, s.reverse_eq_zero_iff⟩

/-- `cor:contact-graph`, with the leading terms derived: positive weighted sums over a finite
graph of edges `(Z_E, Z_F)` on one core with the same contacts. -/
theorem contact_graph {ι : Type*} [Fintype ι] {ZE ZF : ι → Finset ℤ}
    (S : ∀ k, StandingF X Y (ZE k) (ZF k) m r t)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, t < z ∧ z < r) (c : ι → ℝ)
    (hc : ∀ k, 0 < c k) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) r t
          (RE k) (LE k) (RF k) (LF k)) →
        ((∑ k, c k • balanced (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) r t (LF k) (RE k) = 0) → ∀ k, ZE k = ZF k) ∧
        ((∑ k, c k • (pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k) -
          pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k)) = 0) → ∀ k, ZF k ⊆ ZE k) ∧
        ((∑ k, c k • (pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k) -
          pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RF k)) = 0) → ∀ k, ZE k ⊆ ZF k) ∧
        ((∑ k, c k • (balanced (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
              (RigidSetup.cols Y (ZE k) (ZF k)) r t (LF k) (RE k)
            - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) * pairing (hSeries hr)
              (RigidSetup.rows X (ZE k) (ZF k)) (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k)
            + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
              (pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k) +
               pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RF k))) = 0) → ∀ k, ZE k = ZF k) := by
  obtain ⟨hr, hneg, H⟩ := contact_setup_family S hint
  refine ⟨hr, hneg, fun RE LE RF LF c' => ?_⟩
  obtain ⟨A, G, εr, εt, hs, sg⟩ := H RE LE RF LF c'
  have sign : (∀ k ∈ (Finset.univ : Finset ι), ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k,
        0 < A k z * G k z) ∨
      (∀ k ∈ (Finset.univ : Finset ι), ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0) := by
    rcases sg with h | h
    · exact Or.inl fun k _ => h k
    · exact Or.inr fun k _ => h k
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · exact contact_graph_balanced Finset.univ c (fun k _ => hc k) hs sign h0 |> fun H k => H k
      (mem_univ k)
  · exact fun k => contact_graph_inclusion_E Finset.univ c (fun k _ => hc k) hs sign h0 k
      (mem_univ k)
  · exact fun k => contact_graph_inclusion_F Finset.univ c (fun k _ => hc k) hs sign h0 k
      (mem_univ k)
  · exact fun k => contact_graph_reverse Finset.univ c (fun k _ => hc k) hs sign h0 k
      (mem_univ k)

/-- `lem:directional-contact`, with the leading terms and the sorting sign derived: the balanced
current vanishes exactly when `E = F` when `Z_E \ Z_F ⊂ (0, r)` and `Z_F \ Z_E ⊂ (t, m)`. -/
theorem directional_contact (S : StandingF X Y ZE ZF m r t)
    (hE : ∀ z ∈ ZE \ ZF, 0 < z ∧ z < r) (hF : ∀ z ∈ ZF \ ZE, t < z ∧ z < m) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
          ↔ ZE = ZF) := by
  obtain ⟨hr, hneg, H⟩ := contact_setup_general (ι := Unit) (ZE := fun _ => ZE) (ZF := fun _ => ZF)
    (fun _ => S) (fun _ z hz => by
      rcases mem_union.mp hz with h | h
      · have := hF z h
        exact ⟨by have := S.t0; omega, this.2.le, this.1.ne', S.ne_r_of_F h⟩
      · have := hE z h
        exact ⟨this.1.le, by have := S.rm; omega, S.ne_t_of_E h, this.2.ne⟩)
  refine ⟨hr, hneg, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, lt, σ, hσ, hsg⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF)
    (fun _ => LF) (fun _ => c)
  have sg : (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, 0 < sortSign r t z * (A () z * G () z)) ∨
      (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, sortSign r t z * (A () z * G () z) < 0) := by
    rcases hσ with rfl | rfl
    · left
      intro z hz
      have := hsg () z hz
      linarith
    · right
      intro z hz
      have := hsg () z hz
      linarith
  have D : DirectionalSetup (hSeries hr) X Y ZE ZF r t m RE LE RF LF (A ()) (G ()) εr εt :=
    { disjE := S.dE
      disjF := S.dF
      contact := c
      domainE := hE
      domainF := hF
      leading := lt ()
      sign := sg }
  exact D.balanced_eq_zero_iff

end Contacts

end SkewRibbonPeriod
