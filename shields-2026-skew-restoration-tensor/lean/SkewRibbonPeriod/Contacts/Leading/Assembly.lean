-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Assembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Assembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Assembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Sign
import SkewRibbonPeriod.Contacts.Leading.ContactTerms
import SkewRibbonPeriod.Contacts.Rigidity

/-!
# Contact rigidity with the leading terms derived

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `thm:contact-rigidity`, `eq:contact-absent-leading`,
`eq:contact-own-leading`, `eq:contact-cramer-signs`).

Given a connected zero-free diagram of span `m` with full beta lists `X`, `Y` (`Heights`), restored
sets `Z_E`, `Z_F` disjoint from `X ∪ Y` with `Z_E Δ Z_F ⊂ (t, r)`, and shared contacts `r`, `t`
with `0 ≤ t < r ≤ m`, `contact_setup_exists` produces one real generator function `hr` such that
every pair of contact data over `h_0 = ν`, `h_k = hr k` satisfies `RigidSetup`: the leading terms of
the contact vectors at the differing labels and one sign of all products `A_z G_z`.

**Differs from the paper's route.**  The common sign is realized by one specialization of the
generators, `h_k = -T^{B^k}`, chosen for all numerator and denominator boards of the finitely many
differing labels together; the forcing coefficients are the Schur complements of the anchor block,
identified with signed sorted numerators through the bordered determinant.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

/-- The standing data of `thm:contact-rigidity` on the sets: both restored sets are disjoint from
the core lists, the contacts are shared units, and the symmetric difference lies in `(t, r)`. -/
structure StandingF (X Y ZE ZF : Finset ℤ) (m r t : ℤ) : Prop extends Standing X Y ZE m r t where
  dF : Disjoint ZF (X ∪ Y)
  rmemF : r ∈ X ∪ ZF
  tmemF : t ∈ Y ∪ ZF

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

namespace StandingF

variable (S : StandingF X Y ZE ZF m r t)

include S in
theorem ZF_not_X {a : ℤ} (h : a ∈ ZF) : a ∉ X := fun h' =>
  Finset.disjoint_left.mp S.dF h (mem_union_left _ h')

include S in
theorem ZF_not_Y {a : ℤ} (h : a ∈ ZF) : a ∉ Y := fun h' =>
  Finset.disjoint_left.mp S.dF h (mem_union_right _ h')

include S in
theorem r_iff : r ∈ ZE ↔ r ∈ ZF := by
  rcases S.r_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => absurd h h2, fun h => absurd h1 (S.ZF_not_X h)⟩
  · refine ⟨fun _ => ?_, fun _ => h2⟩
    rcases mem_union.mp S.rmemF with h | h
    · exact absurd h h1
    · exact h

include S in
theorem t_iff : t ∈ ZE ↔ t ∈ ZF := by
  rcases S.t_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => absurd h h2, fun h => absurd h1 (S.ZF_not_Y h)⟩
  · refine ⟨fun _ => ?_, fun _ => h2⟩
    rcases mem_union.mp S.tmemF with h | h
    · exact absurd h h1
    · exact h

include S in
theorem offcontact (z : ℤ) (hz : z ∈ ZF \ ZE ∪ ZE \ ZF) (hzt : z ≠ t) (hzr : z ≠ r) :
    z ∉ I0s X ZE r t ∧ z ∉ C0s Y ZE r t := by
  have hX : z ∉ X := by
    rcases mem_union.mp hz with h | h
    · exact S.ZF_not_X (mem_sdiff.mp h).1
    · exact S.ZE_not_X (mem_sdiff.mp h).1
  have hY : z ∉ Y := by
    rcases mem_union.mp hz with h | h
    · exact S.ZF_not_Y (mem_sdiff.mp h).1
    · exact S.ZE_not_Y (mem_sdiff.mp h).1
  refine ⟨?_, ?_⟩
  · unfold I0s
    split_ifs <;> simp [mem_insert, mem_erase, hX, hzt]
  · unfold C0s
    split_ifs <;> simp [mem_insert, mem_erase, hY, hzr]

include S in
theorem ne_t_of_E {z : ℤ} (hz : z ∈ ZE \ ZF) : z ≠ t := by
  rintro rfl
  exact (mem_sdiff.mp hz).2 (S.t_iff.mp (mem_sdiff.mp hz).1)

include S in
theorem ne_r_of_E {z : ℤ} (hz : z ∈ ZE \ ZF) : z ≠ r := by
  rintro rfl
  exact (mem_sdiff.mp hz).2 (S.r_iff.mp (mem_sdiff.mp hz).1)

include S in
theorem ne_t_of_F {z : ℤ} (hz : z ∈ ZF \ ZE) : z ≠ t := by
  rintro rfl
  exact (mem_sdiff.mp hz).2 (S.t_iff.mpr (mem_sdiff.mp hz).1)

include S in
theorem ne_r_of_F {z : ℤ} (hz : z ∈ ZF \ ZE) : z ≠ r := by
  rintro rfl
  exact (mem_sdiff.mp hz).2 (S.r_iff.mpr (mem_sdiff.mp hz).1)

include S in
theorem rowsE : anchorRows (X ∪ ZE) (Y ∪ ZE) r t = I0s X ZE r t :=
  anchorRows_eq S.dXY (Finset.disjoint_of_subset_right subset_union_left S.dE)
    (Finset.disjoint_of_subset_right subset_union_right S.dE) S.tr.ne'

include S in
theorem colsE : anchorCols (X ∪ ZE) (Y ∪ ZE) r t = C0s Y ZE r t :=
  anchorCols_eq S.dXY (Finset.disjoint_of_subset_right subset_union_left S.dE)
    (Finset.disjoint_of_subset_right subset_union_right S.dE) S.tr.ne'

include S in
theorem rowsF : anchorRows (Y ∪ ZF) (X ∪ ZF) t r = C0s Y ZE r t := by
  rw [anchorRows_eq S.dXY.symm (Finset.disjoint_of_subset_right subset_union_right S.dF)
    (Finset.disjoint_of_subset_right subset_union_left S.dF) S.tr.ne]
  unfold C0s
  simp only [S.r_iff]

include S in
theorem colsF : anchorCols (Y ∪ ZF) (X ∪ ZF) t r = I0s X ZE r t := by
  rw [anchorCols_eq S.dXY.symm (Finset.disjoint_of_subset_right subset_union_right S.dF)
    (Finset.disjoint_of_subset_right subset_union_left S.dF) S.tr.ne]
  unfold I0s
  simp only [S.t_iff]

include S in
theorem I0s_eq : I0s X ZE r t = if t ∈ Y then X.erase r else insert t (X.erase r) := by
  unfold I0s
  rcases S.t_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

include S in
theorem C0s_eq : C0s Y ZE r t = if r ∈ X then Y.erase t else insert r (Y.erase t) := by
  unfold C0s
  rcases S.r_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

end StandingF


/-- The common anchor rows of every contact system on the core `(X, Y)`. -/
def anchorI (X Y : Finset ℤ) (r t : ℤ) : Finset ℤ :=
  if t ∈ Y then X.erase r else insert t (X.erase r)

/-- The common anchor columns of every contact system on the core `(X, Y)`. -/
def anchorC (X Y : Finset ℤ) (r t : ℤ) : Finset ℤ :=
  if r ∈ X then Y.erase t else insert r (Y.erase t)


/-- `lem:contact-leading`, for a finite family of pairs of restored sets on one core with
differing labels `z` anywhere with `0 ≤ z ≤ m` off the contacts: one generator function `hr` for
which the contact vectors of every contact datum have the leading terms of
`eq:contact-absent-leading` and `eq:contact-own-leading`, and the products `A_z G_z`, over all
pairs, have the sign `σ · sortSign r t z` for one `σ = ±1`. -/
theorem contact_setup_general_ex {ι : Type*} [Fintype ι] [Nonempty ι] {ZE ZF : ι → Finset ℤ}
    (S : ∀ k, StandingF X Y (ZE k) (ZF k) m r t)
    (hdom : ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 ≤ z ∧ z ≤ m ∧ z ≠ t ∧ z ≠ r)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) r t
          (RE k) (LE k) (RF k) (LF k)) →
        ∃ (A G : ι → ℤ → ℝ) (εr εt : ℤ),
          εr = (if r ∈ X then 0 else 1) ∧ εt = (if t ∈ Y then 0 else 1) ∧
          (∀ k, LeadingTerms (rightImage (hSeries hr) ((Y ∪ ZE k) ∪ (Y ∪ ZF k)) (RE k))
            (leftImage (hSeries hr) ((X ∪ ZE k) ∪ (X ∪ ZF k)) (LF k)) (LF k) (RE k)
            (A k) (G k) εr εt (ZF k \ ZE k) (ZE k \ ZF k)) ∧
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k,
              0 < σ * (sortSign r t z * (A k z * G k z)) := by
  classical
  set I0 := anchorI X Y r t with hI0
  set C0 := anchorC X Y r t with hC0
  have eI : ∀ k, I0s X (ZE k) r t = I0 := fun k => (S k).I0s_eq
  have eC : ∀ k, C0s Y (ZE k) r t = C0 := fun k => (S k).C0s_eq
  set Zs : Finset ℤ := Finset.univ.biUnion (fun k => ZF k \ ZE k ∪ ZE k \ ZF k) with hZs
  have hZmem : ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, z ∈ Zs := fun k z hz =>
    mem_biUnion.mpr ⟨k, mem_univ _, hz⟩
  have hreg : ∀ z ∈ Zs, 0 ≤ z ∧ z ≤ m ∧ z ≠ t ∧ z ≠ r ∧ z ∉ I0 ∧ z ∉ C0 := by
    intro z hz
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp hz
    obtain ⟨h1, h2, h3, h4⟩ := hdom k z hk
    have := (S k).offcontact z hk h3 h4
    rw [eI, eC] at this
    exact ⟨h1, h2, h3, h4, this.1, this.2⟩
  obtain ⟨k0⟩ := ‹Nonempty ι›
  have hfD : Feas I0 C0 := by
    have := (S k0).feas_D
    rwa [eI, eC] at this
  have hfA : ∀ z ∈ Zs, Feas (numA I0 C0 t z).1 (numA I0 C0 t z).2 := by
    intro z hz
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hreg z hz
    have := (S k).feas_numA' h1 (by rw [eI k]; exact h5)
    rwa [eI k, eC k] at this
  have hfG : ∀ z ∈ Zs, Feas (numG I0 C0 r z).1 (numG I0 C0 r z).2 := by
    intro z hz
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hreg z hz
    have := (S k).feas_numG' h2 (by rw [eC k]; exact h6)
    rwa [eI k, eC k] at this
  set fam : Finset (Finset ℤ × Finset ℤ) := insert (I0, C0) (Ex ∪
    ((Zs.image fun z => numA I0 C0 t z) ∪ (Zs.image fun z => numG I0 C0 r z))) with hfam
  have hF : ∀ q ∈ fam, Feas q.1 q.2 := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hfD
    · rcases mem_union.mp hq with hq | hq
      · exact hEx q hq
      · rcases mem_union.mp hq with hq | hq
        · obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
          exact hfA z hz
        · obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
          exact hfG z hz
  obtain ⟨hr, hneg, hpos⟩ := exists_hr fam hF
  have hExnz : ∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0 := fun q hq h => by
    have := hpos q (mem_insert_of_mem (mem_union_left _ hq))
    rw [h] at this
    simp at this
  have hmemA : ∀ z ∈ Zs, numA I0 C0 t z ∈ fam := fun z hz =>
    mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hz)))
  have hmemG : ∀ z ∈ Zs, numG I0 C0 r z ∈ fam := fun z hz =>
    mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hz)))
  set d := sdet hr I0 C0 with hd
  have hd0 : 0 < (-1 : ℝ) ^ seta I0 C0 * d := hpos (I0, C0) (mem_insert_self _ _)
  have hdne : d ≠ 0 := by
    intro h
    rw [h] at hd0
    simp at hd0
  set a : ℤ → ℝ := fun z => (-1) ^ pA I0 C0 t z *
    sdet hr (numA I0 C0 t z).1 (numA I0 C0 t z).2 / d with ha
  set g : ℤ → ℝ := fun z => (-1) ^ pG I0 C0 r z *
    sdet hr (numG I0 C0 r z).1 (numG I0 C0 r z).2 / d with hg
  have htC : t ∉ C0 := by
    have := (S k0).t_notin_C0s
    rwa [eC k0] at this
  have hrI : r ∉ I0 := by
    have := (S k0).r_notin_I0s
    rwa [eI k0] at this
  obtain ⟨σ, hσ, hsg⟩ := sign_uniform' htC hrI Zs
    (fun z hz => ⟨(hreg z hz).2.2.1, (hreg z hz).2.2.2.1, (hreg z hz).2.2.2.2.1,
      (hreg z hz).2.2.2.2.2⟩) hr d a g
    hfA hfG hd0 (fun z hz => div_mul_cancel₀ _ hdne) (fun z hz => div_mul_cancel₀ _ hdne)
    (fun z hz => hpos _ (hmemA z hz)) (fun z hz => hpos _ (hmemG z hz))
  set εr : ℤ := if r ∈ X then 0 else 1 with hεr
  set εt : ℤ := if t ∈ Y then 0 else 1 with hεt
  have hεr' : (if r ∈ C0 then (1 : ℤ) else 0) = εr := by
    simp only [hC0, anchorC, hεr]
    by_cases hrX : r ∈ X
    · have hrY : r ∉ Y := Finset.disjoint_left.mp (S k0).dXY hrX
      simp [hrX, hrY, mem_erase]
    · simp [hrX]
  have hεt' : (if t ∈ I0 then (1 : ℤ) else 0) = εt := by
    simp only [hI0, anchorI, hεt]
    by_cases htY : t ∈ Y
    · have htX : t ∉ X := fun h => Finset.disjoint_left.mp (S k0).dXY h htY
      simp [htY, htX, mem_erase]
    · simp [htY]
  refine ⟨hr, hneg, hExnz, fun RE LE RF LF c => ?_⟩
  have per : ∀ k, ∃ A G : ℤ → ℝ, (∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A z = a z ∧ G z = g z) ∧
      LeadingTerms (rightImage (hSeries hr) ((Y ∪ ZE k) ∪ (Y ∪ ZF k)) (RE k))
        (leftImage (hSeries hr) ((X ∪ ZE k) ∪ (X ∪ ZF k)) (LF k)) (LF k) (RE k)
        A G εr εt (ZF k \ ZE k) (ZE k \ ZF k) := by
    intro k
    have rE : anchorRows (X ∪ ZE k) (Y ∪ ZE k) r t = I0 := (S k).rowsE.trans (eI k)
    have cE : anchorCols (X ∪ ZE k) (Y ∪ ZE k) r t = C0 := (S k).colsE.trans (eC k)
    have rF : anchorRows (Y ∪ ZF k) (X ∪ ZF k) t r = C0 := (S k).rowsF.trans (eC k)
    have cF : anchorCols (Y ∪ ZF k) (X ∪ ZF k) t r = I0 := (S k).colsF.trans (eI k)
    have hcard : C0.card = I0.card := by
      have := (S k).card_diff_D
      rwa [eI k, eC k] at this
    have hAE : (anchorRows (X ∪ ZE k) (Y ∪ ZE k) r t).card = I0.card := by rw [rE]
    have hBE : (anchorCols (X ∪ ZE k) (Y ∪ ZE k) r t).card = I0.card := by rw [cE]; exact hcard
    have hAF : (anchorRows (Y ∪ ZF k) (X ∪ ZF k) t r).card = I0.card := by rw [rF]; exact hcard
    have hBF : (anchorCols (Y ∪ ZF k) (X ∪ ZF k) t r).card = I0.card := by rw [cF]
    have detE : (anchorFin (fun a b => hr (a - b)) (X ∪ ZE k) (Y ∪ ZE k) r t hAE hBE).det = d :=
      anchorFin_det_eq rE cE
    have detF : (anchorFin (fun a b => hr (b - a)) (Y ∪ ZF k) (X ∪ ZF k) t r hAF hBF).det = d :=
      anchorFin_det_eq_T cF rF
    have hAid : ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k,
        labelForcing (fun a b => hr (a - b)) (X ∪ ZE k) (Y ∪ ZE k) r t
          (anchorDinv (fun a b => hr (a - b)) (X ∪ ZE k) (Y ∪ ZE k) r t hAE hBE) z = a z := by
      intro z hz
      have h1 := forcing_mul_det' (hr := hr) (hA := hAE) (hB := hBE) rE cE
        (by rw [detE]; exact hdne) (hreg z (hZmem k z hz)).2.2.2.2.1
      rw [detE] at h1
      simp only [ha]
      rw [eq_div_iff hdne]
      exact h1
    have hGid : ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k,
        labelForcing (fun a b => hr (b - a)) (Y ∪ ZF k) (X ∪ ZF k) t r
          (anchorDinv (fun a b => hr (b - a)) (Y ∪ ZF k) (X ∪ ZF k) t r hAF hBF) z = g z := by
      intro z hz
      have h1 := forcing_mul_det_T' (hr := hr) (hA := hAF) (hB := hBF) cF rF
        (by rw [detF]; exact hdne) (hreg z (hZmem k z hz)).2.2.2.2.2
      rw [detF] at h1
      simp only [hg]
      rw [eq_div_iff hdne]
      exact h1
    have hDE := anchorDinv_mul (fun a b => hr (a - b)) (X ∪ ZE k) (Y ∪ ZE k) r t hAE hBE
      (by rw [detE]; exact hdne)
    have hDF := anchorDinv_mul (fun a b => hr (b - a)) (Y ∪ ZF k) (X ∪ ZF k) t r hAF hBF
      (by rw [detF]; exact hdne)
    have lt := contact_leadingTerms hr (S k).dE (S k).dF (c k) _ hDE _ hDF
      (fun z hz => by rw [hAid z hz]; exact (hsg z (hZmem k z hz)).2.1)
      (fun z hz => by rw [hGid z hz]; exact (hsg z (hZmem k z hz)).2.2)
    have e1 : labelEps (Y ∪ ZF k) (X ∪ ZF k) t r = εr := by
      simp only [labelEps, rF]
      exact hεr'
    have e2 : labelEps (X ∪ ZE k) (Y ∪ ZE k) r t = εt := by
      simp only [labelEps, rE]
      exact hεt'
    rw [e1, e2] at lt
    exact ⟨_, _, fun z hz => ⟨hAid z hz, hGid z hz⟩, lt⟩
  choose A G hAG hLT using per
  refine ⟨A, G, εr, εt, rfl, rfl, hLT, σ, hσ, fun k z hz => ?_⟩
  rw [(hAG k z hz).1, (hAG k z hz).2]
  exact (hsg z (hZmem k z hz)).1

/-- `contact_setup_general_ex` without extra boards. -/
theorem contact_setup_general {ι : Type*} [Fintype ι] {ZE ZF : ι → Finset ℤ}
    (S : ∀ k, StandingF X Y (ZE k) (ZF k) m r t)
    (hdom : ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 ≤ z ∧ z ≤ m ∧ z ≠ t ∧ z ≠ r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) r t
          (RE k) (LE k) (RF k) (LF k)) →
        ∃ (A G : ι → ℤ → ℝ) (εr εt : ℤ),
          (∀ k, LeadingTerms (rightImage (hSeries hr) ((Y ∪ ZE k) ∪ (Y ∪ ZF k)) (RE k))
            (leftImage (hSeries hr) ((X ∪ ZE k) ∪ (X ∪ ZF k)) (LF k)) (LF k) (RE k)
            (A k) (G k) εr εt (ZF k \ ZE k) (ZE k \ ZF k)) ∧
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            ∀ k, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k,
              0 < σ * (sortSign r t z * (A k z * G k z)) := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun RE LE RF LF _ =>
      ⟨fun k => isEmptyElim k, fun k => isEmptyElim k, 0, 0, fun k => isEmptyElim k,
        1, Or.inl rfl, fun k => isEmptyElim k⟩⟩
  · obtain ⟨hr, hneg, -, H⟩ := contact_setup_general_ex S hdom ∅ (by simp)
    refine ⟨hr, hneg, fun RE LE RF LF c => ?_⟩
    obtain ⟨A, G, εr, εt, -, -, lt, rest⟩ := H RE LE RF LF c
    exact ⟨A, G, εr, εt, lt, rest⟩

end Contacts

end SkewRibbonPeriod
