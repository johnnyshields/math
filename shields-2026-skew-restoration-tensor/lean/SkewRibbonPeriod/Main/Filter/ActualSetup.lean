-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/ActualSetup.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/ActualSetup.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/ActualSetup.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.ColumnDual
import SkewRibbonPeriod.Poles.EndFilter.CapSetupDet

/-!
# The highest component of a return core carries a `TopData`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, the paragraph before `eq:end-pole-expansion`: "if the
highest component has support `[b, c)` ...").

For a `ProjSetup` whose core bijection `e` is order preserving with `e k ≤ k`, whose top row `c`
is a core row above every row and unit, and whose core heights `#{I₀ > u} - #{C₀ > u}` are
nonnegative, at least one on `[b, c)` and zero at `b - 1`, the highest component (rows in
`[b, c]`, columns in `[b, c)`) is bundled as a `TopData` over the lower field `ℚ(h_1, …, h_{s-1})`,
`s = c - b`: `topData_of_component`.  The column dual is the same statement for `S.reflect`
(`reflect_component`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix SkewGluing SkewRibbonPeriod.Contacts Finset

/-- Two upward closed subsets of a finite chain with the same cardinality coincide. -/
theorem upset_eq_of_card {α : Type*} [LinearOrder α] (P T : Finset α)
    (hP : ∀ x ∈ P, ∀ y, x ≤ y → y ∈ P) (hT : ∀ x ∈ T, ∀ y, x ≤ y → y ∈ T)
    (h : P.card = T.card) : P = T := by
  have key : ∀ P T : Finset α, (∀ x ∈ P, ∀ y, x ≤ y → y ∈ P) → (∀ x ∈ T, ∀ y, x ≤ y → y ∈ T) →
      P.card = T.card → P ⊆ T := by
    intro P T hP hT h x hx
    by_contra hxT
    have hsub : T ⊆ P.erase x := by
      intro t ht
      have : x < t := by
        by_contra hle
        exact hxT (hT t ht x (not_lt.mp hle))
      exact Finset.mem_erase.mpr ⟨this.ne', hP x hx t this.le⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at this
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  exact Finset.Subset.antisymm (key P T hP hT h) (key T P hT hP h.symm)

section Component

variable (S : ProjSetup)

/-- The number of core rows at or above `b` equals the number of core columns at or above `b`
when the heights vanish at `b - 1`, so the order-preserving `e` carries `{i ≥ b}` onto
`{j ≥ b}`. -/
theorem he_of_heights
    (hmono : ∀ k k' : S.I₀, (k : ℤ) < k' → (S.e k : ℤ) < S.e k') (b : ℤ)
    (hb : (S.C₀.filter (fun x => b ≤ x)).card = (S.I₀.filter (fun x => b ≤ x)).card) :
    ∀ i : S.I₀, b ≤ (S.e i : ℤ) ↔ b ≤ (i : ℤ) := by
  classical
  set P : Finset S.I₀ := Finset.univ.filter (fun i => b ≤ (S.e i : ℤ)) with hPdef
  set T : Finset S.I₀ := Finset.univ.filter (fun i => b ≤ (i : ℤ)) with hTdef
  have hPc : P.card = (S.C₀.filter (fun x => b ≤ x)).card := by
    refine Finset.card_bij (fun i _ => (S.e i : ℤ)) ?_ ?_ ?_
    · intro i hi
      simp only [hPdef, mem_filter, mem_univ, true_and] at hi
      exact mem_filter.mpr ⟨(S.e i).2, hi⟩
    · intro i _ j _ h; exact S.e.injective (Subtype.ext h)
    · intro y hy
      obtain ⟨hyC, hyb⟩ := mem_filter.mp hy
      refine ⟨S.e.symm ⟨y, hyC⟩, ?_, by simp⟩
      simpa only [hPdef, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] using hyb
  have hTc : T.card = (S.I₀.filter (fun x => b ≤ x)).card := by
    refine Finset.card_bij (fun i _ => (i : ℤ)) ?_ ?_ ?_
    · intro i hi
      simp only [hTdef, mem_filter, mem_univ, true_and] at hi
      exact mem_filter.mpr ⟨i.2, hi⟩
    · intro i _ j _ h; exact Subtype.ext h
    · intro y hy
      obtain ⟨hyI, hyb⟩ := mem_filter.mp hy
      exact ⟨⟨y, hyI⟩, by simpa only [hTdef, mem_filter, mem_univ, true_and] using hyb, rfl⟩
  have hPT : P = T := by
    refine upset_eq_of_card P T ?_ ?_ (by rw [hPc, hTc, hb])
    · intro x hx y hxy
      simp only [hPdef, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hxy.eq_or_lt with rfl | hlt
      · exact hx
      · have := hmono x y hlt; omega
    · intro x hx y hxy
      simp only [hTdef, mem_filter, mem_univ, true_and] at hx ⊢
      have : (x : ℤ) ≤ y := hxy
      omega
  intro i
  have := Finset.ext_iff.mp hPT i
  simpa [hPdef, hTdef] using this

end Component


theorem image_desc_fin {S : Finset ℤ} {n : ℕ} (h : S.card = n) :
    Finset.univ.image (desc S h) = S := by
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ desc_mem h i, fun hy => exists_desc_eq h hy⟩

theorem feas_shift {R C : Finset ℤ} (b : ℤ) (h : Feas R C) :
    Feas (R.image fun x => x - b) (C.image fun x => x - b) := by
  have hinj : Function.Injective fun x : ℤ => x - b := sub_left_injective
  have e : ∀ (T : Finset ℤ) (x : ℤ), ((T.image fun y => y - b).filter fun y => x ≤ y) =
      (T.filter fun y => x + b ≤ y).image fun y => y - b := by
    intro T x; ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, by omega⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by omega⟩
  refine ⟨?_, fun x => ?_⟩
  · rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj]; exact h.1
  · rw [e, e, card_image_of_injective _ hinj, card_image_of_injective _ hinj]
    exact h.2 (x + b)

section Top

variable (S : ProjSetup)

/-- The geometry of the component data of a `TopData`: the bottom column is the left end `b`, the
core rows `ρ` are exactly the rows at or above `b` other than the top row, and every core column
`κ` lies strictly above the bottom column. -/
structure TopGeom {S : ProjSetup} {n : Type} [Fintype n] [DecidableEq n]
    {Kl : IntermediateField ℚ LamK} (D : TopData S n Kl) : Prop where
  e_ibot : (S.e D.ibot : ℤ) = D.b
  ρ_inj : Function.Injective D.ρ
  ρ_ge : ∀ j, D.b ≤ (D.ρ j : ℤ)
  ρ_surj : ∀ i : S.I₀, D.b ≤ (i : ℤ) → i ≠ D.c → ∃ j, D.ρ j = i
  κ_gt : ∀ k, (S.e D.ibot : ℤ) < S.e (D.κ k)
  feas : Feas (Finset.univ.image fun j => (D.ρ j : ℤ) - D.b)
    (Finset.univ.image fun k => (S.e (D.κ k) : ℤ) - D.b)

open scoped Classical in
/-- **The highest component as a `TopData`.**  A core with order-preserving `e`, `e k ≤ k`, top row
`c` above every row and unit, `b ≤ c`, equally many core columns as rows at or above `b`, and
strictly more rows than columns at or above each `x ∈ (b, c]`, carries the highest component
`[b, c]` with the data of `eq:local-pole-data` over the lower field `ℚ(h_1, …, h_{s-1})`,
`s = c - e(ibot) > 0`. -/
theorem topData_of_component
    (hmono : ∀ k k' : S.I₀, (k : ℤ) < k' → (S.e k : ℤ) < S.e k')
    (hle : ∀ k : S.I₀, (S.e k : ℤ) ≤ k) (c : S.I₀) (hI : ∀ i ∈ S.I₀, i ≤ (c : ℤ))
    (hZ : ∀ z ∈ S.Z, z < (c : ℤ)) (b : ℤ) (hbc : b ≤ (c : ℤ))
    (hh : ∀ x, b < x → x ≤ (c : ℤ) →
      (S.C₀.filter (fun y => x ≤ y)).card + 1 ≤ (S.I₀.filter (fun y => x ≤ y)).card)
    (hb : (S.C₀.filter (fun y => b ≤ y)).card = (S.I₀.filter (fun y => b ≤ y)).card)
    (hbC : b ∈ S.C₀) :
    ∃ (ibot : S.I₀) (m : ℕ) (D : TopData S (Fin m) (lowerField ((c : ℤ) - S.e ibot))),
      D.c = c ∧ D.ibot = ibot ∧ D.b = b ∧ 0 < (c : ℤ) - S.e ibot ∧ TopGeom D := by
  set R : Finset ℤ := S.I₀.filter (fun y => b ≤ y) with hR
  set Cs : Finset ℤ := S.C₀.filter (fun y => b ≤ y) with hCs
  have hcR : (c : ℤ) ∈ R := mem_filter.mpr ⟨c.2, hbc⟩
  have hCsne : Cs.Nonempty := by
    rw [← Finset.card_pos, hb]; exact Finset.card_pos.mpr ⟨_, hcR⟩
  set ebot : ℤ := Cs.min' hCsne with hebot
  have hebotCs : ebot ∈ Cs := Finset.min'_mem _ _
  have hebotC : ebot ∈ S.C₀ := (mem_filter.mp hebotCs).1
  set ibot : S.I₀ := S.e.symm ⟨ebot, hebotC⟩ with hibot
  have hei : (S.e ibot : ℤ) = ebot := by simp [hibot]
  set R' := R.erase c with hR'
  set Cs' := Cs.erase ebot with hCs'
  have hR'c : R'.card = R.card - 1 := Finset.card_erase_of_mem hcR
  have hCs'c : Cs'.card = R.card - 1 := by rw [Finset.card_erase_of_mem hebotCs, hb]
  have hR'I : ∀ j : Fin (R.card - 1), desc R' hR'c j ∈ S.I₀ := fun j =>
    (mem_filter.mp (Finset.mem_of_mem_erase (desc_mem hR'c j))).1
  have hCs'C : ∀ j : Fin (R.card - 1), desc Cs' hCs'c j ∈ S.C₀ := fun j =>
    (mem_filter.mp (Finset.mem_of_mem_erase (desc_mem hCs'c j))).1
  let ρ : Fin (R.card - 1) → S.I₀ := fun j => ⟨desc R' hR'c j, hR'I j⟩
  let κ : Fin (R.card - 1) → S.I₀ := fun j => S.e.symm ⟨desc Cs' hCs'c j, hCs'C j⟩
  have hρv : ∀ j, (ρ j : ℤ) = desc R' hR'c j := fun j => rfl
  have hκv : ∀ j, (S.e (κ j) : ℤ) = desc Cs' hCs'c j := fun j => by simp [κ]
  have hρb : ∀ j, b ≤ (ρ j : ℤ) := fun j =>
    (mem_filter.mp (Finset.mem_of_mem_erase (desc_mem hR'c j))).2
  have hρlt : ∀ j, (ρ j : ℤ) < c := fun j => by
    have h1 := hI _ (ρ j).2
    have h2 : (ρ j : ℤ) ≠ c := Finset.ne_of_mem_erase (desc_mem hR'c j)
    omega
  have hκgt : ∀ j, ebot < desc Cs' hCs'c j := fun j => by
    have hm := desc_mem hCs'c j
    have h1 : ebot ≤ desc Cs' hCs'c j := Finset.min'_le _ _ (Finset.mem_of_mem_erase hm)
    have h2 := Finset.ne_of_mem_erase hm
    omega
  have hCsb : ∀ y ∈ Cs, b ≤ y := fun y hy => (mem_filter.mp hy).2
  have hCsle : ∀ y ∈ Cs, y ≤ (c : ℤ) := fun y hy => by
    obtain ⟨hyC, -⟩ := mem_filter.mp hy
    have := S.e.symm ⟨y, hyC⟩
    have h1 := hle (S.e.symm ⟨y, hyC⟩)
    have h2 := hI _ (S.e.symm ⟨y, hyC⟩).2
    simp only [Equiv.apply_symm_apply] at h1
    omega
  -- feasibility of the component core
  have hf : ∀ x : ℤ, (Cs'.filter (fun y => x ≤ y)).card ≤ (R'.filter (fun y => x ≤ y)).card := by
    intro x
    by_cases hx1 : x ≤ b
    · have e1 : Cs'.filter (fun y => x ≤ y) = Cs' :=
        Finset.filter_true_of_mem fun y hy => by
          have := hCsb y (Finset.mem_of_mem_erase hy); omega
      have e2 : R'.filter (fun y => x ≤ y) = R' :=
        Finset.filter_true_of_mem fun y hy => by
          have := (mem_filter.mp (Finset.mem_of_mem_erase hy)).2; omega
      rw [e1, e2, hCs'c, hR'c]
    · by_cases hx2 : (c : ℤ) < x
      · have e1 : Cs'.filter (fun y => x ≤ y) = ∅ :=
          Finset.filter_false_of_mem fun y hy => by
            have := hCsle y (Finset.mem_of_mem_erase hy); omega
        rw [e1]; simp
      · have hbx : b < x := by omega
        have hxc : x ≤ (c : ℤ) := by omega
        have h1 := hh x hbx hxc
        have s1 : Cs'.filter (fun y => x ≤ y) ⊆ S.C₀.filter (fun y => x ≤ y) := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp (Finset.mem_of_mem_erase hy1)).1, hy2⟩
        have s2 : S.I₀.filter (fun y => x ≤ y) = insert (c : ℤ) (R'.filter (fun y => x ≤ y)) := by
          ext y
          simp only [mem_filter, Finset.mem_insert, hR', hR, Finset.mem_erase]
          constructor
          · rintro ⟨hy, hxy⟩
            by_cases hyc : y = (c : ℤ)
            · exact Or.inl hyc
            · exact Or.inr ⟨⟨hyc, hy, by omega⟩, hxy⟩
          · rintro (rfl | ⟨⟨-, hy, -⟩, hxy⟩)
            · exact ⟨c.2, hxc⟩
            · exact ⟨hy, hxy⟩
        have hnot : (c : ℤ) ∉ R'.filter (fun y => x ≤ y) := by simp [hR']
        rw [s2, Finset.card_insert_of_notMem hnot] at h1
        have := Finset.card_le_card s1
        omega
  have hcardR : R'.card = R.card - 1 := hR'c
  have hdetK : (S.compK ρ κ).det ≠ 0 := by
    have hsub : S.compK ρ κ =
        (jtMatrix (desc R' hR'c) (desc Cs' hCs'c)).map iota := by
      ext j k
      have hne : desc R' hR'c j - desc Cs' hCs'c k ≠ 0 := by
        intro h
        have h1 : desc R' hR'c j = desc Cs' hCs'c k := by omega
        exact Finset.disjoint_left.mp S.hIC (hR'I j) (h1 ▸ hCs'C k)
      simp only [ProjSetup.compK, ProjSetup.A, Matrix.of_apply, jtMatrix, Matrix.map_apply]
      rw [← hρv, ← hκv, hK_eq_iota (by rw [hρv, hκv]; exact hne)]
    have hdet : (S.compK ρ κ).det = iota (jtMatrix (desc R' hR'c) (desc Cs' hCs'c)).det := by
      rw [hsub, RingHom.map_det]; rfl
    rw [hdet]
    intro h
    have hinj : Function.Injective iota := IsFractionRing.injective Lambda LamK
    have h0 : (jtMatrix (desc R' hR'c) (desc Cs' hCs'c)).det = 0 := by
      apply hinj; rw [h, map_zero]
    exact jtMatrix_det_ne_zero _ _ (desc_strictAnti hR'c) (desc_strictAnti hCs'c)
      (fun i => feas_le hR'c hCs'c hf i) h0
  have hspos : 0 < (c : ℤ) - S.e ibot := by
    have h1 := hle c
    have h2 : (S.e c : ℤ) ≠ c := fun h =>
      Finset.disjoint_left.mp S.hIC c.2 (h ▸ (S.e c).2)
    have h3 : (S.e ibot : ℤ) ≤ S.e c := by
      rw [hei]; exact Finset.min'_le _ _ (mem_filter.mpr ⟨(S.e c).2, by
        have := (he_of_heights S hmono b hb c).mpr hbc; exact this⟩)
    omega
  have hhe := he_of_heights S hmono b hb
  have hebot_eq : ebot = b :=
    le_antisymm (Finset.min'_le _ _ (mem_filter.mpr ⟨hbC, le_rfl⟩)) (hCsb ebot hebotCs)
  refine ⟨ibot, R.card - 1, ?_⟩
  refine ⟨TopData.mk b hhe (projA_det_ne_zero S hmono hle) c ibot hbc ρ κ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (isUnit_iff_ne_zero.mpr hdetK) hZ hI, rfl, rfl, rfl, hspos, ?_⟩
  · intro j k hjk
    have : desc Cs' hCs'c j = desc Cs' hCs'c k := by rw [← hκv, ← hκv, hjk]
    exact desc_injective hCs'c this
  · intro k hk
    have h1 : (S.e (κ k) : ℤ) = S.e ibot := by rw [hk]
    have := hκgt k
    rw [hκv, hei] at h1
    omega
  · intro i' hi'
    have hi'C : (S.e i' : ℤ) ∈ Cs := mem_filter.mpr ⟨(S.e i').2, (hhe i').mpr hi'⟩
    by_cases hx : (S.e i' : ℤ) = ebot
    · left
      apply S.e.injective
      apply Subtype.ext
      rw [hei, hx]
    · right
      obtain ⟨k, hk⟩ := exists_desc_eq hCs'c (s := (S.e i' : ℤ))
        (Finset.mem_erase.mpr ⟨hx, hi'C⟩)
      refine ⟨k, S.e.injective (Subtype.ext ?_)⟩
      rw [hκv, hk]
  · intro j hj
    have := hρlt j; rw [hj] at this; exact lt_irrefl _ this
  · intro j k
    apply hK_mem_lowerField
    have := hρlt j; have := hκgt k; rw [hκv, hei]; omega
  · intro k
    apply hK_mem_lowerField
    have := hκgt k; rw [hκv, hei]; omega
  · intro j
    apply hK_mem_lowerField
    have := hρlt j; omega
  · intro z k
    apply hK_mem_lowerField
    have := hZ z z.2; have := hκgt k; rw [hκv, hei]; omega
  · intro z
    apply hK_mem_lowerField
    have := hZ z z.2; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hei.trans hebot_eq
    · intro j k hjk
      have hjk' : ρ j = ρ k := hjk
      have : desc R' hR'c j = desc R' hR'c k := by rw [← hρv, ← hρv, hjk']
      exact desc_injective hR'c this
    · exact hρb
    · intro i hi hic
      have hiR' : (i : ℤ) ∈ R' := Finset.mem_erase.mpr ⟨fun h => hic (Subtype.ext h),
        mem_filter.mpr ⟨i.2, hi⟩⟩
      obtain ⟨j, hj⟩ := exists_desc_eq hR'c (s := (i : ℤ)) hiR'
      exact ⟨j, Subtype.ext (by rw [hρv, hj])⟩
    · intro k
      have := hκgt k
      rw [hκv, hei]
      exact this
    · have hFe : Feas R' Cs' := ⟨by rw [hCs'c, hR'c], hf⟩
      have := feas_shift b hFe
      have e1 : (Finset.univ.image fun j => (ρ j : ℤ) - b) = R'.image fun x => x - b := by
        rw [← image_desc_fin hR'c, Finset.image_image]
        rfl
      have e2 : (Finset.univ.image fun k => (S.e (κ k) : ℤ) - b) = Cs'.image fun x => x - b := by
        rw [← image_desc_fin hCs'c, Finset.image_image]
        congr 1
        funext k
        simp only [Function.comp_apply, hκv]
      rw [e1, e2]
      exact this

end Top


section Reflected

variable (S : ProjSetup)

theorem card_filter_map_refl (t : ℤ) (T : Finset ℤ) (x : ℤ) :
    ((T.map (ProjSetup.refl t)).filter (fun y => x ≤ y)).card = (T.filter (fun y => y ≤ t - x)).card := by
  classical
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext y
  simp [ProjSetup.refl_apply]
  omega

theorem reflect_e_val (t : ℤ) (k : (S.reflect t).I₀) :
    (((S.reflect t).e k : (S.reflect t).C₀) : ℤ) =
      t - ((S.e.symm ⟨t - (k : ℤ), by
        have := ProjSetup.mem_map_refl.mp k.2; simpa using this⟩ : S.I₀) : ℤ) := by
  rfl

/-- **The lower end as the upper end of the reflection.**  The lowest component of the core, with
bottom column `cm` and support `[cm, d)`, is the highest component of `S.reflect t`. -/
theorem reflect_component
    (hmono : ∀ k k' : S.I₀, (k : ℤ) < k' → (S.e k : ℤ) < S.e k')
    (hle : ∀ k : S.I₀, (S.e k : ℤ) ≤ k) (t cm d : ℤ) (hcm : cm ∈ S.C₀)
    (hcmin : ∀ j ∈ S.C₀, cm ≤ j) (hZ : ∀ z ∈ S.Z, cm < z) (hcd : cm ≤ d) (hdI : d ∈ S.I₀)
    (hh : ∀ w, cm ≤ w → w < d →
      (S.I₀.filter (fun y => y ≤ w)).card + 1 ≤ (S.C₀.filter (fun y => y ≤ w)).card)
    (hb : (S.I₀.filter (fun y => y ≤ d)).card = (S.C₀.filter (fun y => y ≤ d)).card) :
    ∃ (ibot : (S.reflect t).I₀) (m : ℕ) (c : (S.reflect t).I₀)
      (D : TopData (S.reflect t) (Fin m) (lowerField ((c : ℤ) - (S.reflect t).e ibot))),
      D.c = c ∧ D.ibot = ibot ∧ D.b = t - d ∧ (c : ℤ) = t - cm ∧
        0 < (c : ℤ) - (S.reflect t).e ibot ∧ TopGeom D := by
  classical
  have hc : (t - cm) ∈ (S.reflect t).I₀ := by
    change t - cm ∈ S.C₀.map (ProjSetup.refl t)
    exact ProjSetup.mem_map_refl.mpr (by simpa using hcm)
  let c : (S.reflect t).I₀ := ⟨t - cm, hc⟩
  have hmono' : ∀ k k' : (S.reflect t).I₀, (k : ℤ) < k' →
      (((S.reflect t).e k : (S.reflect t).C₀) : ℤ) < ((S.reflect t).e k' : ℤ) := by
    intro k k' hkk
    rw [reflect_e_val, reflect_e_val]
    set a := S.e.symm ⟨t - (k : ℤ), _⟩ with ha
    set a' := S.e.symm ⟨t - (k' : ℤ), _⟩ with ha'
    have h1 : (S.e a : ℤ) = t - k := by simp [ha]
    have h2 : (S.e a' : ℤ) = t - k' := by simp [ha']
    have : (a' : ℤ) < a := by
      by_contra hn
      have : (a : ℤ) ≤ a' := not_lt.mp hn
      rcases this.eq_or_lt with h | h
      · have := Subtype.ext h; rw [this] at h1; omega
      · have := hmono a a' h; omega
    omega
  have hle' : ∀ k : (S.reflect t).I₀, (((S.reflect t).e k : (S.reflect t).C₀) : ℤ) ≤ k := by
    intro k
    rw [reflect_e_val]
    set a := S.e.symm ⟨t - (k : ℤ), _⟩ with ha
    have h1 : (S.e a : ℤ) = t - k := by simp [ha]
    have := hle a
    omega
  have hI' : ∀ i ∈ (S.reflect t).I₀, i ≤ (c : ℤ) := by
    intro i hi
    have := ProjSetup.mem_map_refl.mp hi
    have := hcmin _ (by simpa using this)
    change i ≤ t - cm
    omega
  have hZ' : ∀ z ∈ (S.reflect t).Z, z < (c : ℤ) := by
    intro z hz
    have := ProjSetup.mem_map_refl.mp hz
    have := hZ _ (by simpa using this)
    change z < t - cm
    omega
  have hbc : t - d ≤ (c : ℤ) := by change t - d ≤ t - cm; omega
  have hh' : ∀ x, t - d < x → x ≤ (c : ℤ) →
      ((S.reflect t).C₀.filter (fun y => x ≤ y)).card + 1 ≤
        ((S.reflect t).I₀.filter (fun y => x ≤ y)).card := by
    intro x h1 h2
    change ((S.I₀.map (ProjSetup.refl t)).filter (fun y => x ≤ y)).card + 1 ≤
      ((S.C₀.map (ProjSetup.refl t)).filter (fun y => x ≤ y)).card
    rw [card_filter_map_refl, card_filter_map_refl]
    exact hh (t - x) (by change x ≤ t - cm at h2; omega) (by omega)
  have hb' : ((S.reflect t).C₀.filter (fun y => t - d ≤ y)).card =
      ((S.reflect t).I₀.filter (fun y => t - d ≤ y)).card := by
    change ((S.I₀.map (ProjSetup.refl t)).filter (fun y => t - d ≤ y)).card =
      ((S.C₀.map (ProjSetup.refl t)).filter (fun y => t - d ≤ y)).card
    rw [card_filter_map_refl, card_filter_map_refl, show t - (t - d) = d by ring]
    exact hb
  have hbC : t - d ∈ (S.reflect t).C₀ := by
    change t - d ∈ S.I₀.map (ProjSetup.refl t)
    exact ProjSetup.mem_map_refl.mpr (by simpa using hdI)
  obtain ⟨ibot, m, D, h1, h2, h3, h4, h5⟩ :=
    topData_of_component (S.reflect t) hmono' hle' c hI' hZ' (t - d) hbc hh' hb' hbC
  exact ⟨ibot, m, c, D, h1, h2, h3, rfl, h4, h5⟩

end Reflected

end SkewRibbonPeriod.Response
