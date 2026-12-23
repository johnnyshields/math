-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/Lists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/Lists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/Lists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.BetaHeights
import SkewGluing.CellProfile

/-!
# Connected diagrams from beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`prop:noncell-realization`, the
construction of `J` from `X_J = X_{J_0} ⊔ Z_ρ`, `Y_J = Y_{J_0} ⊔ Z_ρ`).

Two strictly decreasing lists `ξ`, `ζ` form the beta lists of a profile exactly when `ζ` ends in
zero, `ξ` ends positive, and the height `#{ζ ≤ j} - #{ξ ≤ j}` is positive on `0 ≤ j < ξ₀`
(`exists_profile_of_height`, `height_pos_of_profile`).  Adjoining a common set `Z ⊆ {1, …, R - 1}`
of new betas disjoint from both lists leaves every height unchanged, so `J_0` of span `R` is
enlarged to a connected `J` of span `R` (`exists_connected_of_lists`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

section Counts

variable {n : ℕ}

/-- For a strictly decreasing list, the indices exceeding `j` form an initial segment. -/
theorem lt_iff_lt_card {f : Fin (n + 1) → ℤ} (hf : StrictAnti f) (j : ℤ) (i : Fin (n + 1)) :
    j < f i ↔ i.val < (Finset.univ.filter fun k => j < f k).card := by
  set S := Finset.univ.filter fun k : Fin (n + 1) => j < f k with hS
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hi (hf.antitone (Finset.mem_Iic.mp hk))
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hn
    have hsub : S ⊆ Finset.Iio i := by
      intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Iio]
      by_contra hki
      push Not at hki
      exact hn (lt_of_lt_of_le hk (hf.antitone hki))
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at this
    omega

/-- The height of the beta lists of two strictly decreasing sequences, by counting the indices
above `j`. -/
theorem height_image {f g : Fin (n + 1) → ℤ} (hf : StrictAnti f) (hg : StrictAnti g) (j : ℤ) :
    height (Finset.univ.image f) (Finset.univ.image g) j =
      ((Finset.univ.filter fun k => j < f k).card : ℤ) -
        (Finset.univ.filter fun k => j < g k).card := by
  have key : ∀ {h : Fin (n + 1) → ℤ}, StrictAnti h →
      (((Finset.univ.image h).filter (· ≤ j)).card : ℤ) =
        (n + 1 : ℤ) - (Finset.univ.filter fun k => j < h k).card := by
    intro h hh
    have h1 : ((Finset.univ.image h).filter (· ≤ j)).card =
        (Finset.univ.filter fun k => h k ≤ j).card := by
      rw [Finset.filter_image]
      exact Finset.card_image_of_injective _ hh.injective
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (fun k => h k ≤ j)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at h2
    rw [h1]
    omega
  unfold height
  rw [key hf, key hg]
  ring

/-- **Heights of a profile.**  The beta lists of a profile have positive height on `0 ≤ j < ξ₀`. -/
theorem height_pos_of_profile (P : Profile n) {j : ℤ} (hj0 : 0 ≤ j) (hj : j < P.xi 0) :
    0 < height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) j := by
  rw [height_image P.xi_strictAnti P.zeta_strictAnti]
  set mX := (Finset.univ.filter fun k => j < P.xi k).card with hmX
  set T := Finset.univ.filter fun k => j < P.zeta k with hT
  have h0 : 0 < mX := by
    have := (lt_iff_lt_card P.xi_strictAnti j 0).mp hj
    simpa only [Fin.val_zero] using this
  have hsub : T.image Fin.val ⊆ Finset.range (mX - 1) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]
    by_cases hin : i.val < n
    · have hle := P.zeta_le_xi_succ ⟨i.val, hin⟩
      have h1 : j < P.xi (⟨i.val, hin⟩ : Fin n).succ := lt_of_lt_of_le hi hle
      have := (lt_iff_lt_card P.xi_strictAnti j _).mp h1
      simp only [Fin.val_succ] at this
      omega
    · exfalso
      have : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst this
      rw [P.zeta_last] at hi
      omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at this
  simp only [Finset.card_range] at this
  omega

/-- **Feasibility from heights.**  Strictly decreasing lists with `ζ_last = 0`, `ξ_last > 0` and
positive height on `0 ≤ j < ξ₀` satisfy `ζ_i ≤ ξ_{i+1}`. -/
theorem zeta_le_xi_succ_of_height {ξ ζ : Fin (n + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hlast : 0 < ξ (Fin.last n))
    (hh : ∀ j : ℤ, 0 ≤ j → j < ξ 0 →
      0 < height (Finset.univ.image ξ) (Finset.univ.image ζ) j) (i : Fin n) :
    ζ i.castSucc ≤ ξ i.succ := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ξ i.succ := lt_of_lt_of_le hlast (hξ.antitone (Fin.le_last _))
  have hlt : ξ i.succ < ξ 0 := hξ (Fin.succ_pos i)
  have h := hh _ hpos.le hlt
  rw [height_image hξ hζ] at h
  have h1 := (not_congr (lt_iff_lt_card hξ (ξ i.succ) i.succ)).mp (lt_irrefl _)
  have h2 := (lt_iff_lt_card hζ (ξ i.succ) i.castSucc).mp hcon
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  omega

/-- **Profiles from beta lists.**  Finite sets `X`, `Y` of the same cardinality `n + 1`, with
`Y` nonnegative and containing `0`, `X` positive with maximum `R`, and positive height on
`0 ≤ j < R`, are the beta lists of a profile whose top beta is `R`. -/
theorem exists_profile_of_height {X Y : Finset ℤ} {n : ℕ} (hX : X.card = n + 1)
    (hY : Y.card = n + 1) (hY0 : 0 ∈ Y) (hYnn : ∀ y ∈ Y, 0 ≤ y) (hXpos : ∀ x ∈ X, 0 < x) {R : ℤ}
    (hR : R ∈ X) (hXle : ∀ x ∈ X, x ≤ R)
    (hh : ∀ j : ℤ, 0 ≤ j → j < R → 0 < height X Y j) :
    ∃ P : Profile n, Finset.univ.image P.xi = X ∧ Finset.univ.image P.zeta = Y ∧ P.xi 0 = R := by
  let eX := X.orderEmbOfFin hX
  let eY := Y.orderEmbOfFin hY
  let ξ : Fin (n + 1) → ℤ := fun i => eX (Fin.rev i)
  let ζ : Fin (n + 1) → ℤ := fun i => eY (Fin.rev i)
  have hξ : StrictAnti ξ := fun a b hab => eX.strictMono (Fin.rev_lt_rev.mpr hab)
  have hζ : StrictAnti ζ := fun a b hab => eY.strictMono (Fin.rev_lt_rev.mpr hab)
  have imgX : Finset.univ.image ξ = X := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem X hX _
    · intro hx
      have : x ∈ Set.range eX := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, hk⟩ := this
      exact ⟨Fin.rev k, by simp [ξ, hk]⟩
  have imgY : Finset.univ.image ζ = Y := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem Y hY _
    · intro hx
      have : x ∈ Set.range eY := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, hk⟩ := this
      exact ⟨Fin.rev k, by simp [ζ, hk]⟩
  have hξ0 : ξ 0 = R := by
    apply le_antisymm (hXle _ (imgX ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    obtain ⟨i, hi⟩ := Finset.mem_image.mp (imgX.symm ▸ hR)
    rw [← hi.2]
    exact hξ.antitone (Fin.zero_le _)
  have hζl : ζ (Fin.last n) = 0 := by
    have hm : ζ (Fin.last n) ∈ Y := imgY ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    apply le_antisymm _ (hYnn _ hm)
    obtain ⟨i, hi⟩ := Finset.mem_image.mp (imgY.symm ▸ hY0)
    rw [← hi.2]
    exact hζ.antitone (Fin.le_last _)
  have hξl : 0 < ξ (Fin.last n) :=
    hXpos _ (imgX ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hhh : ∀ j : ℤ, 0 ≤ j → j < ξ 0 →
      0 < height (Finset.univ.image ξ) (Finset.univ.image ζ) j := by
    intro j h0 h1
    rw [imgX, imgY]
    exact hh j h0 (hξ0 ▸ h1)
  let B : Profile.BetaPair n :=
    { xi := ξ, zeta := ζ, xi_strictAnti := hξ, zeta_strictAnti := hζ, zeta_last := hζl
      zeta_le_xi_succ := zeta_le_xi_succ_of_height hξ hζ hξl hhh, xi_last_pos := hξl }
  refine ⟨Profile.ofBetaPair B, ?_, ?_, ?_⟩
  · have := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv B)
    simp only [Profile.equivBetaPair, Profile.toBetaPair] at this
    rw [this]; exact imgX
  · have := congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv B)
    simp only [Profile.equivBetaPair, Profile.toBetaPair] at this
    rw [this]; exact imgY
  · have := congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv B)
    simp only [Profile.equivBetaPair, Profile.toBetaPair] at this
    rw [this]; exact hξ0

end Counts

/-- Adjoining a common set of betas, disjoint from both lists, leaves every height unchanged. -/
theorem height_union_common (X Y Z : Finset ℤ) (hX : Disjoint X Z) (hY : Disjoint Y Z) (k : ℤ) :
    height (X ∪ Z) (Y ∪ Z) k = height X Y k := by
  unfold height
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hX),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hY)]
  push_cast
  ring

/-- The beta list `X` (the `ξ` values) of a connected skew diagram, in its normalized frame. -/
noncomputable def betaX (D : Diagram) : Finset ℤ := Finset.univ.image (cellProfile D).2.xi

/-- The beta list `Y` (the `ζ` values) of a connected skew diagram, in its normalized frame. -/
noncomputable def betaY (D : Diagram) : Finset ℤ := Finset.univ.image (cellProfile D).2.zeta

theorem betaX_cells {n : ℕ} (P : Profile n) : betaX P.cells = Finset.univ.image P.xi := by
  have := congrArg (fun a : AnyProfile => Finset.univ.image a.2.xi) (cellProfile_cells P)
  exact this

theorem betaY_cells {n : ℕ} (P : Profile n) : betaY P.cells = Finset.univ.image P.zeta := by
  have := congrArg (fun a : AnyProfile => Finset.univ.image a.2.zeta) (cellProfile_cells P)
  exact this

/-- **The diagram of the enlarged lists** (`prop:noncell-realization`).  For a connected `J₀` of
span `R` and a set `Z ⊆ {1, …, R - 1}` disjoint from both beta lists of `J₀`, the lists
`X_{J₀} ⊔ Z`, `Y_{J₀} ⊔ Z` are the beta lists of a connected skew diagram of span `R`. -/
theorem exists_connected_of_lists {J₀ : Diagram} (hJ : IsConnectedSkew J₀) {R : ℕ}
    (hR : span J₀ = R) {Z : Finset ℤ} (hZ : ∀ z ∈ Z, 1 ≤ z ∧ z < R)
    (hZX : Disjoint (betaX J₀) Z) (hZY : Disjoint (betaY J₀) Z) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧ betaX J = betaX J₀ ∪ Z ∧
      betaY J = betaY J₀ ∪ Z := by
  obtain ⟨v, hv⟩ := hJ.exists_translate_cells
  set P0 := (cellProfile J₀).2 with hP0
  have hspan : (R : ℤ) = P0.xi 0 := by
    have e : span J₀ = span P0.cells := by
      conv_lhs => rw [hv]
      exact span_translate ..
    rw [← hR, e]
    exact P0.span_cells
  have hX0 : (betaX J₀).card = (cellProfile J₀).1 + 1 := by
    unfold betaX
    rw [Finset.card_image_of_injective _ P0.xi_strictAnti.injective]
    simp
  have hY0 : (betaY J₀).card = (cellProfile J₀).1 + 1 := by
    unfold betaY
    rw [Finset.card_image_of_injective _ P0.zeta_strictAnti.injective]
    simp
  have hXc : (betaX J₀ ∪ Z).card = ((cellProfile J₀).1 + Z.card) + 1 := by
    rw [Finset.card_union_of_disjoint hZX, hX0]; ring
  have hYc : (betaY J₀ ∪ Z).card = ((cellProfile J₀).1 + Z.card) + 1 := by
    rw [Finset.card_union_of_disjoint hZY, hY0]; ring
  obtain ⟨P, hPX, hPY, hP0'⟩ := exists_profile_of_height (X := betaX J₀ ∪ Z) (Y := betaY J₀ ∪ Z)
    hXc hYc
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, P0.zeta_last⟩))
    (by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact P0.zeta_nonneg i
      · have := hZ y hy; omega)
    (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact P0.xi_pos i
      · have := hZ x hx; omega)
    (R := (R : ℤ))
    (by
      rw [hspan]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
    (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        rw [hspan]
        exact P0.xi_strictAnti.antitone (Fin.zero_le _)
      · have := hZ x hx; omega)
    (by
      intro j h0 h1
      rw [height_union_common _ _ _ hZX hZY]
      rw [hspan] at h1
      exact height_pos_of_profile P0 h0 h1)
  refine ⟨P.cells, P.isConnectedSkew_cells, ?_, ?_, ?_⟩
  · have := P.span_cells
    omega
  · rw [betaX_cells, hPX]
  · rw [betaY_cells, hPY]


end SkewRibbonPeriod
