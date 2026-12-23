-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/SourceLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ProbeLists

/-!
# The section diagram from the residue class of the source lists

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`): "Define `X_J = {(x - ρ)/q : x ∈ X_E, x ≡ ρ (mod q)}` ...
`X_J = X_{J₀} ⊔ Z_ρ` ... The sorted lists are weakly feasible and reconstruct a connected skew
diagram `J` of span `R`."

`ResidueData q R J₀ E` records what the core quotient `E₀ = J₀ ∘_{η₀} U₀` and the restored common
betas `Z_E = X_E ∩ Y_E` say about the residue class `0 mod q` of the full source lists of `E`: its
entries are the common betas and the entries `q X_{J₀}`, `q Y_{J₀}` of the core, and no core entry
is a beta of the other list.  `exists_section_diagram` builds the connected `J` of span `R` whose
beta lists are exactly the residue class of `E` divided by `q`, with the common part
`Z_ρ ⊆ {1, …, R - 1}` of the paper.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The top beta of a connected diagram is its span. -/
theorem xi_zero_eq_span {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).2.xi 0 = (span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have e : span D = span (cellProfile D).2.cells := by
    conv_lhs => rw [hv]
    exact span_translate ..
  rw [e]
  exact ((cellProfile D).2.span_cells).symm

/-- Every `X`-beta of a connected diagram is positive and at most its span. -/
theorem betaX_bounds {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ} (hx : x ∈ betaX D) :
    0 < x ∧ x ≤ span D := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨(cellProfile D).2.xi_pos i, ?_⟩
  rw [← xi_zero_eq_span hD]
  exact (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le _)

/-- Every `Y`-beta of a connected diagram is nonnegative and below its span. -/
theorem betaY_bounds {D : Diagram} (hD : IsConnectedSkew D) {y : ℤ} (hy : y ∈ betaY D) :
    0 ≤ y ∧ y < span D := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  refine ⟨(cellProfile D).2.zeta_nonneg i, ?_⟩
  rw [← xi_zero_eq_span hD]
  have h1 := (cellProfile D).2.r_pos i
  have h2 := (cellProfile D).2.xi_sub_zeta i
  have h3 : (cellProfile D).2.xi i ≤ (cellProfile D).2.xi 0 :=
    (cellProfile D).2.xi_strictAnti.antitone (Fin.zero_le _)
  omega

/-- **The residue class `0 mod q` of the source lists of `E`** (the output of the list analysis
that `exists_section_diagram` consumes).  The connected core quotient `J₀` has span `R`, the
source `E` has span `R q`, every entry of the residue class of `X_E` (`Y_E`) is a common beta or
`q` times a beta of `J₀`, every `q`-multiple of a beta of `J₀` is in the same list of `E` and in
no list of the other kind. -/
structure ResidueData (q R : ℕ) (J₀ E : Diagram) : Prop where
  hq : 0 < q
  connJ : IsConnectedSkew J₀
  spanJ : span J₀ = R
  connE : IsConnectedSkew E
  spanE : span E = R * q
  resX : ∀ x ∈ betaX E, (q : ℤ) ∣ x → x ∈ betaY E ∨ ∃ x' ∈ betaX J₀, x = q * x'
  resY : ∀ y ∈ betaY E, (q : ℤ) ∣ y → y ∈ betaX E ∨ ∃ y' ∈ betaY J₀, y = q * y'
  coreX : ∀ x' ∈ betaX J₀, (q : ℤ) * x' ∈ betaX E ∧ (q : ℤ) * x' ∉ betaY E
  coreY : ∀ y' ∈ betaY J₀, (q : ℤ) * y' ∈ betaY E ∧ (q : ℤ) * y' ∉ betaX E

namespace ResidueData

variable {q R : ℕ} {J₀ E : Diagram}

/-- The restored common betas on the selected residue, divided by `q`: `Z_ρ`. -/
noncomputable def commonRes (q : ℕ) (E : Diagram) : Finset ℤ :=
  ((betaX E ∩ betaY E).filter fun z => (q : ℤ) ∣ z).image fun z => z / q

/-- `Z_ρ ⊆ {1, …, R - 1}`. -/
theorem commonRes_range (h : ResidueData q R J₀ E) :
    ∀ z ∈ commonRes q E, 1 ≤ z ∧ z < R := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hw, hdvd⟩ := Finset.mem_filter.1 hw
  obtain ⟨hwX, hwY⟩ := Finset.mem_inter.1 hw
  obtain ⟨k, rfl⟩ := hdvd
  have hq : (0 : ℤ) < q := by exact_mod_cast h.hq
  have h1 := (betaX_bounds h.connE hwX).1
  have h2 := (betaY_bounds h.connE hwY).2
  rw [h.spanE] at h2
  push_cast at h2
  have hk : q * k / q = k := Int.mul_ediv_cancel_left _ hq.ne'
  rw [hk]
  constructor
  · by_contra hk0
    nlinarith
  · by_contra hk0
    nlinarith

/-- `Z_ρ` is disjoint from `X_{J₀}`. -/
theorem commonRes_disjoint_X (h : ResidueData q R J₀ E) : Disjoint (betaX J₀) (commonRes q E) := by
  rw [Finset.disjoint_left]
  intro x' hx' hz
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hz
  obtain ⟨hw, ⟨k, rfl⟩⟩ := Finset.mem_filter.1 hw
  have hq : (0 : ℤ) < q := by exact_mod_cast h.hq
  rw [Int.mul_ediv_cancel_left _ hq.ne'] at hwe
  subst hwe
  exact (h.coreX k hx').2 (Finset.mem_inter.1 hw).2

/-- `Z_ρ` is disjoint from `Y_{J₀}`. -/
theorem commonRes_disjoint_Y (h : ResidueData q R J₀ E) : Disjoint (betaY J₀) (commonRes q E) := by
  rw [Finset.disjoint_left]
  intro y' hy' hz
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hz
  obtain ⟨hw, ⟨k, rfl⟩⟩ := Finset.mem_filter.1 hw
  have hq : (0 : ℤ) < q := by exact_mod_cast h.hq
  rw [Int.mul_ediv_cancel_left _ hq.ne'] at hwe
  subst hwe
  exact (h.coreY k hy').2 (Finset.mem_inter.1 hw).1

end ResidueData

/-- **The section diagram** (`prop:noncell-realization`, the construction of `J`).  From the
residue data there is a connected skew diagram `J` of span `R` whose beta lists are the residue
class of the source lists divided by `q`: `X_J = X_{J₀} ⊔ Z_ρ`, `Y_J = Y_{J₀} ⊔ Z_ρ`, with
`Z_ρ ⊆ {1, …, R - 1}` the restored common betas. -/
theorem exists_section_diagram {q R : ℕ} {J₀ E : Diagram} (h : ResidueData q R J₀ E) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧
      betaX J = betaX J₀ ∪ ResidueData.commonRes q E ∧
      betaY J = betaY J₀ ∪ ResidueData.commonRes q E ∧
      (∀ x : ℤ, x ∈ betaX J ↔ ∃ w ∈ betaX E, (q : ℤ) ∣ w ∧ x = w / q) ∧
      (∀ y : ℤ, y ∈ betaY J ↔ ∃ w ∈ betaY E, (q : ℤ) ∣ w ∧ y = w / q) := by
  obtain ⟨J, hJ, hspan, hX, hY⟩ := exists_connected_of_lists h.connJ h.spanJ
    h.commonRes_range h.commonRes_disjoint_X h.commonRes_disjoint_Y
  have hq : (0 : ℤ) < q := by exact_mod_cast h.hq
  refine ⟨J, hJ, hspan, hX, hY, fun x => ?_, fun y => ?_⟩
  · rw [hX, Finset.mem_union]
    constructor
    · rintro (hx | hx)
      · exact ⟨q * x, (h.coreX x hx).1, ⟨x, rfl⟩, (Int.mul_ediv_cancel_left _ hq.ne').symm⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hw, hd⟩ := Finset.mem_filter.1 hw
        exact ⟨w, (Finset.mem_inter.1 hw).1, hd, rfl⟩
    · rintro ⟨w, hw, hd, rfl⟩
      rcases h.resX w hw hd with hwY | ⟨x', hx', rfl⟩
      · right
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hw, hwY⟩, hd⟩, rfl⟩
      · left
        rwa [Int.mul_ediv_cancel_left _ hq.ne']
  · rw [hY, Finset.mem_union]
    constructor
    · rintro (hy | hy)
      · exact ⟨q * y, (h.coreY y hy).1, ⟨y, rfl⟩, (Int.mul_ediv_cancel_left _ hq.ne').symm⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hw, hd⟩ := Finset.mem_filter.1 hw
        exact ⟨w, (Finset.mem_inter.1 hw).2, hd, rfl⟩
    · rintro ⟨w, hw, hd, rfl⟩
      rcases h.resY w hw hd with hwX | ⟨y', hy', rfl⟩
      · right
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hwX, hw⟩, hd⟩, rfl⟩
      · left
        rwa [Int.mul_ediv_cancel_left _ hq.ne']

end SkewRibbonPeriod
