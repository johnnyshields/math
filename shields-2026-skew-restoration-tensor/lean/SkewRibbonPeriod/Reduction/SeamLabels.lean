-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamLabels.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamLabels.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamLabels.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamBeta

/-!
# The block labels of the top-degree matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "Group marked residues `≤ u`
and private residues `> u`.  The marked-to-private block is zero, and the private block is band
triangular with its actual diagonal blocks."  The marked part is cut once more: the rows of the
bottom cap, without the column `0`, and the columns of the top cap, without the row `L g + u`, are
separated from the seam block, which carries every internal band together with the row `L g + u`
and the column `0`.

For row betas `β ≤ L g + u` and column betas `γ < L g + u`, `labR` and `labC` label

* a private beta of quotient `a` by `L - 1 - a`;
* the bottom cap (quotient `0`, without the column `0`) by `L`;
* the seam (internal bands, the row `L g + u` and the column `0`) by `L + 1`;
* the top cap (quotient `L`, without the row `L g + u`) by `L + 2`.

Both labels are functions of the quotient and residue of the beta only (`labQR`), the row
`L g + u` being the top-quotient residue `u` and the column `0` the zero quotient and residue.
`topE_zero_of_lab`: the top-degree entry vanishes whenever the column label is below the row
label, so the matrix is block triangular once its columns are paired with its rows label by label.
`labR_lt`, `labC_lt`: every label is below `L + 3`.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The row label of quotient `q` and residue `r`. -/
def labRQ (u L q r : ℕ) : ℕ :=
  if u < r then L - 1 - q
  else if q = 0 then L
  else if q = L ∧ r ≠ u then L + 2
  else L + 1

/-- The column label of quotient `q` and residue `r`. -/
def labCQ (u L q r : ℕ) : ℕ :=
  if u < r then L - 1 - q
  else if q = 0 ∧ r = 0 then L + 1
  else if q = 0 then L
  else if q = L then L + 2
  else L + 1

/-- The row label. -/
def labR (g u L v : ℕ) : ℕ := labRQ u L (v / g) (v % g)

/-- The column label. -/
def labC (g u L v : ℕ) : ℕ := labCQ u L (v / g) (v % g)

theorem labR_lt (g u L v : ℕ) : labR g u L v < L + 3 := by
  unfold labR labRQ; generalize v / g = q; split_ifs <;> omega

theorem labC_lt (g u L v : ℕ) : labC g u L v < L + 3 := by
  unfold labC labCQ; generalize v / g = q; split_ifs <;> omega

/-- A quotient and a low residue are a window. -/
theorem quot_res_iff {g u a v : ℕ} (hu : u < g) :
    (v / g = a ∧ v % g ≤ u) ↔ (a * g ≤ v ∧ v ≤ a * g + u) := by
  have hg : 0 < g := by omega
  have h1 := Nat.div_add_mod v g
  have h2 := Nat.mod_lt v hg
  constructor
  · rintro ⟨rfl, h⟩
    have : g * (v / g) = v / g * g := by ring
    omega
  · rintro ⟨h3, h4⟩
    have hq : v / g = a := Nat.div_eq_of_lt_le (by omega) (by
      have : (a + 1) * g = a * g + g := by ring
      omega)
    refine ⟨hq, ?_⟩
    rw [hq] at h1
    have : g * a = a * g := by ring
    omega

/-- The quotient and residue of a beta below `L g + u`. -/
theorem qr_facts {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) :
    v / g ≤ L ∧ (v / g = L → v % g ≤ u) ∧ (v = L * g + u ↔ v / g = L ∧ v % g = u) ∧
      (v = 0 ↔ v / g = 0 ∧ v % g = 0) := by
  have hg : 0 < g := by omega
  have hq : v / g ≤ L := by
    have : v / g ≤ (L * g + u) / g := Nat.div_le_div_right hv
    rwa [band_div hu] at this
  have e := Nat.div_add_mod v g
  refine ⟨hq, fun h => ?_, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rw [h] at e
    have : g * L = L * g := by ring
    omega
  · subst h; exact ⟨band_div hu, band_mod hu⟩
  · rw [h1, h2] at e
    have : g * L = L * g := by ring
    omega
  · subst h; simp
  · rw [h1, h2] at e; simpa using e.symm

theorem private_quot_lt' {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (h : u < v % g) :
    v / g < L :=
  private_band_lt hu hv (by omega)

variable {K : Type*} [Field K]

/-- **The top-degree entry by quotient and residue.**  It vanishes above the band, at a residue
inversion, and below the band away from the port difference `u`. -/
theorem topE_zero_qr {g u : ℕ} (lo x : ℕ → K) {β γ : ℕ} (hg : 0 < g)
    (h : β / g < γ / g ∨ β % g < γ % g ∨ (γ / g < β / g ∧ β % g - γ % g ≠ u)) :
    topE g u lo x β γ = 0 := by
  rcases h with h | h | ⟨hq, hne⟩
  · exact topE_zero_of_band g u lo x hg h
  · exact topE_zero_of_residue g u lo x h
  · by_cases hlt : β % g < γ % g
    · exact topE_zero_of_residue g u lo x hlt
    · have e1 := Nat.div_add_mod β g
      have e2 := Nat.div_add_mod γ g
      have eβ : β = β / g * g + β % g := by rw [mul_comm]; exact e1.symm
      have eγ : γ = γ / g * g + γ % g := by rw [mul_comm]; exact e2.symm
      rw [eβ, eγ, topE_split lo x (Nat.mod_lt _ hg) (Nat.mod_lt _ hg) (by omega) hq, if_neg hne]

/-- **The top-degree entry vanishes below the label order.** -/
theorem topE_zero_of_lab {g u L : ℕ} (lo x : ℕ → K) (hu : u < g) (hL : 0 < L) {β γ : ℕ}
    (hβ : β ≤ L * g + u) (hγ : γ < L * g + u) (h : labC g u L γ < labR g u L β) :
    topE g u lo x β γ = 0 := by
  have hg : 0 < g := by omega
  refine topE_zero_qr lo x hg ?_
  obtain ⟨hqb, hqbL, -, -⟩ := qr_facts hu hβ
  obtain ⟨hqc, hqcL, hγe, -⟩ := qr_facts hu hγ.le
  have hγL : γ / g = L → γ % g < u := fun hq => by
    have := hqcL hq
    by_contra hc
    exact (show γ ≠ L * g + u by omega) (hγe.mpr ⟨hq, by omega⟩)
  have hrb := Nat.mod_lt β hg
  have hrc := Nat.mod_lt γ hg
  unfold labC labR labCQ labRQ at h
  generalize β / g = qb at *
  generalize β % g = rb at *
  generalize γ / g = qc at *
  generalize γ % g = rc at *
  split_ifs at h <;> omega

/-! ### The labels as quotient-residue conditions -/

theorem labR_private_iff {g u L v a : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (ha : a < L) :
    labR g u L v = L - 1 - a ↔ (u < v % g ∧ v / g = a) := by
  obtain ⟨hq, -, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labR labRQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

theorem labC_private_iff {g u L v a : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (ha : a < L) :
    labC g u L v = L - 1 - a ↔ (u < v % g ∧ v / g = a) := by
  obtain ⟨hq, -, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labC labCQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

theorem labR_bot_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labR g u L v = L ↔ (v / g = 0 ∧ v % g ≤ u) := by
  obtain ⟨hq, -, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labR labRQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

theorem labC_bot_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labC g u L v = L ↔ (v / g = 0 ∧ v % g ≤ u ∧ v % g ≠ 0) := by
  obtain ⟨hq, -, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labC labCQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

theorem labR_top_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labR g u L v = L + 2 ↔ (v / g = L ∧ v % g < u) := by
  obtain ⟨hq, hqL, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labR labRQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

theorem labC_top_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labC g u L v = L + 2 ↔ (v / g = L ∧ v % g ≤ u) := by
  obtain ⟨hq, hqL, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labC labCQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

/-- The seam rows: an internal marked beta, or the row `L g + u`. -/
theorem labR_seam_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labR g u L v = L + 1 ↔
      (v % g ≤ u ∧ ((1 ≤ v / g ∧ v / g < L) ∨ (v / g = L ∧ v % g = u))) := by
  obtain ⟨hq, hqL, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labR labRQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

/-- The seam columns: an internal marked beta, or the column `0`. -/
theorem labC_seam_iff {g u L v : ℕ} (hu : u < g) (hv : v ≤ L * g + u) (hL : 0 < L) :
    labC g u L v = L + 1 ↔
      (v % g ≤ u ∧ ((1 ≤ v / g ∧ v / g < L) ∨ (v / g = 0 ∧ v % g = 0))) := by
  obtain ⟨hq, hqL, -, -⟩ := qr_facts hu hv
  have hp : u < v % g → v / g < L := fun h => private_quot_lt' hu hv h
  unfold labC labCQ
  generalize v / g = q at *
  generalize v % g = r at *
  split_ifs <;> omega

end SkewRibbonPeriod
