/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.AmpZFlags
import SkewRibbonRecognition.Cofaces.AmpCountsH
import SkewRibbonRecognition.Cofaces.EmptyToepFlags

/-!
# The rows and columns of the extended system are the flags of `Z`, at either phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: `ampRows_eq_betaX_twoCopy`
and `ampCols_eq_betaY_twoCopy` for phases of either kind.  At the empty mark the windows are empty
and the flags of `Z` are `I ⊔ (r + I) ⊔ {2r}` and `{0} ⊔ C ⊔ (r + C)`.

* `ampRows_eq_betaX_twoCopyH`, `ampCols_eq_betaY_twoCopyH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

private theorem ex_shift'' (P : ℤ → Prop) (c e : ℤ) : (∃ i, P i ∧ c + i = e) ↔ P (e - c) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨e - c, h, by ring⟩

variable {μ : MarkedInner}

theorem ampRows_eq_betaX_twoCopyH (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.HasPhases s t) (e : ℤ) :
    e ∈ ampRows μ s ↔ (e ∈ betaX (twoCopy μ) ∧ e ≠ 2 * μ.period + s) := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hJ : IsConnectedSkew μ.E := hl.1.1
    obtain ⟨-, -, -, hsp, hr⟩ := empty_words hl hW
    subst hs0
    rw [empty_betaX_twoCopy hl hW]
    unfold ampRows fixedRowsA fixedRows privX
    rw [ampBp_eq_empty_of_width hl hv]
    simp only [Finset.image_empty, Finset.union_empty, Finset.mem_erase, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, mem_ordBm, ex_shift'', mem_betaX_iff_Xw hJ, hsp, hv,
      Nat.cast_zero]
    omega
  · exact ampRows_eq_betaX_twoCopy hl hW hca hphi e

theorem ampCols_eq_betaY_twoCopyH (hl : μ.IsLegal) (hca : μ.case = .a) {s t : ℤ}
    (hph : μ.HasPhases s t) (e : ℤ) :
    e ∈ ampCols μ t t ↔ (e ∈ betaY (twoCopy μ) ∧ e ≠ t) := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hJ : IsConnectedSkew μ.E := hl.1.1
    obtain ⟨-, -, -, hsp, hr⟩ := empty_words hl hW
    subst ht0
    rw [empty_betaY_twoCopy hl hW]
    unfold ampCols fixedColsA privY
    rw [ampCp_eq_empty_of_width hl hv]
    simp only [Finset.image_empty, Finset.union_empty, Finset.mem_erase, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, mem_ordCm, ex_shift'', mem_betaY_iff_Yw hJ, hsp, hv,
      Nat.cast_zero]
    omega
  · exact ampCols_eq_betaY_twoCopy hl hW hca hphi e

end SkewRibbonRecognition
