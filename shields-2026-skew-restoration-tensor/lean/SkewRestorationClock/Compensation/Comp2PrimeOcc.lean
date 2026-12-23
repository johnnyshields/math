/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrimeOcc.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersRel

/-!
# The prime of an occurrence is linear in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Calibration on the pitch grid» (`lem:calibration`): "Take a maximum prime with
monic `f`".

For the border data `MateData f s` of occurrences of a prime `f` of span `s` (the data of a
`ProfileOcc`) whose occurrence minors are `± f` (the hypothesis `hocc` of `proper_relation`), the
prime is `f = c h_s + r` with `c ≠ 0` and `c`, `r` free of `h_s` (`prime_linear_of_mate`).  This is
the form consumed by `Compensation.eq_zero_of_letterFree_of_fSmall_gen`, with `c = ± ∂_{h_s} f`
(`corner_coeff`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Windows MvPolynomial Finset

/-- **The prime of an occurrence is `c h_s + r`.** -/
theorem prime_linear_of_mate {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 0 < D.r)
    (htop : s.toPNat' ∈ f.vars)
    (hocc : ∀ k, k < D.r → ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f) :
    ∃ c' r' : Lambda, f = c' * X s.toPNat' + r' ∧ c' ≠ 0 ∧ s.toPNat' ∉ c'.vars ∧
      s.toPNat' ∉ r'.vars := by
  classical
  obtain ⟨ε, hε⟩ := hocc 0 hr
  have hlt := D.data.open_lt 0 hr
  have hℓ : (s.toPNat' : ℕ) = D.e 0 - D.a (0 + 1) := by
    have := D.e_eq 0 hr
    rw [Nat.toPNat'_coe, if_pos hs]
    omega
  have hei : D.e 0 ∉ D.Qr := D.data.e_not_mem 0 (by omega)
  have hai : D.a (0 + 1) ∉ D.Qc := D.data.a_not_mem (0 + 1) (by omega)
  have he : ∀ w ∈ window D.Qr (D.a (0 + 1)) (D.e 0 + 1), w < D.e 0 := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have ha : ∀ w ∈ window D.Qc (D.a (0 + 1)) (D.e 0 + 1), D.a (0 + 1) < w := by
    intro w hw
    simp only [window, above, mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  have hocc' : bd toep (insert (D.e 0) (window D.Qr (D.a (0 + 1)) (D.e 0 + 1)))
      (insert (D.a (0 + 1)) (window D.Qc (D.a (0 + 1)) (D.e 0 + 1))) = ((ε : ℤ) : Lambda) * f := by
    rw [← hε]
    unfold occMinor
    rw [window_insert_row hlt.le, window_insert_col hlt.le]
  obtain ⟨R, hRs, hmins, hdec⟩ := toep_border_decomp (rfl : (window D.Qr (D.a (0 + 1))
    (D.e 0 + 1)).card = _) (D.occ_window_card hr).symm he ha hlt s.toPNat' hℓ
  have hfree : ∀ {p : Lambda}, p ∈ supported ℚ (LeSet (((D.e 0 - D.a (0 + 1) : ℕ) : ℤ) - 1)) →
      s.toPNat' ∉ p.vars := by
    intro p hp hv
    have := (mem_supported.1 hp) (Finset.mem_coe.2 hv)
    simp only [LeSet, Set.mem_ofPred_eq] at this
    omega
  set n := (window D.Qr (D.a (0 + 1)) (D.e 0 + 1)).card
  set m0 := bd toep (window D.Qr (D.a (0 + 1)) (D.e 0 + 1)) (window D.Qc (D.a (0 + 1)) (D.e 0 + 1))
  have hsgn : s.toPNat' ∉ ((-1 : Lambda) ^ n).vars := by
    obtain ⟨v, hv⟩ := Sg.neg_one_pow (n := n)
    rw [← hv]; exact free_unit _ v
  have hεfree : s.toPNat' ∉ ((ε : ℤ) : Lambda).vars := free_unit _ ε
  have hε2 : ((ε : ℤ) : Lambda) * ((ε : ℤ) : Lambda) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have hf : f = ((ε : ℤ) : Lambda) * ((-1) ^ n * m0) * X s.toPNat' + ((ε : ℤ) : Lambda) * R := by
    have h1 := congrArg (fun z => ((ε : ℤ) : Lambda) * z) hocc'
    rw [hdec] at h1
    linear_combination (-1 : Lambda) * h1 - f * hε2
  have hc0 : s.toPNat' ∉ (((ε : ℤ) : Lambda) * ((-1) ^ n * m0)).vars :=
    free_mul hεfree (free_mul hsgn (hfree hmins))
  have hr0 : s.toPNat' ∉ (((ε : ℤ) : Lambda) * R).vars := free_mul hεfree (hfree hRs)
  refine ⟨((ε : ℤ) : Lambda) * ((-1) ^ n * m0), ((ε : ℤ) : Lambda) * R, hf, ?_, hc0, hr0⟩
  intro h0
  have : f = ((ε : ℤ) : Lambda) * R := by rw [hf, h0]; ring
  exact hr0 (this ▸ htop)

end SkewRestorationClock.Compensation
