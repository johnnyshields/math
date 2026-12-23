/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersRel

/-!
# A prime of an occurrence divides the proper determinant

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`sec:cell`, "Match each occurrence with a source component of the same function").

`dvd_properDet_of_occ`: if a profile `P` has an occurrence `O : ProfileOcc P f s` of a prime `f`
with `∂_s f ∉ (f)`, then `f` divides the proper determinant `det (h_{ξ_{i+1} - ζ_j})` of `P`
(`proper_relation`: `det · (∂_s f)^r = σ Q f^r`).  `dvd_properDet_of_mate`: for a profile `PF` with
the same Schur function and span as `P`, `f` divides the proper determinant of `PF`
(`pderiv_schur_top`: the proper determinant is `± ∂ s / ∂ h_{ξ₀}`).

So a mate with an occurrence of a prime `f` of span `s` forces `f ∣ det proper (PF)`.  For a row strip
source `PF = ω ∘ R` the census `scripts/census_row_strip_content.py` finds that the content of the
proper determinant with respect to the letters above `s = p + w` lies in `Q[h_1, …, h_w]`, so
no prime of span `p + w` divides it (finite census); the Lean statement that would close it is
`¬ f ∣ properDet (ω ∘ R)` for `f` of span `p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows MvPolynomial

theorem dvd_properDet_of_occ {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O : ProfileOcc P f s) :
    f ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  obtain ⟨σ, -, h⟩ := O.mate.proper_relation hs (fun k hk => O.mate_occ_eq hk)
  rw [O.mate_proper] at h
  have hr : O.mate.r ≠ 0 := Nat.pos_iff_ne_zero.mp O.r_pos
  have h1 : f ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det *
      (pderiv s.toPNat' f) ^ O.mate.r := by
    rw [h]
    exact Dvd.dvd.mul_left (dvd_pow_self f hr) _
  rcases hf.dvd_or_dvd h1 with h2 | h2
  · exact h2
  · exact absurd (Ideal.mem_span_singleton.2 (hf.dvd_of_dvd_pow h2)) hd

/-- **A mate with an occurrence of a prime `f` forces `f ∣ det proper (PF)`.**  `PF` and `P` have
the same Schur function and the same span. -/
theorem dvd_properDet_of_mate {n n' : ℕ} {PF : Profile n} {P : Profile n'} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O : ProfileOcc P f s)
    (hS : PF.schur = P.schur) (hm : P.xi 0 = PF.xi 0) :
    f ∣ (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det := by
  have h1 := dvd_properDet_of_occ hf hs hd O
  have hb : betaDet (fun i : Fin n' => P.xi i.succ) (fun i : Fin n' => P.zeta i.castSucc) =
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := rfl
  have hb' : betaDet (fun i : Fin n => PF.xi i.succ) (fun i : Fin n => PF.zeta i.castSucc) =
      (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det := rfl
  have e : PF.topVar = P.topVar := PNat.eq (by
    have h1 := PF.topVar_coe
    have h2 := P.topVar_coe
    omega)
  have h2 := PF.pderiv_schur_top
  have h3 := P.pderiv_schur_top
  rw [hS, e] at h2
  have h2' := h2.symm.trans h3
  rw [hb, hb'] at h2'
  -- (-1)^n' * det P = (-1)^n * det PF
  have hu : IsUnit ((-1 : Lambda) ^ n) := (isUnit_one.neg).pow n
  have h4 : (-1 : Lambda) ^ n * (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det =
      (-1) ^ n' * (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
    rw [← hb, ← hb']; exact h2'
  have h5 : f ∣ (-1 : Lambda) ^ n * (jtMatrix (PF.xi ∘ Fin.succ) (PF.zeta ∘ Fin.castSucc)).det := by
    rw [h4]; exact Dvd.dvd.mul_left h1 _
  exact (hu.dvd_mul_left).1 h5

end SkewRestorationClock.Cell
