/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellRegular.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCellEnd
import SkewRestorationClock.Cell.CopyFreeHead

/-!
# The regularity hypotheses of the terminal child are automatic

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t`).

`letterFree_padded_lt`: the entries of a padded inverse of a selection whose entries `h_{i - c}` have
index below `S` are free of `h_S` (`Cell.letterFree_padded` for an arbitrary size).  For the board of
`ω ∘ A` of span `S` (rows below `S`, columns `≥ 1`) and for the strip truncated to `[0, S]` (rows
`≤ S`, columns `≥ 1`), the index is `≤ S - 1`: so the regularity hypotheses `hentc`, `hlocs`, `hα` of
`cellChild` hold for every prime with `h_S` in it (`cellChild'`).  What remains of `cellChild` is the
nesting of the selections, the cut of the strip, and the smallness of the terminal value
(`fsmall_chidef`: it is `f / c` with `c` free of `h_S`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

/-- **Entries of a padded inverse are free of the pole letter** when every entry `h_{i - c}` of the selected square has index below `S`. -/
theorem letterFree_padded_lt {S : ℕ+} {w : ℕ}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I)
    (hb : ∀ i ∈ I, ∀ c ∈ C, (i : ℕ) < (c : ℕ) + (S : ℕ)) (x y : Fin (w + 1)) :
    LetterFree S (L x y) := by
  classical
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ I
    · let M : Matrix I C LambdaField := Matrix.of fun i c => mulMat w jtSeries i c
      let N : Matrix C I LambdaField := Matrix.of fun c i => L c i
      have hNM : N * M = 1 := by
        ext c c'
        rw [Matrix.mul_apply, Matrix.one_apply]
        have := hL.left c c.2 c' c'.2
        rw [← Finset.sum_coe_sort I] at this
        simp only [N, M, Matrix.of_apply]
        rw [this]
        have e : ((c : Fin (w + 1)) = c') ↔ c = c' := Subtype.ext_iff.symm
        simp only [e]
      have hinj : Function.Injective M.mulVec := by
        intro v v' h
        have := congrArg N.mulVec h
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      have hM : ∀ e i, LetterFree S (M e i) := by
        intro e i
        simp only [M, Matrix.of_apply, mulMat_apply]
        split_ifs with h
        · exact letterFree_jt (by have := hb e e.2 i i.2; omega)
        · exact LetterFree.zero
      have hb : ∀ e : I, LetterFree S ((fun e : I => if (e : Fin (w + 1)) = y then (1 : LambdaField)
          else 0) e) := fun e => by
        simp only; split_ifs
        · exact LetterFree.one
        · exact LetterFree.zero
      have key := LetterFree.solution (S := S) M hM hinj (b := fun e : I =>
          if (e : Fin (w + 1)) = y then (1 : LambdaField) else 0) hb
        (x := fun c : C => L c y) (by
          funext e
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
          have := hL.right e e.2 y hy
          rw [← Finset.sum_coe_sort C] at this
          exact this) ⟨x, hx⟩
      exact key
    · rw [hL.col_eq_zero x y hy]; exact LetterFree.zero
  · rw [hL.row_eq_zero x hx y]; exact LetterFree.zero


/-- `f / c` is small when `c` is nonzero and free of the pole letter of `f`. -/
theorem fsmall_chidef {fpr c : Lambda} {Sp : ℕ+} (hSf : Sp ∈ fpr.vars) (hcS : Sp ∉ c.vars)
    (hc : c ≠ 0) :
    FSmall fpr (algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c) := by
  have hc0 : algebraMap Lambda LambdaField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).2 hc
  exact ⟨fpr, c, Ideal.mem_span_singleton_self fpr, not_dvd_of_free hSf hcS hc,
    div_mul_cancel₀ _ hc0⟩

/-- **The regularity hypotheses of `cellChild` are automatic.** -/
theorem cellChild'_regular {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N) (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    {cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    (hrS : r.val = Prof.span (cellProfile (ω.compose A)).2)
    (hcs : cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hr : r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hC : (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hI : (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    (∀ x y, FLoc fpr (bdL (ω.compose A) x y)) ∧
    LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)) ∧
    (∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r)) := by
  obtain ⟨hLs, h0s, hlasts⟩ := bdL_facts (ω.compose R)
  obtain ⟨hLc, h0c, hlastc⟩ := bdL_facts (ω.compose A)
  have hentc : ∀ x y, FLoc fpr (bdL (ω.compose A) x y) := fun x y =>
    floc_of_letterFree hSf (letterFree_padded_lt (S := Sp) hLc (fun i hi c hc => by
      have hi' : i ≠ Fin.last _ := fun h => hlastc (h ▸ hi)
      have := Fin.val_lt_last hi'
      omega) x y)
  have hLt := truncM_padded (Prof.span (cellProfile (ω.compose A)).2) hLs hcut
  have hentS : ∀ x y, FLoc fpr (truncM (Prof.span (cellProfile (ω.compose A)).2)
      (bdL (ω.compose R)) x y) := fun x y =>
    floc_of_letterFree hSf (letterFree_padded_lt (S := Sp) hLt (fun i hi c hc => by
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 : c ≠ 0 := fun h => h0s (h ▸ (Finset.mem_filter.1 hc).1)
      have h3 : 0 < c.val := Nat.pos_of_ne_zero (fun h => h2 (Fin.ext h))
      omega) x y)
  have hα : ∀ k : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1),
      k.val ≤ Prof.span (cellProfile (ω.compose A)).2 → FLoc fpr (bdL (ω.compose R) k r) := by
    intro k hk
    have := hentS k r
    simpa [truncM, hk, hrS] using this
  have hlocs : LocSeries fpr (Prof.span (cellProfile (ω.compose A)).2) (diagU (ω.compose R)) := by
    intro d hd
    have hdm : d < Prof.span (cellProfile (ω.compose R)).2 + 1 := by omega
    have e := coeff_unitU_trunc (g := jtSeries) hcut ⟨d, hdm⟩ hd
    change FLoc fpr (coeff d (unitU _ (bdL (ω.compose R)) jtSeries))
    rw [show d = ((⟨d, hdm⟩ : Fin _) : ℕ) from rfl, e]
    exact locSeries_unitU_of_entries hf hentS d (by omega)
  exact ⟨hentc, hlocs, hα⟩


/-- **The terminal child of an outer `A` over a row strip, with the regularity hypotheses derived.**
Only the nesting of the selections, the cut of the strip, the pole letter of the prime and the
smallness of the terminal value of the board of `A` remain. -/
noncomputable def cellChild' {p N : ℕ} (fpr : Lambda) (hf : Prime fpr) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) {A R : Diagram} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hMN : span A < N) (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    {cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    (hrS : r.val = Prof.span (cellProfile (ω.compose A)).2)
    (hcs : cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hr : r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hC : (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hI : (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    ChildDlog fpr p (span A) :=
  cellChild fpr hf hω hp hA hR hspR hMN hcut hSm hrS hcs hr hC hI
    (cellChild'_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hcs hr hC hI hφ).1
    (cellChild'_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hcs hr hC hI hφ).2.1
    (cellChild'_regular fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hcs hr hC hI hφ).2.2
    hφ

/-- **A terminal outer as a `StripEnd`, with the regularity derived.** -/
noncomputable def StripEnd.ofTerminal' {p N s t : ℕ} {fpr : Lambda} (hf : Prime fpr)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N) (ha1 : 1 ≤ span A)
    (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose A)).2) (hSf : Sp ∈ fpr.vars)
    (hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose A)).2 + 1))
    {cs r : Fin (Prof.span (cellProfile (ω.compose R)).2 + 1)}
    (hSm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2)
    (hrS : r.val = Prof.span (cellProfile (ω.compose A)).2)
    (hcs : cs ∉ (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hr : r ∉ (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
      (castE hSm))
    (hC : (Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2)).filter
        (fun c => c.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert cs ((Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hI : (Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2)).filter
        (fun i => i.val ≤ Prof.span (cellProfile (ω.compose A)).2) =
      insert r ((Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        (castE hSm)))
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose A)).2)
      (valueV (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries))) :
    StripEnd fpr p (span A) :=
  { ω := ω, A := A, R := R
    C := cellChild' fpr hf hω hp hA hR hspR hMN Sp hSp hSf hcut hSm hrS hcs hr hC hI hφ
    s := s, t := t, N := N
    hω := hω, hp := hp, hf2 := hf2, hph := hph, hA := hA, hR := hR, hspR := hspR, hRrow := hRrow
    ha1 := ha1, haN := hMN, hn := rfl, hU := rfl
    hBm := by unfold cellChild'; exact castMat_self _ _ }

end SkewRestorationClock.Grid
