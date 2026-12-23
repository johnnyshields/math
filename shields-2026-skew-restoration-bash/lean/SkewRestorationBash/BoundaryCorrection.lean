/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.RowLengtheningWindow
import SkewRestorationBash.TerminalCorrection

/-!
# The corrected anchor coframe (`a20local:boundary-module`, local solve)

Let `Y = ω.compose T` have span `S`, and let `W` be the composite of the row-lengthened outer.
On the coordinates `[0, S]` the flags of `W` are those of `Y` together with at most the pivot row
`S`, and every column of `Y` is a column of `W`.  If the truncation of `W` to `[0, S]` is an
invertible profile (the true cut after `S`), the creation column of that truncation is the creation
column of `Y` plus a scalar times the complete column of the truncated `W`-inverse at the pivot
row `S`: the correction `a_{0,-} χ_Y`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

private theorem profile_flag_bounds' {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    (0 < P.xi i.succ ∧ P.xi i.succ < (span P.cells : ℤ)) ∧
    (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (span P.cells : ℤ)) := by
  have htop : (span P.cells : ℤ) = P.xi 0 := by
    change (CornerGluing.span P.cells : ℤ) = _
    rw [CornerGluing.Profile.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  have hx := P.xi_strictAnti (Fin.succ_pos i)
  rw [← htop] at hx
  have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
  rw [P.zeta_last] at hy
  exact ⟨⟨P.xi_pos _, hx⟩, ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩⟩

/-- The two flag inclusions of the lengthened chart on `[0, d]`.  The profiles `PY`, `PW` have the composites of the
original and the row-lengthened outer as diagrams; `(rows, cols, B)` is the invertible embedded
profile of `Y` on `[0, d]`, `d = span Y`; `(rows', cols', B')` is the truncation of `W` to `[0, d]`
(every proper row and column of `W` at most `d`, and only those), with both inverse laws.  Then the
creation column of the truncation is that of `Y` plus a scalar times the column of the truncated
`W`-inverse at the pivot row `d`. -/
theorem lengthen_boundary_inclusions {n nY nW : ℕ} {ω : SkewGluing.MarkedInner}
    (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    (P : CornerGluing.Profile n) (hm : 2 ≤ span P.cells)
    (PY : CornerGluing.Profile nY) (PW : CornerGluing.Profile nW)
    (hPY : PY.cells = ω.compose P.cells) (hPW : PW.cells = ω.compose (lengthen P).cells)
    {d : ℕ} (hd : (d : ℤ) = (span PY.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin nY ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = PY.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = PY.zeta i.castSucc)
    {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]
    (rows' : J ↪ Fin (d + 1)) (cols' : D ↪ Fin (d + 1))
    (hrowsW : ∀ j, ∃ i : Fin nW, ((rows' j).val : ℤ) = PW.xi i.succ)
    (hcolsW' : ∀ i : Fin nW, PW.zeta i.castSucc ≤ d →
      ∃ j, ((cols' j).val : ℤ) = PW.zeta i.castSucc)
    : Set.range rows' ⊆ insert (Fin.last d) (Set.range rows) ∧ Set.range cols ⊆ Set.range cols' := by
  classical
  have hP := CornerGluing.Profile.isConnectedSkew_cells P
  have hS : (d : ℤ) = (span (ω.compose P.cells) : ℤ) := by rw [hd, hPY]
  refine ⟨?_, ?_⟩
  · -- rows of the truncation
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hrowsW j
    by_cases hlast : (rows' j) = Fin.last d
    · exact Or.inl hlast
    · right
      have hlt : ((rows' j).val : ℤ) < d := by
        have : (rows' j).val < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (rows' j).isLt)
          (fun h => hlast (Fin.ext (by simpa using h)))
        exact_mod_cast this
      have hb := (profile_flag_bounds' PW i).1
      rw [← hi] at hb
      have hfW := (original_profile_proper_flag_words PW hb.1 hb.2).1.mp ⟨i, hi.symm⟩
      rw [hPW] at hfW
      have hshape := (lengthen_flag_shape hω hph hp P hm hb.1 (by rw [← hS]; exact hlt)).1 hfW
      rw [← hPY] at hshape
      have hbY : (0 : ℤ) < (rows' j).val ∧ ((rows' j).val : ℤ) < (span PY.cells : ℤ) :=
        ⟨hb.1, by rw [← hd]; exact hlt⟩
      obtain ⟨i', hi'⟩ := (original_profile_proper_flag_words PY hbY.1 hbY.2).1.mpr hshape
      have hi'' : PY.xi i'.succ = ((rows' j).val : ℤ) := hi'
      exact ⟨i', Fin.ext (by have := hrows i'; rw [hi''] at this; exact_mod_cast this)⟩
  · -- columns of the base
    rintro _ ⟨i, rfl⟩
    have hb := (profile_flag_bounds' PY i).2
    have hci : ((cols i).val : ℤ) = PY.zeta i.castSucc := hcols i
    rw [← hci] at hb
    have hfY := (original_profile_proper_flag_words PY hb.1 hb.2).2.mp ⟨i, hci.symm⟩
    rw [hPY] at hfY
    have hbd : ((cols i).val : ℤ) < (span (ω.compose P.cells) : ℤ) := by
      rw [← hPY]; exact hb.2
    have hshape := (lengthen_flag_shape hω hph hp P hm hb.1 hbd).2 hfY
    have hbW : (0 : ℤ) < (cols i).val ∧ ((cols i).val : ℤ) < (span PW.cells : ℤ) := by
      refine ⟨hb.1, ?_⟩
      have hsp : ((span (lengthen P).cells : ℕ) : ℤ) = span P.cells + 1 := by
        exact_mod_cast span_lengthen P
      have hcomp : (span PW.cells : ℤ) =
          ((span (lengthen P).cells : ℕ) : ℤ) * ω.period + ω.widthZ := by
        rw [hPW, MarkedInner.span_compose
          (CornerGluing.Profile.isConnectedSkew_cells (lengthen P)) hω]
        rfl
      have hY : (span PY.cells : ℤ) = (span P.cells : ℤ) * ω.period + ω.widthZ := by
        rw [hPY, MarkedInner.span_compose hP hω]; rfl
      have hpos := hω.period_pos
      have := hb.2
      rw [hcomp, hsp]; nlinarith
    have hcolW := (original_profile_proper_flag_words PW hbW.1 hbW.2).2.mpr
      (by rw [hPW]; exact hshape)
    obtain ⟨i', hi'⟩ := hcolW
    have hi'' : PW.zeta i'.castSucc = ((cols i).val : ℤ) := hi'
    obtain ⟨j, hj⟩ := hcolsW' i' (by
      rw [hi'']; exact_mod_cast Nat.lt_succ_iff.mp (cols i).isLt)
    exact ⟨j, Fin.ext (by rw [hi''] at hj; exact_mod_cast hj)⟩

/-- **The local solve of the boundary module.**  With `(rows, cols, B)` the invertible embedded
profile of `Y` on `[0, d]`, `d = span Y`, and `(rows', cols', B')` the truncation of `W` to `[0, d]`
with both inverse laws (the true cut after `S`), the creation column of the truncation is that of
`Y` plus a scalar times the column of the truncated `W`-inverse at the pivot row `d`. -/
theorem lengthen_boundary_correction {n nY nW : ℕ} {ω : SkewGluing.MarkedInner}
    (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    (P : CornerGluing.Profile n) (hm : 2 ≤ span P.cells)
    (PY : CornerGluing.Profile nY) (PW : CornerGluing.Profile nW)
    (hPY : PY.cells = ω.compose P.cells) (hPW : PW.cells = ω.compose (lengthen P).cells)
    {d : ℕ} (hd : (d : ℤ) = (span PY.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin nY ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = PY.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = PY.zeta i.castSucc)
    (B : Matrix (Fin nY) (Fin nY) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]
    (rows' : J ↪ Fin (d + 1)) (cols' : D ↪ Fin (d + 1)) (B' : Matrix D J K)
    (hrowsW : ∀ j, ∃ i : Fin nW, ((rows' j).val : ℤ) = PW.xi i.succ)
    (hcolsW' : ∀ i : Fin nW, PW.zeta i.castSucc ≤ d →
      ∃ j, ((cols' j).val : ℤ) = PW.zeta i.castSucc)
    (hAB' : (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' = 1) :
    ∃ χ : K, creationColumn (embeddedNegativeInverse rows' cols' B')
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1) =
      creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1) +
        χ • (embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single (Fin.last d) 1) := by
  obtain ⟨h1, h2⟩ := lengthen_boundary_inclusions hω hph hp P hm PY PW hPY hPW hd raw rows cols
    hrows hcols rows' cols' hrowsW hcolsW'
  exact Contact.terminal_correction_row _ (Fin.last d) rows cols rows' cols' B B' hAB hAB' hBA'
    h1 h2 _

/-- **The correction scalar is the terminal row residual.**  If the truncation retains the pivot
row `d`, the scalar of `lengthen_boundary_correction` is the coefficient at `d` of the raw series
times the coframe of `Y`: the final row residual `r_- V = χ_Y` of the anchor. -/
theorem lengthen_boundary_residual {n nY nW : ℕ} {ω : SkewGluing.MarkedInner}
    (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    (P : CornerGluing.Profile n) (hm : 2 ≤ span P.cells)
    (PY : CornerGluing.Profile nY) (PW : CornerGluing.Profile nW)
    (hPY : PY.cells = ω.compose P.cells) (hPW : PW.cells = ω.compose (lengthen P).cells)
    {d : ℕ} (hd : (d : ℤ) = (span PY.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows cols : Fin nY ↪ Fin (d + 1))
    (hrows : ∀ i, ((rows i).val : ℤ) = PY.xi i.succ)
    (hcols : ∀ i, ((cols i).val : ℤ) = PY.zeta i.castSucc)
    (B : Matrix (Fin nY) (Fin nY) K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    {J D : Type*} [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]
    (rows' : J ↪ Fin (d + 1)) (cols' : D ↪ Fin (d + 1)) (B' : Matrix D J K)
    (hrowsW : ∀ j, ∃ i : Fin nW, ((rows' j).val : ℤ) = PW.xi i.succ)
    (hcolsW' : ∀ i : Fin nW, PW.zeta i.castSucc ≤ d →
      ∃ j, ((cols' j).val : ℤ) = PW.zeta i.castSucc)
    (hAB' : (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' * B' = 1)
    (hBA' : B' * (Shields.toeplitzLower raw (d + 1)).submatrix rows' cols' = 1)
    (hpivot : Fin.last d ∈ Set.range rows') :
    ∃ χ : K, creationColumn (embeddedNegativeInverse rows' cols' B')
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1) =
      creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1) +
        χ • (embeddedNegativeInverse rows' cols' B' *ᵥ Pi.single (Fin.last d) 1) ∧
      χ = PeriodicModule.rawProdCoeff raw (columnCoefficients
        (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))) d := by
  obtain ⟨h1, h2⟩ := lengthen_boundary_inclusions hω hph hp P hm PY PW hPY hPW hd raw rows cols
    hrows hcols rows' cols' hrowsW hcolsW'
  obtain ⟨χ, hχ, hχ'⟩ := Contact.terminal_correction_row_residual _ (Fin.last d) rows cols rows'
    cols' B B' hAB hAB' hBA' h1 h2 hpivot _
  refine ⟨χ, hχ, ?_⟩
  rw [hχ', ← PeriodicModule.toeplitz_mulVec_eq_rawProdCoeff raw _ le_rfl]
  rfl

end SkewRestorationBash
