/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedBoard.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedLeading

/-!
# The leading interval of `lem:tied` for explicit boards

`lem_tied_win` (`TiedLeading`) with the profiles `PF`, `PH` replaced by two padded inverses `LF`, `LH` of
`M_𝓗` with the common full sum `𝒦⁺ + 𝒦⁻` (`BoardSum`); the cuts are those of `WinCutsB`.  The statement
is symmetric under the turn: applied to `antiT LF`, `antiT LH` it gives the rows of the trailing window.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The two boards have the same full sum of the exterior multipliers. -/
def BoardSum {m : ℕ} (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
    kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
      kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries)

/-- The four boards `LF`, `antiT LF`, `LH`, `antiT LH` have cuts at `a` and `b`. -/
def WinCutsB {m : ℕ} (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a b : ℕ) : Prop :=
  (IsCut LF a ∧ IsCut LF b ∧ IsCut (antiT LF) a ∧ IsCut (antiT LF) b) ∧
    (IsCut LH a ∧ IsCut LH b ∧ IsCut (antiT LH) a ∧ IsCut (antiT LH) b)

/-- The pole part of the source sum of the two principal `𝒦`-blocks at the window `[a, a + w]` is
`e ⊗ ρ` for a row `ρ` of the window. -/
def SourceResidueRowB {m : ℕ} (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a w : ℕ)
    (ι : LambdaField →+* LaurentSeries KK) : Prop :=
  ∃ ρ : Fin (w + 1) → KK, ∀ i j : Fin (w + 1), ∃ φ : PowerSeries KK,
    ι ((kOp (blk (LF) a a (w + 1))
      (unitU (m) (LF) jtSeries)
      (unitU (m) (antiT (LF)) jtSeries) +
    kOp (blk (antiT (LF)) a a (w + 1))
      (unitU (m) (antiT (LF)) jtSeries)
      (unitU (m) (LF) jtSeries)) i j) =
    ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
      (PowerSeries.C (if i = 0 then ρ j else 0))


/-- **The source residue is `e ⊗ ρ` once its first row has at most a simple pole.**  The sum of the
two principal `𝒦`-blocks of the source heads at the window `a` is regular off the first row
(`kblock_regular_off_first_row`, from the first-row inclusions of both readings); if each first-row
entry is a power series plus a simple pole (`hfirst`), the residue is `e ⊗ ρ`. -/
theorem sourceResidueRow_of_first_b {m : ℕ} {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {a w : ℕ} (hw0 : 0 < w)
    (ha : a + (w + 1) ≤ m + 1)
    {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat (m) jtSeries) (LF) CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlF : Fin.last (m) ∉ IF)
    (cF : IsCut (LF) a)
    (cF' : IsCut (LF) (a + (w + 1)))
    (c0 : IsCut (LF) (w + 1))
    (cFa : IsCut (antiT (LF)) a)
    (cFa' : IsCut (antiT (LF)) (a + (w + 1)))
    (c0a : IsCut (antiT (LF)) (w + 1))
    (hIp : Incl w a (by omega) ha CF IF)
    (hIm : Incl w a (by omega) ha (IF.map Fin.revPerm.toEmbedding)
      (CF.map Fin.revPerm.toEmbedding))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
    (hfirst : ∀ j : Fin (w + 1), ∃ (φ : PowerSeries KK) (k : KK),
      ι ((kOp (blk (LF) a a (w + 1))
        (unitU (m) (LF) jtSeries)
        (unitU (m) (antiT (LF)) jtSeries) +
      kOp (blk (antiT (LF)) a a (w + 1))
        (unitU (m) (antiT (LF)) jtSeries)
        (unitU (m) (LF)
          jtSeries)) 0 j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (PowerSeries.C k)) :
    SourceResidueRowB LF a w ι := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have hX := kblock_regular_off_first_row hw0 ha hF hF' h0F h0F' cF cF' c0 c0a ι c hι hIp.1 hIp.2
  have hL'' : IsPaddedInverse (mulMat (m) jtSeries)
      (antiT (antiT (LF))) CF IF := by rw [antiT_antiT]; exact hF
  have hc0'' : IsCut (antiT (antiT (LF))) (w + 1) := by
    rw [antiT_antiT]; exact c0
  have hY := kblock_regular_off_first_row (L := antiT (LF)) hw0 ha hF' hL''
    h0F' h0F cFa cFa' c0a hc0'' ι c hι hIm.1 hIm.2
  simp only [antiT_antiT] at hY
  choose φ0 k0 hφ0 using hfirst
  refine ⟨k0, fun i j => ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨φ0 j, by rw [hφ0 j, if_pos rfl]⟩
  · obtain ⟨φ1, h1⟩ := hX i j hi
    obtain ⟨φ2, h2⟩ := hY i j hi
    refine ⟨φ1 + φ2, ?_⟩
    rw [Matrix.add_apply, map_add, ← h1, ← h2, if_neg hi]
    simp


/-- **`lem:span-head`, two occurrences, both readings, a source residue `e ⊗ ρ`.** -/
theorem lem_span_head_two_win_row_b (p : ℕ) {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) (t : ℕ)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hcuts : WinCutsB LF LH (t * p) (t * p + (Prof.span P + 1))) (hcuts0 : WinCutsB LF LH (0 * p) (Prof.span P + 1))
    (hs : Prof.span P' = Prof.span P)
    (hw : t * p + (Prof.span P + 1) ≤ m + 1)
    (hC : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (hCm : ∀ CH' IH' : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) (antiT LH)
        CH' IH' →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH') =
      insert 0 (Prof.selC P' (Prof.span P)))
    (hIm : ∀ CH' IH' : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) (antiT LH)
        CH' IH' →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH') =
      insert (Fin.last (Prof.span P)) (Prof.selI P' (Prof.span P)))
    -- the terminal Schur complements of the two components agree
    (hχeq : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff (Prof.span P) (valueV (Prof.span P) (hs ▸ Prof.properPaddedInverse P') jtSeries))
    -- the source sum has residue `e ⊗ ρ` for a row `ρ`
    (hZ : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) →
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      ∃ ρ : Fin (Prof.span P + 1) → KK, ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (LF) (t * p) (t * p)
          (Prof.span P + 1)) (unitU (m) (LF) jtSeries)
          (unitU (m) (antiT (LF)) jtSeries) +
        kOp (blk (antiT (LF)) (t * p) (t * p) (Prof.span P + 1))
          (unitU (m) (antiT (LF)) jtSeries)
          (unitU (m) (LF) jtSeries)) i j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (if i = 0 then ρ j else 0))) :
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH ∧
      (∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ m + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH) ∧
      (∀ x ∈ Prof.selC P' (Prof.span P), ∃ h : Prof.span P + 1 ≤ m + 1,
        winEmb 0 (Prof.span P) (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hwpos : 0 < Prof.span P := Prof.span_pos' P
  obtain ⟨c, ι, hι, hχp⟩ := exists_pole_expansion_any P
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨-, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
  have hw0 : Prof.span P + 1 ≤ m + 1 := by omega
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcut0 : IsCut LH (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0'
  have hcut0a : IsCut (antiT LH) (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0a'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
  have hagree := unitU_blk_agree (H := jtSeries) LH
    (w := Prof.span P) hw0 c0'
  have hagreea := unitU_blk_agree (H := jtSeries) (antiT LH)
    (w := Prof.span P) hw0 c0a'
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have h0₀ : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 (Prof.span P) (by omega) j ∈ CH) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H (by simpa [winEmb] using this)
  have h0₀a : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 (Prof.span P) (by omega) j ∈ IH.map Fin.revPerm.toEmbedding) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H' (by simpa [winEmb] using this)
  have hLreg := paddedInv_regular_window hwpos ι c hι hL₀ h0₀
  have hLrega := paddedInv_regular_window hwpos ι c hι hL₀a h0₀a
  have hUloc : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (m)
      LH jtSeries))) := by
    intro k hk
    rw [hagree k hk]
    exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)
  have hUloca : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (m)
      (antiT LH) jtSeries))) := by
    intro k hk
    rw [hagreea k hk]
    exact regular_unitU ι _ jtSeries hLrega (fun j => hjt j) k (by omega)
  -- the two component boards
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  obtain ⟨hLm, h0m, hlm⟩ := Prof.window_data P' hs
  have hχm : ι (borderChi (mulMat (Prof.span P) jtSeries) (hs ▸ Prof.properPaddedInverse P') 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [borderChi_eq_coeff, ← hχeq, ← borderChi_eq_coeff]
    exact hχp
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  obtain ⟨ρ, hρ⟩ := hZ c ι hι hχp
  have hcore := two_reading_poles_rho (m := m) (a := t * p) hwpos hw hH hH' h0H h0H'
    cH cH' cHa cHa' hLp (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P)
    hLm h0m hlm (hC CH IH hH) (hI CH IH hH) (hCm _ _ hH') (hIm _ _ hH') ι c hι hχp hχm hχeq
    hUloc hUloca hsum.symm ρ hρ
  refine ⟨CH, IH, hH, fun j => ⟨hw0, ?_⟩, fun x hx => ⟨hw0, ?_⟩⟩
  · have hmem := Prof.profile_support_inclusion P ι c hι hL₀ (fun j => by
      have h1 : coeff (Prof.properCol P j : ℕ)
          (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
            (Prof.properCol P j) := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, hcore.1 (Prof.properCol P j),
        ← hagree _ (Nat.lt_succ_iff.mp (Prof.properCol P j).2)]) j
    exact (Finset.mem_filter.mp hmem).2
  · have hmem := Prof.profile_support_inclusion_window P' hs hwpos ι c hι hL₀a (fun x _ => by
      have h1 : coeff (x : ℕ) (unitU (Prof.span P) (hs ▸ Prof.properPaddedInverse P') jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (hs ▸ Prof.properPaddedInverse P') 0 x := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, hcore.2 x, ← hagreea _ (Nat.lt_succ_iff.mp x.2)]) x hx
    exact (Finset.mem_filter.mp hmem).2




/-- **`lem:tied`, the leading interval, both mate readings spanning in associate colors.**  On the
window `[t p, t p + w]` (the leading interval, `w = d`) of the four boards, with the cuts at the window
ends and at `[0, w]`, if the plus head and the minus head of the mate both span the window with no start
inside, in associate colors (`hassoc`), and the source sum of the two principal `𝒦`-blocks has residue
`e ⊗ ρ` at the pole of the plus head (`hZ2`), then the selected columns of both heads on the window
are selected columns of the initial window.  The residue row `ρ` is arbitrary: only the column of the
source residue enters. -/
theorem lem_tied_win_b (p : ℕ) {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) (t : ℕ)
    {w : ℕ} (hcuts : WinCutsB LF LH (t * p) (t * p + (w + 1)))
    (hcuts0 : WinCutsB LF LH (0 * p) (w + 1)) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ m + 1)
    (hspanp : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) (antiT LH)
        CH' IH' →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' ∧ Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk LH (t * p) (t * p) (w + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT LH) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hZ2 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk LH (t * p) (t * p) (w + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT LH) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidueRowB LF (t * p) w ι) :
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ m + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ m + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile hw0 hw hH hcuts.2.1 hcuts.2.2.1 hp0 hpl hpstart
  obtain ⟨h0m, hml, hmstart⟩ := hspanm _ _ hH'
  obtain ⟨n', P', hs', hheadm, hCms, hIms⟩ :=
    window_profile hw0 hw hH' hcuts.2.2.2.1 hcuts.2.2.2.2 h0m hml hmstart
  have hχ0 : coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) :=
    chi_eq_of_associated P P' hs hs' hw0 (hassoc P P' hs hs' hhead hheadm)
  have hZ0 := hZ2 P P' hs hs' hhead hheadm
  subst hs
  obtain ⟨CH₂, IH₂, hH₂, hp, hq⟩ := lem_span_head_two_win_row_b p hF hH h0F h0H hlF hlH hK t P P' hcuts hcuts0 hs' hw
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH').1]; exact hCms)
    (fun CH₂ IH₂ h₂ => by
      rw [(padded_sel_unique h₂ hH').2]; exact hIms)
    hχ0 hZ0
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
  refine ⟨CH₂, IH₂, hH₂, ?_, ?_⟩
  · intro x hx0 hx
    have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j
  · intro x hx0 hx
    have hx' : x ∈ insert 0 (Prof.selC P' (Prof.span P)) := by rw [← hCms]; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · exact hq x h


/-- **`lem:tied`, the leading interval, with the source residue derived from the first-row
inclusions.**  As `lem_tied_win`, with `hZ2` replaced by the two first-row inclusions of
`lem:include` for the source selections (`hincl`: the leading window of the head `t` against the
initial window, in both readings).  The first row of the sum of the two source `𝒦`-blocks has at most
a simple pole at every pole coordinate of the top letter of the window (`first_row_sum_simplePole`). -/
theorem lem_tied_win_src_b (p : ℕ) {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) (t : ℕ)
    {w : ℕ} (hcuts : WinCutsB LF LH (t * p) (t * p + (w + 1)))
    (hcuts0 : WinCutsB LF LH (0 * p) (w + 1)) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ m + 1)
    (hspanp : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) (antiT LH)
        CH' IH' →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' ∧ Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk LH (t * p) (t * p) (w + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT LH) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hincl : ∀ CF IF : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) (LF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat (m) jtSeries) LH CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ m + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ m + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id hcuts
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id hcuts0
  have hIn := hincl CF IF hF
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlF
  refine lem_tied_win_b p hF hH h0F h0H hlF hlH hK t hcuts hcuts0 hw0 hw hspanp hspanm hassoc ?_
  intro n n' P P' hs hs' hhead hheadm c ι hι hχ
  exact sourceResidueRow_of_first_b hw0 hw hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2 ι c hι
    (fun j => first_row_sum_simplePole hw0 hw hF hF' h0F h0F' cF cF' f0' cFa cFa' f0a' ι c hι j)

end SkewRestorationClock.Operators
