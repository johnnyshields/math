/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Eq.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.TiedBoard

/-!
# The leading windows of two tied heads have the same selected columns

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Evaluation of the initial gauge gives the intrinsic coframe of the leading
component and hence its literal flags, the same at sites 1 through `M`."

`win_pole_core_b`: for a window `[a, a + w]` whose four boards have the cuts at both ends and at
`w + 1`, in which the plus head and the minus head are the full padded inverses of profiles `P`, `P'`
of span `w` with the same terminal Schur complement, and a source sum with residue `e ⊗ ρ` at the pole
of the top letter, the pole value of the border column of `P` (resp. `P'`) at every coordinate is the
pole value of the coefficient of the global gauge of the plus (resp. minus) board.  The global gauge
does not depend on the window.  `tied_win_sel_eq_b`: two such windows with the same terminal Schur
complements have the same selected columns of the leading component, in both readings (a column of
the component has a border column with nonzero pole value, `profile_support_inclusion_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The pole values of the border columns of a window agree with those of the global gauge.** -/
theorem win_pole_core_b {m a w : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
    (hs' : Prof.span P' = w) (hw0 : 0 < w)
    (hcuts : WinCutsB LF LH a (a + (w + 1))) (hcuts0 : WinCutsB LF LH 0 (w + 1))
    (hw : a + (w + 1) ≤ m + 1)
    (hCs : winSel a w hw CH = insert 0 (Prof.selC P w))
    (hIs : winSel a w hw IH = insert (Fin.last w) (Prof.selI P w))
    (hCms : winSel a w hw (IH.map Fin.revPerm.toEmbedding) = insert 0 (Prof.selC P' w))
    (hIms : winSel a w hw (CH.map Fin.revPerm.toEmbedding) = insert (Fin.last w) (Prof.selI P' w))
    (hχeq : coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries))
    (c : KK) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
    (hχp : ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hρ : SourceResidueRowB LF a w ι) :
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m LH jtSeries))).coeff 0) ∧
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) (hs' ▸ Prof.properPaddedInverse P') 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m (antiT LH) jtSeries))).coeff 0) := by
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨-, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
  have hw1 : w + 1 ≤ m + 1 := by omega
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcut0 : IsCut LH (0 + (w + 1)) := by
    rw [zero_add]; exact c0'
  have hcut0a : IsCut (antiT LH) (0 + (w + 1)) := by
    rw [zero_add]; exact c0a'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := w) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := w) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
  have hagree := unitU_blk_agree (H := jtSeries) LH (w := w) hw1 c0'
  have hagreea := unitU_blk_agree (H := jtSeries) (antiT LH) (w := w) hw1 c0a'
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have h0₀ : (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 w (by omega) j ∈ CH) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H (by simpa [winEmb] using this)
  have h0₀a : (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 w (by omega) j ∈ IH.map Fin.revPerm.toEmbedding) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H' (by simpa [winEmb] using this)
  have hLreg := paddedInv_regular_window hw0 ι c hι hL₀ h0₀
  have hLrega := paddedInv_regular_window hw0 ι c hι hL₀a h0₀a
  have hUloc : ∀ k ≤ w, Regular (ι (coeff k (unitU m LH jtSeries))) := by
    intro k hk
    rw [hagree k hk]
    exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)
  have hUloca : ∀ k ≤ w, Regular (ι (coeff k (unitU m (antiT LH) jtSeries))) := by
    intro k hk
    rw [hagreea k hk]
    exact regular_unitU ι _ jtSeries hLrega (fun j => hjt j) k (by omega)
  have hLp := (Prof.window_data P hs).1
  obtain ⟨hLm, h0m, hlm⟩ := Prof.window_data P' hs'
  have hχm : ι (borderChi (mulMat w jtSeries) (hs' ▸ Prof.properPaddedInverse P') 0
      (Fin.last w)) = HahnSeries.single (1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [borderChi_eq_coeff, ← hχeq, ← borderChi_eq_coeff]
    exact hχp
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  obtain ⟨ρ, hρ⟩ := hρ
  exact two_reading_poles_rho (m := m) (a := a) hw0 hw hH hH' h0H h0H'
    cH cH' cHa cHa' hLp (Prof.window_data P hs).2.1 (Prof.window_data P hs).2.2
    hLm h0m hlm hCs hIs hCms hIms ι c hι hχp hχm hχeq
    hUloc hUloca hsum.symm ρ hρ

/-- **Two profiles with the same pole values of the border columns have the same selected columns.** -/
theorem sel_eq_of_pole {n n' w : ℕ} (P : Profile n) (Q : Profile n') (hs : Prof.span P = w)
    (hs' : Prof.span Q = w) (hw0 : 0 < w) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
    (hpole : ∀ x : Fin (w + 1),
      (ι (borderU (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 x)).coeff 0 =
        (ι (borderU (mulMat w jtSeries) (hs' ▸ Prof.properPaddedInverse Q) 0 x)).coeff 0) :
    Prof.selC P w = Prof.selC Q w := by
  have key : ∀ {k k' : ℕ} (R S : Profile k) (R' : Profile k') (hr : Prof.span R = w)
      (hr' : Prof.span R' = w), (∀ x : Fin (w + 1),
      (ι (borderU (mulMat w jtSeries) (hr ▸ Prof.properPaddedInverse R) 0 x)).coeff 0 =
        (ι (borderU (mulMat w jtSeries) (hr' ▸ Prof.properPaddedInverse R') 0 x)).coeff 0) →
      ∀ x ∈ Prof.selC R w, x ∈ Prof.selC R' w := by
    intro k k' R S R' hr hr' hp
    exact Prof.profile_support_inclusion_window R hr hw0 ι c hι (Prof.window_data R' hr').1
      (fun x _ => by
        have e1 : ∀ (k : ℕ) (R : Profile k) (hr : Prof.span R = w),
            coeff (x : ℕ) (unitU w (hr ▸ Prof.properPaddedInverse R) jtSeries) =
              borderU (mulMat w jtSeries) (hr ▸ Prof.properPaddedInverse R) 0 x := fun k R hr => by
          rw [borderU_eq_unitU]; rfl
        rw [e1 k R hr, e1 k' R' hr']
        exact hp x)
  exact Finset.Subset.antisymm (key P P Q hs hs' hpole)
    (key Q Q P hs' hs (fun x => (hpole x).symm))

/-- **The leading windows of two tied heads have the same selected columns, in both readings.** -/
theorem tied_win_sel_eq_b {m a b w : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) {n1 n1' n2 n2' : ℕ} (P1 : Profile n1) (P1' : Profile n1')
    (P2 : Profile n2) (P2' : Profile n2') (hs1 : Prof.span P1 = w) (hs1' : Prof.span P1' = w)
    (hs2 : Prof.span P2 = w) (hs2' : Prof.span P2' = w) (hw0 : 0 < w)
    (hcuts : WinCutsB LF LH a (a + (w + 1))) (hcutsb : WinCutsB LF LH b (b + (w + 1)))
    (hcuts0 : WinCutsB LF LH 0 (w + 1)) (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (hCs1 : winSel a w hwa CH = insert 0 (Prof.selC P1 w))
    (hIs1 : winSel a w hwa IH = insert (Fin.last w) (Prof.selI P1 w))
    (hCms1 : winSel a w hwa (IH.map Fin.revPerm.toEmbedding) = insert 0 (Prof.selC P1' w))
    (hIms1 : winSel a w hwa (CH.map Fin.revPerm.toEmbedding) =
      insert (Fin.last w) (Prof.selI P1' w))
    (hCs2 : winSel b w hwb CH = insert 0 (Prof.selC P2 w))
    (hIs2 : winSel b w hwb IH = insert (Fin.last w) (Prof.selI P2 w))
    (hCms2 : winSel b w hwb (IH.map Fin.revPerm.toEmbedding) = insert 0 (Prof.selC P2' w))
    (hIms2 : winSel b w hwb (CH.map Fin.revPerm.toEmbedding) =
      insert (Fin.last w) (Prof.selI P2' w))
    (hχ1 : coeff w (valueV w (hs1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff w (valueV w (hs1' ▸ Prof.properPaddedInverse P1') jtSeries))
    (hχ2 : coeff w (valueV w (hs1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff w (valueV w (hs2 ▸ Prof.properPaddedInverse P2) jtSeries))
    (hχ2' : coeff w (valueV w (hs1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff w (valueV w (hs2' ▸ Prof.properPaddedInverse P2') jtSeries))
    (hZ1 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      SourceResidueRowB LF a w ι)
    (hZ2 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      SourceResidueRowB LF b w ι) :
    Prof.selC P1 w = Prof.selC P2 w ∧ Prof.selC P1' w = Prof.selC P2' w := by
  subst hs1
  obtain ⟨c, ι, hι, hχp⟩ := exists_pole_expansion_any P1
  have hχp2 : ι (borderChi (mulMat (Prof.span P1) jtSeries) (hs2 ▸ Prof.properPaddedInverse P2) 0
      (Fin.last (Prof.span P1))) = HahnSeries.single (1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [borderChi_eq_coeff, ← hχ2, ← borderChi_eq_coeff]
    exact hχp
  have c1 := win_pole_core_b hF hH h0F h0H hlF hlH hK P1 P1' rfl hs1' hw0 hcuts hcuts0 hwa hCs1
    hIs1 hCms1 hIms1 hχ1 c ι hι hχp (hZ1 c ι hι)
  have c2 := win_pole_core_b hF hH h0F h0H hlF hlH hK P2 P2' hs2 hs2' hw0 hcutsb hcuts0 hwb hCs2
    hIs2 hCms2 hIms2 (hχ2.symm.trans hχ2') c ι hι hχp2 (hZ2 c ι hι)
  exact ⟨sel_eq_of_pole P1 P2 rfl hs2 hw0 ι c hι (fun x => by rw [c1.1 x, c2.1 x]),
    sel_eq_of_pole P1' P2' hs1' hs2' hw0 ι c hι (fun x => by rw [c1.2 x, c2.2 x])⟩

end SkewRestorationClock.Operators
