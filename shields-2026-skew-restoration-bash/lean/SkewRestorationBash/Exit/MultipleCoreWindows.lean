/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBlockCuts
import SkewRestorationBash.Exit.MultipleWindowLabels

/-!
# From a window of a child in a sub-profile to the pair with the native reference window

The generic half of `link_child_window_pair`: a sub-profile `Qc` (link, cap) whose interior block
`iq` carries a residue window `W` of the child, with the values of its lists at the child's flags
given in terms of the parent's flags up to one shift `κ0`, and the parent's child a translate of
`ω.compose A`, gives the native reference window `U` over the same child labels.  Only the
hypotheses of `native_auxiliary_residue_window_exists` appear as mark hypotheses.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- The common-label pair `(W, U)` from the window `W` of a child inside a sub-profile. -/
theorem child_window_pair_core {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {m : ℕ} (P : SkewGluing.Profile m) {n' : ℕ}
    (Qc : CornerGluing.Profile n') (iq : Fin n') {f l q0 : ℕ} {κ0 : ℤ} (hfl : f ≤ l) (hl : l < m)
    (ic : Fin m) (hfd : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic).val = f)
    (hld : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic).val = l)
    (hgenic : (SkewRibbonPeriod.toCornerProfile P).zeta ic.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ic.succ)
    (hQfirst : (interiorBlockFirst Qc iq).val = q0)
    (hQlast : (interiorBlockLast Qc iq).val = q0 + (l - f))
    (keyQ : ∀ (k : ℕ) (hk : k ≤ l - f) (ha' : (interiorBlockFirst Qc iq).val + k < n'),
      Qc.xi (⟨(interiorBlockFirst Qc iq).val + k, ha'⟩ : Fin n').succ =
          P.xi ⟨f + k + 1, by omega⟩ - κ0 ∧
        Qc.zeta (⟨(interiorBlockFirst Qc iq).val + k, ha'⟩ : Fin n').castSucc =
          P.zeta ⟨f + k, by omega⟩ - κ0)
    {a d : ℕ}
    (hd : (d : ℤ) = P.xi ⟨f + 1, by omega⟩ - P.zeta ⟨l, by omega⟩)
    {R S : Fin (interiorBlockLength Qc iq + 1) ↪ Fin (d + 1)}
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n')
      (Fin (interiorBlockLength Qc iq + 1)) R S)
    (hWs : W.start = a)
    (hWr : W.rows = (Fin.succEmb n').trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (hWi : W.index = originalChildIndex Qc iq)
    (hlz : Qc.zeta (interiorBlockLast Qc iq).castSucc = (a : ℤ))
    {ω : MarkedInner} (hω : ω.IsLegal) (hca : ω.case = .a) (hp : 2 ≤ ω.period)
    (hw : ω.widthZ ≤ 1) {A : Diagram} (hA : IsConnectedSkew A)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : ω.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells)
    (w : ℤ × ℤ)
    (hcls : CornerGluing.translate w
      (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic) = ω.compose A) :
    span (ω.compose A) = d ∧
      ∃ U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx)
        (Fin (interiorBlockLength Qc iq + 1)) R S, U.start = ω.period.toNat := by
  obtain ⟨iaux, hgenaux, hcellsaux, -, R₀, S₀, W₀, hW₀s, hW₀r, hW₀c, hW₀i⟩ :=
    native_auxiliary_residue_window_exists hω hca hp hw hA c hhigh hchild Paux uaux hPaux
  obtain ⟨i₁, hgen₁, hcells₁, hz₁, hx₁⟩ :=
    native_auxiliary_original_child_block hω hca hp hA Paux uaux hPaux
  -- the two auxiliary block indices have equal cells, hence equal first and last flags
  have hcell_eq : interiorBlockCells Paux i₁ = interiorBlockCells Paux iaux :=
    SkewGluing.translate_injective uaux (hcells₁.trans hcellsaux.symm)
  have hfl₁ := interior_block_first_last_of_translate Paux Paux i₁ iaux hgen₁ hgenaux 0
    (by rw [CornerGluing.translate_zero]; exact hcell_eq)
  have hlast_eq : interiorBlockLast Paux iaux = interiorBlockLast Paux i₁ := by
    apply Fin.ext
    have := hfl₁.2
    simp only [Prod.fst_zero, add_zero] at this
    exact_mod_cast this
  have hfirst_eq : interiorBlockFirst Paux iaux = interiorBlockFirst Paux i₁ := by
    apply Fin.ext
    have := hfl₁.1
    simp only [Prod.fst_zero, add_zero] at this
    exact_mod_cast this
  -- translate class of the parent's child and the auxiliary's child
  set w' : ℤ × ℤ := w - uaux with hw'
  have hcells' : CornerGluing.translate w' (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic) =
      interiorBlockCells Paux iaux := by
    apply SkewGluing.translate_injective uaux
    change CornerGluing.translate uaux _ = CornerGluing.translate uaux _
    rw [hcellsaux, CornerGluing.translate_translate, ← hcls]
    congr 1
    ext <;> simp [hw']
  have hfl' := interior_block_first_last_of_translate (SkewRibbonPeriod.toCornerProfile P) Paux ic
    iaux hgenic hgenaux w' hcells'
  have hf1 : ((interiorBlockFirst Paux iaux).val : ℤ) = (f : ℤ) + w'.1 := by
    have := hfl'.1; rw [hfd] at this; exact this
  have hl1 : ((interiorBlockLast Paux iaux).val : ℤ) = (l : ℤ) + w'.1 := by
    have := hfl'.2; rw [hld] at this; exact this
  have hlen : interiorBlockLength Paux iaux =
      interiorBlockLength Qc iq := by
    unfold interiorBlockLength
    omega
  have hlenQ : interiorBlockLength Qc iq = l - f := by
    unfold interiorBlockLength; omega
  -- flags of the child in the auxiliary, in terms of the parent's
  have keyAux : ∀ (k : ℕ) (hk : k ≤ l - f) (hb : (interiorBlockFirst Paux iaux).val + k < nx),
      Paux.xi (⟨(interiorBlockFirst Paux iaux).val + k, hb⟩ : Fin nx).succ =
          P.xi ⟨f + k + 1, by omega⟩ + (w'.2 - w'.1) ∧
        Paux.zeta (⟨(interiorBlockFirst Paux iaux).val + k, hb⟩ : Fin nx).castSucc =
          P.zeta ⟨f + k, by omega⟩ + (w'.2 - w'.1) := by
    intro k hk hb
    have hjm : interiorBlock (SkewRibbonPeriod.toCornerProfile P) (⟨f + k, by omega⟩ : Fin m) =
        interiorBlock (SkewRibbonPeriod.toCornerProfile P) ic := by
      rw [← mem_interiorBlockFiber, mem_interiorBlockFiber_iff]
      exact ⟨Fin.le_def.mpr (by simp only; omega), Fin.le_def.mpr (by simp only; omega)⟩
    obtain ⟨j', hj', hj'r, hz', hx'⟩ := interior_block_flags_of_translate
      (SkewRibbonPeriod.toCornerProfile P) Paux ic iaux hgenic hgenaux w' hcells' _ hjm
    have hj'eq : j' = ⟨(interiorBlockFirst Paux iaux).val + k, hb⟩ := by
      apply Fin.ext
      change j'.val = (interiorBlockFirst Paux iaux).val + k
      have : (j'.val : ℤ) = (f : ℤ) + k + w'.1 := by simpa using hj'r
      omega
    subst hj'eq
    exact ⟨hx', hz'⟩
  -- the width of the child
  have hdd : span (ω.compose A) = d := by
    have hfa : (⟨(interiorBlockFirst Paux iaux).val + 0, by
        have := interiorBlock_interval_bound Paux iaux; omega⟩ : Fin nx) = interiorBlockFirst Paux iaux :=
      Fin.ext (by simp only; omega)
    have hla : (⟨(interiorBlockFirst Paux iaux).val + (l - f), by
        have := interiorBlock_interval_bound Paux iaux
        have : interiorBlockLength Paux iaux = l - f := by rw [hlen]; exact hlenQ
        unfold interiorBlockLength at this; omega⟩ : Fin nx) = interiorBlockLast Paux iaux :=
      Fin.ext (by simp only; omega)
    have k0 := (keyAux 0 (by omega) (by
      have := interiorBlock_interval_bound Paux iaux; omega)).1
    have k1 := (keyAux (l - f) le_rfl (by
        have := interiorBlock_interval_bound Paux iaux
        have : interiorBlockLength Paux iaux = l - f := by rw [hlen]; exact hlenQ
        unfold interiorBlockLength at this; omega)).2
    rw [hfa] at k0
    rw [hla] at k1
    rw [← hfirst_eq] at hx₁
    rw [← hlast_eq] at hz₁
    have e1 : (⟨f + 0 + 1, by omega⟩ : Fin (m + 1)) = ⟨f + 1, by omega⟩ := Fin.ext rfl
    have e2 : (⟨f + (l - f), by omega⟩ : Fin (m + 1)) = ⟨l, by omega⟩ :=
      Fin.ext (by change f + (l - f) = l; omega)
    rw [e1] at k0
    rw [e2] at k1
    have : (span (ω.compose A) : ℤ) = d := by
      rw [hd]
      linarith [hx₁, hz₁, k0, k1]
    exact_mod_cast this
  refine ⟨hdd, ?_⟩
  subst hdd
  have hstA : Qc.zeta
      (interiorBlockLast Qc iq).castSucc = (W.start : ℤ) := by
    rw [hWs]; exact hlz
  have hstB : Paux.zeta (interiorBlockLast Paux iaux).castSucc = (W₀.start : ℤ) := by
    rw [hlast_eq, hz₁, hW₀s, Int.toNat_of_nonneg hω.period_pos.le]
  obtain ⟨U, hUs, -, -, -⟩ := windows_share_child_labels c Qc
    Paux iq iaux W W₀ hWr hWc hWi hW₀r hW₀c hW₀i rfl hlen
    (κ0 + (w'.2 - w'.1))
    (by
      intro k hk ha' hb
      have hk' : k ≤ l - f := by rw [← hlenQ]; exact hk
      have a1 := keyAux k hk' hb
      have a2 := keyQ k hk' ha'
      constructor
      · rw [a1.1, a2.1]; ring
      · rw [a1.2, a2.2]; ring)
    hstA hstB
  exact ⟨U, hUs.trans hW₀s⟩


end SkewRestorationBash
