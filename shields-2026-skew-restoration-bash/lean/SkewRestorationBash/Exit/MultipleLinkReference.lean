/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleBlockCuts
import SkewRestorationBash.Exit.MultipleWindowLabels

/-!
# The window of a regular child in a link and its native reference window, with common labels

The child of the parent is a translate of `ω.compose A` (it is a child through the mark).  The
native auxiliary `ω.compose (thickenedCoarse A)` carries the same child with its own residue window.
The flags of the child in the link and in the auxiliary agree up to one constant shift, so the
auxiliary's window can be relabelled by the link window's child labels.  The result is the pair of
windows that `same_child_protected_stencil` takes.

The only mark hypotheses are those of `native_auxiliary_residue_window_exists`
(`ω.case = .a`, `ω.widthZ ≤ 1`), which are explicit binders here.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section Pair

variable {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}

/-- **The link window and the native reference window of a regular child, with common labels.** -/
theorem link_child_window_pair {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (h : LinkHyps P F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col)
    (hreg : c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0)
    {f l : ℕ} (hfl : f ≤ l) (hvf : v < f) (hlu : l < u)
    (hcutf : P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨f - 1, by have := h.hL; have := h.huL; omega⟩)
    (hcutl : P.xi ⟨l + 2, by have := h.hL; have := h.huL; omega⟩ <
      P.zeta ⟨l, by have := h.hL; have := h.huL; omega⟩)
    (hin : ∀ (j : ℕ) (hj : j + 1 < m + 1), f < j → j ≤ l →
      P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, hj⟩)
    (hgen : P.zeta ⟨f, by have := h.hL; have := h.huL; omega⟩ <
      P.xi ⟨f + 1, by have := h.hL; have := h.huL; omega⟩)
    (ic : Fin m)
    (hfd : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic).val = f)
    (hld : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic).val = l)
    (hgenic : (SkewRibbonPeriod.toCornerProfile P).zeta ic.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ic.succ)
    {ω : MarkedInner} (hω : ω.IsLegal) (hca : ω.case = .a) (hp : 2 ≤ ω.period)
    (hw : ω.widthZ ≤ 1) {A : Diagram} (hA : IsConnectedSkew A)
    (hhigh : ω.period ≤ (c.top : ℤ)) (hchild : span (ω.compose A) < (c.top : ℕ))
    {nx : ℕ} (Paux : CornerGluing.Profile nx) (uaux : ℤ × ℤ)
    (hPaux : ω.compose (thickenedCoarse A) = CornerGluing.translate uaux Paux.cells)
    (w : ℤ × ℤ)
    (hcls : CornerGluing.translate w
      (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic) = ω.compose A) :
    ∃ (a : ℕ) (R S : Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
            ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ + 1) ↪ Fin (span (ω.compose A) + 1))
      (W : ResidueChildWindow c ((SkewRibbonPeriod.toCornerProfile Q).topVar + 1)
        (span (ω.compose A) + 1) (Fin n')
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ + 1)) R S)
      (U : ResidueChildWindow c (Paux.topVar + 1) (span (ω.compose A) + 1) (Fin nx)
        (Fin (interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q)
          ⟨f - F - 1, by have := h.hFv; have := h.huL; omega⟩ + 1)) R S),
      W.start = a ∧ U.start = ω.period.toNat := by
  have hL := h.hL
  have hFv := h.hFv
  have hvu := h.hvu
  have huL := h.huL
  let iq : Fin n' := ⟨f - F - 1, by omega⟩
  obtain ⟨a, d, ha, hd, R, S, W, hWs, hWr, hWc, hWi, hl⟩ :=
    link_child_residue_window P c h Q hQx hQz hreg hfl hvf hlu hcutf hcutl hin hgen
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
  have hblk := linkQ_child_block P h Q hQx hQz hfl hvf hlu hcutf hcutl hin
  have hQfirst : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q) iq).val = f - F - 1 :=
    congrArg Fin.val hblk.1
  have hQlast : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q) iq).val = l - F - 1 :=
    congrArg Fin.val hblk.2
  have hf1 : ((interiorBlockFirst Paux iaux).val : ℤ) = (f : ℤ) + w'.1 := by
    have := hfl'.1; rw [hfd] at this; exact this
  have hl1 : ((interiorBlockLast Paux iaux).val : ℤ) = (l : ℤ) + w'.1 := by
    have := hfl'.2; rw [hld] at this; exact this
  have hlen : interiorBlockLength Paux iaux =
      interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q) iq := by
    unfold interiorBlockLength
    omega
  have hlenQ : interiorBlockLength (SkewRibbonPeriod.toCornerProfile Q) iq = l - f := by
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
  -- flags of the child in the link, in terms of the parent's
  have keyQ : ∀ (k : ℕ) (hk : k ≤ l - f) (ha' : (interiorBlockFirst
      (SkewRibbonPeriod.toCornerProfile Q) iq).val + k < n'),
      (SkewRibbonPeriod.toCornerProfile Q).xi (⟨(interiorBlockFirst
        (SkewRibbonPeriod.toCornerProfile Q) iq).val + k, ha'⟩ : Fin n').succ =
          P.xi ⟨f + k + 1, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ ∧
        (SkewRibbonPeriod.toCornerProfile Q).zeta (⟨(interiorBlockFirst
          (SkewRibbonPeriod.toCornerProfile Q) iq).val + k, ha'⟩ : Fin n').castSucc =
          P.zeta ⟨f + k, by omega⟩ - P.zeta ⟨F + n' + 1, by omega⟩ := by
    intro k hk ha'
    have e : (⟨(interiorBlockFirst (SkewRibbonPeriod.toCornerProfile Q) iq).val + k, ha'⟩ : Fin n') =
        ⟨f - F - 1 + k, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e]
    constructor
    · change Q.xi (⟨f - F - 1 + k, _⟩ : Fin n').succ = _
      rw [linkQ_xi P h Q hQx]
      have e2 : (⟨linkRowIndex F u ((⟨f - F - 1 + k, by omega⟩ : Fin n').val + 1),
          by unfold linkRowIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = ⟨f + k + 1, by omega⟩ := by
        apply Fin.ext; unfold linkRowIndex; simp only; split_ifs <;> omega
      rw [e2]
    · change Q.zeta (⟨f - F - 1 + k, _⟩ : Fin n').castSucc = _
      rw [linkQ_zeta P h Q hQz]
      have e2 : (⟨linkColIndex F v (⟨f - F - 1 + k, by omega⟩ : Fin n').val,
          by unfold linkColIndex; split_ifs <;> omega⟩ : Fin (m + 1)) = ⟨f + k, by omega⟩ := by
        apply Fin.ext; unfold linkColIndex; simp only; split_ifs <;> omega
      rw [e2]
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
  subst hdd
  have hstA : (SkewRibbonPeriod.toCornerProfile Q).zeta
      (interiorBlockLast (SkewRibbonPeriod.toCornerProfile Q) iq).castSucc = (W.start : ℤ) := by
    rw [hWs]; exact hl
  have hstB : Paux.zeta (interiorBlockLast Paux iaux).castSucc = (W₀.start : ℤ) := by
    rw [hlast_eq, hz₁, hW₀s, Int.toNat_of_nonneg hω.period_pos.le]
  obtain ⟨U, hUs, -, -, -⟩ := windows_share_child_labels c (SkewRibbonPeriod.toCornerProfile Q)
    Paux iq iaux W W₀ hWr hWc hWi hW₀r hW₀c hW₀i rfl hlen
    (P.zeta ⟨F + n' + 1, by omega⟩ + (w'.2 - w'.1))
    (by
      intro k hk ha' hb
      have hk' : k ≤ l - f := by rw [← hlenQ]; exact hk
      have a1 := keyAux k hk' hb
      have a2 := keyQ k hk' ha'
      constructor
      · rw [a1.1, a2.1]; ring
      · rw [a1.2, a2.2]; ring)
    hstA hstB
  exact ⟨a, R, S, W, U, hWs, hUs.trans hW₀s⟩

end Pair

end SkewRestorationBash
