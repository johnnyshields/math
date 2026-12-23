-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Cross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Cross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Cross.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Corner
import SkewRibbonRecognition.Completion.ActivationProofs10Phase

/-!
# Two matched mixed sources have the same window blocks and the same sorting signs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`).  For a matched pair of mixed marks `ω`, `ω'` with the same phases, the
equivalences `φG` and `φZ` between the index types of the two block matrices carry the row and
column values of the window blocks to each other, and carry the private blocks to blocks of the same
order type.  The sorting signs of the low block `G_t` and of the two-copy block matrix are therefore
equal (`sG_eq`, `sZ_eq`), and the determinants of `H`, `G_t` and `G_0` are equal (`Hd_eq`, `Gd_eq`,
`G0d_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

theorem decList_cast {S S' : Finset ℤ} {m m' : ℕ} (hS : S = S') (hm : m = m') (i : Fin m) :
    decList S m i = decList S' m' (Fin.cast hm i) := by
  subst hS; subst hm; rfl

/-- The determinant `det JT(S, T)` of two decreasing lists. -/
noncomputable def Hd (S T : Finset ℤ) : Lambda :=
  (Matrix.of fun i j : Fin S.card => hh (decList S S.card i - decList T S.card j)).det

/-- The same with the column of value `0` replaced by the column of value `t`. -/
noncomputable def G0d (S T : Finset ℤ) (t : ℤ) : Lambda :=
  (Matrix.of fun i j : Fin S.card => hh (decList S S.card i -
    (if decList T S.card j = 0 then t else decList T S.card j))).det

section Blocks

variable {μ : MarkedInner} {s t : ℤ}

theorem det_lamH : (lamH (mxRho μ) (mxColV μ s t)).det = Hd (mxHr μ) (mxHc μ s t) := by
  unfold Hd
  congr 1
  ext i j
  simp only [lamH, mxRho, mxColV, Matrix.of_apply, Sum.elim_inl]
  congr 1; ring

theorem det_lamG : (lamG (mxRho μ) (mxColV μ s t)).det = Hd (markRows μ) (markCols μ t) := by
  unfold Hd
  congr 1

theorem det_lamG0 : (lamG0 (mxRho μ) (mxColV μ s t) t).det = G0d (markRows μ) (markCols μ t) t := by
  unfold G0d
  congr 1

end Blocks

section Matched

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t : ℤ}
  (h : WindowPair E U w ω ω')
include h

theorem mxHr_eq : mxHr ω = mxHr ω' := by
  unfold mxHr; rw [markRows_eq h, matched_width_eq h]

theorem mxHc_eq : mxHc ω s t = mxHc ω' s t := by
  unfold mxHc; rw [mxYw_eq h]

theorem markCols_eq' : markCols ω t = markCols ω' t := by
  rw [markCols_eq, markCols_eq, mxYw_eq h]

theorem Hd_eq : Hd (mxHr ω) (mxHc ω s t) = Hd (mxHr ω') (mxHc ω' s t) := by
  rw [mxHr_eq h, mxHc_eq h]

theorem Gd_eq : Hd (markRows ω) (markCols ω t) = Hd (markRows ω') (markCols ω' t) := by
  rw [markRows_eq h, markCols_eq' h]

theorem G0d_eq : G0d (markRows ω) (markCols ω t) t = G0d (markRows ω') (markCols ω' t) t := by
  rw [markRows_eq h, markCols_eq' h]

end Matched

/-- The equivalence of the low-block index types of two marks with the same mark rows. -/
noncomputable def phiG {ω ω' : MarkedInner} (hg : (mxHr ω).card = (mxHr ω').card) :
    (mxG ω ⊕ Unit) ≃ (mxG ω' ⊕ Unit) :=
  Equiv.sumCongr (finCongr hg) (Equiv.refl Unit)

section PackFacts

variable {μ : MarkedInner} {s t : ℤ}

/-- The row values of the low block, indexed through `up`. -/
noncomputable def valR (μ : MarkedInner) : mxG μ ⊕ Unit → ℤ :=
  Sum.elim (decList (mxHr μ) (mxHr μ).card) fun _ => (μ.width : ℤ)

/-- The column values of the low block, indexed through `cm`. -/
noncomputable def valC (μ : MarkedInner) (s : ℤ) : mxG μ ⊕ Unit → ℤ :=
  Sum.elim (decList (mxHc μ s t) (mxHr μ).card) fun _ => s

theorem mxRho_gam (i : mxG μ) :
    mxRho μ (Sum.inl (Sum.inl (Sum.inl i))) = μ.period + decList (mxHr μ) (mxHr μ).card i := rfl

theorem mxRho_kap (m : mxK μ) :
    mxRho μ (Sum.inl (Sum.inl (Sum.inr m))) = decList (privRows μ) (privRows μ).card m := rfl

theorem mxRho_low (b : mxB μ) :
    mxRho μ (Sum.inl (Sum.inr b)) = decList (markRows μ) (markRows μ).card b := rfl

theorem mxColV_gam (i : mxG μ) : mxColV μ s t (Sum.inl (Sum.inl (Sum.inl i))) =
    μ.period + decList (mxHc μ s t) (mxHr μ).card i := rfl

theorem mxColV_kap (m : mxK μ) : mxColV μ s t (Sum.inl (Sum.inl (Sum.inr m))) =
    decList (privCols μ) (privRows μ).card m := rfl

theorem mxColV_low (b : mxB μ) : mxColV μ s t (Sum.inl (Sum.inr b)) =
    decList (markCols μ t) (markRows μ).card b := rfl

theorem pack_up (P : MxPack μ s t) (b : mxB μ) :
    decList (markRows μ) (markRows μ).card b = valR μ (P.up b) := by
  have h := P.vals.row_up b
  unfold valR
  obtain ⟨x, hu⟩ : ∃ x, P.up b = x := ⟨_, rfl⟩
  rw [hu]
  rcases x with g | ⟨⟩
  · simp only [mxRow, hu, Sum.elim_inl] at h
    rw [mxRho_gam, mxRho_low] at h
    simp only [Sum.elim_inl]
    omega
  · simp only [mxRow, hu, Sum.elim_inr] at h
    rw [mxRho_low] at h
    simp only [Sum.elim_inr]
    have : mxRho μ (Sum.inr ()) = μ.period + μ.width := rfl
    omega

theorem pack_cm (P : MxPack μ s t) (x : mxG μ ⊕ Unit) :
    decList (markCols μ t) (markRows μ).card (P.cm x) = valC (t := t) μ s x := by
  unfold valC
  rcases x with g | ⟨⟩
  · have h := P.vals.col_cm g
    rw [mxColV_gam, mxColV_low] at h
    simp only [Sum.elim_inl]
    omega
  · have h := P.hs
    rw [mxColV_low] at h
    simpa using h

end PackFacts

section SignG

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t : ℤ}
  (h : WindowPair E U w ω ω') (hc : ω.case = .d) (hph : ω.HasPhases s t)
  (hph' : ω'.HasPhases s t)
include h hc hph hph'

theorem valR_phi (x : mxG ω ⊕ Unit) :
    valR ω' (phiG (by rw [mxHr_eq h]) x) = valR ω x := by
  unfold valR phiG
  rcases x with g | ⟨⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, finCongr_apply]
    exact (decList_cast (mxHr_eq h) (by rw [mxHr_eq h]) g).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    rw [matched_width_eq h]

theorem valC_phi (x : mxG ω ⊕ Unit) :
    valC (t := t) ω' s (phiG (by rw [mxHr_eq h]) x) = valC (t := t) ω s x := by
  unfold valC phiG
  rcases x with g | ⟨⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, finCongr_apply]
    exact (decList_cast (mxHc_eq h) (by rw [mxHr_eq h]) g).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]

/-- **The sign of the low block is common to a matched pair.** -/
theorem sG_eq (P : MxPack ω s t) (P' : MxPack ω' s t) : P.sG = P'.sG := by
  have hl := h.legal
  have hl' := h.legal'
  have hc' : ω'.case = .d := h.hcase ▸ hc
  have hb : (markRows ω).card = (markRows ω').card := by rw [markRows_eq h]
  have key := permSign_pattern (I := mxG ω ⊕ Unit) (I' := mxG ω' ⊕ Unit)
    (ξ := decList (markRows ω) (markRows ω).card)
    (ζ := decList (markCols ω t) (markRows ω).card)
    (ξ' := decList (markRows ω') (markRows ω').card)
    (ζ' := decList (markCols ω' t) (markRows ω').card)
    (decList_strictAnti _ rfl) (decList_strictAnti _ (markCols_card hl hc hph))
    (decList_strictAnti _ rfl) (decList_strictAnti _ (markCols_card hl' hc' hph'))
    (er := P.up.symm) (ec := P.cm) (er' := P'.up.symm) (ec' := P'.cm)
    (ρ := valR ω) (c := valC (t := t) ω s) (ρ' := valR ω') (c' := valC (t := t) ω' s)
    (fun x => by have := pack_up P (P.up.symm x); rwa [Equiv.apply_symm_apply] at this)
    (fun x => pack_cm P x)
    (fun x => by have := pack_up P' (P'.up.symm x); rwa [Equiv.apply_symm_apply] at this)
    (fun x => pack_cm P' x)
    (phiG (by rw [mxHr_eq h]))
    (fun x y => by rw [valR_phi h hc hph hph', valR_phi h hc hph hph'])
    (fun x y => by rw [valC_phi h hc hph hph', valC_phi h hc hph hph'])
  simpa [MxPack.sG] using key

end SignG

/-! ### The two-copy block matrix -/

theorem pattern_zlike {I I' : Type*} (φ : I ≃ I') (KI KA : I → Prop) (f : I → ℤ) (f' : I' → ℤ)
    (r v : ℤ) (hv : 0 ≤ v) (hr : 0 < r)
    (hcl : ∀ x, (KI x ∧ v < f x ∧ f x < r ∧ v < f' (φ x) ∧ f' (φ x) < r) ∨
      (KA x ∧ r + v < f x ∧ f x < 2 * r ∧ r + v < f' (φ x) ∧ f' (φ x) < 2 * r) ∨
      (¬ KI x ∧ ¬ KA x ∧ f' (φ x) = f x ∧ (f x ≤ v ∨ (r ≤ f x ∧ f x ≤ r + v) ∨ 2 * r ≤ f x)))
    (hKI : ∀ x y, KI x → KI y → (f x < f y ↔ f' (φ x) < f' (φ y)))
    (hKA : ∀ x y, KA x → KA y → (f x < f y ↔ f' (φ x) < f' (φ y))) :
    ∀ x y, f x < f y ↔ f' (φ x) < f' (φ y) := by
  intro x y
  rcases hcl x with ⟨hx, hx1, hx2, hx3, hx4⟩ | ⟨hx, hx1, hx2, hx3, hx4⟩ | ⟨hx, hx', hx1, hx2⟩ <;>
    rcases hcl y with ⟨hy, hy1, hy2, hy3, hy4⟩ | ⟨hy, hy1, hy2, hy3, hy4⟩ | ⟨hy, hy', hy1, hy2⟩
  · exact hKI x y hx hy
  · omega
  · omega
  · omega
  · exact hKA x y hx hy
  · omega
  · omega
  · omega
  · omega

section ZSign

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t : ℤ}

/-- The equivalence of the index types of the block matrices of two marks with the same blocks
sizes. -/
noncomputable def phiI {ω ω' : MarkedInner} (hg : (mxHr ω).card = (mxHr ω').card)
    (hk : (privRows ω).card = (privRows ω').card) (hb : (markRows ω).card = (markRows ω').card) :
    MxI (mxG ω) (mxK ω) (mxB ω) ≃ MxI (mxG ω') (mxK ω') (mxB ω') :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr (finCongr hg) (finCongr hk)) (finCongr hb))
    (Equiv.refl Unit)

/-- The same for the high rows. -/
noncomputable def phiA {ω ω' : MarkedInner} (hg : (mxHr ω).card = (mxHr ω').card)
    (hk : (privRows ω).card = (privRows ω').card) :
    MxA (mxG ω) (mxK ω) ≃ MxA (mxG ω') (mxK ω') :=
  Equiv.sumCongr (Equiv.sumCongr (finCongr hg) (finCongr hk)) (Equiv.refl Unit)

/-- The same for the two-copy block matrix. -/
noncomputable def phiZ {ω ω' : MarkedInner} (hg : (mxHr ω).card = (mxHr ω').card)
    (hk : (privRows ω).card = (privRows ω').card) (hb : (markRows ω).card = (markRows ω').card) :
    (MxI (mxG ω) (mxK ω) (mxB ω) ⊕ MxA (mxG ω) (mxK ω)) ≃
      (MxI (mxG ω') (mxK ω') (mxB ω') ⊕ MxA (mxG ω') (mxK ω')) :=
  Equiv.sumCongr (phiI hg hk hb) (phiA hg hk)

variable (h : WindowPair E U w ω ω') (hc : ω.case = .d) (hph : ω.HasPhases s t)
  (hph' : ω'.HasPhases s t)
  (hg : (mxHr ω).card = (mxHr ω').card) (hk : (privRows ω).card = (privRows ω').card)
  (hb : (markRows ω).card = (markRows ω').card)

section
include h hc hph hph'

theorem rhoE_gam (i : mxG ω) :
    mxRho ω' (Sum.inl (Sum.inl (Sum.inl (Fin.cast hg i)))) = mxRho ω (Sum.inl (Sum.inl (Sum.inl i))) := by
  rw [mxRho_gam, mxRho_gam, ← decList_cast (mxHr_eq h) hg i, matched_period_eq h]

theorem rhoE_low (b : mxB ω) :
    mxRho ω' (Sum.inl (Sum.inr (Fin.cast hb b))) = mxRho ω (Sum.inl (Sum.inr b)) := by
  rw [mxRho_low, mxRho_low, ← decList_cast (markRows_eq h) hb b]

theorem colE_gam (i : mxG ω) :
    mxColV ω' s t (Sum.inl (Sum.inl (Sum.inl (Fin.cast hg i)))) =
      mxColV ω s t (Sum.inl (Sum.inl (Sum.inl i))) := by
  rw [mxColV_gam, mxColV_gam, ← decList_cast (mxHc_eq h) hg i, matched_period_eq h]

theorem colE_low (b : mxB ω) :
    mxColV ω' s t (Sum.inl (Sum.inr (Fin.cast hb b))) = mxColV ω s t (Sum.inl (Sum.inr b)) := by
  rw [mxColV_low, mxColV_low, ← decList_cast (markCols_eq' h) hb b]

/-- The kinds of the rows of the two-copy block matrix whose values are not window values. -/
def KI {γ κ β : Type*} (x : MxI γ κ β ⊕ MxA γ κ) : Prop :=
  ∃ m, x = Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))

def KA {γ κ β : Type*} (x : MxI γ κ β ⊕ MxA γ κ) : Prop :=
  ∃ m, x = Sum.inr (Sum.inl (Sum.inr m))

theorem zRho_pattern (x y : MxI (mxG ω) (mxK ω) (mxB ω) ⊕ MxA (mxG ω) (mxK ω)) :
    zRho ω.period (mxRho ω) x < zRho ω.period (mxRho ω) y ↔
      zRho ω'.period (mxRho ω') (phiZ hg hk hb x) <
        zRho ω'.period (mxRho ω') (phiZ hg hk hb y) := by
  have hl := h.legal
  have hl' := h.legal'
  have hc' : ω'.case = .d := h.hcase ▸ hc
  have hper := matched_period_eq h
  have hw := matched_width_eq h
  obtain ⟨-, -, -, hv1, hvr, -⟩ := mixedWords hl hc hph
  refine pattern_zlike (phiZ hg hk hb) KI KA _ _ ω.period ω.width (by omega) (by omega) ?_ ?_ ?_ x y
  · intro x
    rcases x with (((g | m) | b) | ⟨⟩) | ((g | m) | ⟨⟩)
    · right; right
      have h1 := rho_gam hl hc hph g
      have h2 := rhoE_gam h hc hph hph' hg g
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho, Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), h2, ?_⟩
      omega
    · left
      have h1 := rho_kap hl hc hph m
      have h2 := rho_kap hl' hc' hph' (Fin.cast hk m)
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho, Sum.elim_inl]
      refine ⟨⟨m, rfl⟩, ?_⟩
      omega
    · right; right
      have h1 := rho_low hl hc hph b
      have h2 := rhoE_low h hc hph hph' hb b
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho, Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), h2, ?_⟩
      omega
    · right; right
      rename_i u; obtain rfl : u = () := rfl
      have p1 : mxRho ω (Sum.inr ()) = ω.period + ω.width := rho_port
      have p2 : mxRho ω' (Sum.inr ()) = ω'.period + ω'.width := rho_port
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, zRho, Sum.elim_inl,
        Equiv.refl_apply]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by omega, ?_⟩
      omega
    · right; right
      have h1 := rho_gam hl hc hph g
      have h2 := rhoE_gam h hc hph hph' hg g
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho,
        Sum.elim_inr, mxTop, Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by rw [h2]; omega, ?_⟩
      omega
    · right; left
      have h1 := rho_kap hl hc hph m
      have h2 := rho_kap hl' hc' hph' (Fin.cast hk m)
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho,
        Sum.elim_inr, mxTop, Sum.elim_inl]
      refine ⟨⟨m, rfl⟩, ?_⟩
      omega
    · right; right
      rename_i u; obtain rfl : u = () := rfl
      have p1 : mxRho ω (Sum.inr ()) = ω.period + ω.width := rho_port
      have p2 : mxRho ω' (Sum.inr ()) = ω'.period + ω'.width := rho_port
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inr, zRho, Sum.elim_inr, mxTop,
        Equiv.refl_apply]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by omega, ?_⟩
      omega
  · rintro x y ⟨m, rfl⟩ ⟨m', rfl⟩
    have := (decList_strictAnti (privRows ω) rfl).lt_iff_gt (a := m) (b := m')
    have := (decList_strictAnti (privRows ω') rfl).lt_iff_gt (a := Fin.cast hk m) (b := Fin.cast hk m')
    simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho, Sum.elim_inl,
      mxRho_kap, Fin.cast_lt_cast]
    simp_all
  · rintro x y ⟨m, rfl⟩ ⟨m', rfl⟩
    have := (decList_strictAnti (privRows ω) rfl).lt_iff_gt (a := m) (b := m')
    have := (decList_strictAnti (privRows ω') rfl).lt_iff_gt (a := Fin.cast hk m) (b := Fin.cast hk m')
    simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zRho,
      Sum.elim_inr, mxTop, Sum.elim_inl, mxRho_kap, Fin.cast_lt_cast]
    rw [hper]
    simp_all

theorem zCol_pattern (P : MxPack ω s t) (P' : MxPack ω' s t)
    (x y : MxI (mxG ω) (mxK ω) (mxB ω) ⊕ MxA (mxG ω) (mxK ω)) :
    zCol ω.period P.cm (mxColV ω s t) x < zCol ω.period P.cm (mxColV ω s t) y ↔
      zCol ω'.period P'.cm (mxColV ω' s t) (phiZ hg hk hb x) <
        zCol ω'.period P'.cm (mxColV ω' s t) (phiZ hg hk hb y) := by
  have hl := h.legal
  have hl' := h.legal'
  have hc' : ω'.case = .d := h.hcase ▸ hc
  have hper := matched_period_eq h
  have hw := matched_width_eq h
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  have hs1 := P.hs
  have hs2 := P'.hs
  refine pattern_zlike (phiZ hg hk hb) KI KA _ _ ω.period ω.width (by omega) (by omega) ?_ ?_ ?_ x y
  · intro x
    rcases x with (((g | m) | b) | ⟨⟩) | ((g | m) | ⟨⟩)
    · right; right
      have h1 := col_gam hl hc hph g
      have h2 := colE_gam h hc hph hph' hg g
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
        Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), h2, ?_⟩
      omega
    · left
      have h1 := col_kap hl hc hph m
      have h2 := col_kap hl' hc' hph' (Fin.cast hk m)
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
        Sum.elim_inl]
      refine ⟨⟨m, rfl⟩, ?_⟩
      omega
    · right; right
      have h1 := col_low hl hc hph b
      have h2 := colE_low h hc hph hph' hb b
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
        Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), h2, ?_⟩
      omega
    · right; right
      rename_i u; obtain rfl : u = () := rfl
      have p1 : mxColV ω s t (Sum.inr ()) = t := col_port
      have p2 : mxColV ω' s t (Sum.inr ()) = t := col_port
      simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, zCol, Sum.elim_inl,
        Equiv.refl_apply]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by omega, ?_⟩
      omega
    · right; right
      have h1 := col_gam hl hc hph g
      have h2 := colE_gam h hc hph hph' hg g
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
        Sum.elim_inr, mxCol, Sum.elim_inl]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by rw [h2]; omega, ?_⟩
      omega
    · right; left
      have h1 := col_kap hl hc hph m
      have h2 := col_kap hl' hc' hph' (Fin.cast hk m)
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
        Sum.elim_inr, mxCol, Sum.elim_inl]
      refine ⟨⟨m, rfl⟩, ?_⟩
      omega
    · right; right
      rename_i u; obtain rfl : u = () := rfl
      simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inr, zCol, Sum.elim_inr, mxCol,
        Equiv.refl_apply]
      refine ⟨(by rintro ⟨m, hm⟩; cases hm), (by rintro ⟨m, hm⟩; cases hm), by omega, ?_⟩
      omega
  · rintro x y ⟨m, rfl⟩ ⟨m', rfl⟩
    have := (decList_strictAnti (privCols ω) (privCols_card hl)).lt_iff_gt (a := m) (b := m')
    have := (decList_strictAnti (privCols ω') (privCols_card hl')).lt_iff_gt
      (a := Fin.cast hk m) (b := Fin.cast hk m')
    simp only [phiZ, phiI, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
      Sum.elim_inl, mxColV_kap, Fin.cast_lt_cast]
    simp_all
  · rintro x y ⟨m, rfl⟩ ⟨m', rfl⟩
    have := (decList_strictAnti (privCols ω) (privCols_card hl)).lt_iff_gt (a := m) (b := m')
    have := (decList_strictAnti (privCols ω') (privCols_card hl')).lt_iff_gt
      (a := Fin.cast hk m) (b := Fin.cast hk m')
    simp only [phiZ, phiA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finCongr_apply, zCol,
      Sum.elim_inr, mxCol, Sum.elim_inl, mxColV_kap, Fin.cast_lt_cast]
    rw [hper]
    simp_all

include hg hk hb in
/-- **The sign of the two-copy block matrix is common to a matched pair.** -/
theorem sZ_eq (P : MxPack ω s t) (P' : MxPack ω' s t) : P.sZ = P'.sZ := by
  have key := permSign_pattern
    (ξ := (cellProfile (twoCopy ω)).2.xi) (ζ := (cellProfile (twoCopy ω)).2.zeta)
    (ξ' := (cellProfile (twoCopy ω')).2.xi) (ζ' := (cellProfile (twoCopy ω')).2.zeta)
    (cellProfile (twoCopy ω)).2.xi_strictAnti (cellProfile (twoCopy ω)).2.zeta_strictAnti
    (cellProfile (twoCopy ω')).2.xi_strictAnti (cellProfile (twoCopy ω')).2.zeta_strictAnti
    (er := P.erZ) (ec := P.ecZ) (er' := P'.erZ) (ec' := P'.ecZ)
    P.herZ P.hecZ P'.herZ P'.hecZ (phiZ hg hk hb)
    (zRho_pattern h hc hph hph' hg hk hb) (zCol_pattern h hc hph hph' hg hk hb P P')
  exact key

end

end ZSign

end SkewRibbonRecognition.Comparison
