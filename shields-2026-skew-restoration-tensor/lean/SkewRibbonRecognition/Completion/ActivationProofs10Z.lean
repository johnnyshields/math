-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Z.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Z.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Z.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Flags
import SkewRibbonRecognition.Completion.ActivationProofs9Trace

/-!
# The two-copy block matrix of the mixed source is the Jacobi--Trudi matrix of its two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  The
block matrix `Z = [[M, Y], [L, B_s]]` of the mixed source `J = μ.E` is the matrix
`(h_{ρ_Z x - c_Z y})` with row values `ρ_Z = ρ ⊕ (r + ρ ∘ top)` and column values
`c_Z = c ⊕ (r + c ∘ mxCol)` (`mxZ_eq`).  These are the beta flags of the two-copy diagram
`μ.compose row2` (`mixed_rows_iff`, `mixed_columns_two_iff`), so `Z` is the Jacobi--Trudi matrix of
that diagram up to one sorting sign (`mxZ_det`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open SkewGluing Matrix

variable {μ : MarkedInner} {s t : ℤ}

section Exists

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

/-- **The value conditions of `MxVals`, with the value of the port column.** -/
theorem mxVals_exists' {F : Type*} [Field F] (hh : ℤ → F) (hneg : ∀ n, n < 0 → hh n = 0) :
    ∃ (up : mxB μ ≃ mxG μ ⊕ Unit) (cm : mxG μ ⊕ Unit ≃ mxB μ),
      MxVals hh up cm μ.period (mxRho μ) (mxColV μ s t) ∧
        mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s := by
  classical
  obtain ⟨ht0, hts, hsv, hv1, hvr, hsp, -⟩ := mixedWords hl hc hph
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have hHr := card_mxHr hl hc hph
  have sH := decList_strictAnti (mxHr μ) (rfl : (mxHr μ).card = _)
  have sHc := decList_strictAnti (mxHc μ s t) hCm
  have sR := decList_strictAnti (markRows μ) (rfl : (markRows μ).card = _)
  have sMc := decList_strictAnti (markCols μ t) hMc
  have sB := decList_strictAnti (privRows μ) (rfl : (privRows μ).card = _)
  have sC := decList_strictAnti (privCols μ) (privCols_card hl)
  -- the equivalence `up`
  obtain ⟨e1, he1⟩ := exists_equiv_of_values
    (ι := mxG μ ⊕ Unit) (M := (markRows μ).card)
    (Sum.elim (decList (mxHr μ) (mxHr μ).card) fun _ => (μ.width : ℤ))
    (decList (markRows μ) (markRows μ).card)
    (Function.Injective.sumElim sH.injective (fun a b _ => Subsingleton.elim a b) (by
      intro i _ h
      have := decList_mem (mxHr μ) (rfl : (mxHr μ).card = _) i
      exact (mxHr_subset hl hc hph this).2 h))
    sR.injective (by
      intro x
      constructor
      · rintro ⟨y, rfl⟩
        rcases y with i | ⟨⟩
        · exact exists_decList _ rfl ((mxHr_subset hl hc hph (decList_mem _ rfl i)).1)
        · exact exists_decList _ rfl (v_mem hl hc hph)
      · rintro ⟨i, rfl⟩
        have hm := decList_mem (markRows μ) (rfl : (markRows μ).card = _) i
        by_cases hx : decList (markRows μ) (markRows μ).card i = μ.width
        · exact ⟨Sum.inr (), by simp [hx]⟩
        · obtain ⟨j, hj⟩ := exists_decList (mxHr μ) (rfl : (mxHr μ).card = _)
            (show decList (markRows μ) (markRows μ).card i ∈ mxHr μ from
              Finset.mem_erase.mpr ⟨hx, hm⟩)
          exact ⟨Sum.inl j, by simpa using hj⟩)
  -- the equivalence `cm`
  obtain ⟨e2, he2⟩ := exists_equiv_of_values
    (ι := mxG μ ⊕ Unit) (M := (markRows μ).card)
    (Sum.elim (decList (mxHc μ s t) (mxHr μ).card) fun _ => s)
    (decList (markCols μ t) (markRows μ).card)
    (Function.Injective.sumElim sHc.injective (fun a b _ => Subsingleton.elim a b) (by
      intro i _ h
      have := decList_mem (mxHc μ s t) hCm i
      exact ((mxHc_mem hl hc hph).mp this).1 h))
    sMc.injective (by
      intro x
      constructor
      · rintro ⟨y, rfl⟩
        rcases y with i | ⟨⟩
        · have := (mxHc_mem hl hc hph).mp (decList_mem _ hCm i)
          exact exists_decList _ hMc ((markCols_mem hl hc hph).mpr ⟨this.2.1, this.2.2⟩)
        · exact exists_decList _ hMc ((markCols_mem hl hc hph).mpr
            ⟨show s ≠ t by omega, s_mem hl hc hph⟩)
      · rintro ⟨i, rfl⟩
        have hm := (markCols_mem hl hc hph).mp (decList_mem (markCols μ t) hMc i)
        by_cases hx : decList (markCols μ t) (markRows μ).card i = s
        · exact ⟨Sum.inr (), by simp [hx]⟩
        · obtain ⟨j, hj⟩ := exists_decList (mxHc μ s t) hCm
            ((mxHc_mem hl hc hph).mpr ⟨hx, hm.1, hm.2⟩)
          exact ⟨Sum.inl j, by simpa using hj⟩)
  refine ⟨e1.symm, e2, ?_, ?_⟩
  swap
  · have h1 := he2 (Sum.inr ())
    simp only [mxColV, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
    exact h1
  refine ⟨hneg, fun b => ?_, fun g => ?_, fun m g => ?_, fun b y => ?_⟩
  · -- row_up
    have h1 : decList (markRows μ) (markRows μ).card b =
        Sum.elim (decList (mxHr μ) (mxHr μ).card) (fun _ => (μ.width : ℤ)) (e1.symm b) := by
      have := he1 (e1.symm b)
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨y, hy⟩ : ∃ y, e1.symm b = y := ⟨_, rfl⟩
    simp only [mxRow]
    rw [hy] at h1 ⊢
    rcases y with i | ⟨⟩
    · simp only [mxRow, mxRho, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
      rw [h1]
    · simp only [mxRow, mxRho, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
      rw [h1]
  · -- col_cm
    have h1 := he2 (Sum.inl g)
    simp only [mxColV, Sum.elim_inl, Sum.elim_inr] at h1 ⊢
    rw [h1]
  · -- kg_lt
    simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
    have := (mem_privRows hl hc hph).mp (decList_mem (privRows μ) (rfl : (privRows μ).card = _) m)
    have h2 := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm g)
    have := (mem_mxYw hl hc hph).mp h2.2.2
    omega
  · -- bl_lt
    have hb := (mem_markRows hl hc hph).mp (decList_mem (markRows μ) (rfl : (markRows μ).card = _) b)
    rcases y with i | m
    · simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
      have h2 := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm i)
      have := (mem_mxYw hl hc hph).mp h2.2.2
      omega
    · simp only [mxRho, mxColV, Sum.elim_inl, Sum.elim_inr]
      have := (mem_privCols hl hc hph).mp
        (decList_mem (privCols μ) (privCols_card hl) m)
      omega
end Exists

section Generic

variable {γ κ β F : Type*} [Field F] [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ]
  [DecidableEq κ] [DecidableEq β]

/-- The row values of the two-copy block matrix. -/
def zRho (Q : ℤ) (ρ : MxI γ κ β → ℤ) : MxI γ κ β ⊕ MxA γ κ → ℤ :=
  Sum.elim ρ fun a => Q + ρ (mxTop a)

/-- The column values of the two-copy block matrix. -/
def zCol (Q : ℤ) (cm : γ ⊕ Unit ≃ β) (c : MxI γ κ β → ℤ) : MxI γ κ β ⊕ MxA γ κ → ℤ :=
  Sum.elim c fun a => Q + c (mxCol cm a)

/-- **The block matrix `Z` is the value matrix of `zRho`, `zCol`.** -/
theorem mxZ_eq {hh : ℤ → F} {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {Q : ℤ}
    {ρ c : MxI γ κ β → ℤ} (h : MxVals hh up cm Q ρ c)
    (hY : ∀ x, (∀ b, mxRow up b ≠ x) → ρ x < Q + c (Sum.inl (Sum.inr (cm (Sum.inr ())))))
    (hZ : ∀ x (a : MxA γ κ), a ≠ Sum.inr () → ρ x < Q + c (mxCol cm a)) :
    mxZ up cm (mxValMat hh ρ c) (mxValRaised hh Q ρ c) =
      Matrix.of fun x y => hh (zRho Q ρ x - zCol Q cm c y) := by
  ext (x | a) (y | a')
  · simp [mxZ, zRho, zCol, mxValMat]
  · rcases a' with a' | ⟨⟩
    · simp only [mxZ, fromBlocks_apply₁₂, mxY, Matrix.of_apply, zRho, zCol, Sum.elim_inl,
        Sum.elim_inr]
      rw [if_neg (by simp), h.hneg _ (by have := hZ x (Sum.inl a') (by simp); omega)]
    · simp only [mxZ, fromBlocks_apply₁₂, mxY, Matrix.of_apply, zRho, zCol, Sum.elim_inl,
        Sum.elim_inr, if_true]
      simp only [mxCol, Sum.elim_inr]
      by_cases hx : ∃ b, mxRow up b = x
      · obtain ⟨b, rfl⟩ := hx
        unfold mxYv
        rw [Finset.sum_eq_single b]
        · simp only [if_true, mxValMat, Matrix.of_apply, h.row_up, mxCol]
          congr 1; ring
        · intro b' _ hb'
          rw [if_neg (fun e => hb' (mxRow_injective up e))]
        · simp
      · push_neg at hx
        unfold mxYv
        rw [Finset.sum_eq_zero (fun b _ => if_neg (hx b)), h.hneg _
          (by have := hY x hx; omega)]
  · simp [mxZ, zRho, zCol, mxValRaised, mxL]
  · simp only [mxZ, fromBlocks_apply₂₂, mxBs, Matrix.of_apply, zRho, zCol, Sum.elim_inr,
      mxValMat]
    congr 1; ring

end Generic

section Values

variable (hl : μ.IsLegal) (hc : μ.case = .d) (hph : μ.HasPhases s t)
include hl hc hph

theorem rho_low (b : mxB μ) : 0 ≤ mxRho μ (Sum.inl (Sum.inr b)) ∧
    mxRho μ (Sum.inl (Sum.inr b)) ≤ μ.width := by
  have h := (mem_markRows hl hc hph).mp (decList_mem (markRows μ) (rfl : (markRows μ).card = _) b)
  simp only [mxRho, Sum.elim_inl, Sum.elim_inr]
  exact h.1

theorem rho_kap (m : mxK μ) : (μ.width : ℤ) < mxRho μ (Sum.inl (Sum.inl (Sum.inr m))) ∧
    mxRho μ (Sum.inl (Sum.inl (Sum.inr m))) < μ.period := by
  have h := (mem_privRows hl hc hph).mp (decList_mem (privRows μ) (rfl : (privRows μ).card = _) m)
  simp only [mxRho, Sum.elim_inl, Sum.elim_inr]
  exact h.1

theorem rho_gam (g : mxG μ) : μ.period ≤ mxRho μ (Sum.inl (Sum.inl (Sum.inl g))) ∧
    mxRho μ (Sum.inl (Sum.inl (Sum.inl g))) < μ.period + μ.width := by
  have h := mxHr_subset hl hc hph (decList_mem (mxHr μ) (rfl : (mxHr μ).card = _) g)
  have h2 := (mem_markRows hl hc hph).mp h.1
  have h3 := h.2
  simp only [mxRho, Sum.elim_inl, Sum.elim_inr]
  omega

omit hl hc hph in
theorem rho_port : mxRho μ (Sum.inr ()) = μ.period + μ.width := rfl

theorem col_low (b : mxB μ) : 0 ≤ mxColV μ s t (Sum.inl (Sum.inr b)) ∧
    mxColV μ s t (Sum.inl (Sum.inr b)) ≤ μ.width ∧ mxColV μ s t (Sum.inl (Sum.inr b)) ≠ t := by
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have h := (markCols_mem hl hc hph).mp (decList_mem (markCols μ t) hMc b)
  have h2 := (mem_mxYw hl hc hph).mp h.2
  simp only [mxColV, Sum.elim_inl, Sum.elim_inr]
  exact ⟨h2.1.1, h2.1.2, h.1⟩

theorem col_kap (m : mxK μ) : (μ.width : ℤ) < mxColV μ s t (Sum.inl (Sum.inl (Sum.inr m))) ∧
    mxColV μ s t (Sum.inl (Sum.inl (Sum.inr m))) < μ.period := by
  have h := (mem_privCols hl hc hph).mp
    (decList_mem (privCols μ) (privCols_card hl) m)
  simp only [mxColV, Sum.elim_inl, Sum.elim_inr]
  exact h.1

theorem col_gam (g : mxG μ) : μ.period ≤ mxColV μ s t (Sum.inl (Sum.inl (Sum.inl g))) ∧
    mxColV μ s t (Sum.inl (Sum.inl (Sum.inl g))) ≤ μ.period + μ.width ∧
    mxColV μ s t (Sum.inl (Sum.inl (Sum.inl g))) ≠ μ.period + s ∧
    mxColV μ s t (Sum.inl (Sum.inl (Sum.inl g))) ≠ μ.period + t := by
  have hCm := card_mxHc hl hc hph
  have h := (mxHc_mem hl hc hph).mp (decList_mem (mxHc μ s t) hCm g)
  have h2 := (mem_mxYw hl hc hph).mp h.2.2
  simp only [mxColV, Sum.elim_inl, Sum.elim_inr]
  have := h.1; have := h.2.1
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> intro e <;> omega

omit hl hc hph in
theorem col_port : mxColV μ s t (Sum.inr ()) = t := rfl

theorem zRho_inj : Function.Injective (zRho μ.period (mxRho μ) : MxI (mxG μ) (mxK μ) (mxB μ) ⊕
    MxA (mxG μ) (mxK μ) → ℤ) := by
  have hinj := mxRho_inj hl hc hph
  obtain ⟨-, -, -, -, hvr, -⟩ := mixedWords hl hc hph
  have top_gt : ∀ a : MxA (mxG μ) (mxK μ), (μ.width : ℤ) < mxRho μ (mxTop a) := fun a => by
    rcases a with (g | m) | ⟨⟩
    · have := rho_gam hl hc hph g; simp only [mxTop, Sum.elim_inl]; omega
    · have := rho_kap hl hc hph m; simp only [mxTop, Sum.elim_inl]; omega
    · simp only [mxTop, Sum.elim_inr, rho_port]; omega
  have top_inj : Function.Injective (mxRho μ ∘ (mxTop : MxA (mxG μ) (mxK μ) → _)) := by
    intro a b h
    have := hinj h
    rcases a with (g | m) | ⟨⟩ <;> rcases b with (g' | m') | ⟨⟩ <;>
      simp_all [mxTop]
  have hle : ∀ x : MxI (mxG μ) (mxK μ) (mxB μ), mxRho μ x ≤ μ.period + μ.width := fun x => by
    rcases x with ((g | m) | b) | ⟨⟩
    · exact (rho_gam hl hc hph g).2.le
    · have := rho_kap hl hc hph m; omega
    · have := rho_low hl hc hph b; omega
    · exact rho_port.le
  rintro (x | a) (y | b) h
  · simp only [zRho, Sum.elim_inl] at h; rw [hinj h]
  · exfalso; simp only [zRho, Sum.elim_inl, Sum.elim_inr] at h
    have := top_gt b; have := hle x; omega
  · exfalso; simp only [zRho, Sum.elim_inl, Sum.elim_inr] at h
    have := top_gt a; have := hle y; omega
  · simp only [zRho, Sum.elim_inr] at h
    exact congrArg Sum.inr (top_inj (show mxRho μ (mxTop a) = mxRho μ (mxTop b) by omega))

omit hl hc hph in
theorem mxCol_injective {γ κ β : Type*} (cm : γ ⊕ Unit ≃ β) :
    Function.Injective (mxCol (κ := κ) cm) := by
  rintro ((g | m) | ⟨⟩) ((g' | m') | ⟨⟩) h <;>
    simp only [mxCol, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
    first | exact h | rfl

theorem zCol_inj (cm : mxG μ ⊕ Unit ≃ mxB μ)
    (hs : mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s) :
    Function.Injective (zCol μ.period cm (mxColV μ s t) : MxI (mxG μ) (mxK μ) (mxB μ) ⊕
      MxA (mxG μ) (mxK μ) → ℤ) := by
  have hinj := mxColV_inj hl hc hph
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  have cls : ∀ y : MxI (mxG μ) (mxK μ) (mxB μ), mxColV μ s t y ≤ μ.period + μ.width ∧
      (mxColV μ s t y ≠ μ.period + s) := fun y => by
    rcases y with ((g | m) | b) | ⟨⟩
    · have := col_gam hl hc hph g; omega
    · have := col_kap hl hc hph m; omega
    · have := col_low hl hc hph b; omega
    · rw [col_port]; omega
  have sec : ∀ a : MxA (mxG μ) (mxK μ), μ.period + μ.width < μ.period + mxColV μ s t (mxCol cm a) ∨
      μ.period + mxColV μ s t (mxCol cm a) = μ.period + s := fun a => by
    rcases a with (g | m) | ⟨⟩
    · have := col_gam hl hc hph g; left; simp only [mxCol, Sum.elim_inl]; omega
    · have := col_kap hl hc hph m; left; simp only [mxCol, Sum.elim_inl]; omega
    · right; simp only [mxCol, Sum.elim_inr]; rw [hs]
  rintro (x | a) (y | b) h
  · simp only [zCol, Sum.elim_inl] at h; rw [hinj h]
  · exfalso; simp only [zCol, Sum.elim_inl, Sum.elim_inr] at h
    have := cls x; have := sec b; omega
  · exfalso; simp only [zCol, Sum.elim_inl, Sum.elim_inr] at h
    have := cls y; have := sec a; omega
  · simp only [zCol, Sum.elim_inr] at h
    exact congrArg Sum.inr (mxCol_injective cm (hinj (by omega)))

theorem zRho_range (k : ℤ) :
    (∃ x, zRho μ.period (mxRho μ) x = k) ↔ k ∈ betaX (twoCopy μ) := by
  have hsp2 : span row2 = 2 := by exact_mod_cast span_row2
  unfold twoCopy
  rw [mixed_rows_iff hl hc hph row2_connected, hsp2]
  obtain ⟨-, -, -, -, hvr, -⟩ := mixedWords hl hc hph
  have hv := v_mem hl hc hph
  have lowv : ∀ b : mxB μ, decList (markRows μ) (markRows μ).card b ∈ markRows μ :=
    fun b => decList_mem _ rfl b
  have kapv : ∀ m : mxK μ, decList (privRows μ) (privRows μ).card m ∈ privRows μ :=
    fun m => decList_mem _ rfl m
  have gamv : ∀ g : mxG μ, decList (mxHr μ) (mxHr μ).card g ∈ markRows μ ∧
      decList (mxHr μ) (mxHr μ).card g ≠ μ.width :=
    fun g => mxHr_subset hl hc hph (decList_mem _ rfl g)
  constructor
  · rintro ⟨(((g | m) | b) | ⟨⟩) | ((g | m) | ⟨⟩), rfl⟩
    · left; exact ⟨1, by norm_num, _, (gamv g).1, by simp [zRho, mxRho]⟩
    · right; exact ⟨0, by norm_num, _, kapv m, by simp [zRho, mxRho]⟩
    · left; exact ⟨0, by norm_num, _, lowv b, by simp [zRho, mxRho]⟩
    · left; exact ⟨1, by norm_num, _, hv, by simp [zRho, mxRho]⟩
    · left; exact ⟨2, by norm_num, _, (gamv g).1, by simp [zRho, mxRho, mxTop]; ring⟩
    · right; exact ⟨1, by norm_num, _, kapv m, by simp [zRho, mxRho, mxTop]⟩
    · left; exact ⟨2, by norm_num, _, hv, by simp [zRho, mxRho, mxTop]; ring⟩
  · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩)
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · obtain ⟨b, hb⟩ := exists_decList (markRows μ) (rfl : (markRows μ).card = _) hx
        exact ⟨Sum.inl (Sum.inl (Sum.inr b)), by simp [zRho, mxRho, hb]⟩
      · by_cases hxv : x = μ.width
        · exact ⟨Sum.inl (Sum.inr ()), by simp [zRho, mxRho, hxv]⟩
        · obtain ⟨g, hg⟩ := exists_decList (mxHr μ) (rfl : (mxHr μ).card = _)
            (Finset.mem_erase.mpr ⟨hxv, hx⟩)
          exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl g))), by simp [zRho, mxRho, hg]⟩
      · by_cases hxv : x = μ.width
        · exact ⟨Sum.inr (Sum.inr ()), by simp [zRho, mxRho, mxTop, hxv]; ring⟩
        · obtain ⟨g, hg⟩ := exists_decList (mxHr μ) (rfl : (mxHr μ).card = _)
            (Finset.mem_erase.mpr ⟨hxv, hx⟩)
          exact ⟨Sum.inr (Sum.inl (Sum.inl g)), by simp [zRho, mxRho, mxTop, hg]; ring⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · obtain ⟨m, hm⟩ := exists_decList (privRows μ) (rfl : (privRows μ).card = _) hx
        exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr m))), by simp [zRho, mxRho, hm]⟩
      · obtain ⟨m, hm⟩ := exists_decList (privRows μ) (rfl : (privRows μ).card = _) hx
        exact ⟨Sum.inr (Sum.inl (Sum.inr m)), by simp [zRho, mxRho, mxTop, hm]⟩

theorem zCol_range (cm : mxG μ ⊕ Unit ≃ mxB μ)
    (hs : mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s) (k : ℤ) :
    (∃ x, zCol μ.period cm (mxColV μ s t) x = k) ↔ k ∈ betaY (twoCopy μ) := by
  unfold twoCopy
  have := mixed_columns_two_iff hl hc hph (k := k)
  unfold twoCopy at this
  rw [this]
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  have hCm := card_mxHc hl hc hph
  have hMc : (markCols μ t).card = (markRows μ).card := markCols_card hl hc hph
  have hPc := privCols_card hl
  have lowv : ∀ b : mxB μ, decList (markCols μ t) (markRows μ).card b ∈ markCols μ t :=
    fun b => decList_mem _ hMc b
  have kapv : ∀ m : mxK μ, decList (privCols μ) (privRows μ).card m ∈ privCols μ :=
    fun m => decList_mem _ hPc m
  have gamv : ∀ g : mxG μ, decList (mxHc μ s t) (mxHr μ).card g ∈ markCols μ t ∧
      decList (mxHc μ s t) (mxHr μ).card g ≠ s := fun g => by
    have h := (mxHc_mem hl hc hph).mp (decList_mem _ hCm g)
    exact ⟨(markCols_mem hl hc hph).mpr ⟨h.2.1, h.2.2⟩, h.1⟩
  have hsM : s ∈ markCols μ t := (markCols_mem hl hc hph).mpr ⟨by omega, s_mem hl hc hph⟩
  constructor
  · rintro ⟨(((g | m) | b) | ⟨⟩) | ((g | m) | ⟨⟩), rfl⟩
    · right; left; exact ⟨_, (gamv g).1, by simp [zCol, mxColV]⟩
    · right; right; right; exact ⟨0, by norm_num, _, kapv m, by simp [zCol, mxColV]⟩
    · left; exact Finset.mem_insert_of_mem (by simpa [zCol, mxColV] using lowv b)
    · left; simp [zCol, mxColV]
    · right; right; left; exact ⟨_, (gamv g).1, (gamv g).2, by simp [zCol, mxColV, mxCol]; ring⟩
    · right; right; right; exact ⟨1, by norm_num, _, kapv m, by simp [zCol, mxColV, mxCol]⟩
    · right; left; exact ⟨s, hsM, by simp [zCol, mxCol, hs]⟩
  · rintro (hk | ⟨y, hy, rfl⟩ | ⟨y, hy, hys, rfl⟩ | ⟨j, hj, y, hy, rfl⟩)
    · rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact ⟨Sum.inl (Sum.inr ()), by simp [zCol, mxColV]⟩
      · obtain ⟨b, hb⟩ := exists_decList (markCols μ t) hMc hk
        exact ⟨Sum.inl (Sum.inl (Sum.inr b)), by simp [zCol, mxColV, hb]⟩
    · by_cases hys : y = s
      · subst hys; exact ⟨Sum.inr (Sum.inr ()), by simp [zCol, mxCol, hs]⟩
      · obtain ⟨g, hg⟩ := exists_decList (mxHc μ s t) hCm
          ((mxHc_mem hl hc hph).mpr ⟨hys, ((markCols_mem hl hc hph).mp hy).1,
            ((markCols_mem hl hc hph).mp hy).2⟩)
        exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl g))), by simp [zCol, mxColV, hg]⟩
    · obtain ⟨g, hg⟩ := exists_decList (mxHc μ s t) hCm
        ((mxHc_mem hl hc hph).mpr ⟨hys, ((markCols_mem hl hc hph).mp hy).1,
          ((markCols_mem hl hc hph).mp hy).2⟩)
      exact ⟨Sum.inr (Sum.inl (Sum.inl g)), by simp [zCol, mxColV, mxCol, hg]; ring⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · obtain ⟨m, hm⟩ := exists_decList (privCols μ) hPc hy
        exact ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr m))), by simp [zCol, mxColV, hm]⟩
      · obtain ⟨m, hm⟩ := exists_decList (privCols μ) hPc hy
        exact ⟨Sum.inr (Sum.inl (Sum.inr m)), by simp [zCol, mxColV, mxCol, hm]⟩

omit hl hc hph in
open SkewCoframeRigidity.Coframe Endpoints in
/-- **A value matrix whose row and column values are the beta flags of a connected diagram has
its determinant equal to the Schur function, up to one sign.** -/
theorem valMat_det_of_flags {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Diagram)
    (hD : IsConnectedSkew D) (ρ c : ι → ℤ) (hρ : Function.Injective ρ)
    (hcj : Function.Injective c) (hρr : ∀ v, (∃ x, ρ x = v) ↔ v ∈ betaX D)
    (hcr : ∀ v, (∃ x, c x = v) ↔ v ∈ betaY D) :
    ∃ ε : FractionRing Lambda, ε ^ 2 = 1 ∧
      (Matrix.of fun x y : ι => letterOf fracLetters (ρ x - c y)).det =
        ε * algebraMap Lambda (FractionRing Lambda) (cellSchur D) := by
  obtain ⟨er, her⟩ := exists_equiv_of_values ρ (cellProfile D).2.xi hρ
    (cellProfile D).2.xi_strictAnti.injective
    fun v => by rw [hρr, Endpoints.mem_betaX_iff]
  obtain ⟨ec, hec⟩ := exists_equiv_of_values c (cellProfile D).2.zeta hcj
    (cellProfile D).2.zeta_strictAnti.injective
    fun v => by rw [hcr, Endpoints.mem_betaY_iff]
  obtain ⟨ε, hε, hd, -⟩ := det_trace_submatrix (jtMatrix (cellProfile D).2 0)
    (jtMatrix (cellProfile D).2 0) er ec
  refine ⟨algebraMap Lambda (FractionRing Lambda) ε, ?_, ?_⟩
  · rw [← map_pow, hε, map_one]
  · have hM : (Matrix.of fun x y : ι => letterOf fracLetters (ρ x - c y)) =
        (algebraMap Lambda (FractionRing Lambda)).mapMatrix
          ((jtMatrix (cellProfile D).2 0).submatrix er ec) := by
      ext x y
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, jtMatrix,
        Matrix.of_apply, zero_add, her, hec]
      exact letterOf_frac _
    rw [hM, ← RingHom.map_det, hd, Comparison.det_jtMatrix_zero,
      ← cellSchur_of_isConnectedSkew hD, map_mul]

theorem mxZ_conditions (cm : mxG μ ⊕ Unit ≃ mxB μ)
    (hs : mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s) (up : mxB μ ≃ mxG μ ⊕ Unit) :
    (∀ x, (∀ b, mxRow up b ≠ x) →
      mxRho μ x < μ.period + mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ()))))) ∧
    (∀ x (a : MxA (mxG μ) (mxK μ)), a ≠ Sum.inr () →
      mxRho μ x < μ.period + mxColV μ s t (mxCol cm a)) := by
  obtain ⟨ht0, hts, hsv, hv1, hvr, -⟩ := mixedWords hl hc hph
  refine ⟨fun x hx => ?_, fun x a ha => ?_⟩
  · rw [hs]
    rcases x with ((g | m) | b) | ⟨⟩
    · exact absurd (by simp [mxRow]) (hx (up.symm (Sum.inl g)))
    · have := rho_kap hl hc hph m; omega
    · have := rho_low hl hc hph b; omega
    · exact absurd (by simp [mxRow]) (hx (up.symm (Sum.inr ())))
  · have hle : mxRho μ x ≤ μ.period + μ.width := by
      rcases x with ((g | m) | b) | ⟨⟩
      · exact (rho_gam hl hc hph g).2.le
      · have := rho_kap hl hc hph m; omega
      · have := rho_low hl hc hph b; omega
      · exact rho_port.le
    rcases a with (g | m) | ⟨⟩
    · have := col_gam hl hc hph g; simp only [mxCol, Sum.elim_inl]; omega
    · have := col_kap hl hc hph m; simp only [mxCol, Sum.elim_inl]; omega
    · exact absurd rfl ha

open SkewCoframeRigidity.Coframe Endpoints in
/-- **The determinant of the two-copy block matrix is the Schur function of the two-copy
diagram, up to one sign.** -/
theorem mxZ_det (up : mxB μ ≃ mxG μ ⊕ Unit) (cm : mxG μ ⊕ Unit ≃ mxB μ)
    (h : MxVals (letterOf fracLetters) up cm μ.period (mxRho μ) (mxColV μ s t))
    (hs : mxColV μ s t (Sum.inl (Sum.inr (cm (Sum.inr ())))) = s) :
    ∃ ε : FractionRing Lambda, ε ^ 2 = 1 ∧
      (mxZ up cm (mxValMat (letterOf fracLetters) (mxRho μ) (mxColV μ s t))
        (mxValRaised (letterOf fracLetters) μ.period (mxRho μ) (mxColV μ s t))).det =
        ε * algebraMap Lambda (FractionRing Lambda) (cellSchur (twoCopy μ)) := by
  have hF : IsConnectedSkew (twoCopy μ) := hl.isConnectedSkew_compose row2_connected
  obtain ⟨hY, hZ⟩ := mxZ_conditions hl hc hph cm hs up
  have hZeq := mxZ_eq h hY hZ
  rw [hZeq]
  exact valMat_det_of_flags (twoCopy μ) hF _ _ (zRho_inj hl hc hph) (zCol_inj hl hc hph cm hs)
    (fun v => zRho_range hl hc hph v) (fun v => zCol_range hl hc hph cm hs v)

end Values

end SkewRibbonRecognition.Comparison
