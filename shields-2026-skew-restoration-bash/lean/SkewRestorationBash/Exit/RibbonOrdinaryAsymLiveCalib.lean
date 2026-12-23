/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinWords
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.MateLivePin

/-!
# Two full marks over one actual cap are the same mark

Two connected diagrams of one span and one Schur function that both omit one row from their closed
flags to give the same actual cap have the same beta lists, hence the same closed words.  The
omitted rows agree because the weight of each full mark is its area.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

/-- The actual cap of a diagram has well determined flag lists. -/
theorem cap_flags_unique {D : Diagram} {w : ℕ} (A A' : OneTailActualCap D w) :
    A.rows = A'.rows ∧ A.cols = A'.cols := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := A.rowEquiv.surjective ⟨x, hx⟩
      have h1 := A.row_position i
      have h2 := A'.row_position i
      have : (A'.rowEquiv i).val = x := by
        apply Fin.ext
        rw [h2, ← h1, hi]
      rw [← this]
      exact (A'.rowEquiv i).property
    · intro hx
      obtain ⟨i, hi⟩ := A'.rowEquiv.surjective ⟨x, hx⟩
      have h1 := A.row_position i
      have h2 := A'.row_position i
      have : (A.rowEquiv i).val = x := by
        apply Fin.ext
        rw [h1, ← h2, hi]
      rw [← this]
      exact (A.rowEquiv i).property
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := A.colEquiv.surjective ⟨x, hx⟩
      have h1 := A.col_position i
      have h2 := A'.col_position i
      have : (A'.colEquiv i).val = x := by
        apply Fin.ext
        rw [h2, ← h1, hi]
      rw [← this]
      exact (A'.colEquiv i).property
    · intro hx
      obtain ⟨i, hi⟩ := A'.colEquiv.surjective ⟨x, hx⟩
      have h1 := A.col_position i
      have h2 := A'.col_position i
      have : (A.colEquiv i).val = x := by
        apply Fin.ext
        rw [h1, ← h2, hi]
      rw [← this]
      exact (A.colEquiv i).property

/-- The exterior column is in the closed column list of every connected diagram. -/
theorem closedFlags_zero_mem_cols {D : Diagram} {w : ℕ} (C : OneTailClosedFlags D w) :
    (0 : Fin (w + 1)) ∈ C.cols := by
  have h0 : (0 : ℤ) ∈ betaY D := by
    change (0 : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta
    exact Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, (cellProfile D).2.zeta_last⟩
  rw [← C.col_labels] at h0
  obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h0
  have : i = 0 := by
    apply Fin.ext
    rw [Fin.val_zero]
    have h : (i.val : ℤ) = 0 := hi0
    omega
  rwa [this] at hi

/-- **Two full marks omitting one row to give the same actual cap have the same beta lists.** -/
theorem beta_eq_of_omits {H U₁ U₂ : Diagram} {w : ℕ} (hU₁ : IsConnectedSkew U₁)
    (hU₂ : IsConnectedSkew U₂) (hs₁ : span U₁ = w) (hs₂ : span U₂ = w)
    (hsch : cellSchur U₁ = cellSchur U₂) (A₁ A₂ : OneTailActualCap H w) (a₁ a₂ : Fin (w + 1))
    (h₁ : (OneTailClosedFlags.ofSpan U₁ hU₁ hs₁).OmitsRow A₁.physicalBoard a₁)
    (h₂ : (OneTailClosedFlags.ofSpan U₂ hU₂ hs₂).OmitsRow A₂.physicalBoard a₂) :
    betaX U₁ = betaX U₂ ∧ betaY U₁ = betaY U₂ ∧ a₁ = a₂ := by
  obtain ⟨hr, hc⟩ := cap_flags_unique A₁ A₂
  set C₁ := OneTailClosedFlags.ofSpan U₁ hU₁ hs₁ with hC₁
  set C₂ := OneTailClosedFlags.ofSpan U₂ hU₂ hs₂ with hC₂
  have e1r : A₁.rows = C₁.rows.erase a₁ := h₁.2.1
  have e1c : A₁.cols = C₁.cols.erase 0 := h₁.2.2
  have e2r : A₂.rows = C₂.rows.erase a₂ := h₂.2.1
  have e2c : A₂.cols = C₂.cols.erase 0 := h₂.2.2
  have hcols : C₁.cols = C₂.cols := by
    rw [← Finset.insert_erase (closedFlags_zero_mem_cols C₁),
      ← Finset.insert_erase (closedFlags_zero_mem_cols C₂), ← e1c, ← e2c, hc]
  have hrows₁ : C₁.rows = insert a₁ A₁.rows := by
    rw [e1r, Finset.insert_erase h₁.1]
  have hrows₂ : C₂.rows = insert a₂ A₂.rows := by
    rw [e2r, Finset.insert_erase h₂.1]
  have hn₁ : a₁ ∉ A₁.rows := by rw [e1r]; simp
  have hn₂ : a₂ ∉ A₂.rows := by rw [e2r]; simp
  have hw₁ := C₁.weight_eq_area hU₁
  have hw₂ := C₂.weight_eq_area hU₂
  have hcard : U₁.card = U₂.card := card_eq_of_cellSchur_eq hU₁ hU₂ hsch
  have hweq : oneTailFlagWeight C₁.rows C₁.cols = oneTailFlagWeight C₂.rows C₂.cols := by
    rw [hw₁, hw₂, hcard]
  unfold oneTailFlagWeight at hweq
  rw [hrows₁, hrows₂, Finset.sum_insert hn₁, Finset.sum_insert hn₂, hcols, ← hr] at hweq
  have ha : a₁ = a₂ := Fin.ext (by
    have : (a₁.val : ℤ) = a₂.val := by linarith
    exact_mod_cast this)
  have hrows : C₁.rows = C₂.rows := by rw [hrows₁, hrows₂, ha, hr]
  refine ⟨?_, ?_, ha⟩
  · rw [← C₁.row_labels, ← C₂.row_labels, hrows]
  · rw [← C₁.col_labels, ← C₂.col_labels, hcols]

/-- Two connected diagrams of one span with the same beta lists have the same closed words. -/
theorem words_eq_of_beta_eq {U₁ U₂ : Diagram} {w : ℕ} (hU₁ : IsConnectedSkew U₁)
    (hU₂ : IsConnectedSkew U₂) (hs₁ : span U₁ = w) (hs₂ : span U₂ = w)
    (hX : betaX U₁ = betaX U₂) (hY : betaY U₁ = betaY U₂) :
    ∀ k : ℤ, 0 ≤ k → k ≤ w → Xw U₁ k = Xw U₂ k ∧ Yw U₁ k = Yw U₂ k := by
  intro k hk0 hkw
  have n1 := native_beta_words hU₁ hk0 (by rw [hs₁]; exact hkw)
  have n2 := native_beta_words hU₂ hk0 (by rw [hs₂]; exact hkw)
  have b1 := Xw_bit hU₁ hk0 (by rw [hs₁]; exact hkw)
  have b2 := Xw_bit hU₂ hk0 (by rw [hs₂]; exact hkw)
  have c1 := Yw_bit hU₁ hk0 (by rw [hs₁]; exact hkw)
  have c2 := Yw_bit hU₂ hk0 (by rw [hs₂]; exact hkw)
  have hx : Xw U₁ k = 1 ↔ Xw U₂ k = 1 := by rw [← n1.1, ← n2.1, hX]
  have hy : Yw U₁ k = 1 ↔ Yw U₂ k = 1 := by rw [← n1.2, ← n2.2, hY]
  refine ⟨?_, ?_⟩
  · rcases b1 with h1 | h1 <;> rcases b2 with h2 | h2 <;> simp_all
  · rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> simp_all

/-- **The live pin carries the words of the calibrated overlap.**  The live window has the words of
a board `U_f` whose flags are the cap flags; the calibrated overlap `U*` omits one row of its closed
flags to give the same cap, so the two coincide. -/
theorem live_pin_words_eq {H Ustar Wd : Diagram} {w p k m : ℕ} (U : BetaDiagram (m + 1))
    (hU : U.Connected) (hUc : IsConnectedSkew Ustar) (hUw : span Ustar = w)
    (hsch : cellSchur Wd = cellSchur Ustar)
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hUs : SkewCoframeRigidity.Coframe.span U = w)
    (hschU : cellSchur (betaRealize U hU) = cellSchur Wd)
    (hcols : (OneTailActualCap.ofCut H w hcap).cols.map Fin.valEmbedding = colSet U)
    (hrows : ∃ s ∈ insert w (rowSet U),
      s ∉ (OneTailActualCap.ofCut H w hcap).rows.map Fin.valEmbedding ∧
      (OneTailActualCap.ofCut H w hcap).rows.map Fin.valEmbedding =
        (insert w (rowSet U)).erase s)
    (hwords : ∀ c : ℕ, c ≤ w → Xw H ((k * p + c : ℕ) : ℤ) = Xw (betaRealize U hU) (c : ℤ) ∧
      Yw H ((k * p + c : ℕ) : ℤ) = Yw (betaRealize U hU) (c : ℤ))
    (Astar : OneTailActualCap H w) (a : Fin (w + 1))
    (hOm : (OneTailClosedFlags.ofSpan Ustar hUc hUw).OmitsRow Astar.physicalBoard a) :
    ∀ c : ℕ, c ≤ w → Xw H ((k * p + c : ℕ) : ℤ) = Xw Ustar (c : ℤ) ∧
      Yw H ((k * p + c : ℕ) : ℤ) = Yw Ustar (c : ℤ) := by
  have hWm := betaRealize_connected U hU
  have hspanU := betaRealize_span_eq U hU hUs
  obtain ⟨s, hs, -, hrowsE⟩ := hrows
  obtain ⟨-, hsw⟩ := bounds_of_mem_insert_rowSet U (by rw [hUs]; exact hs)
  rw [hUs] at hsw
  have hOmf := omitsRow_of_cap_flags U hU hUs (OneTailActualCap.ofCut H w hcap) hrowsE hcols hs
    hsw hspanU
  obtain ⟨hbx, hby, -⟩ := beta_eq_of_omits hUc hWm hUw hspanU (hsch.symm.trans hschU.symm) Astar
    (OneTailActualCap.ofCut H w hcap) a ⟨s, by omega⟩ hOm hOmf
  have hw := words_eq_of_beta_eq hWm hUc hspanU hUw hbx.symm hby.symm
  intro c hc
  obtain ⟨h1, h2⟩ := hwords c hc
  obtain ⟨h3, h4⟩ := hw (c : ℤ) (by positivity) (by exact_mod_cast hc)
  exact ⟨h1.trans h3, h2.trans h4⟩

section Support

variable {ι s s' K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s]
  [Fintype s'] [DecidableEq s'] [Field K]

/-- The row flags of a board are the positions where its embedded inverse has a nonzero column. -/
theorem mem_range_rows_iff_support (H : Matrix ι ι K) (r c : s ↪ ι) (V : Matrix s s K)
    (h1 : H.submatrix r c * V = 1) (b : ι) :
    b ∈ Set.range r ↔ ∃ a, embeddedNegativeInverse r c V a b ≠ 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    by_contra hall
    push_neg at hall
    have e := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply] at e
    have : ∀ j, V j i = 0 := fun j => by
      have := hall (c j)
      rw [embed_apply_flags] at this
      exact neg_eq_zero.mp this
    simp [this] at e
  · rintro ⟨a, ha⟩
    by_contra hb
    exact ha (embed_apply_not_row r c V a hb)

/-- The column flags of a board are the positions where its embedded inverse has a nonzero row. -/
theorem mem_range_cols_iff_support (H : Matrix ι ι K) (r c : s ↪ ι) (V : Matrix s s K)
    (h2 : V * H.submatrix r c = 1) (a : ι) :
    a ∈ Set.range c ↔ ∃ b, embeddedNegativeInverse r c V a b ≠ 0 := by
  constructor
  · rintro ⟨j, rfl⟩
    by_contra hall
    push_neg at hall
    have e := congrFun (congrFun h2 j) j
    rw [Matrix.mul_apply] at e
    have : ∀ i, V j i = 0 := fun i => by
      have := hall (r i)
      rw [embed_apply_flags] at this
      exact neg_eq_zero.mp this
    simp [this] at e
  · rintro ⟨b, hb⟩
    by_contra ha
    exact hb (embed_apply_not_col r c V ha b)

/-- Two boards with the same embedded inverse have the same flag ranges. -/
theorem ranges_eq_of_embedded_eq (H : Matrix ι ι K) (r c : s ↪ ι) (V : Matrix s s K)
    (h1 : H.submatrix r c * V = 1) (h2 : V * H.submatrix r c = 1)
    (r' c' : s' ↪ ι) (V' : Matrix s' s' K) (h1' : H.submatrix r' c' * V' = 1)
    (h2' : V' * H.submatrix r' c' = 1)
    (he : embeddedNegativeInverse r c V = embeddedNegativeInverse r' c' V') :
    Set.range r = Set.range r' ∧ Set.range c = Set.range c' := by
  constructor
  · ext b
    rw [mem_range_rows_iff_support H r c V h1, mem_range_rows_iff_support H r' c' V' h1', he]
  · ext a
    rw [mem_range_cols_iff_support H r c V h2, mem_range_cols_iff_support H r' c' V' h2', he]

end Support

end SkewRestorationBash
