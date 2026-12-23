/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPairSupport
import SkewRestorationBash.Exit.OneTailSourceLastComponent
import SkewRestorationBash.OrdinaryOneTailBootstrap

/-!
# Wiring the paired support to the original caps

Every actual cap with \(0<w\) either has a last column of the normalized inverse that vanishes
below \(w\) (no row at \(w\), or a row and a column at \(w\) forming a unit block) or has a last
square component starting at a column \(c\) with \(0<c<w\).
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction

local notation "Kphys" => PhysicalCoframeField

namespace BlockCorner

variable {D : Diagram} {w : ℕ}

/-- The last column of the normalized inverse vanishes at every output below \(w\). -/
def ZeroBelowTop (A : OneTailActualCap D w) : Prop :=
  ∀ a : Fin (w + 1), a.val < w →
    liveCapNormalized A.physicalBoard.inverse A.no_zero a (Fin.last w) = 0

/-- Below the start of a square block the lower inverse has no output at an input in the block. -/
theorem reader_zero_below (A : OneTailActualCap D w) (hw : 0 < w) (c : Fin (w + 1))
    (hb0 : LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding)
      c.val = 0) :
    ∀ (a : ↥A.cols) (r : ↥A.rows), a.val.val < c.val → c.val ≤ r.val.val →
      A.lowerInverse a r = 0 := by
  classical
  let N := (markedCapLowerMatrix D w)⁻¹
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (retained_lower_matrix_isUnit D w)
  have h1 : capMat w (rowZ D w) (colZ D w) * N = 1 := by
    rw [capMat_eq]; exact Matrix.mul_nonsing_inv _ hU
  have h2 : N * capMat w (rowZ D w) (colZ D w) = 1 := by
    rw [capMat_eq]; exact Matrix.nonsing_inv_mul _ hU
  have hsq : ((Finset.univ.image (rowZ D w)).filter (fun x : ℤ => (c.val : ℤ) ≤ x)).card =
      ((Finset.univ.image (colZ D w)).filter (fun x : ℤ => (c.val : ℤ) ≤ x)).card := by
    rw [image_rowZ A, image_colZ A, card_filter_map_cast, card_filter_map_cast]
    unfold LastComponent.bal at hb0
    omega
  intro a r har hcr
  exact BlockInverse.inverse_zero_block (capMat w (rowZ D w) (colZ D w)) N h1 h2
    (fun i => rowZ D w i < c.val) (fun j => colZ D w j < c.val)
    (zero_block hw _ _ _) (lower_card_eq rowZ_injective colZ_injective hsq)
    (A.colEquiv.symm a) (A.rowEquiv.symm r)
    (by rw [colZ_eq A, A.colEquiv.apply_symm_apply]; exact_mod_cast har)
    (by rw [rowZ_eq A, A.rowEquiv.apply_symm_apply]; simp only [not_lt]; exact_mod_cast hcr)

theorem bal_top_both {S T : Finset ℕ} {w : ℕ} (hw : w ∈ S) (hwT : w ∈ T)
    (hS : ∀ x ∈ S, x ≤ w) (hT : ∀ x ∈ T, x ≤ w) : LastComponent.bal S T w = 0 := by
  unfold LastComponent.bal
  have h1 : S.filter (fun x => w ≤ x) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hk⟩; have := hS x hx; omega
    · rintro rfl; exact ⟨hw, le_rfl⟩
  have h2 : T.filter (fun x => w ≤ x) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hk⟩; have := hT x hx; omega
    · rintro rfl; exact ⟨hwT, le_rfl⟩
  rw [h1, h2]; simp

/-- A cap with a row and a column at \(w\) has a unit last block: its normalized last column
vanishes below \(w\). -/
theorem zeroBelowTop_of_unit (A : OneTailActualCap D w) (hw : 0 < w)
    (hrow : Fin.last w ∈ A.rows) (hcol : Fin.last w ∈ A.cols) : ZeroBelowTop A := by
  classical
  have hS : ∀ x ∈ A.rows.map Fin.valEmbedding, x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp i.isLt
  have hT : ∀ x ∈ A.cols.map Fin.valEmbedding, x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp i.isLt
  have hb0 := bal_top_both (S := A.rows.map Fin.valEmbedding) (T := A.cols.map Fin.valEmbedding)
    (w := w) (by simpa using ⟨Fin.last w, hrow, rfl⟩) (by simpa using ⟨Fin.last w, hcol, rfl⟩) hS hT
  have hz := reader_zero_below A hw (Fin.last w) hb0
  have hP : ∀ b : Fin (w + 1), b.val < w →
      embeddedNegativeInverse (capFlag A.physicalBoard.rows) (capFlag A.physicalBoard.cols)
        A.physicalBoard.inverse b (Fin.last w) = 0 := by
    intro b hb
    by_cases hbc : b ∈ A.cols
    · have e1 : embeddedNegativeInverse (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse b (Fin.last w) =
          -(A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) :=
        embeddedNegativeInverse_apply_flags (capFlag A.physicalBoard.rows)
          (capFlag A.physicalBoard.cols) A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩
      have e2 : A.physicalBoard.inverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ = 0 := by
        change algebraMap (markedCapLowerField w) Kphys
          (A.lowerInverse ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩) = 0
        rw [hz ⟨b, hbc⟩ ⟨Fin.last w, hrow⟩ (by simpa using hb) (by simp), map_zero]
      rw [e1, e2, neg_zero]
    · exact embeddedNegativeInverse_apply_of_notMem_cols _ _ _
        (fun ⟨x, hx⟩ => hbc (hx ▸ x.property)) _
  intro a ha
  unfold liveCapNormalized physicalCapGauge
  rw [normalizedInverse_toeplitzGaugeUnit_last _ _ a (fun b hb => hP b (by
    have : b.val < a.val := hb
    omega))]
  exact hP a ha

/-- Every actual cap has a vanishing normalized last column below \(w\), or a last square
component starting at a column \(c\) with \(0<c<w\). -/
theorem zeroBelowTop_or_readerStart (A : OneTailActualCap D w) (hw : 0 < w) :
    ZeroBelowTop A ∨ ∃ c, ReaderStart A c := by
  classical
  by_cases hrow : Fin.last w ∈ A.rows
  · by_cases hcol : Fin.last w ∈ A.cols
    · exact Or.inl (zeroBelowTop_of_unit A hw hrow hcol)
    · obtain ⟨c, hc0, hcw, hcc, -, hb0, hpos⟩ := OrdinaryGapBoard.exists_last_component
        A.physicalBoard hrow hcol A.no_zero
      exact Or.inr ⟨c, ⟨hc0, hcw, hcc, hrow, hb0, hpos⟩⟩
  · exact Or.inl fun a _ => normalized_last_column_of_no_row A hrow a

/-- **Paired support of the mate last columns.**  Below the start \(c\) of the source forward
cap's last component, the normalized last columns of both mate caps vanish. -/
theorem pair_support_below (hw : 0 < w) {DF₁ DF₂ DH₁ DH₂ : Diagram}
    (F₁ : OneTailActualCap DF₁ w) (F₂ : OneTailActualCap DF₂ w)
    (H₁ : OneTailActualCap DH₁ w) (H₂ : OneTailActualCap DH₂ w)
    (hPair : liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero =
      liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero)
    {c : Fin (w + 1)} (hF₁ : ReaderStart F₁ c) (hF₂ : ZeroBelowTop F₂) :
    ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) = 0 ∧
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
  classical
  have hid : ∀ a : Fin (w + 1), a.val < c.val →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
    intro a ha
    have := congrFun (congrFun hPair a) (Fin.last w)
    simp only [Matrix.add_apply] at this
    rw [this, (hF₁.column hw).1 a ha, hF₂ a (by have := hF₁.lt; omega), add_zero]
  have hcw := hF₁.lt
  -- the start of each mate reader is not below `c`
  have key : ∀ {c₁ c₂ : Fin (w + 1)}, ReaderStart H₁ c₁ →
      (ZeroBelowTop H₂ ∨ ReaderStart H₂ c₂) → c.val ≤ c₁.val := by
    intro c₁ c₂ hs₁ hH₂
    by_contra hlt
    have hlt : c₁.val < c.val := by omega
    obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
    have hi := hid c₁ hlt
    rcases hH₂ with hn₂ | hs₂
    · rw [hn₂ c₁ (by omega), add_zero, he₁] at hi
      exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
    · obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
      rcases lt_trichotomy c₁.val c₂.val with h | h | h
      · rw [hz₂ c₁ h, add_zero, he₁] at hi
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi
      · have hc : c₂ = c₁ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₁.pos hs₁.lt hα₁ hα₂ hi
      · have hi2 := hid c₂ (by omega)
        rw [hz₁ c₂ h, zero_add, he₂] at hi2
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi2
  have key2 : ∀ {c₁ c₂ : Fin (w + 1)}, ReaderStart H₂ c₂ →
      (ZeroBelowTop H₁ ∨ ReaderStart H₁ c₁) → c.val ≤ c₂.val := by
    intro c₁ c₂ hs₂ hH₁
    by_contra hlt
    have hlt : c₂.val < c.val := by omega
    obtain ⟨hz₂, α₂, hα₂, he₂⟩ := hs₂.column hw
    have hi := hid c₂ hlt
    rcases hH₁ with hn₁ | hs₁
    · rw [hn₁ c₂ (by omega), zero_add, he₂] at hi
      exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
    · obtain ⟨hz₁, α₁, hα₁, he₁⟩ := hs₁.column hw
      rcases lt_trichotomy c₂.val c₁.val with h | h | h
      · rw [hz₁ c₂ h, zero_add, he₂] at hi
        exact poleEntry_ne_zero hs₂.pos hs₂.lt hα₂ hi
      · have hc : c₁ = c₂ := Fin.ext h.symm
        subst hc
        rw [he₁, he₂] at hi
        exact poleEntry_add_ne_zero hs₂.pos hs₂.lt hα₁ hα₂ hi
      · have hi2 := hid c₁ (by omega)
        rw [hz₂ c₁ h, add_zero, he₁] at hi2
        exact poleEntry_ne_zero hs₁.pos hs₁.lt hα₁ hi2
  intro a ha
  have hz1 : ∀ (c₂ : Fin (w + 1)), (ZeroBelowTop H₂ ∨ ReaderStart H₂ c₂) →
      liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last w) = 0 := by
    intro c₂ hH₂
    rcases zeroBelowTop_or_readerStart H₁ hw with h | ⟨c₁, hs₁⟩
    · exact h a (by omega)
    · exact (hs₁.column hw).1 a (by have := key hs₁ hH₂; omega)
  have hz2 : ∀ (c₁ : Fin (w + 1)), (ZeroBelowTop H₁ ∨ ReaderStart H₁ c₁) →
      liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last w) = 0 := by
    intro c₁ hH₁
    rcases zeroBelowTop_or_readerStart H₂ hw with h | ⟨c₂, hs₂⟩
    · exact h a (by omega)
    · exact (hs₂.column hw).1 a (by have := key2 hs₂ hH₁; omega)
  rcases zeroBelowTop_or_readerStart H₁ hw with h1 | ⟨c₁, hs₁⟩
  · rcases zeroBelowTop_or_readerStart H₂ hw with h2 | ⟨c₂, hs₂⟩
    · exact ⟨h1 a (by omega), h2 a (by omega)⟩
    · exact ⟨hz1 c₂ (Or.inr hs₂), hz2 c₂ (Or.inl h1)⟩
  · rcases zeroBelowTop_or_readerStart H₂ hw with h2 | ⟨c₂, hs₂⟩
    · exact ⟨hz1 c₁ (Or.inl h2), hz2 c₁ (Or.inr hs₁)⟩
    · exact ⟨hz1 c₂ (Or.inr hs₂), hz2 c₁ (Or.inr hs₁)⟩

/-- A cap that omits a row \(s<w\) keeps the top row \(w\). -/
theorem last_mem_rows_of_omits {W : Diagram} {w : ℕ} (hW : IsConnectedSkew W)
    (hspan : span W = w) {I : OneTailClosedFlags W w}
    {B : OrdinaryGapBoard (rawBeforePole w)} {s : Fin (w + 1)} (h : I.OmitsRow B s)
    (hs : s.val < w) : Fin.last w ∈ B.rows := by
  have htop : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← hspan]; exact SkewRibbonPeriod.span_eq_xi_zero hW
  have hmem : (w : ℤ) ∈ SkewRibbonPeriod.betaX W := by
    rw [htop]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  rw [← I.row_labels] at hmem
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
  have hil : i = Fin.last w := Fin.ext (by have := Int.ofNat_inj.mp he; exact this)
  rw [h.2.1]
  refine Finset.mem_erase.mpr ⟨?_, hil ▸ hi⟩
  intro e
  have : s.val = w := by rw [← e]; rfl
  omega

/-- A cap with the exterior column deleted and the top label only a row has no column \(w\). -/
theorem last_notMem_cols_of_omits {W : Diagram} {w : ℕ} (hW : IsConnectedSkew W)
    (hspan : span W = w) {I : OneTailClosedFlags W w}
    {B : OrdinaryGapBoard (rawBeforePole w)} {s : Fin (w + 1)} (h : I.OmitsRow B s) :
    Fin.last w ∉ B.cols := by
  have htop : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← hspan]; exact SkewRibbonPeriod.span_eq_xi_zero hW
  intro hc
  rw [h.2.2] at hc
  have := I.col_lt_span htop (Finset.mem_erase.mp hc).2
  simp at this

/-- **The source forward cap and the turned source cap.**  The source forward cap has a last
square component starting at some \(c\), and the turned source cap has a vanishing normalized
last column below \(w\). -/
theorem source_support_data {ω : MarkedInner} {D : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    {s : ℤ} (hph : ω.IsPhases s 0) (hshort : s < ω.widthZ)
    (hsize : span (ω.compose D) = N + 1) (hw : 0 < ω.width)
    (A : OneTailActualCap (ω.compose D) ω.width)
    (B : OneTailActualCap (rotate (ω.compose D)) ω.width) :
    (∃ c, ReaderStart A c) ∧ ZeroBelowTop B := by
  obtain ⟨a, ha, hA, hB, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hsize A B
  have hlt : a.val < ω.width := by
    have h1 : (ω.widthZ : ℤ) = (ω.width : ℤ) := by simp [MarkedInner.widthZ]
    omega
  have hW := hω.nonemptyMark.2.1
  refine ⟨?_, fun x _ => normalized_last_column_of_no_row B ?_ x⟩
  · obtain ⟨c, hc0, hcw, hcc, -, hb0, hpos⟩ := hA.exists_last_component hW rfl hlt
    exact ⟨c, ⟨hc0, hcw, hcc, last_mem_rows_of_omits hW rfl hA hlt, hb0, hpos⟩⟩
  · have : Fin.last ω.width ∉ B.physicalBoard.rows := by
      rw [hB.2.1]
      exact Finset.notMem_erase _ _
    exact this

/-- **The all-east paired support at the original pair.**  For a source-minimal chart with an
ordinary one-tail mark in phases \((s,0)\), \(s<w\), and any actual caps of the specified mate and
its half-turn, the normalized last columns of both mate caps vanish below the start \(c\) of the
last square component of the source forward cap. -/
theorem original_pair_support {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (H₁ : OneTailActualCap H χ.ω.width) (H₂ : OneTailActualCap (rotate H) χ.ω.width) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      ∀ a : Fin (χ.ω.width + 1), a.val < c.val →
        liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero a (Fin.last χ.ω.width) = 0 ∧
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero a (Fin.last χ.ω.width) = 0 := by
  let F₀ := χ.ω.compose χ.D
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v F₀ := hv
  have hc : χ.IsSourceMinimal F₀ := (Chart.isSourceMinimal_translate_iff χ F₀ v).mp
    (by rwa [← ht])
  have hEq₀ : cellSchur F₀ = cellSchur H := by
    rwa [ht, cellSchur_translate] at hEq
  have hω : χ.ω.IsLegalNonempty := ⟨hc.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hc.1.two_le_period
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hc hW hI hH hEq₀
  have hN : (span χ.D * χ.ω.period.toNat + χ.ω.width - 1) + 1 =
      span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hcutF : HasPhysicalSquareCutBefore F₀ (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcutFr : HasPhysicalSquareCutBefore (rotate F₀) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  let F₁ := OneTailActualCap.ofCut F₀ χ.ω.width hcutF
  let F₂ := OneTailActualCap.ofCut (rotate F₀) χ.ω.width hcutFr
  have hPair := ordinary_one_tail_original_true_cap_pair
    (isConnectedSkew_of_isSourceMinimal hc) hH hEq₀
    (hFspan.trans hN.symm) (hHspan.trans hN.symm) hN hwp hM cF cFr cH cHr F₁ F₂ H₁ H₂
  obtain ⟨⟨c, hs₁⟩, hs₂⟩ := source_support_data hω hHH hp hc.1.1 hph hshort
    (hFspan.trans hN.symm) hw F₁ F₂
  exact ⟨c, hs₁.pos, hs₁.lt, pair_support_below hw F₁ F₂ H₁ H₂ hPair hs₁ hs₂⟩

end BlockCorner

end SkewRestorationBash
