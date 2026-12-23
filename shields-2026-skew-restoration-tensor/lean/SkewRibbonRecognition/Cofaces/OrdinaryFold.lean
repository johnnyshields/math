-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryFold.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeFold
import SkewGluing.FoldSupplied.Ordinary

/-!
# The ordinary fold at a zero matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-zero`), assembled on the actual inner of a legal
case-(a) mark `μ` of period `r`, width `v` and phases `s`, `t`.

The two readers of the zero ordinary first matrix are named Props: the row reader
(`OrdinaryRowReader`, the available-input test: an absent outside numerator `i` has nonzero response
whenever `i - δ` is an actual row) and the column reader (`OrdinaryColReader`: the zero `G`
response forces `j - δ` to be an actual column, except at the protected intercept
`j = r + δ + t`).  With the open mate implications of `ph:activation` they give the two closures
of `ph:ordinary-zero`, hence the class conditions of the ordinary residue fold for
`g = gcd(r, δ)`, and the fold gives a proper legal chart of `J` of period `g` when `g ≥ 2`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **A set shift-closed off one residue is full or empty off its class.** -/
theorem fullOrEmptyOff_of_shiftClosed {S : Finset ℕ} {r g e : ℕ} {δ : ℤ}
    (hS : ∀ x ∈ S, x < r) (hr : 0 < r) (hg : g = Int.gcd (r : ℤ) δ)
    (hcl : ShiftClosedOn S r δ (fun x => x ≠ e)) : FullOrEmptyOff S g r e := by
  intro ρ hρ he
  have hgpos : 0 < g := by omega
  have hcl' : ShiftClosedOn S r δ (fun x => x % g ≠ e % g) := fun x hx hP y hy hyx =>
    hcl x hx (fun h => hP (by rw [h])) y hy hyx
  refine fullOrEmpty_of_shiftClosed hS hr hg ?_ hcl' hρ ?_
  · intro x y hxy hx
    have := nat_mod_eq_of_modEq hxy
    rw [← hg] at this
    rw [← this]; exact hx
  · intro j _
    have : (j * g + ρ) % g = ρ := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hρ
    rw [this]; exact he

/-- The row reader of `ph:ordinary-zero` on the actual inner. -/
def OrdinaryRowReader (J : Diagram) (v δ : ℤ) : Prop :=
  ∀ i : ℤ, v < i → i < (span J : ℤ) → 0 < i - δ → i - δ < span J → i ∉ betaX J →
    i - δ ∉ betaX J

/-- The row reader without the protected row.  At the available input `i = r + s + δ` the
response is the constant `-1` (`landingF₁_protected_row`), so it cannot contradict the row
`r + s` of the inner (`rowSucc_mem_betaX`); the test concerns the nonreturned rows `i - δ ≠ r + s`.
-/
def OrdinaryRowReaderS (J : Diagram) (v r s δ : ℤ) : Prop :=
  ∀ i : ℤ, v < i → i < (span J : ℤ) → 0 < i - δ → i - δ < span J → i - δ ≠ r + s →
    i ∉ betaX J → i - δ ∉ betaX J

theorem OrdinaryRowReader.toS {J : Diagram} {v δ : ℤ} (h : OrdinaryRowReader J v δ) (r s : ℤ) :
    OrdinaryRowReaderS J v r s δ := fun i h1 h2 h3 h4 _ hi => h i h1 h2 h3 h4 hi

/-- The column reader of `ph:ordinary-zero` on the actual inner, with the protected intercept
`j = r + t + δ`. -/
def OrdinaryColReader (J : Diagram) (r v t δ : ℤ) : Prop :=
  ∀ j ∈ betaY J, v < j → j < (span J : ℤ) → j ≠ r + t + δ → 0 ≤ j - δ → j - δ < span J →
    j - δ ∈ betaY J

variable {μ : MarkedInner} {s t : ℤ} {D : Diagram} {w : ℕ}

/-- **`ph:ordinary-zero` on the actual inner.** -/
theorem ordinary_closures_of_zero_matrix_S (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReaderS μ.E μ.width μ.period.toNat s.toNat ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReader μ.E μ.period.toNat μ.width t.toNat ((μ.width : ℤ) - w)) :
    ShiftClosedOn (nativeRowSet μ.E μ.period.toNat s.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun x => x ≠ s.toNat) ∧
      ShiftClosedOn (nativeColSet μ.E μ.period.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x ≠ t.toNat) := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  have hJ := h.isConnectedSkew_E
  set r := μ.period.toNat with hrdef
  set v := μ.width with hvdef
  set E := μ.compose D with hEdef
  set M := span D with hMdef
  have hrz : (r : ℤ) = μ.period := Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hspanJ : (span μ.E : ℤ) = r + v := by rw [h.span_eq, hrz]; rfl
  have hEconn : IsConnectedSkew E := hμ.isConnectedSkew_compose hD
  have hspanE : (span E : ℤ) = M * r + v := by
    rw [hEdef, h.span_compose_eq hD, ← span_eq_of_isConnectedSkew hD, hrz]; rfl
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  have hs1 := OW.s_pos
  have hsv := OW.s_le
  have htv := OW.t_lt
  have hwr : w < r := by omega
  have hXJ : ∀ x : ℤ, 1 ≤ x → x < r + v → (x ∈ betaX μ.E ↔ wordB μ.E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hJ h1 (by omega)
  have hYJ : ∀ y : ℤ, 1 ≤ y → y < r + v → (y ∈ betaY μ.E ↔ wordA μ.E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hJ h1 (by omega)
  have hXE : ∀ x : ℤ, 1 ≤ x → x < M * r + v → (x ∈ betaX E ↔ wordB E x = 1) := fun x h1 h2 =>
    mem_betaX_iff_wordB hEconn h1 (by omega)
  have hYE : ∀ y : ℤ, 1 ≤ y → y < M * r + v → (y ∈ betaY E ↔ wordA E y = 1) := fun y h1 h2 =>
    mem_betaY_iff_wordA hEconn h1 (by omega)
  have hMr : ((M - 1) * r : ℕ) = ((M : ℤ) - 1) * r := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hMr' : ((M * r : ℕ) : ℤ) = (M : ℤ) * r := by push_cast; ring
  have hM1r : 0 ≤ ((M : ℤ) - 1) * r := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    exact mul_nonneg (by omega) (by omega)
  have hrM : (r : ℤ) ≤ (M : ℤ) * r := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith
  have hlast : ∀ x : ℤ, (v : ℤ) < x → x < r + v →
      wordA E (((M : ℤ) - 1) * r + x) = wordA μ.E x ∧
        wordB E (((M : ℤ) - 1) * r + x) = wordB μ.E x := by
    intro x h1 h2
    have hk1 : ((span D : ℤ) - 1) * μ.period + μ.width + 1 ≤ ((M : ℤ) - 1) * r + x := by
      rw [← hrz]; change ((M : ℤ) - 1) * r + v + 1 ≤ ((M : ℤ) - 1) * r + x; omega
    have hk2 : ((M : ℤ) - 1) * r + x ≤ (span (μ.compose D) : ℤ) - 1 := by
      rw [← hEdef, hspanE]; linarith
    have := hμ.words_compose_last hD hk1 hk2
    rwa [show ((M : ℤ) - 1) * r + x - ((span D : ℤ) - 1) * μ.period = x by rw [← hrz]; ring]
      at this
  have hfirst : ∀ x : ℤ, 1 ≤ x → x < r →
      wordA E x = wordA μ.E x ∧ wordB E x = wordB μ.E x := fun x h1 h2 =>
    ⟨hμ.wordA_compose_first hD h1 (by omega), hμ.wordB_compose_first hD h1 (by omega)⟩
  -- the word facts at natural positions
  have wA : ∀ k : ℕ, wordA μ.E (k : ℤ) = (fun k : ℕ => wordA μ.E k) k := fun _ => rfl
  have hBs : wordB μ.E (s.toNat : ℤ) = 0 := OW.capB
  have hrows := ordinary_rows_shiftClosed (XJ := betaX μ.E) (XE := betaX E) (M := M)
    (𝓑 := nativeRowSet μ.E r s.toNat) (w := w) (s := s.toNat) (δ := (v : ℤ) - w)
    hvr hv1 hwr hwv rfl hM
    (by
      intro x
      unfold nativeRowSet
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx, hx1, hb⟩)
        · exact ⟨by omega, by omega, Or.inr rfl⟩
        · exact ⟨by omega, hx, Or.inl ((hXJ x (by exact_mod_cast hx1) (by omega)).mpr hb)⟩
      · rintro ⟨hx0, hx, hb | hb⟩
        · exact Or.inr ⟨hx, hx0, (hXJ x (by exact_mod_cast hx0) (by omega)).mp hb⟩
        · exact Or.inl hb)
    (by
      rw [hXJ _ (by omega) (by omega)]
      have := OW.B_r; omega)
    (by have := span_mem_betaX hJ; rw [hspanJ] at this; exact_mod_cast this)
    (by
      intro x hx0 hxv
      rcases eq_or_lt_of_le hxv with rfl | hxv
      · refine ⟨fun _ => ?_, fun _ => by
          have := span_mem_betaX hJ; rwa [hspanJ] at this⟩
        have hBv := OW.B_v
        by_cases hsv' : s.toNat < v
        · rw [ite_eq_left hsv'] at hBv
          exact Or.inl ((hXJ _ (by omega) (by omega)).mpr hBv)
        · exact Or.inr (by omega)
      · obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0.le
        have hcp := OW.copyB x' (by omega) (by omega)
        have hb := (OW.words.bits x' (by omega) (by omega)).2
        rw [hXJ _ (by omega) (by omega), hXJ _ (by omega) (by omega)]
        have e : ((r + x' : ℕ) : ℤ) = (r : ℤ) + x' := by push_cast; ring
        rw [e] at hcp
        rw [hcp]
        by_cases hxs : x' = s.toNat
        · subst hxs
          rw [ite_eq_left rfl]
          have := hBs
          constructor
          · intro _; exact Or.inr rfl
          · intro _; omega
        · rw [ite_eq_right hxs]
          constructor
          · intro h; exact Or.inl (by omega)
          · rintro (h | h)
            · omega
            · exact absurd (by exact_mod_cast h) hxs)
    (by
      intro x h1 h2
      rw [hMr, hXE _ (by linarith) (by push_cast at h2; linarith),
        hXJ _ (by omega) (by push_cast at h2; omega), (hlast x h1 (by push_cast at h2; omega)).2])
    (by
      intro x hx h0 hxw
      have := hmates.1 x hx h0 hxw
      rw [hspanE] at this
      rw [hMr']
      convert this using 1
      ring)
    (by
      intro x h1 h2
      rw [hXE _ (by omega) (by omega), hXJ _ (by omega) (by omega), (hfirst x h1 h2).2])
    (by
      rw [hXJ _ (by omega) (by omega), hBs]; omega)
    (by
      intro i h1 h2 h3 h4 h5 hi
      exact hrowR i h1 (by rw [hspanJ]; push_cast at h2; exact h2) h3
        (by rw [hspanJ]; push_cast at h4; exact h4) h5 hi)
  have hcols := ordinary_cols_shiftClosed (YJ := betaY μ.E) (YE := betaY E) (M := M)
    (𝓒 := nativeColSet μ.E r) (w := w) (t := t.toNat) (δ := (v : ℤ) - w)
    hvr hv1 hwr hwv rfl hM htv
    (by
      intro x
      unfold nativeColSet
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx, hx1, ha⟩)
        · exact ⟨by omega, zero_mem_betaY _⟩
        · exact ⟨hx, (hYJ x (by exact_mod_cast hx1) (by omega)).mpr ha⟩
      · rintro ⟨hx, hy⟩
        rcases Nat.eq_zero_or_pos x with rfl | hx0
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx0, (hYJ x (by exact_mod_cast hx0) (by omega)).mp hy⟩)
    (zero_mem_betaY _)
    (by
      rcases Nat.eq_zero_or_pos t.toNat with ht0 | ht0
      · rw [ht0]; exact_mod_cast zero_mem_betaY _
      · rw [hYJ _ (by omega) (by omega)]; exact OW.capA ht0)
    (by rw [hYJ _ (by omega) (by omega)]; have := OW.A_v; omega)
    (by
      intro c hc0 hcv
      rcases eq_or_lt_of_le hc0 with rfl | hc0
      · rw [add_zero, hYJ _ (by omega) (by omega)]
        have hAr := OW.A_r
        rw [hAr]
        constructor
        · intro ht
          split_ifs at ht with h1
          · exact ⟨zero_mem_betaY _, by omega⟩
          · omega
        · rintro ⟨-, h0t⟩
          rw [ite_eq_left (by omega)]
      · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
        have hcp := OW.copyA c' (by omega) (by omega)
        have hb := (OW.words.bits c' (by omega) (by omega)).1
        have e : ((r + c' : ℕ) : ℤ) = (r : ℤ) + c' := by push_cast; ring
        rw [e] at hcp
        rw [hYJ _ (by omega) (by omega), hYJ _ (by omega) (by omega), hcp]
        by_cases hct : c' = t.toNat
        · subst hct
          have hA := OW.capA (by omega)
          rw [ite_eq_left rfl, hA]
          constructor
          · intro h; omega
          · rintro ⟨-, h⟩; exact absurd rfl h
        · rw [ite_eq_right hct]
          constructor
          · intro h; exact ⟨by omega, by exact_mod_cast hct⟩
          · rintro ⟨h, -⟩; omega)
    (by
      intro y h1 h2
      rw [hYE _ (by omega) (by omega), hYJ _ (by omega) (by omega), (hfirst y h1 h2).1])
    (by
      intro y h1 h2
      rw [hMr, hYE _ (by linarith) (by push_cast at h2; linarith),
        hYJ _ (by omega) (by push_cast at h2; omega), (hlast y h1 (by push_cast at h2; omega)).1])
    (by
      intro y hy h1 h2
      have := hmates.2 y hy (by rw [hspanE]; rw [hMr'] at h1; linarith)
        (by rw [hspanE]; rw [hMr'] at h2; linarith)
      rw [hspanE] at this
      rw [hMr']
      convert this using 1
      ring)
    (by
      intro j hj h1 h2 h3 h4 h5
      exact hcolR j hj h1 (by rw [hspanJ]; push_cast at h2; exact h2) h3 h4
        (by rw [hspanJ]; push_cast at h5; exact h5))
  exact ⟨hrows, hcols⟩

/-- **The ordinary fold at a zero matrix** (`ph:ordinary-zero`,
`shields-2026-skew-gluing.tex#ge:ordinary-fold`). When
`g = gcd(r, δ) ≥ 2`, the inner has a proper legal chart of period `g`. -/
theorem ordinary_zero_matrix_fold_of_readers_S (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReaderS μ.E μ.width μ.period.toNat s.toNat ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReader μ.E μ.period.toNat μ.width t.toNat ((μ.width : ℤ) - w))
    (hg2 : 2 ≤ Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) := by
  obtain ⟨hrows, hcols⟩ := ordinary_closures_of_zero_matrix_S hμ hW hca hph hD hM hw hwv hmates
    hrowR hcolR
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have OW := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords h hca hph
  have hv1 := OW.v_pos
  have hvr := OW.v_lt
  have hs1 := OW.s_pos
  have hsv := OW.s_le
  set r := μ.period.toNat
  have hrpos : 0 < r := by omega
  have hgr : Int.gcd (r : ℤ) ((μ.width : ℤ) - w) ∣ r := by
    exact_mod_cast Int.gcd_dvd_left (r : ℤ) ((μ.width : ℤ) - w)
  have hrz : (r : ℤ) = μ.period := Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hglt : Int.gcd (r : ℤ) ((μ.width : ℤ) - w) < r := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd hrpos hgr) with h1 | h1
    · exact h1
    · exfalso
      have hd : (Int.gcd (r : ℤ) ((μ.width : ℤ) - w) : ℤ) ∣ ((μ.width : ℤ) - w) :=
        Int.gcd_dvd_right _ _
      rw [h1] at hd
      obtain ⟨k, hk⟩ := hd
      have hr0 : (0 : ℤ) < r := by omega
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (r : ℤ) * k ≤ -(r : ℤ) := by nlinarith
        omega
      · simp at hk; omega
      · have : (r : ℤ) ≤ (r : ℤ) * k := by nlinarith
        omega
  have hSr : ∀ x ∈ nativeRowSet μ.E r s.toNat, x < r := by
    intro x hx
    unfold nativeRowSet at hx
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hSc : ∀ x ∈ nativeColSet μ.E r, x < r := by
    intro x hx
    unfold nativeColSet at hx
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hB := fullOrEmptyOff_of_shiftClosed hSr hrpos rfl hrows
  have hC := fullOrEmptyOff_of_shiftClosed hSc hrpos (by rw [Int.gcd_neg]) hcols
  obtain ⟨χ, h1, h2, h3, -⟩ := ordinary_fold hμ hW hca hph hg2 hgr hglt hB hC
  exact ⟨χ, h1, h2, h3⟩

/-- **`ph:ordinary-zero` on the actual inner**, from the unrestricted row reader. -/
theorem ordinary_closures_of_zero_matrix (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReader μ.E μ.width ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReader μ.E μ.period.toNat μ.width t.toNat ((μ.width : ℤ) - w)) :
    ShiftClosedOn (nativeRowSet μ.E μ.period.toNat s.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun x => x ≠ s.toNat) ∧
      ShiftClosedOn (nativeColSet μ.E μ.period.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x ≠ t.toNat) :=
  ordinary_closures_of_zero_matrix_S hμ hW hca hph hD hM hw hwv hmates (hrowR.toS _ _) hcolR

/-- **The ordinary fold at a zero matrix**, from the unrestricted row reader. -/
theorem ordinary_zero_matrix_fold_of_readers (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowR : OrdinaryRowReader μ.E μ.width ((μ.width : ℤ) - w))
    (hcolR : OrdinaryColReader μ.E μ.period.toNat μ.width t.toNat ((μ.width : ℤ) - w))
    (hg2 : 2 ≤ Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) :=
  ordinary_zero_matrix_fold_of_readers_S hμ hW hca hph hD hM hw hwv hmates (hrowR.toS _ _) hcolR
    hg2

end SkewRibbonRecognition
