-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeFold.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeClosures
import SkewRibbonRecognition.Cofaces.ActivePairs
import SkewRibbonRecognition.Cofaces.CoherentLeft
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewRibbonRecognition.Comparison.Defs
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewGluing.Lines.FirstWindow
import SkewGluing.Decoder.Native
import SkewGluing.FoldSupplied.MixedWords

/-!
# The mixed fold at a zero matrix, from the coface readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:mixed-native`, `ph:zero-matrix`), assembled on the actual
inner.

Let `μ` be a legal case-(d) mark of the finer inner `J = μ.E`, of period `r`, width `v` and phases
`t < s`, let `E = V ∘_μ J` be a source with `M = N_V ≥ 2`, and let `w` be the original upper
width, `0 ≤ w < r`, `w ≠ v`, `δ = v - w`.  The inputs are

* the open mate implications `ph:UM` of `E` (`Comparison.Mates`, from `ph:activation`);
* at each available outside numerator `i`, the absence of the target row `i - δ`, which the zero
  numerator response gives: the one-period response coefficient at a target is nonzero at every
  actual row and zero at every available input (`native_closures_of_row_reader`).  The coframe
  form `η C_{N_J+δ-i} = 0` (`ZeroRowResponse`, `native_closures_of_zero_matrix`) is the special
  case where that coefficient is a multiple of the left coface;
* at each actual input `i ∈ Y_J`, `i > v`, `v < N_J + δ - i < N_J`, the zero-matrix equation
  `η Q_{N_J+δ-i} = -b_i(ϑ)` with a mark-only intercept (`ZeroMatrixEquation`).

The flags of `J` come from the boundary words of the mark (`IsLegalNonempty.mixWords`), and the
windows of `E` from the first- and last-window lemmas of the composition.  The two coface readers
then give the native closures, and the mixed residue fold gives a proper legal chart of `J` of
period `g = gcd(r, δ)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-! ### Beta lists of a connected diagram -/

theorem mem_betaX_iff_wordB {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : k ∈ betaX D ↔ wordB D k = 1 := by
  classical
  rw [Endpoints.wordB_eq_betaX hD h1 h2]
  split_ifs with h <;> simp [h]

theorem mem_betaY_iff_wordA {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span D : ℤ)) : k ∈ betaY D ↔ wordA D k = 1 := by
  classical
  rw [Endpoints.wordA_eq_betaY hD h1 h2]
  split_ifs with h <;> simp [h]

theorem betaX_pos {D : Diagram} {x : ℤ} (hx : x ∈ betaX D) : 0 < x := by
  obtain ⟨i, rfl⟩ := Endpoints.mem_betaX_iff.mp hx
  exact Profile.xi_pos _ i

theorem span_mem_betaX {D : Diagram} (hD : IsConnectedSkew D) : (span D : ℤ) ∈ betaX D :=
  Endpoints.mem_betaX_iff.mpr ⟨0, (span_eq_xi_zero hD).symm⟩

theorem zero_mem_betaY (D : Diagram) : (0 : ℤ) ∈ betaY D :=
  Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, Profile.zeta_last _⟩

/-! ### The two reader hypotheses -/

/-- The zero response of `ph:mixed-native` at an outside numerator input `i`:
`η C_{N_J+δ-i} = 0` for a nonzero normalizer `η`, read at the proper column of the left coframe
(the right coframe of the rotation) whose position is `N_J + δ - i`. -/
def ZeroRowResponse {n : ℕ} (J : Profile n) (δ i : ℤ) : Prop :=
  ∃ η : SkewCoframeRigidity.Coframe.CohField, η ≠ 0 ∧
    ∀ j, properCols J.rotate j = J.xi 0 + δ - i → η * cofaceCcoh J j = 0

/-- The row reader on the beta list. -/
theorem not_mem_betaX_of_zeroRowResponse {D : Diagram} (hD : IsConnectedSkew D) {δ i : ℤ}
    (hlt : i - δ < (span D : ℤ)) (hresp : ZeroRowResponse (cellProfile D).2 δ i) :
    i - δ ∉ betaX D := by
  obtain ⟨η, hη, hz⟩ := hresp
  have habs := row_absent_of_zero_response (cellProfile D).2 hη hz
  intro hmem
  obtain ⟨k, hk⟩ := Endpoints.mem_betaX_iff.mp hmem
  refine Fin.cases (motive := fun k => (cellProfile D).2.xi k = i - δ → False) ?_ ?_ k hk
  · intro h0
    rw [← span_eq_xi_zero hD] at h0
    omega
  · intro x hx
    exact habs x hx

/-- The column reader on the beta list. -/
theorem mem_betaY_of_zeroMatrixEquation {D : Diagram} (hD : IsConnectedSkew D) {v δ i : ℤ}
    (hv : 0 ≤ v) (h1 : v < (span D : ℤ) + δ - i) (h2 : (span D : ℤ) + δ - i < span D)
    (heq : ZeroMatrixEquation (cellProfile D).2 v δ i) : i - δ ∈ betaY D := by
  have hx := span_eq_xi_zero hD
  obtain ⟨j, hj⟩ := zero_matrix_closure_step (cellProfile D).2 hv (by rw [← hx]; exact h1)
    (by rw [← hx]; exact h2) heq
  exact Endpoints.mem_betaY_iff.mpr ⟨j, hj⟩

/-! ### The assembly -/

section Assembly

variable {μ : MarkedInner} {s t : ℤ} {D : Diagram} {w : ℕ}

/-- **`ph:mixed-native` and `ph:zero-matrix`, the native closures on the actual inner**, from the
row absences the zero numerator response reads: an absent available input `i` has an absent
target `i - δ`. -/
theorem native_closures_of_rowAbsent (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowAbs : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      i - ((μ.width : ℤ) - w) < (span μ.E : ℤ) → i - ((μ.width : ℤ) - w) ∉ betaX μ.E)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ShiftClosedOn (mixRowSet μ.E μ.period.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun _ => True) ∧
      ShiftClosedOn (mixColSet μ.E μ.period.toNat t.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            t.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
          x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            s.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w)) := by
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have MW := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords h hcd hph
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
  have hv1 := MW.v_pos
  have hvr := MW.v_lt
  have hwr : w < r := by omega
  -- the flags of `J`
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
  -- the last window of `E`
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
  have hrows := native_rows_shiftClosed (XJ := betaX μ.E) (XE := betaX E) (M := M)
    (𝓑 := mixRowSet μ.E r) (w := w) (δ := (v : ℤ) - w) hvr hv1 hwr hwv rfl hM
    (by
      intro x
      unfold mixRowSet
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hx1, hb⟩
        exact ⟨by omega, hx, (hXJ x (by exact_mod_cast hx1) (by omega)).mpr hb⟩
      · rintro ⟨hx0, hx, hb⟩
        exact ⟨hx, hx0, (hXJ x (by exact_mod_cast hx0) (by omega)).mp hb⟩)
    (fun x hx => betaX_pos hx)
    (by have := span_mem_betaX hJ; rw [hspanJ] at this; exact_mod_cast this)
    (by
      intro x hx0 hxv
      rcases eq_or_lt_of_le hx0 with rfl | hx0
      · refine ⟨fun h0 => absurd (betaX_pos h0) (lt_irrefl _), fun hr => ?_⟩
        rw [add_zero, hXJ _ (by omega) (by omega)] at hr
        have := MW.B_r
        omega
      rcases eq_or_lt_of_le hxv with rfl | hxv
      · refine ⟨fun _ => ?_, fun _ => (hXJ _ (by omega) (by omega)).mpr MW.B_v⟩
        have := span_mem_betaX hJ
        rwa [hspanJ] at this
      · obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0.le
        rw [hXJ _ (by omega) (by omega), hXJ _ (by omega) (by omega),
          MW.copyB x' (by omega) (by omega)])
    (by
      intro x h1 h2
      rw [hMr, hXE _ (by linarith) (by push_cast at h2; linarith),
        hXJ _ (by omega) (by push_cast at h2; omega),
        (hlast x h1 (by push_cast at h2; omega)).2])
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
      intro i h1 h2 h3 h4 hi
      exact hrowAbs i h1 (by rw [hspanJ]; push_cast at h2; exact h2) hi
        (by rw [hspanJ]; push_cast at h4; exact h4))
  have hcols := native_cols_shiftClosed (YJ := betaY μ.E) (YE := betaY E) (M := M)
    (𝓒 := mixColSet μ.E r t.toNat) (w := w) (t := t.toNat) (s := s.toNat) (δ := (v : ℤ) - w)
    hvr hv1 hwr hwv rfl hM MW.t_lt
    (by
      intro x
      unfold mixColSet nativeColSet
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hxt, rfl | ⟨hx, hx1, ha⟩⟩
        · exact ⟨by omega, zero_mem_betaY _, hxt⟩
        · exact ⟨hx, (hYJ x (by exact_mod_cast hx1) (by omega)).mpr ha, hxt⟩
      · rintro ⟨hx, hy, hxt⟩
        refine ⟨hxt, ?_⟩
        rcases Nat.eq_zero_or_pos x with rfl | hx0
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx0, (hYJ x (by exact_mod_cast hx0) (by omega)).mp hy⟩)
    (zero_mem_betaY _)
    (by
      intro c hc0 hcv
      have hs1 := MW.s_pos
      have hts := MW.t_lt
      rcases eq_or_lt_of_le hc0 with rfl | hc0
      · rw [add_zero, hYJ _ (by omega) (by omega), MW.A_r]
        constructor
        · intro ht
          split_ifs at ht with h1
          · exact ⟨zero_mem_betaY _, by omega, by omega⟩
          · omega
        · rintro ⟨-, h0t, -⟩
          rw [ite_eq_left (by omega)]
      · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
        have hb := MW.bits (c' : ℤ) (by omega) (by omega)
        have hb' := MW.bits ((r : ℤ) + c') (by omega) (by omega)
        have hcp := MW.copyA c' (by omega) (by omega)
        rw [hYJ _ (by omega) (by omega), hYJ _ (by omega) (by omega), hcp]
        by_cases hcs : c' = s.toNat
        · subst hcs
          rw [ite_eq_left rfl, ite_eq_right (by omega)] at hcp ⊢
          constructor
          · intro h; omega
          · rintro ⟨-, -, h⟩; exact absurd rfl h
        · by_cases hct : c' = t.toNat
          · subst hct
            rw [ite_eq_right hcs, ite_eq_left rfl] at hcp ⊢
            constructor
            · intro h; omega
            · rintro ⟨-, h, -⟩; exact absurd rfl h
          · rw [ite_eq_right hcs, ite_eq_right hct]
            constructor
            · intro h; exact ⟨by omega, by exact_mod_cast hct, by exact_mod_cast hcs⟩
            · rintro ⟨h, -, -⟩; omega)
    (by
      intro hvY
      rw [hYJ _ (by omega) (by omega), MW.A_v] at hvY
      split_ifs at hvY with hsv
      · exact_mod_cast hsv.symm
      · omega)
    (by
      intro y h1 h2
      rw [hYE _ (by omega) (by omega), hYJ _ (by omega) (by omega), (hfirst y h1 h2).1])
    (by
      intro y h1 h2
      rw [hMr, hYE _ (by linarith) (by push_cast at h2; linarith),
        hYJ _ (by omega) (by push_cast at h2; omega),
        (hlast y h1 (by push_cast at h2; omega)).1])
    (by
      intro y hy h1 h2
      have := hmates.2 y hy (by rw [hspanE]; rw [hMr'] at h1; linarith)
        (by rw [hspanE]; rw [hMr'] at h2; linarith)
      rw [hspanE] at this
      rw [hMr']
      convert this using 1
      ring)
    (by
      intro i hi h1 h2 h3
      have h2' : (v : ℤ) < (span μ.E : ℤ) + ((v : ℤ) - w) - i := by
        rw [hspanJ]; push_cast at h2; linarith
      have h3' : (span μ.E : ℤ) + ((v : ℤ) - w) - i < span μ.E := by
        rw [hspanJ]; push_cast at h3; linarith
      exact mem_betaY_of_zeroMatrixEquation hJ (by omega) h2' h3' (hcolEq i hi h1 h2' h3'))
  refine ⟨hrows, ?_⟩
  simpa only [Int.gcd_neg] using hcols

/-- **`ph:mixed-native` and `ph:zero-matrix`, the native closures**, from the coframe form of the
row reader, `η C_{N_J+δ-i} = 0`.  That identification of the one-period response holds at high
and private targets and at `t = 0`; at a low mark target with `t > 0` use
`native_closures_of_row_reader`. -/
theorem native_closures_of_zero_matrix (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowResp : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      ZeroRowResponse (cellProfile μ.E).2 ((μ.width : ℤ) - w) i)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ShiftClosedOn (mixRowSet μ.E μ.period.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun _ => True) ∧
      ShiftClosedOn (mixColSet μ.E μ.period.toNat t.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            t.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
          x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            s.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w)) :=
  native_closures_of_rowAbsent hμ hW hcd hph hD hM hw hwv hmates
    (fun i h1 h2 hi h4 => not_mem_betaX_of_zeroRowResponse
      (MarkedInner.IsLegalNonempty.isConnectedSkew_E ⟨hμ, hW⟩) h4 (hrowResp i h1 h2 hi))
    hcolEq

/-- **`ph:mixed-native` and `ph:zero-matrix`, the native closures, from the one-period response.**
`resp x` is the one-period coefficient of the numerator response at the target `x` (the
coefficient `[u¹] ℓ_x` for `x < r`, `[u⁰] ℓ_{x-r}` beyond); the paper's reading is that it is
nonzero at every actual row (`hsupp`) and that the full numerator response vanishes at every
available outside input (`hzero`). -/
theorem native_closures_of_row_reader (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    {K : Type*} [Field K] (resp : ℤ → K)
    (hsupp : ∀ x ∈ betaX μ.E, x < (span μ.E : ℤ) → resp x ≠ 0)
    (hzero : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      i - ((μ.width : ℤ) - w) < (span μ.E : ℤ) → resp (i - ((μ.width : ℤ) - w)) = 0)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ShiftClosedOn (mixRowSet μ.E μ.period.toNat) μ.period.toNat ((μ.width : ℤ) - w)
        (fun _ => True) ∧
      ShiftClosedOn (mixColSet μ.E μ.period.toNat t.toNat) μ.period.toNat (-((μ.width : ℤ) - w))
        (fun x => x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            t.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
          x % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ≠
            s.toNat % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w)) :=
  native_closures_of_rowAbsent hμ hW hcd hph hD hM hw hwv hmates
    (fun i h1 h2 hi h4 hmem => hsupp _ hmem h4 (hzero i h1 h2 hi h4))
    hcolEq

/-- **The mixed fold at a zero matrix** (`ph:zero-matrix`, `shields-2026-skew-gluing.tex#ge:mixed-fold`),
with both
native closures produced from the coface readers. -/
theorem mixed_zero_matrix_fold_of_rowAbsent (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowAbs : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      i - ((μ.width : ℤ) - w) < (span μ.E : ℤ) → i - ((μ.width : ℤ) - w) ∉ betaX μ.E)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      0 < μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      χ.ω.E.card < μ.E.card ∧ χ.D.card < μ.E.card := by
  obtain ⟨hrows, hcols⟩ := native_closures_of_rowAbsent hμ hW hcd hph hD hM hw hwv hmates
    hrowAbs hcolEq
  have h : μ.IsLegalNonempty := ⟨hμ, hW⟩
  have MW := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords h hcd hph
  have hrz : (μ.period.toNat : ℤ) = μ.period :=
    Int.toNat_of_nonneg (by have := hμ.period_pos; omega)
  have hv1 := MW.v_pos
  have hvr := MW.v_lt
  have hδ : ¬ (μ.period.toNat : ℤ) ∣ ((μ.width : ℤ) - w) := by
    rintro ⟨k, hk⟩
    have hr0 : (0 : ℤ) < μ.period.toNat := by omega
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (μ.period.toNat : ℤ) * k ≤ -(μ.period.toNat : ℤ) := by nlinarith
      omega
    · simp at hk; omega
    · have : (μ.period.toNat : ℤ) ≤ (μ.period.toNat : ℤ) * k := by nlinarith
      omega
  have hv : μ.width ∈ mixRowSet μ.E μ.period.toNat := by
    unfold mixRowSet
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hvr, hv1, MW.B_v⟩
  exact mixed_zero_matrix_fold hμ hW hcd hph hδ hv hrows hcols

/-- **The mixed fold at a zero matrix**, from the coframe form of the row reader. -/
theorem mixed_zero_matrix_fold_of_readers (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    (hrowResp : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      ZeroRowResponse (cellProfile μ.E).2 ((μ.width : ℤ) - w) i)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      0 < μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      χ.ω.E.card < μ.E.card ∧ χ.D.card < μ.E.card :=
  mixed_zero_matrix_fold_of_rowAbsent hμ hW hcd hph hD hM hw hwv hmates
    (fun i h1 h2 hi h4 => not_mem_betaX_of_zeroRowResponse
      (MarkedInner.IsLegalNonempty.isConnectedSkew_E ⟨hμ, hW⟩) h4 (hrowResp i h1 h2 hi))
    hcolEq

/-- **The mixed fold at a zero matrix**, from the one-period response reader. -/
theorem mixed_zero_matrix_fold_of_row_reader (hμ : μ.IsLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hph : μ.IsPhases s t) (hD : IsConnectedSkew D) (hM : 2 ≤ span D)
    (hw : (w : ℤ) < μ.period) (hwv : w ≠ μ.width)
    (hmates : Mates (μ.compose D) w ((span (μ.compose D) : ℤ) - w))
    {K : Type*} [Field K] (resp : ℤ → K)
    (hsupp : ∀ x ∈ betaX μ.E, x < (span μ.E : ℤ) → resp x ≠ 0)
    (hzero : ∀ i : ℤ, (μ.width : ℤ) < i → i < (span μ.E : ℤ) → i ∉ betaX μ.E →
      i - ((μ.width : ℤ) - w) < (span μ.E : ℤ) → resp (i - ((μ.width : ℤ) - w)) = 0)
    (hcolEq : ∀ i ∈ betaY μ.E, (μ.width : ℤ) < i →
      (μ.width : ℤ) < (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i →
      (span μ.E : ℤ) + ((μ.width : ℤ) - w) - i < span μ.E →
      ZeroMatrixEquation (cellProfile μ.E).2 μ.width ((μ.width : ℤ) - w) i) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf μ.E ∧
      χ.period = Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧ χ.ω.case = .d ∧
      χ.ω.width = μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      0 < μ.width % Int.gcd (μ.period.toNat : ℤ) ((μ.width : ℤ) - w) ∧
      χ.ω.E.card < μ.E.card ∧ χ.D.card < μ.E.card :=
  mixed_zero_matrix_fold_of_rowAbsent hμ hW hcd hph hD hM hw hwv hmates
    (fun i h1 h2 hi h4 hmem => hsupp _ hmem h4 (hzero i h1 h2 hi h4))
    hcolEq

end Assembly

end SkewRibbonRecognition
