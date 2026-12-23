-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/AlignedCover.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.ChartDecoding
import SkewAreaInduction.JointInduction
import SkewClassInflation.InflateBridge
import SkewAreaInduction.PhysicalObservations
import CornerGluing.BetaTableau

/-!
# Aligned extension of the two singleton cofaces

The native lists use closed beta flags, including the two boundary caps. The compiler
applies to the named original, not to an independently reflected or Schur-equivalent
replacement. Neither a globally least site nor a connected weak intersection is needed
for the extension.
-/

namespace SkewAreaInduction

open SkewGluing

/-- The actual closed row beta flags. -/
def closedRows (D : Diagram) : Finset ℤ := (Finset.Icc 0 (span D : ℤ)).filter (Xw D · = 1)

/-- The actual closed column beta flags. -/
def closedCols (D : Diagram) : Finset ℤ := (Finset.Icc 0 (span D : ℤ)).filter (Yw D · = 1)

/-- Position a native list at content offset `a`. -/
def shiftFlags (a : ℤ) (S : Finset ℤ) : Finset ℤ := S.image (fun z => z + a)

private theorem mem_shiftFlags {a k : ℤ} {S : Finset ℤ} :
    k ∈ shiftFlags a S ↔ k - a ∈ S := by
  simp only [shiftFlags, Finset.mem_image]
  exact ⟨fun ⟨z, hz, he⟩ => by rwa [show k - a = z by omega],
    fun h => ⟨k - a, h, sub_add_cancel _ _⟩⟩

private theorem closedRows_bounds {D : Diagram} {k : ℤ} (h : k ∈ closedRows D) :
    0 < k ∧ k ≤ (span D : ℤ) := by
  obtain ⟨hk, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨h0, hN⟩ := Finset.mem_Icc.mp hk
  have hn : k ≠ 0 := by rintro rfl; rw [Xw_zero] at hb; omega
  exact ⟨by omega, hN⟩

private theorem closedCols_bounds {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (h : k ∈ closedCols D) : 0 ≤ k ∧ k < (span D : ℤ) := by
  obtain ⟨hk, hb⟩ := Finset.mem_filter.mp h
  obtain ⟨h0, hN⟩ := Finset.mem_Icc.mp hk
  have hn : k ≠ (span D : ℤ) := by
    intro e
    rw [e, Yw_span (span_pos hD)] at hb
    omega
  exact ⟨h0, by omega⟩

/-- The exact native lists of a singleton at `(x,b)`, before any leastness or FULL comparison.
`L`, `R`, and `C` are the actual cofaces and the connected deletion board. The child retains
both original lists with only the selected endpoints erased. -/
structure SingletonGeometry (F : Diagram) where
  P : Diagram
  Q : Diagram
  T : Diagram
  L : Diagram
  R : Diagram
  C : Diagram
  x : ℤ
  b : ℤ
  connectedF : IsConnectedSkew F
  connectedP : IsConnectedSkew P
  connectedQ : IsConnectedSkew Q
  connectedT : IsConnectedSkew T
  connectedL : IsConnectedSkew L
  connectedR : IsConnectedSkew R
  connectedC : IsConnectedSkew C
  row_mem : x ∈ closedRows Q
  col_mem : b ∈ closedCols Q
  short_pos : b < x
  spanF : (span F : ℤ) = (span P : ℤ) + span Q + span T
  spanL : (span L : ℤ) = (span P : ℤ) + span Q
  spanR : (span R : ℤ) = (span Q : ℤ) + span T
  rowsF : closedRows F = ((closedRows P).erase (span P : ℤ) ∪
    shiftFlags (span P : ℤ) (closedRows Q)) ∪ shiftFlags ((span P : ℤ) + span Q) (closedRows T)
  colsF : closedCols F = (closedCols P ∪ shiftFlags (span P : ℤ) (closedCols Q)) ∪
    shiftFlags ((span P : ℤ) + span Q) ((closedCols T).erase 0)
  rowsL : closedRows L = (closedRows P).erase (span P : ℤ) ∪ shiftFlags (span P : ℤ) (closedRows Q)
  colsL : closedCols L = closedCols P ∪ shiftFlags (span P : ℤ) ((closedCols Q).erase b)
  rowsR : closedRows R = (closedRows Q).erase x ∪ shiftFlags (span Q : ℤ) (closedRows T)
  colsR : closedCols R = closedCols Q ∪ shiftFlags (span Q : ℤ) ((closedCols T).erase 0)
  rowsC : closedRows C = (closedRows F).erase ((span P : ℤ) + x)
  colsC : closedCols C = (closedCols F).erase ((span P : ℤ) + b)

namespace SingletonGeometry

variable {F : Diagram} (G : SingletonGeometry F)

/-- The positive cost of deleting the actual native row and column flags. -/
def cost : ℤ := G.x - G.b

private theorem left_flags {k : ℤ} (hk : k ≤ (span G.P : ℤ)) :
    (k ∈ closedRows F ↔ k ∈ closedRows G.L) ∧
    (k ≠ (span G.P : ℤ) + G.b → (k ∈ closedCols F ↔ k ∈ closedCols G.L)) := by
  have hq := span_pos G.connectedQ
  have htX : k - ((span G.P : ℤ) + span G.Q) ∉ closedRows G.T :=
    fun h => by have := (closedRows_bounds h).1; omega
  have htY : k - ((span G.P : ℤ) + span G.Q) ∉ (closedCols G.T).erase 0 :=
    fun h => by have := (closedCols_bounds G.connectedT (Finset.mem_of_mem_erase h)).1; omega
  constructor
  · simp only [G.rowsF, G.rowsL, Finset.mem_union, mem_shiftFlags, htX, or_false]
  · intro hne
    have hne' : k - (span G.P : ℤ) ≠ G.b := by omega
    have he : k ∈ shiftFlags (span G.P : ℤ) ((closedCols G.Q).erase G.b) ↔
        k ∈ shiftFlags (span G.P : ℤ) (closedCols G.Q) := by
      simp only [mem_shiftFlags, Finset.mem_erase]
      exact and_iff_right hne'
    have hn : k ∉ shiftFlags ((span G.P : ℤ) + span G.Q) ((closedCols G.T).erase 0) :=
      fun h => htY (mem_shiftFlags.mp h)
    simp only [G.colsF, G.colsL, Finset.mem_union, he, hn, or_false]

private theorem right_flags {k : ℤ} (hk : (span G.P : ℤ) < k) :
    (k ≠ (span G.P : ℤ) + G.x → (k ∈ closedRows F ↔ k - (span G.P : ℤ) ∈ closedRows G.R)) ∧
    (k ∈ closedCols F ↔ k - (span G.P : ℤ) ∈ closedCols G.R) := by
  have hpX : k ∉ (closedRows G.P).erase (span G.P : ℤ) :=
    fun h => by have := (closedRows_bounds (Finset.mem_of_mem_erase h)).2; omega
  have hpY : k ∉ closedCols G.P := fun h => by
    have := (closedCols_bounds G.connectedP h).2
    omega
  have e : k - (span G.P : ℤ) - span G.Q = k - ((span G.P : ℤ) + span G.Q) := by ring
  constructor
  · intro hne
    have hne' : k - (span G.P : ℤ) ≠ G.x := by omega
    have he : k - (span G.P : ℤ) ∈ (closedRows G.Q).erase G.x ↔
        k - (span G.P : ℤ) ∈ closedRows G.Q := by
      rw [Finset.mem_erase, and_iff_right hne']
    simp only [G.rowsF, G.rowsR, Finset.mem_union, hpX, false_or]
    simp only [mem_shiftFlags, he, e]
  · simp only [G.colsF, G.colsR, Finset.mem_union, hpY, false_or]
    simp only [mem_shiftFlags, e]

end SingletonGeometry

private theorem word_eq_of_one_iff {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a = 1 ↔ b = 1) : a = b := by omega

private theorem row_word_eq {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (span D : ℤ)) (hj : 0 ≤ j) (hj' : j ≤ (span E : ℤ))
    (h : i ∈ closedRows D ↔ j ∈ closedRows E) : Xw D i = Xw E j := by
  apply word_eq_of_one_iff (Xw_bit hD hi hi') (Xw_bit hE hj hj')
  simpa only [closedRows, Finset.mem_filter, Finset.mem_Icc, hi, hi', hj, hj', true_and] using h

private theorem col_word_eq {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (span D : ℤ)) (hj : 0 ≤ j) (hj' : j ≤ (span E : ℤ))
    (h : i ∈ closedCols D ↔ j ∈ closedCols E) : Yw D i = Yw E j := by
  apply word_eq_of_one_iff (Yw_bit hD hi hi') (Yw_bit hE hj hj')
  simpa only [closedCols, Finset.mem_filter, Finset.mem_Icc, hi, hi', hj, hj', true_and] using h

private theorem closed_words_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ)
    {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · simp only [Xw_zero, Yw_zero, and_self]
  rcases eq_or_lt_of_le hk' with rfl | hk'
  · have hsp := span_pos hD
    have hsp' : 1 ≤ (span (translate v D) : ℤ) := by rw [span_translate]; exact hsp
    have hs : (span (translate v D) : ℤ) = (span D : ℤ) := by rw [span_translate]
    exact ⟨(congrArg (Xw (translate v D)) hs).symm.trans ((Xw_span hsp').trans (Xw_span hsp).symm),
      (congrArg (Yw (translate v D)) hs).symm.trans ((Yw_span hsp').trans (Yw_span hsp).symm)⟩
  · have ht : k < (span (translate v D) : ℤ) := by rwa [span_translate]
    rw [Xw_of_mem (by omega) ht, Xw_of_mem (by omega) hk', Yw_of_mem (by omega) ht,
      Yw_of_mem (by omega) hk', wordB_translate hD v (by omega) hk',
      wordA_translate hD v (by omega) hk']
    exact ⟨rfl, rfl⟩

private theorem native_of_chart {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) {A D : Diagram} (hA : IsConnectedSkew A)
    (h : (⟨A, ω⟩ : Chart).IsChartOf D) {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ (span D : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t → Xw D k = Xw ω.E (natPos ω.period (span A) k)) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw D k = Yw ω.E (natPos ω.period (span A) k)) := by
  obtain ⟨v, rfl⟩ := h
  change k ≤ (span (translate v (ω.compose A)) : ℤ) at hk'
  rw [span_translate] at hk'
  obtain ⟨hx, hy⟩ := closed_words_translate (hω.isConnectedSkew_compose hA) v hk hk'
  obtain ⟨hX, hY⟩ := hω.compose_native hph hf hA k hk hk'
  exact ⟨fun hb => hx.trans (hX hb), fun ha => hy.trans (hY ha)⟩

private theorem span_of_chart {ω : MarkedInner} (hω : ω.IsLegal) {A D : Diagram}
    (hA : IsConnectedSkew A) (h : (⟨A, ω⟩ : Chart).IsChartOf D) :
    (span D : ℤ) = (span A : ℤ) * ω.period + ω.widthZ := by
  obtain ⟨v, rfl⟩ := h
  change (span (translate v (ω.compose A)) : ℤ) = _
  rw [span_translate]
  exact MarkedInner.span_compose_Z hω hA

private theorem natPos_left {f a l m k : ℤ} (hf : 0 < f) (hl : a ≤ l) (hm : a ≤ m)
    (hk : k ≤ a * f) : natPos f l k = natPos f m k := by
  by_cases hk0 : k ≤ 0
  · simp only [natPos, hk0, ite_true]
  have hq : (k - 1) / f < a := (Int.ediv_lt_iff_lt_mul hf).mpr (by omega)
  simp only [natPos, hk0, ite_false, min_eq_left (show (k - 1) / f ≤ l - 1 by omega),
    min_eq_left (show (k - 1) / f ≤ m - 1 by omega)]

private theorem natPos_right {f a r k : ℤ} (hf : 0 < f) (hk : 0 < k)
    (hk' : 0 < k + a * f) : natPos f (a + r) (k + a * f) = natPos f r k := by
  have hd : (k + a * f - 1) / f = (k - 1) / f + a := by
    rw [show k + a * f - 1 = (k - 1) + a * f by ring, Int.add_mul_ediv_right _ _ hf.ne']
  have he : min ((k - 1) / f + a) (a + r - 1) = min ((k - 1) / f) (r - 1) + a := by
    simp only [min_def]
    split_ifs <;> omega
  simp only [natPos, not_le.mpr hk, not_le.mpr hk', ite_false, hd, he]
  ring

/-- The selected row and column are genuine opposite disagreements of the two cofaces,
including the cases of a selected lower or upper cap of the active interval. -/
theorem SingletonGeometry.pivot_flags {F : Diagram} (G : SingletonGeometry F) :
    (span G.P : ℤ) + G.x ∈ closedRows G.L ∧ G.x ∉ closedRows G.R ∧
      (span G.P : ℤ) + G.b ∉ closedCols G.L ∧ G.b ∈ closedCols G.R := by
  have hx := closedRows_bounds G.row_mem
  have hb := closedCols_bounds G.connectedQ G.col_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [G.rowsL]
    apply Finset.mem_union_right
    apply mem_shiftFlags.mpr
    rw [add_sub_cancel_left]
    exact G.row_mem
  · rw [G.rowsR, Finset.mem_union, mem_shiftFlags]
    rintro (h | h)
    · exact (Finset.mem_erase.mp h).1 rfl
    · have := (closedRows_bounds h).1
      omega
  · rw [G.colsL, Finset.mem_union, mem_shiftFlags, add_sub_cancel_left]
    rintro (h | h)
    · have := (closedCols_bounds G.connectedP h).2
      omega
    · exact (Finset.mem_erase.mp h).1 rfl
  · rw [G.colsR]
    exact Finset.mem_union_left _ G.col_mem

/-- The two omitted flags must use their respective variable channels. This excludes either
fixed mixed frame, not a mixed chart obtained by changing the mark. -/
theorem SingletonGeometry.ordinary_of_typed_pivot {F : Diagram} (G : SingletonGeometry F)
    {ω : MarkedInner} {s t : ℤ}
    (hx : G.x % ω.period ∈ holesB ω.case s t) (hb : G.b % ω.period ∈ holesA ω.case s t) :
    ω.case = .a ∨ ω.case = .b := by
  cases hc : ω.case with
  | a => exact Or.inl rfl
  | b => exact Or.inr rfl
  | c => simp [hc, holesA] at hb
  | d => simp [hc, holesB] at hx

/-- In the empty gauge the selected row and column are both on the period grid. -/
theorem SingletonGeometry.empty_pivot_on_grid {F : Diagram} (G : SingletonGeometry F)
    {ω : MarkedInner} (hω : ω.IsLegalEmpty)
    (hx : G.x % ω.period ∈ holesB ω.case 0 0) (hb : G.b % ω.period ∈ holesA ω.case 0 0) :
    G.x % ω.period = 0 ∧ G.b % ω.period = 0 := by
  simpa only [hω.case_a, holesB, holesA, Finset.mem_singleton] using And.intro hx hb

/-- `ag91:aligned`: splice the actual coface words in one supplied literal legal frame.
The closed left window through `p` uses the left chart; the right window strictly after `p`
uses the shifted right chart. This choice keeps the truncated terminal cap of the left chart
out of the original's interior. The full decoder restores every origin and supplement. -/
theorem SingletonGeometry.proper_chart_of_aligned_cofaces {F : Diagram} (G : SingletonGeometry F)
    {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hL : (⟨A, ω⟩ : Chart).IsChartOf G.L) (hR : (⟨B, ω⟩ : Chart).IsChartOf G.R)
    (hp : ω.period ∣ (span G.P : ℤ)) (ht : ω.period ∣ (span G.T : ℤ))
    (hx : G.x % ω.period ∈ holesB ω.case s t) (hb : G.b % ω.period ∈ holesA ω.case s t) :
    ∃ χ : Chart, χ.ω = ω ∧ χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.D.card < F.card ∧
      χ.ω.E.card < F.card := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨c, hc⟩ := ht
  have hf0 : 0 < ω.period := by omega
  have ha' : (span G.P : ℤ) = a * ω.period := by simpa only [mul_comm] using ha
  have hc' : (span G.T : ℤ) = c * ω.period := by simpa only [mul_comm] using hc
  have hap : 1 ≤ a := by
    have h := span_pos G.connectedP
    by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) hf0.le
    omega
  have hcp : 1 ≤ c := by
    have h := span_pos G.connectedT
    by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (show c ≤ 0 by omega) hf0.le
    omega
  have hq := span_pos G.connectedQ
  have hw : 0 ≤ ω.widthZ ∧ ω.widthZ < ω.period := hω.2.2.1
  have hLs := span_of_chart hω hA hL
  have hRs := span_of_chart hω hB hR
  have hl : a ≤ (span A : ℤ) := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (show (span A : ℤ) + 1 ≤ a by omega) hf0.le
    simp only [add_mul, one_mul] at hh
    have hs := G.spanL
    omega
  let m := span A + c.toNat
  have hmZ : (m : ℤ) = (span A : ℤ) + c := by
    simp only [m, Nat.cast_add, Int.toNat_of_nonneg (show 0 ≤ c by omega)]
  have hm : 2 ≤ m := by omega
  have hFs : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ := by
    rw [hmZ, add_mul]
    have hs := G.spanF
    have hsl := G.spanL
    omega
  have hmr : (m : ℤ) = a + (span B : ℤ) := by
    apply (mul_left_cancel₀ hf0.ne')
    rw [hmZ, mul_add, mul_add, mul_comm ω.period (span A : ℤ), mul_comm ω.period c,
      mul_comm ω.period a, mul_comm ω.period (span B : ℤ)]
    have hsl := G.spanL
    have hsr := G.spanR
    omega
  have hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span F : ℤ) →
      (k % ω.period ∉ holesB ω.case s t → Xw F k = Xw ω.E (natPos ω.period m k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw F k = Yw ω.E (natPos ω.period m k)) := by
    intro k hk hkF
    have hpmod (u : ℤ) : (u + (span G.P : ℤ)) % ω.period = u % ω.period := by
      rw [ha', Int.add_mul_emod_self_right]
    by_cases hkp : k ≤ (span G.P : ℤ)
    · have hkL : k ≤ (span G.L : ℤ) := by have := G.spanL; omega
      have hn := natPos_left hf0 hl (show a ≤ (m : ℤ) by omega) (by omega : k ≤ a * ω.period)
      have hread := native_of_chart hω hf hph hA hL hk hkL
      obtain ⟨hrow, hcol⟩ := G.left_flags hkp
      constructor
      · intro h
        rw [row_word_eq G.connectedF G.connectedL hk hkF hk hkL hrow, ← hn]
        exact hread.1 h
      · intro h
        have hne : k ≠ (span G.P : ℤ) + G.b := by
          intro he
          apply h
          rw [he, add_comm (span G.P : ℤ) G.b, hpmod]
          exact hb
        rw [col_word_eq G.connectedF G.connectedL hk hkF hk hkL (hcol hne), ← hn]
        exact hread.2 h
    · let j := k - (span G.P : ℤ)
      have hk' : k = j + a * ω.period := by dsimp only [j]; omega
      have hj : 0 < j := by dsimp only [j]; omega
      have hjR : j ≤ (span G.R : ℤ) := by dsimp only [j]; have := G.spanR; have := G.spanF; omega
      have hjmod : k % ω.period = j % ω.period := by
        rw [show k = j + (span G.P : ℤ) by dsimp only [j]; omega, hpmod]
      have hn : natPos ω.period m k = natPos ω.period (span B) j := by
        rw [hmr, hk']
        exact natPos_right hf0 hj (by omega)
      have hread := native_of_chart hω hf hph hB hR hj.le hjR
      obtain ⟨hrow, hcol⟩ := G.right_flags (lt_of_not_ge hkp)
      constructor
      · intro h
        have hne : k ≠ (span G.P : ℤ) + G.x := by
          intro he
          apply h
          rw [he, add_comm (span G.P : ℤ) G.x, hpmod]
          exact hx
        rw [row_word_eq G.connectedF G.connectedR hk hkF hj.le hjR (hrow hne), hn]
        exact hread.1 (hjmod ▸ h)
      · intro h
        rw [col_word_eq G.connectedF G.connectedR hk hkF hj.le hjR hcol, hn]
        exact hread.2 (hjmod ▸ h)
  obtain ⟨χ, hχ, _, hlχ, hfχ, ho, hi⟩ :=
    proper_chart_of_native_words hω hf hph G.connectedF hm hFs hnat
  exact ⟨χ, hχ, hlχ, hfχ, ho, hi⟩

open scoped BigOperators

private theorem closed_flags_profile {n : ℕ} (P : SkewClassInflation.Profile n) :
    closedRows (SkewClassInflation.profileCells P) = Finset.univ.image P.xi ∧
    closedCols (SkewClassInflation.profileCells P) = Finset.univ.image P.zeta := by
  classical
  let D := SkewClassInflation.profileCells P
  have hD : IsConnectedSkew D := SkewClassInflation.profileCells_connected P
  have hs : (span D : ℤ) = P.xi 0 := SkewClassInflation.profileCells_span P
  have hmin : minContent D = 0 := SkewClassInflation.Profile.minContent_profileCells P
  have hx (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ (span D : ℤ)) :
      Xw D k = SkewClassInflation.Profile.wordB P k := by
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [Xw_zero, SkewClassInflation.Profile.wordB, ite_eq_right]
      rintro ⟨i, hi⟩
      have := P.xi_pos i
      omega
    rcases eq_or_lt_of_le hk' with rfl | hk'
    · rw [Xw_span (span_pos hD), hs]
      simp [SkewClassInflation.Profile.wordB]
    rw [Xw_of_mem (by omega) hk', wordB, hmin, zero_add]
    exact P.bitB_profileCells (by omega) (by omega)
  have hy (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ (span D : ℤ)) :
      Yw D k = SkewClassInflation.Profile.wordA P k := by
    rcases eq_or_lt_of_le hk with rfl | hk
    · rw [Yw_zero, SkewClassInflation.Profile.wordA, ite_eq_left ⟨Fin.last n, P.zeta_last⟩]
    rcases eq_or_lt_of_le hk' with rfl | hk'
    · rw [Yw_span (span_pos hD), SkewClassInflation.Profile.wordA, ite_eq_right]
      rintro ⟨i, hi⟩
      have := P.zeta_strictAnti.antitone (Fin.zero_le i)
      have := P.xi_sub_zeta (0 : Fin (n + 1))
      have := P.r_pos (0 : Fin (n + 1))
      omega
    rw [Yw_of_mem (by omega) hk', wordA, hmin, zero_add]
    exact P.bitA_profileCells (by omega) (by omega)
  change closedRows D = _ ∧ closedCols D = _
  constructor
  · ext k
    simp only [closedRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, hN⟩, h⟩
      rw [hx _ h0 hN, SkewClassInflation.Profile.wordB] at h
      split_ifs at h with h <;> simp_all
    · rintro ⟨i, rfl⟩
      have h0 := P.xi_pos i
      have hN := P.xi_strictAnti.antitone (Fin.zero_le i)
      exact ⟨⟨by omega, by omega⟩, by
        rw [hx _ (by omega) (by omega), SkewClassInflation.Profile.wordB, ite_eq_left ⟨i, rfl⟩]⟩
  · ext k
    simp only [closedCols, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, hN⟩, h⟩
      rw [hy _ h0 hN, SkewClassInflation.Profile.wordA] at h
      split_ifs at h with h <;> simp_all
    · rintro ⟨i, rfl⟩
      have h0 := P.zeta_nonneg i
      have hN := P.zeta_strictAnti.antitone (Fin.zero_le i)
      have := P.xi_sub_zeta (0 : Fin (n + 1))
      have := P.r_pos (0 : Fin (n + 1))
      exact ⟨⟨h0, by omega⟩, by
        rw [hy _ h0 (by omega), SkewClassInflation.Profile.wordA, ite_eq_left ⟨i, rfl⟩]⟩

private theorem closed_flags_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) :
    closedRows (translate v D) = closedRows D ∧ closedCols (translate v D) = closedCols D := by
  constructor
  · ext k
    simp only [closedRows, Finset.mem_filter, span_translate, Finset.mem_Icc]
    by_cases hk : 0 ≤ k ∧ k ≤ (span D : ℤ)
    · simp only [hk, true_and, (closed_words_translate hD v hk.1 hk.2).1]
    · simp [hk]
  · ext k
    simp only [closedCols, Finset.mem_filter, span_translate, Finset.mem_Icc]
    by_cases hk : 0 ≤ k ∧ k ≤ (span D : ℤ)
    · simp only [hk, true_and, (closed_words_translate hD v hk.1 hk.2).2]
    · simp [hk]

/-- The closed flags are exactly the two sorted beta lists of the physical profile. -/
theorem closed_flags_eq_profile {D : Diagram} (hD : IsConnectedSkew D) :
    closedRows D = Finset.univ.image (cellProfile D).2.xi ∧
      closedCols D = Finset.univ.image (cellProfile D).2.zeta := by
  let U := SkewClassInflation.ofGluingProfile (cellProfile D).2
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  change D = translate v (SkewClassInflation.profileCells U) at hv
  have ht := closed_flags_translate (SkewClassInflation.profileCells_connected U) v
  have hp := closed_flags_profile U
  exact ⟨(congrArg closedRows hv).trans (ht.1.trans hp.1),
    (congrArg closedCols hv).trans (ht.2.trans hp.2)⟩

/-- The native area is the sum of the actual upper betas minus the actual lower betas. -/
theorem card_eq_sum_closed_flags {D : Diagram} (hD : IsConnectedSkew D) :
    (D.card : ℤ) = (∑ k ∈ closedRows D, k) - ∑ k ∈ closedCols D, k := by
  let P := (cellProfile D).2
  obtain ⟨hX, hY⟩ := closed_flags_eq_profile hD
  rw [hX, hY, Finset.sum_image (fun i _ j _ e => P.xi_strictAnti.injective e),
    Finset.sum_image (fun i _ j _ e => P.zeta_strictAnti.injective e), ← Finset.sum_sub_distrib]
  exact card_eq_sum_diagonal_raw hD

private theorem closed_flags_card {D : Diagram} (hD : IsConnectedSkew D) :
    (closedRows D).card = (closedCols D).card := by
  obtain ⟨hX, hY⟩ := closed_flags_eq_profile hD
  rw [hX, hY, Finset.card_image_of_injective _ (cellProfile D).2.xi_strictAnti.injective,
    Finset.card_image_of_injective _ (cellProfile D).2.zeta_strictAnti.injective]

private theorem row_top {D : Diagram} (hD : IsConnectedSkew D) :
    (span D : ℤ) ∈ closedRows D := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := span_pos hD; omega, le_rfl⟩,
    Xw_span (span_pos hD)⟩

private theorem col_bottom (D : Diagram) : 0 ∈ closedCols D :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by positivity⟩, Yw_zero D⟩

private theorem shiftFlags_card (a : ℤ) (S : Finset ℤ) : (shiftFlags a S).card = S.card :=
  Finset.card_image_of_injective _ (add_left_injective a)

private theorem shiftFlags_sum (a : ℤ) (S : Finset ℤ) :
    (∑ k ∈ shiftFlags a S, k) = (∑ k ∈ S, k) + (S.card : ℤ) * a := by
  rw [shiftFlags, Finset.sum_image (fun i _ j _ e => add_right_cancel e)]
  simp [Finset.sum_add_distrib]

private theorem disjoint_before {S T : Finset ℤ} (h : ∀ a ∈ S, ∀ b ∈ T, a < b) :
    Disjoint S T := Finset.disjoint_left.mpr fun k hs ht => (lt_irrefl k) (h k hs k ht)

namespace SingletonGeometry

variable {F : Diagram} (G : SingletonGeometry F)

private theorem left_row_disjoint :
    Disjoint ((closedRows G.P).erase (span G.P : ℤ)) (shiftFlags (span G.P : ℤ) (closedRows G.Q)) := by
  apply disjoint_before
  intro i hi j hj
  obtain ⟨hni, hi⟩ := Finset.mem_erase.mp hi
  have hil := (closedRows_bounds hi).2
  have hjl := (closedRows_bounds (mem_shiftFlags.mp hj)).1
  omega

private theorem right_row_disjoint (U : Finset ℤ) (hU : U ⊆ closedRows G.Q) :
    Disjoint U (shiftFlags (span G.Q : ℤ) (closedRows G.T)) := by
  apply disjoint_before
  intro i hi j hj
  have hil := (closedRows_bounds (hU hi)).2
  have hjl := (closedRows_bounds (mem_shiftFlags.mp hj)).1
  omega

private theorem left_col_disjoint (U : Finset ℤ) (hU : U ⊆ closedCols G.Q) :
    Disjoint (closedCols G.P) (shiftFlags (span G.P : ℤ) U) := by
  apply disjoint_before
  intro i hi j hj
  have hil := (closedCols_bounds G.connectedP hi).2
  have hjl := (closedCols_bounds G.connectedQ (hU (mem_shiftFlags.mp hj))).1
  omega

private theorem right_col_disjoint :
    Disjoint (closedCols G.Q) (shiftFlags (span G.Q : ℤ) ((closedCols G.T).erase 0)) := by
  apply disjoint_before
  intro i hi j hj
  have hil := (closedCols_bounds G.connectedQ hi).2
  have hjl := (closedCols_bounds G.connectedT (Finset.mem_of_mem_erase (mem_shiftFlags.mp hj))).1
  omega

private theorem far_row_disjoint :
    Disjoint ((closedRows G.P).erase (span G.P : ℤ) ∪ shiftFlags (span G.P : ℤ) (closedRows G.Q))
      (shiftFlags ((span G.P : ℤ) + span G.Q) (closedRows G.T)) := by
  apply disjoint_before
  intro i hi j hj
  have hq := span_pos G.connectedQ
  have hjl := (closedRows_bounds (mem_shiftFlags.mp hj)).1
  rcases Finset.mem_union.mp hi with hi | hi
  · have hil := (closedRows_bounds (Finset.mem_of_mem_erase hi)).2
    omega
  · have hil := (closedRows_bounds (mem_shiftFlags.mp hi)).2
    omega

private theorem far_col_disjoint :
    Disjoint (closedCols G.P ∪ shiftFlags (span G.P : ℤ) (closedCols G.Q))
      (shiftFlags ((span G.P : ℤ) + span G.Q) ((closedCols G.T).erase 0)) := by
  apply disjoint_before
  intro i hi j hj
  have hq := span_pos G.connectedQ
  have hjl := (closedCols_bounds G.connectedT (Finset.mem_of_mem_erase (mem_shiftFlags.mp hj))).1
  rcases Finset.mem_union.mp hi with hi | hi
  · have hil := (closedCols_bounds G.connectedP hi).2
    omega
  · have hil := (closedCols_bounds G.connectedQ (mem_shiftFlags.mp hi)).2
    omega

private theorem erased_card_cast {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    ((S.erase i).card : ℤ) = S.card - 1 := by
  have hn := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Finset.card_erase_of_mem hi]
  omega

/-- `as91:singleton`: the actual original, its deletion child, and both cofaces have the
native occupied-area ledger. The deficits are not inferred from their Schur comparisons. -/
theorem area_ledger :
    (F.card : ℤ) = (G.P.card : ℤ) + G.Q.card + G.T.card + span G.Q ∧
    (G.C.card : ℤ) = F.card - G.cost ∧
    (F.card : ℤ) - G.L.card = G.T.card + (span G.Q : ℤ) - G.b ∧
    (F.card : ℤ) - G.R.card = G.P.card + G.x := by
  have hF := card_eq_sum_closed_flags G.connectedF
  have hL := card_eq_sum_closed_flags G.connectedL
  have hR := card_eq_sum_closed_flags G.connectedR
  have hC := card_eq_sum_closed_flags G.connectedC
  have hP := card_eq_sum_closed_flags G.connectedP
  have hQ := card_eq_sum_closed_flags G.connectedQ
  have hT := card_eq_sum_closed_flags G.connectedT
  have hQn := closed_flags_card G.connectedQ
  have hTn := closed_flags_card G.connectedT
  have hbt := erased_card_cast G.col_mem
  have ht0 := erased_card_cast (col_bottom G.T)
  have heP := Finset.sum_erase_add (closedRows G.P) id (row_top G.connectedP)
  have heQx := Finset.sum_erase_add (closedRows G.Q) id G.row_mem
  have heQb := Finset.sum_erase_add (closedCols G.Q) id G.col_mem
  have heT := Finset.sum_erase_add (closedCols G.T) id (col_bottom G.T)
  have hxr : (span G.P : ℤ) + G.x ∈ closedRows F := by
    rw [G.rowsF]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shiftFlags.mpr (by
      rw [add_sub_cancel_left]; exact G.row_mem)))
  have hyb : (span G.P : ℤ) + G.b ∈ closedCols F := by
    rw [G.colsF]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shiftFlags.mpr (by
      rw [add_sub_cancel_left]; exact G.col_mem)))
  have heFx := Finset.sum_erase_add (closedRows F) id hxr
  have heFb := Finset.sum_erase_add (closedCols F) id hyb
  simp only [id_eq] at heP heQx heQb heT heFx heFb
  rw [G.rowsC, G.colsC] at hC
  have hchild : (G.C.card : ℤ) = F.card - G.cost := by unfold cost; omega
  rw [G.rowsF, G.colsF, Finset.sum_union G.far_row_disjoint,
    Finset.sum_union G.far_col_disjoint, Finset.sum_union G.left_row_disjoint,
    Finset.sum_union (G.left_col_disjoint _ (fun _ h => h))] at hF
  rw [G.rowsL, G.colsL, Finset.sum_union G.left_row_disjoint,
    Finset.sum_union (G.left_col_disjoint _ (Finset.erase_subset _ _))] at hL
  rw [G.rowsR, G.colsR, Finset.sum_union (G.right_row_disjoint _ (Finset.erase_subset _ _)),
    Finset.sum_union G.right_col_disjoint] at hR
  simp only [shiftFlags_sum, hQn, hTn, hbt, ht0] at hF hL hR
  refine ⟨?_, hchild, ?_, ?_⟩ <;> linarith

/-- Every connected object actually available for descent is strictly smaller than the original. -/
theorem strict_areas : G.C.card < F.card ∧ G.L.card < F.card ∧ G.R.card < F.card := by
  obtain ⟨_, hC, hL, hR⟩ := G.area_ledger
  have hx := closedRows_bounds G.row_mem
  have hb := closedCols_bounds G.connectedQ G.col_mem
  have hd := G.short_pos
  unfold cost at hC
  omega

private theorem erase_union_flags (S T : Finset ℤ) (k : ℤ) :
    (S ∪ T).erase k = S.erase k ∪ T.erase k := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_union]
  tauto

private theorem shift_erase_flags (S : Finset ℤ) (a k : ℤ) :
    (shiftFlags a S).erase (a + k) = shiftFlags a (S.erase k) := by
  ext z
  simp only [Finset.mem_erase, mem_shiftFlags]
  have h : z ≠ a + k ↔ z - a ≠ k := by omega
  rw [h]

private theorem shift_union_flags (S T : Finset ℤ) (a : ℤ) :
    shiftFlags a (S ∪ T) = shiftFlags a S ∪ shiftFlags a T := by
  ext z
  simp only [mem_shiftFlags, Finset.mem_union]

private theorem shift_shift_flags (S : Finset ℤ) (a b : ℤ) :
    shiftFlags a (shiftFlags b S) = shiftFlags (a + b) S := by
  ext z
  simp only [mem_shiftFlags]
  rw [show z - a - b = z - (a + b) by ring]

/-- The four actual ordered Hall minors, at the level of their complete beta supports.
The two mixed deletions leave the genuine coface and the twofold deletion leaves exactly
the actual erased active arrays. No flags of the two exteriors are removed except their
true corner flags. -/
theorem hall_flag_partitions :
    let p : ℤ := span G.P
    let q : ℤ := span G.Q
    let N : ℤ := span F
    let rT := shiftFlags (p + q) ((closedRows G.T).erase (span G.T : ℤ))
    let cT := shiftFlags (p + q) ((closedCols G.T).erase 0)
    let rP := (closedRows G.P).erase p
    let cP := (closedCols G.P).erase 0
    (closedRows F).erase N = (rP ∪ shiftFlags p (closedRows G.Q)) ∪ rT ∧
    (closedCols F).erase 0 = (cP ∪ shiftFlags p (closedCols G.Q)) ∪ cT ∧
    (closedRows F).erase N = closedRows G.L ∪ rT ∧
    (closedCols F).erase (p + G.b) = closedCols G.L ∪ cT ∧
    (closedRows F).erase (p + G.x) = rP ∪ shiftFlags p (closedRows G.R) ∧
    (closedCols F).erase 0 = cP ∪ shiftFlags p (closedCols G.R) ∧
    ((closedRows F).erase N).erase (p + G.x) =
      (rP ∪ shiftFlags p ((closedRows G.Q).erase G.x)) ∪ rT ∧
    ((closedCols F).erase 0).erase (p + G.b) =
      (cP ∪ shiftFlags p ((closedCols G.Q).erase G.b)) ∪ cT := by
  intro p q N rT cT rP cP
  have hF : N = p + q + span G.T := G.spanF
  have hp : 1 ≤ p := span_pos G.connectedP
  have hq : 1 ≤ q := span_pos G.connectedQ
  have ht : 1 ≤ (span G.T : ℤ) := span_pos G.connectedT
  have hx := closedRows_bounds G.row_mem
  have hb := closedCols_bounds G.connectedQ G.col_mem
  have forward_no_top : N ∉ rP ∪ shiftFlags p (closedRows G.Q) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have b := (closedRows_bounds (Finset.mem_of_mem_erase h)).2
      change N ≤ p at b
      omega
    · have b := (closedRows_bounds (mem_shiftFlags.mp h)).2
      change N - p ≤ q at b
      omega
  have q_no_base : 0 ∉ shiftFlags p (closedCols G.Q) := by
    intro h
    have b := (closedCols_bounds G.connectedQ (mem_shiftFlags.mp h)).1
    omega
  have tail_no_base : 0 ∉ cT := by
    intro h
    have b := (closedCols_bounds G.connectedT (Finset.mem_of_mem_erase (mem_shiftFlags.mp h))).1
    change 0 ≤ 0 - (p + q) at b
    omega
  have p_no_x : p + G.x ∉ rP := by
    intro h
    have b := (closedRows_bounds (Finset.mem_of_mem_erase h)).2
    change p + G.x ≤ p at b
    omega
  have p_no_b : p + G.b ∉ closedCols G.P := by
    intro h
    have b := (closedCols_bounds G.connectedP h).2
    change p + G.b < p at b
    omega
  have tail_no_x : p + G.x ∉ shiftFlags (p + q) (closedRows G.T) := by
    intro h
    have b := (closedRows_bounds (mem_shiftFlags.mp h)).1
    omega
  have tail_no_b : p + G.b ∉ cT := by
    intro h
    have b := (closedCols_bounds G.connectedT (Finset.mem_of_mem_erase (mem_shiftFlags.mp h))).1
    change 0 ≤ p + G.b - (p + q) at b
    omega
  have row_top_cut : (closedRows F).erase N = (rP ∪ shiftFlags p (closedRows G.Q)) ∪ rT := by
    rw [G.rowsF, erase_union_flags]
    change (rP ∪ shiftFlags p (closedRows G.Q)).erase N ∪
      (shiftFlags (p + q) (closedRows G.T)).erase N = _
    rw [Finset.erase_eq_of_notMem forward_no_top, hF, shift_erase_flags]
  have col_bottom_cut : (closedCols F).erase 0 = (cP ∪ shiftFlags p (closedCols G.Q)) ∪ cT := by
    rw [G.colsF, erase_union_flags, erase_union_flags]
    change cP ∪ (shiftFlags p (closedCols G.Q)).erase 0 ∪ cT.erase 0 = _
    rw [Finset.erase_eq_of_notMem q_no_base, Finset.erase_eq_of_notMem tail_no_base]
  have col_site_cut : (closedCols F).erase (p + G.b) = closedCols G.L ∪ cT := by
    rw [G.colsF, erase_union_flags, erase_union_flags]
    change (closedCols G.P).erase (p + G.b) ∪
      (shiftFlags p (closedCols G.Q)).erase (p + G.b) ∪ cT.erase (p + G.b) = _
    rw [Finset.erase_eq_of_notMem p_no_b, shift_erase_flags,
      Finset.erase_eq_of_notMem tail_no_b, G.colsL]
  have row_site_cut : (closedRows F).erase (p + G.x) = rP ∪ shiftFlags p (closedRows G.R) := by
    rw [G.rowsF, erase_union_flags, erase_union_flags, G.rowsR, shift_union_flags, shift_shift_flags]
    change rP.erase (p + G.x) ∪ (shiftFlags p (closedRows G.Q)).erase (p + G.x) ∪
      (shiftFlags (p + q) (closedRows G.T)).erase (p + G.x) = _
    rw [Finset.erase_eq_of_notMem p_no_x, shift_erase_flags, Finset.erase_eq_of_notMem tail_no_x,
      Finset.union_assoc]
  refine ⟨row_top_cut, col_bottom_cut, ?_, col_site_cut, row_site_cut, ?_, ?_, ?_⟩
  · rw [row_top_cut, G.rowsL]
  · rw [col_bottom_cut, G.colsR, shift_union_flags, shift_shift_flags, Finset.union_assoc]
  · have ht' : p + G.x ∉ rT := fun h =>
      tail_no_x (mem_shiftFlags.mpr (Finset.mem_of_mem_erase (mem_shiftFlags.mp h)))
    rw [row_top_cut, erase_union_flags, erase_union_flags, Finset.erase_eq_of_notMem p_no_x,
      shift_erase_flags, Finset.erase_eq_of_notMem ht']
  · have hp' : p + G.b ∉ cP := fun h => p_no_b (Finset.mem_of_mem_erase h)
    rw [col_bottom_cut, erase_union_flags, erase_union_flags, Finset.erase_eq_of_notMem hp',
      shift_erase_flags, Finset.erase_eq_of_notMem tail_no_b]

end SingletonGeometry

/-- The number of physical beta flags at or below a closed content position. -/
def before (S : Finset ℤ) (k : ℤ) : ℤ := ((S.filter (· ≤ k)).card : ℤ)

/-- A cut above all the flags counts every flag. -/
theorem before_all {S : Finset ℤ} {k : ℤ} (h : ∀ i ∈ S, i ≤ k) :
    before S k = S.card := by
  rw [before, Finset.filter_eq_self.mpr h]

/-- A cut strictly below all the flags counts no flags. -/
theorem before_none {S : Finset ℤ} {k : ℤ} (h : ∀ i ∈ S, k < i) :
    before S k = 0 := by
  rw [before, Finset.filter_eq_empty_iff.mpr (fun i hi => not_le.mpr (h i hi)),
    Finset.card_empty, Nat.cast_zero]

private theorem before_shift (S : Finset ℤ) (a k : ℤ) :
    before (shiftFlags a S) k = before S (k - a) := by
  rw [before, shiftFlags, Finset.filter_image,
    Finset.card_image_of_injective _ (add_left_injective a)]
  unfold before
  congr 2
  apply Finset.filter_congr
  intro i _
  exact ⟨fun h => by change i + a ≤ k at h; omega,
    fun h => by omega⟩

/-- Counting through a cut adds on disjoint lists. -/
theorem before_union {S T : Finset ℤ} (h : Disjoint S T) (k : ℤ) :
    before (S ∪ T) k = before S k + before T k := by
  simp [before, Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private theorem before_erase {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) (k : ℤ) :
    before (S.erase i) k = before S k - if i ≤ k then 1 else 0 := by
  have he : (S.erase i).filter (· ≤ k) = (S.filter (· ≤ k)).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  unfold before
  rw [he]
  split_ifs with hc
  · exact SingletonGeometry.erased_card_cast (Finset.mem_filter.mpr ⟨hi, hc⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [hi, hc]), sub_zero]

private theorem before_nonneg (S : Finset ℤ) (k : ℤ) : 0 ≤ before S k := by
  unfold before
  positivity

private theorem before_le_card (S : Finset ℤ) (k : ℤ) : before S k ≤ (S.card : ℤ) := by
  unfold before
  exact_mod_cast Finset.card_filter_le S (· ≤ k)

/-- Both closed beta counts recover the exact cell interval in the original southwest gauge. -/
theorem normalized_diagonal {D : Diagram} (hD : IsConnectedSkew D) (i k : ℤ) :
    (i, i + k) ∈ SkewGluing.normalize D ↔
      1 - before (closedCols D) k ≤ i ∧ i ≤ -before (closedRows D) k := by
  classical
  let U := SkewClassInflation.ofGluingProfile (cellProfile D).2
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  change D = translate v (SkewClassInflation.profileCells U) at hv
  have hU := SkewClassInflation.profileCells_connected U
  have ht := closed_flags_translate hU v
  rw [hv, normalize_translate hU.2.1, ht.1, ht.2,
    (closed_flags_profile U).1, (closed_flags_profile U).2]
  let n := (cellProfile D).1
  have hcounts (f : Fin (n + 1) → ℤ) (hf : Function.Injective f) (j : ℤ) :
      ((Finset.univ.filter (fun a => j < f a)).card : ℤ) =
        (n : ℤ) + 1 - before (Finset.univ.image f) j := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun a => f a ≤ j)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
    unfold before
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
    omega
  have hzero : before (Finset.univ.image U.zeta) 0 = 1 := by
    unfold before
    rw [Finset.filter_image, Finset.card_image_of_injective _ U.zeta_strictAnti.injective]
    have he : Finset.univ.filter (fun a => U.zeta a ≤ 0) = {Fin.last n} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have e : U.zeta a = 0 := le_antisymm h (U.zeta_nonneg a)
        exact U.zeta_strictAnti.injective (e.trans U.zeta_last.symm)
      · rintro rfl
        rw [U.zeta_last]
    rw [he]
    norm_num
  have hsw : sw (SkewClassInflation.profileCells U) = ((n : ℤ), (n : ℤ)) := by
    have hspan : 0 < U.xi 0 := U.xi_pos 0
    have h := (SkewClassInflation.Profile.diag_profileCells U (le_refl _) hspan).1
    rw [hcounts U.zeta U.zeta_strictAnti.injective 0, hzero] at h
    simp only [sw, SkewClassInflation.Profile.minContent_profileCells, h, add_zero,
      add_sub_cancel_right]
  rw [mem_normalize, hsw, Prod.mk_add_mk,
    show i + k + (n : ℤ) = i + n + k by ring, SkewClassInflation.Profile.mem_diag_profileCells]
  change (∃ j : Fin (n + 1), (j.val : ℤ) = i + n ∧ U.zeta j ≤ k ∧ k < U.xi j) ↔
    1 - before (Finset.univ.image U.zeta) k ≤ i ∧ i ≤ -before (Finset.univ.image U.xi) k
  have countX (j : Fin (n + 1)) : k < U.xi j ↔
      (j.val : ℤ) < (n : ℤ) + 1 - before (Finset.univ.image U.xi) k := by
    rw [← hcounts U.xi U.xi_strictAnti.injective, SkewClassInflation.Profile.lt_xi_iff U]
    exact Int.ofNat_lt.symm
  have countY (j : Fin (n + 1)) : k < U.zeta j ↔
      (j.val : ℤ) < (n : ℤ) + 1 - before (Finset.univ.image U.zeta) k := by
    rw [← hcounts U.zeta U.zeta_strictAnti.injective, SkewClassInflation.Profile.lt_zeta_iff U]
    exact Int.ofNat_lt.symm
  constructor
  · rintro ⟨j, hj, hlo, hhi⟩
    have hA := (countY j).not.mp (not_lt.mpr hlo)
    have hB := (countX j).mp hhi
    omega
  · rintro ⟨hlo, hhi⟩
    have hc := before_le_card (Finset.univ.image U.zeta) k
    rw [Finset.card_image_of_injective _ U.zeta_strictAnti.injective,
      Finset.card_univ, Fintype.card_fin] at hc
    have hr := before_nonneg (Finset.univ.image U.xi) k
    let j : Fin (n + 1) := ⟨(i + n).toNat, by omega⟩
    have hj : (j.val : ℤ) = i + n := by dsimp only [j]; omega
    refine ⟨j, hj, ?_, ?_⟩
    · exact le_of_not_gt ((countY j).not.mpr (by omega))
    · exact (countX j).mpr (by omega)

namespace SingletonGeometry

variable {F : Diagram} (G : SingletonGeometry F)

/-- The weak pivot is reconstructed in its padded native row gauge. No empty row is
removed when passing from the two flag lists to the physical interval. -/
def weakPivot : Diagram :=
  (Finset.Ico (0 : ℤ) (span G.Q : ℤ)).biUnion fun k =>
    (Finset.Icc (1 - before ((closedCols G.Q).erase G.b) k)
      (-before ((closedRows G.Q).erase G.x) k)).image fun i => (i, i + k)

/-- The actual embedding of the right coface and weak pivot in the southwest gauge. -/
def rightOffset : ℤ × ℤ := (-(↑(closedRows G.P).card : ℤ),
  (span G.P : ℤ) - (closedRows G.P).card)

private theorem mem_weakPivot (i k : ℤ) :
    (i, i + k) ∈ G.weakPivot ↔ 0 ≤ k ∧ k < (span G.Q : ℤ) ∧
      1 - before ((closedCols G.Q).erase G.b) k ≤ i ∧
      i ≤ -before ((closedRows G.Q).erase G.x) k := by
  simp only [weakPivot, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k', ⟨h0, hq⟩, i', ⟨hl, hh⟩, rfl, he⟩
    have : k' = k := by omega
    subst k'
    exact ⟨h0, hq, hl, hh⟩
  · rintro ⟨h0, hq, hl, hh⟩
    exact ⟨k, ⟨h0, hq⟩, i, ⟨hl, hh⟩, rfl, rfl⟩

/-- An empty ordered minor has no occupied cells, rather than one artificial padded cell. -/
theorem weak_pivot_empty (hx : (closedRows G.Q).erase G.x = ∅)
    (hy : (closedCols G.Q).erase G.b = ∅) : G.weakPivot = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ h
  have h' := (G.mem_weakPivot i (j - i)).mp (by simpa only [add_sub_cancel] using h)
  rw [hx, hy] at h'
  simp [before] at h'
  omega

/-- Identify the weak pivot with the actual padded beta-cell board, up to the common
southwest gauge for its full rank. Empty rows are not removed in this identification. -/
theorem weak_pivot_eq_beta_cells {n : ℕ} {X Y : Fin (n + 1) → ℤ} (hx : StrictAnti X)
    (hy : StrictAnti Y) (hr : Finset.univ.image X = (closedRows G.Q).erase G.x)
    (hc : Finset.univ.image Y = (closedCols G.Q).erase G.b) :
    G.weakPivot = SkewGluing.translate (-(n : ℤ), -(n : ℤ)) (CornerGluing.betaCells X Y) := by
  classical
  let xr := (closedRows G.Q).erase G.x
  let yc := (closedCols G.Q).erase G.b
  have counts (f : Fin (n + 1) → ℤ) (hf : StrictAnti f) (k : ℤ) (a : Fin (n + 1)) :
      k < f a ↔ (a.val : ℤ) < (n : ℤ) + 1 - before (Finset.univ.image f) k := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
      (fun i => f i ≤ k)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
    rw [before, Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
    have e := SkewClassInflation.lt_card_filter_iff (fun i => k < f i)
      (fun i j hij hj => hj.trans_le (hf.antitone hij)) a
    constructor <;> intro ht
    · have := e.mp ht
      omega
    · apply e.mpr
      omega
  have hcardX : (xr.card : ℤ) = (n : ℤ) + 1 := by
    change (((closedRows G.Q).erase G.x).card : ℤ) = _
    rw [← hr, Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hcardY : (yc.card : ℤ) = (n : ℤ) + 1 := by
    change (((closedCols G.Q).erase G.b).card : ℤ) = _
    rw [← hc, Finset.card_image_of_injective _ hy.injective, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hband (k i : ℤ) (h1 : 1 - before yc k ≤ i) (h2 : i ≤ -before xr k) :
      0 ≤ k ∧ k < (span G.Q : ℤ) := by
    constructor
    · by_contra! hn
      have hX : before xr k = 0 := before_none (fun a ha => by
        have := (closedRows_bounds (Finset.mem_of_mem_erase ha)).1
        omega)
      have hY : before yc k = 0 := before_none (fun a ha => by
        have := (closedCols_bounds G.connectedQ (Finset.mem_of_mem_erase ha)).1
        omega)
      omega
    · by_contra! hn
      have hX : before xr k = xr.card := before_all (fun a ha =>
        (closedRows_bounds (Finset.mem_of_mem_erase ha)).2.trans hn)
      have hY : before yc k = yc.card := before_all (fun a ha =>
        (closedCols_bounds G.connectedQ (Finset.mem_of_mem_erase ha)).2.le.trans hn)
      omega
  ext z
  obtain ⟨i, j⟩ := z
  let k := j - i
  have hz : (i, j) = (i, i + k) := by congr 1; dsimp only [k]; ring
  rw [hz, G.mem_weakPivot, mem_translate, Prod.mk_sub_mk]
  simp only [CornerGluing.betaCells, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, sub_neg_eq_add]
  constructor
  · rintro ⟨_, _, hlo, hhi⟩
    change 1 - before yc k ≤ i at hlo
    change i ≤ -before xr k at hhi
    have hyc : before yc k ≤ (n : ℤ) + 1 := by
      exact (before_le_card yc k).trans_eq hcardY
    have hxr : 0 ≤ before xr k := by unfold before; positivity
    let a : Fin (n + 1) := ⟨(i + n).toNat, by omega⟩
    have ha : (a.val : ℤ) = i + n := by dsimp only [a]; omega
    have hY : Y a ≤ k := by
      apply le_of_not_gt
      rw [counts Y hy k a, hc]
      change ¬ (a.val : ℤ) < (n : ℤ) + 1 - before yc k
      omega
    have hX : k < X a := by
      rw [counts X hx k a, hr]
      change (a.val : ℤ) < (n : ℤ) + 1 - before xr k
      omega
    exact ⟨a, i + k + n, ⟨by omega, by omega⟩, ha, rfl⟩
  · rintro ⟨a, _, ⟨hlo, hhi⟩, ha, rfl⟩
    have hY : Y a ≤ k := by omega
    have hX : k < X a := by omega
    have h₁ := (counts Y hy k a).not.mp (not_lt.mpr hY)
    have h₂ := (counts X hx k a).mp hX
    rw [hc] at h₁
    rw [hr] at h₂
    change ¬ (a.val : ℤ) < (n : ℤ) + 1 - before yc k at h₁
    change (a.val : ℤ) < (n : ℤ) + 1 - before xr k at h₂
    have a₁ : 1 - before yc k ≤ i := by omega
    have a₂ : i ≤ -before xr k := by omega
    exact ⟨(hband k i a₁ a₂).1, (hband k i a₁ a₂).2, a₁, a₂⟩

private theorem content_neg_at (v : ℤ × ℤ) : content (-v) = -content v := by
  simp only [content, Prod.fst_neg, Prod.snd_neg]
  ring

/-- `ag91:coface`: the two genuine cofaces cover the unchanged southwest-normalized original.
Their overlap is the translated weak pivot, which need not be a connected diagram. -/
theorem translated_cover :
    SkewGluing.normalize F =
      SkewGluing.normalize G.L ∪ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R) ∧
    SkewGluing.normalize G.L ∩ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R) =
      SkewGluing.translate G.rightOffset G.weakPivot := by
  let p : ℤ := span G.P
  let q : ℤ := span G.Q
  let r : ℤ := (closedRows G.P).card
  have hr : ((closedCols G.P).card : ℤ) = r := by
    rw [← closed_flags_card G.connectedP]
  have hp : 1 ≤ p := span_pos G.connectedP
  have hq : 1 ≤ q := span_pos G.connectedQ
  have hsL : (span G.L : ℤ) = p + q := G.spanL
  have hsR : (span G.R : ℤ) = q + span G.T := G.spanR
  have hxr (k : ℤ) :
      before (closedRows F) k = before ((closedRows G.P).erase p) k +
        before (closedRows G.Q) (k - p) + before (closedRows G.T) (k - p - q) := by
    rw [G.rowsF, before_union G.far_row_disjoint, before_union G.left_row_disjoint,
      before_shift, before_shift]
    rw [show k - (p + q) = k - p - q by ring]
  have hxc (k : ℤ) :
      before (closedCols F) k = before (closedCols G.P) k +
        before (closedCols G.Q) (k - p) + before ((closedCols G.T).erase 0) (k - p - q) := by
    rw [G.colsF, before_union G.far_col_disjoint,
      before_union (G.left_col_disjoint _ (fun _ h => h)), before_shift, before_shift]
    rw [show k - (p + q) = k - p - q by ring]
  have hlr (k : ℤ) :
      before (closedRows G.L) k =
        before ((closedRows G.P).erase p) k + before (closedRows G.Q) (k - p) := by
    rw [G.rowsL, before_union G.left_row_disjoint, before_shift]
  have hlc (k : ℤ) :
      before (closedCols G.L) k = before (closedCols G.P) k +
        before (closedCols G.Q) (k - p) - (if G.b ≤ k - p then 1 else 0) := by
    rw [G.colsL, before_union (G.left_col_disjoint _ (Finset.erase_subset _ _)),
      before_shift, before_erase G.col_mem]
    ring
  have hrr (k : ℤ) :
      before (closedRows G.R) k = before (closedRows G.Q) k +
        before (closedRows G.T) (k - q) - (if G.x ≤ k then 1 else 0) := by
    rw [G.rowsR, before_union (G.right_row_disjoint _ (Finset.erase_subset _ _)),
      before_shift, before_erase G.row_mem]
    ring
  have hrc (k : ℤ) :
      before (closedCols G.R) k = before (closedCols G.Q) k +
        before ((closedCols G.T).erase 0) (k - q) := by
    rw [G.colsR, before_union G.right_col_disjoint, before_shift]
  have exclude_row (D : Diagram) {k : ℤ} (hk : k ≤ 0) : before (closedRows D) k = 0 :=
    before_none fun i hi => by have := (closedRows_bounds hi).1; omega
  have exclude_col {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ} (hk : k < 0) :
      before ((closedCols D).erase 0) k = 0 :=
    before_none fun i hi => by
      have := (closedCols_bounds hD (Finset.mem_of_mem_erase hi)).1
      omega
  have pRow {k : ℤ} (hk : p ≤ k) : before ((closedRows G.P).erase p) k = r - 1 := by
    rw [before_all (fun i hi => (closedRows_bounds (Finset.mem_of_mem_erase hi)).2.trans hk),
      erased_card_cast (row_top G.connectedP)]
  have pCol {k : ℤ} (hk : p ≤ k) : before (closedCols G.P) k = r := by
    rw [before_all (fun i hi => (closedCols_bounds G.connectedP hi).2.le.trans hk), hr]
  have hnormalized_span {D : Diagram} (hD : IsConnectedSkew D) (i k : ℤ)
      (hm : (i, i + k) ∈ SkewGluing.normalize D) : 0 ≤ k ∧ k < (span D : ℤ) := by
    have hs : minContent (SkewGluing.normalize D) = 0 := by
      rw [SkewGluing.normalize, minContent_translate hD.2.1, content_neg_at,
        content_sw hD.2.1, add_neg_cancel]
    have hspan := span_eq_of_isConnectedSkew (isConnectedSkew_normalize hD)
    rw [hs, show span (SkewGluing.normalize D) = span D from span_translate _] at hspan
    have hk := content_mem_contents hm
    rw [content_mk_add] at hk
    have h₁ := minContent_le hk
    have h₂ := le_maxContent hk
    omega
  have hsub (i k : ℤ) :
      ((i, i + k) : ℤ × ℤ) - G.rightOffset = (i + r, (i + r) + (k - p)) := by
    change (i - -r, i + k - (p - r)) = _
    congr 1 <;> ring
  have step (i k : ℤ) :
      ((i, i + k) ∈ SkewGluing.normalize F ↔ (i, i + k) ∈ SkewGluing.normalize G.L ∨
        (i, i + k) ∈ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) ∧
      (((i, i + k) ∈ SkewGluing.normalize G.L ∧
        (i, i + k) ∈ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) ↔
        (i, i + k) ∈ SkewGluing.translate G.rightOffset G.weakPivot) := by
    simp only [mem_translate, hsub]
    by_cases hi : k < p
    · have hn : (i + r, i + r + (k - p)) ∉ SkewGluing.normalize G.R := fun h =>
        (not_le.mpr (show k - p < 0 by omega)) (hnormalized_span G.connectedR _ _ h).1
      have hw : (i + r, i + r + (k - p)) ∉ G.weakPivot := fun h =>
        (not_le.mpr (show k - p < 0 by omega)) ((G.mem_weakPivot _ _).mp h).1
      have hbd := (closedCols_bounds G.connectedQ G.col_mem).1
      simp only [hn, hw, or_false, and_false, iff_self, and_true]
      rw [normalized_diagonal G.connectedF, normalized_diagonal G.connectedL,
        hxr, hxc, hlr, hlc, exclude_row G.T (by omega), exclude_col G.connectedT (by omega),
        ite_eq_right (show ¬ G.b ≤ k - p by omega)]
      omega
    · by_cases hj : k < p + q
      · have hl := normalized_diagonal G.connectedL i k
        have hright := normalized_diagonal G.connectedR (i + r) (k - p)
        have hQpos (k' : ℤ) (hk0 : 0 ≤ k') (hk1 : k' < q) :
            before (closedRows G.Q) k' < before (closedCols G.Q) k' := by
          have hc : k' ∈ contents (SkewGluing.normalize G.Q) := by
            have hn := isConnectedSkew_normalize G.connectedQ
            have hz : minContent (SkewGluing.normalize G.Q) = 0 := by
              rw [SkewGluing.normalize, minContent_translate G.connectedQ.2.1, content_neg_at,
                content_sw G.connectedQ.2.1, add_neg_cancel]
            have hs := span_eq_of_isConnectedSkew hn
            rw [hz, show span (SkewGluing.normalize G.Q) = span G.Q from span_translate _] at hs
            exact ((isConnectedSkew_iff_diagonal.mp hn).mem_contents_iff).mpr
              ⟨by omega, by omega⟩
          have hh := (normalized_diagonal G.connectedQ _ _).mp (diagLo_mem hc)
          omega
        have hpos := hQpos (k - p) (by omega) (by omega)
        have hb := G.short_pos
        rw [normalized_diagonal G.connectedF, hl, hright, G.mem_weakPivot,
          hxr, hxc, hlr, hlc, hrr, hrc, pRow (by omega), pCol (by omega),
          exclude_row G.T (by omega), exclude_col G.connectedT (by omega),
          before_erase G.row_mem, before_erase G.col_mem]
        split_ifs <;> omega
      · have hn : (i, i + k) ∉ SkewGluing.normalize G.L := fun h =>
          (not_lt.mpr (show (span G.L : ℤ) ≤ k by omega)) (hnormalized_span G.connectedL _ _ h).2
        have hw : (i + r, i + r + (k - p)) ∉ G.weakPivot := fun h =>
          (not_lt.mpr (show q ≤ k - p by omega)) ((G.mem_weakPivot _ _).mp h).2.1
        have hx := (closedRows_bounds G.row_mem).2
        simp only [hn, hw, false_or, false_and, iff_self, and_true]
        rw [normalized_diagonal G.connectedF, normalized_diagonal G.connectedR,
          hxr, hxc, hrr, hrc, pRow (by omega), pCol (by omega),
          ite_eq_left (show G.x ≤ k - p by omega)]
        omega
  constructor
  · ext z
    obtain ⟨i, j⟩ := z
    rw [show (i, j) = (i, i + (j - i)) by congr 1; ring, Finset.mem_union]
    exact (step i (j - i)).1
  · ext z
    obtain ⟨i, j⟩ := z
    rw [show (i, j) = (i, i + (j - i)) by congr 1; ring, Finset.mem_inter]
    exact (step i (j - i)).2

/-- The same cover in the coordinates of the named parent and its two original cofaces. -/
theorem cover_in_parent_coordinates :
    let a := sw F - sw G.L
    let b := sw F + G.rightOffset - sw G.R
    F = SkewGluing.translate a G.L ∪ SkewGluing.translate b G.R ∧
      SkewGluing.translate a G.L ∩ SkewGluing.translate b G.R =
        SkewGluing.translate (sw F + G.rightOffset) G.weakPivot := by
  intro a b
  obtain ⟨hU, hI⟩ := G.translated_cover
  have hF : SkewGluing.translate (sw F) (SkewGluing.normalize F) = F := by
    rw [SkewGluing.normalize, SkewGluing.translate_translate, add_neg_cancel, translate_zero]
  have hL : SkewGluing.translate (sw F) (SkewGluing.normalize G.L) =
      SkewGluing.translate a G.L := by
    simp only [SkewGluing.normalize, SkewGluing.translate_translate, sub_eq_add_neg, a]
  have hR : SkewGluing.translate (sw F)
      (SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) =
        SkewGluing.translate b G.R := by
    rw [SkewGluing.normalize, SkewGluing.translate_translate, SkewGluing.translate_translate]
    congr 1
  constructor
  · have h := congrArg (SkewGluing.translate (sw F)) hU
    rw [hF] at h
    have hu : SkewGluing.translate (sw F)
        (SkewGluing.normalize G.L ∪ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) =
      SkewGluing.translate (sw F) (SkewGluing.normalize G.L) ∪
        SkewGluing.translate (sw F) (SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) := by
      ext z
      simp only [mem_translate, Finset.mem_union]
    rwa [hu, hL, hR] at h
  · have h := congrArg (SkewGluing.translate (sw F)) hI
    have hi : SkewGluing.translate (sw F)
        (SkewGluing.normalize G.L ∩ SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) =
      SkewGluing.translate (sw F) (SkewGluing.normalize G.L) ∩
        SkewGluing.translate (sw F) (SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R)) := by
      ext z
      simp only [mem_translate, Finset.mem_inter]
    rwa [hi, hL, hR, SkewGluing.translate_translate] at h

/-- The genuine weak overlap loses exactly `x - b` occupied cells, including the empty
pivot case. This is an area identity, not a connectedness assertion. -/
theorem weak_pivot_area : (G.weakPivot.card : ℤ) = G.Q.card - G.cost := by
  obtain ⟨hu, hi⟩ := G.translated_cover
  have h := Finset.card_union_add_card_inter (SkewGluing.normalize G.L)
    (SkewGluing.translate G.rightOffset (SkewGluing.normalize G.R))
  rw [← hu, hi] at h
  simp only [SkewGluing.normalize, SkewGluing.translate,
    Finset.card_image_of_injective _ (add_left_injective _)] at h
  obtain ⟨hF, _, hL, hR⟩ := G.area_ledger
  unfold cost
  omega

end SingletonGeometry

/-- `ag91:reinsertion`: a nonempty aligned atlas of actual restorations of one child,
all in the same closed span. The cover concerns both complete physical lists. In particular
it cannot be supplied by comparing the Schur functions of unrelated restorations. -/
structure CoherentRestoredCover (F C : Diagram) (ω : MarkedInner) (m : ℕ) where
  charts : Finset Diagram
  nonempty : charts.Nonempty
  connectedF : IsConnectedSkew F
  connectedC : IsConnectedSkew C
  parent_span : (span F : ℤ) = m * ω.period + ω.widthZ
  child_rows : closedRows C ⊆ closedRows F
  child_cols : closedCols C ⊆ closedCols F
  retained_rows : ∀ D ∈ charts, closedRows C ⊆ closedRows D
  retained_cols : ∀ D ∈ charts, closedCols C ⊆ closedCols D
  tile : ∀ D ∈ charts, ∃ A : Diagram, IsConnectedSkew A ∧ span A = m ∧
    (⟨A, ω⟩ : Chart).IsChartOf D
  row_cover : closedRows F = charts.biUnion closedRows
  col_cover : closedCols F = charts.biUnion closedCols

/-- Compile the actual original from a coherent full-span atlas, not from a final chart
assumed on the original. Both factor areas are strictly below the original's. -/
theorem CoherentRestoredCover.proper_chart {F C : Diagram} {ω : MarkedInner} {m : ℕ}
    (G : CoherentRestoredCover F C ω m) (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) (hm : 2 ≤ m) :
    ∃ χ : Chart, χ.ω = ω ∧ χ.IsProperLegal ∧ χ.IsChartOf F ∧
      χ.D.card < F.card ∧ χ.ω.E.card < F.card := by
  have read_chart (D : Diagram) (hD : D ∈ G.charts) (k : ℤ) (hk : 0 ≤ k)
      (hF : k ≤ (span F : ℤ)) :
      (k ∈ closedRows D ↔ Xw D k = 1) ∧
      (k ∈ closedCols D ↔ Yw D k = 1) ∧
      (k % ω.period ∉ holesB ω.case s t → Xw D k = Xw ω.E (natPos ω.period m k)) ∧
      (k % ω.period ∉ holesA ω.case s t → Yw D k = Yw ω.E (natPos ω.period m k)) := by
    obtain ⟨A, hA, hsp, hchart⟩ := G.tile D hD
    have hs := span_of_chart hω hA hchart
    rw [hsp, ← G.parent_span] at hs
    have hkD : k ≤ (span D : ℤ) := by omega
    obtain ⟨hx, hy⟩ := native_of_chart hω hf hph hA hchart hk hkD
    rw [hsp] at hx hy
    refine ⟨?_, ?_, hx, hy⟩
    · simp only [closedRows, Finset.mem_filter, Finset.mem_Icc, hk, hkD, true_and]
    · simp only [closedCols, Finset.mem_filter, Finset.mem_Icc, hk, hkD, true_and]
  have hwords (w : Diagram → ℤ → ℤ) (flags : Diagram → Finset ℤ) (S : Finset ℤ)
      (hcover : flags F = G.charts.biUnion flags)
      (hbit : ∀ D : Diagram, IsConnectedSkew D → ∀ k, 0 ≤ k → k ≤ (span D : ℤ) →
        w D k = 0 ∨ w D k = 1)
      (hmem : ∀ k, 0 ≤ k → k ≤ (span F : ℤ) → (k ∈ flags F ↔ w F k = 1))
      (hread : ∀ D ∈ G.charts, ∀ k, 0 ≤ k → k ≤ (span F : ℤ) → k % ω.period ∉ S →
        (k ∈ flags D ↔ w D k = 1) ∧ w D k = w ω.E (natPos ω.period m k)) :
      ∀ k, 0 ≤ k → k ≤ (span F : ℤ) → k % ω.period ∉ S →
        w F k = w ω.E (natPos ω.period m k) := by
    intro k hk hkF hS
    obtain ⟨D₀, hD₀⟩ := G.nonempty
    obtain ⟨A, hA, hsp, hchart⟩ := G.tile D₀ hD₀
    have hs := span_of_chart hω hA hchart
    rw [hsp, ← G.parent_span] at hs
    have hD : IsConnectedSkew D₀ := by
      obtain ⟨v, rfl⟩ := hchart
      exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hA)
    have hread₀ := hread D₀ hD₀ k hk hkF hS
    apply word_eq_of_one_iff (hbit F G.connectedF k hk hkF)
    · rw [← hread₀.2]
      exact hbit D₀ hD k hk (by omega)
    · rw [← hmem k hk hkF, hcover, Finset.mem_biUnion]
      constructor
      · rintro ⟨D, hD, hflag⟩
        have h := hread D hD k hk hkF hS
        exact h.2.symm.trans (h.1.mp hflag)
      · intro h
        exact ⟨D₀, hD₀, hread₀.1.mpr (hread₀.2.trans h)⟩
  have hX := hwords Xw closedRows (holesB ω.case s t) G.row_cover
    (fun _ hD _ hk hk' => Xw_bit hD hk hk')
    (fun k hk hk' => by simp only [closedRows, Finset.mem_filter, Finset.mem_Icc, hk, hk', true_and])
    (fun D hD k hk hk' hS =>
      let h := read_chart D hD k hk hk'
      ⟨h.1, h.2.2.1 hS⟩)
  have hY := hwords Yw closedCols (holesA ω.case s t) G.col_cover
    (fun _ hD _ hk hk' => Yw_bit hD hk hk')
    (fun k hk hk' => by simp only [closedCols, Finset.mem_filter, Finset.mem_Icc, hk, hk', true_and])
    (fun D hD k hk hk' hS =>
      let h := read_chart D hD k hk hk'
      ⟨h.2.1, h.2.2.2 hS⟩)
  obtain ⟨χ, hχ, _, hp, hc, ha, hb⟩ := proper_chart_of_native_words hω hf hph
    G.connectedF hm G.parent_span (fun k hk hk' => ⟨hX k hk hk', hY k hk hk'⟩)
  exact ⟨χ, hχ, hp, hc, ha, hb⟩

/-- The aligned coface chart is a pointed restoration of the named original. -/
theorem SingletonGeometry.rooted_of_aligned_cofaces {F : Diagram} (G : SingletonGeometry F)
    {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hL : (⟨A, ω⟩ : Chart).IsChartOf G.L) (hR : (⟨B, ω⟩ : Chart).IsChartOf G.R)
    (hp : ω.period ∣ (span G.P : ℤ)) (ht : ω.period ∣ (span G.T : ℤ))
    (hx : G.x % ω.period ∈ holesB ω.case s t) (hb : G.b % ω.period ∈ holesA ω.case s t) :
    HasProperChart F := by
  obtain ⟨χ, _, hproper, hparent, _, _⟩ :=
    G.proper_chart_of_aligned_cofaces hω hf hph hA hB hL hR hp ht hx hb
  exact ⟨χ, hproper, hparent⟩

/-- The coherent restoration atlas also provides a rooted-member witness for the original
connected Schur class. The witnessed member is the original itself. -/
theorem CoherentRestoredCover.root_witness {F C : Diagram} {ω : MarkedInner} {m : ℕ}
    (G : CoherentRestoredCover F C ω m) (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) (hm : 2 ≤ m) :
    ∃ H : Diagram, IsConnectedSkew H ∧ cellSchur H = cellSchur F ∧ HasProperChart H := by
  obtain ⟨χ, _, hproper, hparent, _, _⟩ := G.proper_chart hω hf hph hm
  exact ⟨F, G.connectedF, rfl, χ, hproper, hparent⟩

/-- Copy a private flag list once in each full period; there is no copy in the final cap. -/
def periodicPrivateFlags (f : ℤ) (m : ℕ) (S : Finset ℤ) : Finset ℤ :=
  (Finset.range m).biUnion (fun j => shiftFlags ((j : ℤ) * f) S)

private theorem mem_periodic_private_flags {f k : ℤ} {m : ℕ} {S : Finset ℤ}
    (hf : 0 < f) (hm : 1 ≤ m) (hk : 0 ≤ k) (hS : ∀ r ∈ S, 1 ≤ r ∧ r < f) :
    k ∈ periodicPrivateFlags f m S ↔ natPos f m k ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp h
    have hj' : (j : ℤ) < m := by exact_mod_cast Finset.mem_range.mp hj
    have ht : 0 ≤ (j : ℤ) * f := mul_nonneg (by positivity) hf.le
    have hmem := mem_shiftFlags.mp h
    obtain ⟨hlo, hhi⟩ := hS _ hmem
    have hd : (k - 1) / f = j := ediv_eq_of_bounds hf (by omega) (by
      rw [add_mul, one_mul]
      omega)
    rw [natPos, ite_eq_right (show ¬ k ≤ 0 by omega), hd, min_eq_left (by omega), mul_comm]
    exact hmem
  · intro h
    have hk' : 0 < k := by
      by_contra! hn
      rw [natPos, ite_eq_left hn] at h
      have := (hS _ h).1
      omega
    let z := min ((k - 1) / f) ((m : ℤ) - 1)
    have hz₀ : 0 ≤ z := le_min (Int.ediv_nonneg (by omega) hf.le) (by omega)
    have hz₁ : z ≤ (m : ℤ) - 1 := min_le_right _ _
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz₀
    have hmem : k - f * z ∈ S := by simpa only [natPos, ite_eq_right (not_le.mpr hk'), z] using h
    apply Finset.mem_biUnion.mpr
    refine ⟨z.toNat, Finset.mem_range.mpr (by omega), mem_shiftFlags.mpr ?_⟩
    rwa [hcast, mul_comm]

private theorem natPos_closed_bounds {f a k : ℤ} {m : ℕ} (hf : 0 < f)
    (ha : 0 ≤ a) (_hm : 1 ≤ m) (_hk : 0 ≤ k) (hk' : k ≤ (m : ℤ) * f + a) :
    0 ≤ natPos f m k ∧ natPos f m k ≤ f + a := by
  by_cases hz : k ≤ 0
  · simp only [natPos, ite_eq_left hz]
    omega
  let q := (k - 1) / f
  have hhi : k - 1 < (q + 1) * f :=
    (Int.ediv_lt_iff_lt_mul hf).mp (by dsimp only [q]; omega)
  have hlo : q * f ≤ k - 1 := (Int.le_ediv_iff_mul_le hf).mp le_rfl
  simp only [natPos, ite_eq_right hz]
  change 0 ≤ k - f * min q ((m : ℤ) - 1) ∧
    k - f * min q ((m : ℤ) - 1) ≤ f + a
  rcases le_total q ((m : ℤ) - 1) with h | h
  · rw [min_eq_left h, mul_comm f q]
    rw [add_mul, one_mul] at hhi
    omega
  · rw [min_eq_right h, mul_comm f, sub_mul, one_mul]
    have e := mul_le_mul_of_nonneg_right h hf.le
    rw [sub_mul, one_mul] at e
    omega

/-- The physical data for a complete buffered insertion. The resulting full legal mark is
supplied, including its translated upper band and integer-hat checks. The two actual parent
lists retain every variable insertion, separately from the periodic private flags. -/
structure BufferedPrivateInsertion (F C : Diagram) (ω ν : MarkedInner) (m : ℕ) (s t : ℤ) where
  pairs : Finset (ℤ × ℤ)
  variableRows : Finset ℤ
  variableCols : Finset ℤ
  connectedF : IsConnectedSkew F
  legalOld : ω.IsLegal
  legalNew : ν.IsLegal
  phasesOld : ω.HasPhases s t
  phasesNew : ν.HasPhases s t
  sameCase : ν.case = ω.case
  samePeriod : ν.period = ω.period
  sameWidth : ν.widthZ = ω.widthZ
  displacement : ν.v = ω.v - ((pairs.card : ℤ), (pairs.card : ℤ))
  lowerMark : ν.W = ω.W
  privatePairs : ∀ e ∈ pairs, ω.widthZ + 1 ≤ e.2 ∧ e.2 < e.1 ∧ e.1 < ω.period
  distinctRows : Set.InjOn Prod.fst (pairs : Set (ℤ × ℤ))
  distinctCols : Set.InjOn Prod.snd (pairs : Set (ℤ × ℤ))
  innerRows : closedRows ν.E = closedRows ω.E ∪ pairs.image Prod.fst
  innerCols : closedCols ν.E = closedCols ω.E ∪ pairs.image Prod.snd
  variableRowTypes : ∀ k ∈ variableRows, k % ω.period ∈ holesB ω.case s t
  variableColTypes : ∀ k ∈ variableCols, k % ω.period ∈ holesA ω.case s t
  parentSpan : (span F : ℤ) = (m : ℤ) * ω.period + ω.widthZ
  parentRows : closedRows F = (closedRows C ∪
    periodicPrivateFlags ω.period m (pairs.image Prod.fst)) ∪ variableRows
  parentCols : closedCols F = (closedCols C ∪
    periodicPrivateFlags ω.period m (pairs.image Prod.snd)) ∪ variableCols

/-- The origin of every genuine copy changes by its content times the common diagonal
displacement, in each of the four attachment cases. -/
theorem BufferedPrivateInsertion.copy_origin {F C : Diagram} {ω ν : MarkedInner}
    {m : ℕ} {s t : ℤ} (G : BufferedPrivateInsertion F C ω ν m s t)
    (A : Diagram) (d : ℤ × ℤ) :
    ν.origin A d = ω.origin A d - content d • ((G.pairs.card : ℤ), (G.pairs.card : ℤ)) := by
  unfold MarkedInner.origin
  rw [G.sameCase, G.displacement]
  cases ω.case <;> simp only [smul_sub] <;> abel

/-- The supplemental copy keeps its actual attachment correction. Its upper band has already
shifted by one extra diagonal displacement, so its total motion uses `content d + 1`. -/
theorem BufferedPrivateInsertion.supplemental_copy {F C : Diagram} {ω ν : MarkedInner}
    {m : ℕ} {s t : ℤ} (G : BufferedPrivateInsertion F C ω ν m s t)
    (A : Diagram) (d : ℤ × ℤ) :
    SkewGluing.translate (ν.origin A d + ν.supplementalShift) ν.upper =
      SkewGluing.translate (-((content d + 1) • ((G.pairs.card : ℤ), (G.pairs.card : ℤ))))
        (SkewGluing.translate (ω.origin A d + ω.supplementalShift) ω.upper) := by
  have hs : ν.supplementalShift = ω.supplementalShift := by
    unfold MarkedInner.supplementalShift
    rw [G.sameCase]
  rw [G.copy_origin A d, hs, MarkedInner.upper, MarkedInner.upper, G.lowerMark, G.displacement]
  simp only [SkewGluing.translate_translate, add_smul, one_smul]
  congr 1
  abel

/-- `ag91:reinsertion`: expand the actual private flags of a charted child periodically,
then insert the two typed variable lists. Compile the complete original with the supplied,
buffered, inflated mark. This does not infer legality of that mark from height data. -/
theorem BufferedPrivateInsertion.proper_chart {F C : Diagram} {ω ν : MarkedInner}
    {m : ℕ} {s t : ℤ} (G : BufferedPrivateInsertion F C ω ν m s t)
    (hf : 2 ≤ ω.period) (hm : 2 ≤ m) {A : Diagram} (hA : IsConnectedSkew A)
    (hspan : span A = m) (hC : (⟨A, ω⟩ : Chart).IsChartOf C) :
    ∃ χ : Chart, χ.ω = ν ∧ χ.IsProperLegal ∧ χ.IsChartOf F ∧
      χ.D.card < F.card ∧ χ.ω.E.card < F.card := by
  have hCs := span_of_chart G.legalOld hA hC
  rw [hspan, ← G.parentSpan] at hCs
  have h0 := G.legalOld.2.2.1.1
  change 0 ≤ ω.widthZ at h0
  have hE := G.legalOld.1.span_eq
  have hE' := G.legalNew.1.span_eq
  change (span ω.E : ℤ) = ω.period + ω.widthZ at hE
  change (span ν.E : ℤ) = ν.period + ν.widthZ at hE'
  rw [G.samePeriod, G.sameWidth] at hE'
  have hperiod : ∀ k, 0 ≤ k → k ≤ (span F : ℤ) →
      0 ≤ natPos ω.period m k ∧ natPos ω.period m k ≤ (span ν.E : ℤ) := by
    intro k hk hk'
    have hbound : k ≤ (m : ℤ) * ω.period + ω.widthZ := by rwa [← G.parentSpan]
    obtain ⟨hl, hh⟩ := natPos_closed_bounds (show 0 < ω.period by omega) h0
      (show 1 ≤ m by omega) hk hbound
    exact ⟨hl, by rwa [hE']⟩
  have hr : ∀ k ∈ G.pairs.image Prod.fst, 1 ≤ k ∧ k < ω.period := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    have h := G.privatePairs e he
    omega
  have hc : ∀ k ∈ G.pairs.image Prod.snd, 1 ≤ k ∧ k < ω.period := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    have h := G.privatePairs e he
    omega
  have hword : ∀ k : ℤ, 0 ≤ k → k ≤ (span F : ℤ) →
      (k % ν.period ∉ holesB ν.case s t → Xw F k = Xw ν.E (natPos ν.period m k)) ∧
      (k % ν.period ∉ holesA ν.case s t → Yw F k = Yw ν.E (natPos ν.period m k)) := by
    intro k hk hkF
    let j := natPos ω.period m k
    obtain ⟨hj, hjN⟩ := hperiod k hk hkF
    change 0 ≤ j at hj
    change j ≤ (span ν.E : ℤ) at hjN
    have hjO : j ≤ (span ω.E : ℤ) := by
      change j ≤ _ at hjN
      omega
    have hkC : k ≤ (span C : ℤ) := by omega
    have read := native_of_chart G.legalOld hf G.phasesOld hA hC hk hkC
    rw [hspan] at read
    rw [G.samePeriod, G.sameCase]
    constructor
    · intro hport
      have hbit : k ∈ closedRows C ↔ j ∈ closedRows ω.E := by
        simp only [closedRows, Finset.mem_filter, Finset.mem_Icc, hk, hkC, hj, hjO, true_and]
        rw [read.1 hport]
      have hv : k ∉ G.variableRows := fun h => hport (G.variableRowTypes k h)
      apply row_word_eq G.connectedF G.legalNew.1.1 hk hkF hj hjN
      simp only [G.parentRows, G.innerRows, Finset.mem_union, hbit, hv, or_false,
        mem_periodic_private_flags (show 0 < ω.period by omega) (show 1 ≤ m by omega) hk hr]
      rfl
    · intro hport
      have hbit : k ∈ closedCols C ↔ j ∈ closedCols ω.E := by
        simp only [closedCols, Finset.mem_filter, Finset.mem_Icc, hk, hkC, hj, hjO, true_and]
        rw [read.2 hport]
      have hv : k ∉ G.variableCols := fun h => hport (G.variableColTypes k h)
      apply col_word_eq G.connectedF G.legalNew.1.1 hk hkF hj hjN
      simp only [G.parentCols, G.innerCols, Finset.mem_union, hbit, hv, or_false,
        mem_periodic_private_flags (show 0 < ω.period by omega) (show 1 ≤ m by omega) hk hc]
      rfl
  obtain ⟨χ, hχ, _, hp, hh, ha, he⟩ := proper_chart_of_native_words G.legalNew
    (by rwa [G.samePeriod]) G.phasesNew G.connectedF hm
    (by rw [G.samePeriod, G.sameWidth]; exact G.parentSpan) hword
  exact ⟨χ, hχ, hp, hh, ha, he⟩

private theorem sum_periodic_private_flags {f : ℤ} {m : ℕ} {S : Finset ℤ}
    (hf : 0 < f) (hS : ∀ r ∈ S, 1 ≤ r ∧ r < f) :
    (∑ k ∈ periodicPrivateFlags f m S, k) =
      ∑ j ∈ Finset.range m, ((∑ k ∈ S, k) + (S.card : ℤ) * ((j : ℤ) * f)) := by
  have hp : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun j => shiftFlags ((j : ℤ) * f) S) := by
    intro j _ l _ hne
    apply Finset.disjoint_left.mpr
    intro k hk hl
    obtain ⟨hk0, hk1⟩ := hS _ (mem_shiftFlags.mp hk)
    obtain ⟨hl0, hl1⟩ := hS _ (mem_shiftFlags.mp hl)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' := mul_le_mul_of_nonneg_right (show (j : ℤ) + 1 ≤ l by omega) hf.le
      rw [add_mul, one_mul] at h'
      omega
    · have h' := mul_le_mul_of_nonneg_right (show (l : ℤ) + 1 ≤ j by omega) hf.le
      rw [add_mul, one_mul] at h'
      omega
  rw [periodicPrivateFlags, Finset.sum_biUnion hp]
  simp only [shiftFlags_sum]

/-- `ag91:reinsertion`: charge a private pair once in the new inner and once in each
full period of the original, then retain the actual contribution of the variable slots.
The six disjointness premises say that the displayed insertions are new physical flags. -/
theorem BufferedPrivateInsertion.area_ledger {F C : Diagram} {ω ν : MarkedInner}
    {m : ℕ} {s t : ℤ} (G : BufferedPrivateInsertion F C ω ν m s t)
    (hC : IsConnectedSkew C) (hf : 0 < ω.period)
    (hr : Disjoint (closedRows ω.E) (G.pairs.image Prod.fst))
    (hc : Disjoint (closedCols ω.E) (G.pairs.image Prod.snd))
    (hpr : Disjoint (closedRows C) (periodicPrivateFlags ω.period m (G.pairs.image Prod.fst)))
    (hpc : Disjoint (closedCols C) (periodicPrivateFlags ω.period m (G.pairs.image Prod.snd)))
    (hvr : Disjoint (closedRows C ∪ periodicPrivateFlags ω.period m (G.pairs.image Prod.fst))
      G.variableRows)
    (hvc : Disjoint (closedCols C ∪ periodicPrivateFlags ω.period m (G.pairs.image Prod.snd))
      G.variableCols) :
    let Δ : ℤ := ∑ e ∈ G.pairs, (e.1 - e.2)
    let b₀ : ℤ := (∑ k ∈ G.variableRows, k) - ∑ k ∈ G.variableCols, k
    (ν.E.card : ℤ) - ω.E.card = Δ ∧
      (F.card : ℤ) - C.card = (m : ℤ) * Δ + b₀ ∧
      (F.card : ℤ) - ν.E.card = ((C.card : ℤ) - ω.E.card) + ((m : ℤ) - 1) * Δ + b₀ := by
  intro Δ b₀
  let U := G.pairs.image Prod.fst
  let V := G.pairs.image Prod.snd
  have h₀ : 0 ≤ ω.widthZ := G.legalOld.2.2.1.1
  have hU : ∀ r ∈ U, 1 ≤ r ∧ r < ω.period := by
    intro r hr'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr'
    have h := G.privatePairs e he
    omega
  have hV : ∀ r ∈ V, 1 ≤ r ∧ r < ω.period := by
    intro r hr'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr'
    have h := G.privatePairs e he
    omega
  have hUC : U.card = G.pairs.card := Finset.card_image_of_injOn G.distinctRows
  have hVC : V.card = G.pairs.card := Finset.card_image_of_injOn G.distinctCols
  have hd : (∑ k ∈ U, k) - (∑ k ∈ V, k) = Δ := by
    dsimp only [U, V, Δ]
    rw [Finset.sum_image (fun a ha b hb e => G.distinctRows ha hb e),
      Finset.sum_image (fun a ha b hb e => G.distinctCols ha hb e), Finset.sum_sub_distrib]
  have hp : (∑ k ∈ periodicPrivateFlags ω.period m U, k) -
      (∑ k ∈ periodicPrivateFlags ω.period m V, k) = (m : ℤ) * Δ := by
    rw [sum_periodic_private_flags hf hU, sum_periodic_private_flags hf hV,
      ← Finset.sum_sub_distrib, hUC, hVC]
    calc
      _ = ∑ j ∈ Finset.range m, Δ := by
        apply Finset.sum_congr rfl
        intro j _
        linarith only [hd]
      _ = _ := by simp
  have hE := card_eq_sum_closed_flags G.legalOld.1.1
  have hE' := card_eq_sum_closed_flags G.legalNew.1.1
  have hF := card_eq_sum_closed_flags G.connectedF
  have hChild := card_eq_sum_closed_flags hC
  rw [G.innerRows, G.innerCols, Finset.sum_union hr, Finset.sum_union hc] at hE'
  rw [G.parentRows, G.parentCols, Finset.sum_union hvr, Finset.sum_union hvc,
    Finset.sum_union hpr, Finset.sum_union hpc] at hF
  change (ν.E.card : ℤ) = ((∑ k ∈ closedRows ω.E, k) + ∑ k ∈ U, k) -
      ((∑ k ∈ closedCols ω.E, k) + ∑ k ∈ V, k) at hE'
  have hInner : (ν.E.card : ℤ) - ω.E.card = Δ := by linarith only [hE, hE', hd]
  have hParent : (F.card : ℤ) - C.card = (m : ℤ) * Δ + b₀ := by
    dsimp only [b₀, U, V] at *
    linarith only [hF, hChild, hp]
  exact ⟨hInner, hParent, by nlinarith only [hInner, hParent]⟩

end SkewAreaInduction
