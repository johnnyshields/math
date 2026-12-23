-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/CoprimeCutsLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/CoprimeCutsLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/CoprimeCutsLine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ZeroRemainderGrid
import SkewRibbonPeriod.Empty.RowCount
import SkewRibbonPeriod.Aligned.RibbonImage.Cuts
import SkewRibbonPeriod.Reduction.CoprimeCuts
import SkewRibbonPeriod.Reduction.FreshDescent.LineShape

/-!
# A cut set with a free seam word and a coprime periodic mate is empty or full

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "On the wide row side its indicator word has period
`a` ... On the coincident side the indicator native has `b` cells and empty overlap ... The
indicator class has strict area `L < n`, and its two actual periods `a, b` are coprime.  Full
smaller-area transport and the line alternative make both indicator natives lines in the same
orientation ... Choose any class that occurs.  Its indicator has a cut, so it is the whole column."

The indicator ribbons are realized from their cut sets (`cutRibbon L C`, the ribbon of `L` cells
whose bit word is the indicator of `C`): it is a ribbon with `ribbonCuts = C ∩ (0, L)`
(`ribbonCuts_cutRibbon`) and `|C ∩ (0, L)| + 1` rows (`numRows_cutRibbon`), so its function is the
signed canonical polynomial (`cellSchur_cutRibbon`).  The cut count is read off the canonical
polynomial at `h_j = 3` (`eval_ribQ`, `3 (-2)^{|C|}`), so equal canonical polynomials give
Schur-equal ribbons (`cellSchur_cutRibbon_eq`).

`coprime_cuts_whole`: let `L = m A = j B + k`, `1 ≤ k < B`, `A, B ≥ 2` coprime, `C` periodic of
period `A` away from the multiples of `A` (the seams, where it is free), `C'` periodic of period
`B`, and `ribQ C L = ribQ C' L`.  Then `C ∩ (0, L)` is empty or everything.  The ribbon of `C`
carries an empty chart of period `A` (`ribbon_chart_empty`); the ribbon of `C'`, or its
antitranspose when `B ∈ C'`, carries an ordinary chart of period `B` (`ribbon_chart_ord`) or a mixed
one (`ribbon_chart_mix`).  The ribbon classification puts the two inners on one axis
(`coprime_charts_axis`): a mixed chart cannot have a line inner (`not_mixed_of_line`), and an
ordinary one makes the ribbon of `C'` a row or a column, hence so is the ribbon of `C`.

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewJacobiNegative Finset MvPolynomial

/-! ### The ribbon of a cut set -/

/-- The indicator word of a cut set. -/
def cutWord (C : Finset ℕ) : ℕ → ℤ := fun k => if k ∈ C then 1 else 0

theorem isBitData_cutWord (C : Finset ℕ) {L : ℕ} (hL : 0 < L) :
    IsBitData L (cutWord C) (cutWord C) :=
  ⟨hL, fun k _ _ => by unfold cutWord; split_ifs <;> simp,
    fun k _ => by rw [heightWord_self]; norm_num, heightWord_self _ _⟩

/-- The ribbon of `L` cells whose bit word is the indicator of `C`. -/
def cutRibbon (L : ℕ) (C : Finset ℕ) : Diagram := fromBits L (cutWord C) (cutWord C)

variable {L : ℕ} {C : Finset ℕ}

theorem cutRibbon_conn (hL : 0 < L) : IsConnectedSkew (cutRibbon L C) :=
  isConnectedSkew_fromBits (isBitData_cutWord C hL)

theorem span_cutRibbon (hL : 0 < L) : span (cutRibbon L C) = L :=
  span_fromBits (isBitData_cutWord C hL)

theorem card_cutRibbon (hL : 0 < L) : (cutRibbon L C).card = L := by
  have h := FoldSupplied.card_fromBits (isBitData_cutWord C hL)
  simp only [heightWord_self, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem interior_cutRibbon (hL : 0 < L) : interior (cutRibbon L C) = ∅ := by
  rw [interior_eq_empty_iff_card_eq_span (cutRibbon_conn hL).1, card_cutRibbon hL,
    span_cutRibbon hL]

theorem wordA_cutRibbon (hL : 0 < L) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < L) :
    wordA (cutRibbon L C) k = cutWord C k := by
  unfold wordA cutRibbon
  exact bitA_fromBits (isBitData_cutWord C hL) hk1 hk

/-- The cells of the ribbon of a cut set. -/
theorem mem_cutRibbon {i j : ℤ} :
    (i, j) ∈ cutRibbon L C ↔ ∃ k : ℕ, k < L ∧ j = i + k ∧ i = bitsLo (cutWord C) k := by
  unfold cutRibbon
  rw [mem_fromBits]
  refine exists_congr fun k => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [heightWord_self]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro rfl; omega

/-- **The cuts of the ribbon of a cut set.** -/
theorem ribbonCuts_cutRibbon (hL : 0 < L) :
    ribbonCuts (cutRibbon L C) = (Ioo 0 L).filter (· ∈ C) := by
  have hb := isBitData_cutWord C hL
  have hmin : minContent (cutRibbon L C) = 0 := minContent_fromBits hb
  ext k
  rw [mem_ribbonCuts, card_cutRibbon hL, mem_filter, mem_Ioo, hmin, zero_add]
  constructor
  · rintro ⟨hkb, hno⟩
    refine ⟨hkb, ?_⟩
    by_contra hk
    apply hno
    -- the cell on content `k - 1` and its eastern neighbor on content `k`
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨(bitsLo (cutWord C) m, bitsLo (cutWord C) m + m), ?_, by simp [content], ?_⟩
    · exact mem_cutRibbon.mpr ⟨m, by omega, rfl, rfl⟩
    · refine mem_cutRibbon.mpr ⟨m + 1, hkb.2, ?_, ?_⟩
      · simp; ring
      · rw [bitsLo_succ]; simp [cutWord, hk]
  · rintro ⟨hkb, hk⟩
    refine ⟨hkb, ?_⟩
    rintro ⟨x, hx, hc, hx'⟩
    obtain ⟨i, j⟩ := x
    obtain ⟨a, ha, rfl, rfl⟩ := mem_cutRibbon.mp hx
    simp only [content] at hc
    obtain ⟨b, hb', hbj, hbi⟩ := mem_cutRibbon.mp (show (bitsLo (cutWord C) a,
      bitsLo (cutWord C) a + a + 1) ∈ cutRibbon L C by simpa using hx')
    have hba : b = a + 1 := by omega
    subst hba
    rw [bitsLo_succ] at hbi
    have hk' : a + 1 = k := by omega
    subst hk'
    simp [cutWord, hk] at hbi
    omega

/-- **The rows of the ribbon of a cut set**: one more than its cuts. -/
theorem numRows_cutRibbon (hL : 0 < L) :
    numRows (cutRibbon L C) = ((Ioo 0 L).filter (· ∈ C)).card + 1 := by
  have hb := isBitData_cutWord C hL
  have hR := cutRibbon_conn (C := C) hL
  have h := numRows_eq hR
  have hmin : minContent (cutRibbon L C) = 0 := minContent_fromBits hb
  have hmax : maxContent (cutRibbon L C) = ((L - 1 : ℕ) : ℤ) := by
    have := span_eq_of_isConnectedSkew hR
    rw [span_cutRibbon hL, hmin] at this; omega
  rw [hmin, hmax] at h
  have e0 := diagHi_fromBits hb hL
  have e1 := diagLo_fromBits hb (n := L - 1) (by omega)
  simp only [Nat.cast_zero] at e0
  unfold cutRibbon at h
  rw [e0, e1] at h
  have hs : bitsLo (cutWord C) 0 - bitsLo (cutWord C) (L - 1) =
      (((Ioo 0 L).filter (· ∈ C)).card : ℤ) := by
    simp only [bitsLo, range_zero, sum_empty, neg_zero, zero_sub, neg_neg]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    have e : Ioo 0 L = (range (L - 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x; simp only [mem_Ioo, mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [e, sum_map]
    refine sum_congr rfl fun x _ => ?_
    simp [cutWord]
  have : (numRows (cutRibbon L C) : ℤ) = (((Ioo 0 L).filter (· ∈ C)).card : ℤ) + 1 := by
    unfold cutRibbon; omega
  exact_mod_cast this

/-! ### The canonical polynomial at `h_j = 3` -/

/-- The cut sets of `ribQ`. -/
theorem ribQ_filter (C : Finset ℕ) (L : ℕ) : ribQ ((Ioo 0 L).filter (· ∈ C)) L = ribQ C L := by
  have e : (Ioo 0 L).filter (· ∈ (Ioo 0 L).filter (· ∈ C)) = (Ioo 0 L).filter (· ∈ C) := by
    ext x; simp only [mem_filter, mem_Ioo]; tauto
  unfold ribQ
  rw [e]

theorem eval_complete_pos {k : ℤ} (hk : 0 < k) : eval (fun _ => (3 : ℚ)) (complete k) = 3 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ+, k = ((n : ℕ) : ℤ) := ⟨⟨k.toNat, by omega⟩, by simp; omega⟩
  rw [complete_nat, eval_X]

/-- A block monomial at `h_j = 3` is `3^(|K| + 1)`. -/
theorem eval_ribMon (K : Finset ℕ) :
    ∀ N : ℕ, 0 < N → (∀ k ∈ K, 0 < k ∧ k < N) →
      eval (fun _ => (3 : ℚ)) (ribMon N K) = 3 ^ (K.card + 1) := by
  induction K using Finset.induction_on_max with
  | empty =>
    intro N hN _
    rw [ribMon_empty, eval_complete_pos (by exact_mod_cast hN)]; simp
  | insert i K hlt ih =>
    intro N hN hK
    have hi : i ∉ K := fun h => lt_irrefl _ (hlt i h)
    obtain ⟨hi0, hiN⟩ := hK i (mem_insert_self _ _)
    rw [ribMon_insert N i K hlt, card_insert_of_notMem hi, map_mul,
      eval_complete_pos (by omega),
      ih i hi0 fun k hk => ⟨(hK k (mem_insert_of_mem hk)).1, hlt k hk⟩]
    ring

/-- **The canonical polynomial at `h_j = 3` is `3 (-2)^{|C|}`.** -/
theorem eval_ribQ (C : Finset ℕ) {L : ℕ} (hL : 0 < L) :
    eval (fun _ => (3 : ℚ)) (ribQ C L) = 3 * (-2) ^ ((Ioo 0 L).filter (· ∈ C)).card := by
  unfold ribQ
  rw [map_sum]
  have hterm : ∀ K ∈ ((Ioo 0 L).filter (· ∈ C)).powerset,
      eval (fun _ => (3 : ℚ)) ((-1 : CompleteRing) ^ K.card * ribMon L K) =
        3 * ∏ _i ∈ K, (-3 : ℚ) := by
    intro K hK
    have hK' : ∀ k ∈ K, 0 < k ∧ k < L := fun k hk => by
      have := (mem_filter.mp (mem_powerset.mp hK hk)).1
      exact mem_Ioo.mp this
    rw [map_mul, eval_ribMon K L hL hK', map_pow, map_neg, map_one, prod_const]
    rw [show (-3 : ℚ) = -1 * 3 by norm_num, mul_pow]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  congr 1
  have := Finset.prod_add (fun _ : ℕ => (-3 : ℚ)) (fun _ => (1 : ℚ))
    ((Ioo 0 L).filter (· ∈ C))
  simp only [prod_const_one, mul_one] at this
  rw [← this, prod_const]
  norm_num

/-- **Equal canonical polynomials have equally many cuts.** -/
theorem card_cuts_eq_of_ribQ {C C' : Finset ℕ} {L : ℕ} (hL : 0 < L) (h : ribQ C L = ribQ C' L) :
    ((Ioo 0 L).filter (· ∈ C)).card = ((Ioo 0 L).filter (· ∈ C')).card := by
  have e := congrArg (eval fun _ => (3 : ℚ)) h
  rw [eval_ribQ C hL, eval_ribQ C' hL] at e
  have e' : ((-2 : ℚ)) ^ ((Ioo 0 L).filter (· ∈ C)).card =
      (-2) ^ ((Ioo 0 L).filter (· ∈ C')).card := by linarith
  have := congrArg abs e'
  rw [abs_pow, abs_pow] at this
  norm_num at this
  exact this

/-- **The function of the ribbon of a cut set is its signed canonical polynomial.** -/
theorem cellSchur_cutRibbon (hL : 0 < L) :
    cellSchur (cutRibbon L C) = (-1 : CompleteRing) ^ ((Ioo 0 L).filter (· ∈ C)).card *
      ribQ C L := by
  have hR := cutRibbon_conn (C := C) hL
  rw [cellSchur_ribbon (isRibbon_of_interior hR (interior_cutRibbon hL)), numRows_cutRibbon hL,
    ribbonCuts_cutRibbon hL, card_cutRibbon hL, ribQ_filter, Nat.add_sub_cancel]

/-- **Equal canonical polynomials give Schur-equal ribbons.** -/
theorem cellSchur_cutRibbon_eq {C C' : Finset ℕ} (hL : 0 < L) (h : ribQ C L = ribQ C' L) :
    cellSchur (cutRibbon L C) = cellSchur (cutRibbon L C') := by
  rw [cellSchur_cutRibbon hL, cellSchur_cutRibbon hL, card_cuts_eq_of_ribQ hL h, h]

/-! ### Coprime charts on the two ribbons -/

/-- A word periodic one step is periodic many steps. -/
theorem word_iter {G : ℕ → ℤ} {P N : ℕ}
    (hper : ∀ x, 1 ≤ x → x + P < N → G (x + P) = G x) :
    ∀ t x, 1 ≤ x → x + t * P < N → G (x + t * P) = G x := by
  intro t
  induction t with
  | zero => intro x _ _; simp
  | succ t ih =>
    intro x hx hxt
    rw [show x + (t + 1) * P = x + t * P + P by ring, hper _ (by omega) (by nlinarith),
      ih x hx (by nlinarith)]

/-- The words of the antitranspose of a ribbon are complementary. -/
theorem wordA_anti_ribbon {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅) {x : ℕ}
    (h1 : 1 ≤ x) (h2 : x < span R) :
    wordA (antitranspose R) x = 1 - wordA R x := by
  rw [ordFold_wordA_antitranspose hR (by exact_mod_cast h1) (by exact_mod_cast h2),
    words_eq_of_ribbon hR hI (by exact_mod_cast h1) (by exact_mod_cast h2)]

/-- **The ribbon with the `B`-periodic word and no cut at `B` is a row**, once Schur-equal to a
ribbon carrying a chart of a coprime period. -/
theorem periodic_ribbon_row (hRC : RibbonClassification) {R₁ R₂ : Diagram}
    (hR₁ : IsConnectedSkew R₁) (hI₁ : interior R₁ = ∅) (hR₂ : IsConnectedSkew R₂)
    (hI₂ : interior R₂ = ∅) (hs : cellSchur R₁ = cellSchur R₂) {κ : Chart}
    (hκ : κ.IsProperLegal) (hκR : κ.IsChartOf R₁) {B j k : ℕ} (hB : 2 ≤ B)
    (hcop : Nat.Coprime κ.period.toNat B) (hj : 2 ≤ j) (hk1 : 1 ≤ k) (hkB : k < B)
    (hspan : span R₂ = j * B + k)
    (hper : ∀ x : ℕ, 1 ≤ x → x + B < span R₂ → wordA R₂ ((x + B : ℕ) : ℤ) = wordA R₂ x)
    (hB0 : wordA R₂ B = 0) : IsRowDiagram R₂ := by
  have hit := word_iter (G := fun x : ℕ => wordA R₂ x) hper
  have hzero : ∀ t : ℕ, 1 ≤ t → t ≤ j → wordA R₂ ((t * B : ℕ) : ℤ) = 0 := by
    intro t ht1 htj
    have := hit (t - 1) B (by omega) (by
      have : (t - 1) * B + B = t * B := by
        rw [Nat.sub_mul, one_mul]; have : B ≤ t * B := by nlinarith
        omega
      have : t * B ≤ j * B := Nat.mul_le_mul_right B htj
      omega)
    rw [show B + (t - 1) * B = t * B by
      rw [Nat.sub_mul, one_mul]; have : B ≤ t * B := by nlinarith
      omega] at this
    rw [this, hB0]
  have hkw := words_bits hR₂ (k := (k : ℤ)) (by exact_mod_cast hk1)
    (by rw [hspan]; push_cast; nlinarith)
  rcases hkw.1 with hk0 | hk1'
  · obtain ⟨χ, h1, h2, h3, -, -, hrow⟩ := ribbon_chart_ord hR₂ hI₂ hj hk1 hkB hspan hper hzero hk0
    have hax := coprime_charts_axis hRC hR₁ hI₁ hR₂ hs hκ h1 hκR h2
      (by rw [h3]; simpa using hcop)
    exact hrow hax.symm.lineInner_left
  · exfalso
    obtain ⟨χ, h1, h2, h3, h4⟩ := ribbon_chart_mix hR₂ hI₂ hj hk1 hkB hspan
      (fun x h1 h2 _ _ => hper x h1 h2) hzero (fun t ht => by
        have := hit t k hk1 (by rw [hspan] at *; nlinarith)
        rw [show t * B + k = k + t * B by ring, this]; exact hk1')
    have hax := coprime_charts_axis hRC hR₁ hI₁ hR₂ hs hκ h1 hκR h2
      (by rw [h3]; simpa using hcop)
    exact not_mixed_of_line h1.2.2.2 h1.2.2.1 hax.symm.lineInner_left (Or.inr h4)

/-- **Schur-equal ribbons with an `A`-periodic seam word and a `B`-periodic word are lines.**  The
first ribbon `R₁` has span `m A`, and its word is `A`-periodic away from the multiples of `A`; the
second has span `j B + k`, `1 ≤ k < B`, and a `B`-periodic word.  Then `R₁` is a row or a
column. -/
theorem coprime_ribbons_line (hRC : RibbonClassification) {R₁ R₂ : Diagram}
    (hR₁ : IsConnectedSkew R₁) (hI₁ : interior R₁ = ∅) (hR₂ : IsConnectedSkew R₂)
    (hI₂ : interior R₂ = ∅) (hs : cellSchur R₁ = cellSchur R₂) {A B m j k : ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hcop : Nat.Coprime A B) (hm : 2 ≤ m) (hj : 2 ≤ j) (hk1 : 1 ≤ k)
    (hkB : k < B) (hsp₁ : span R₁ = m * A) (hsp₂ : span R₂ = j * B + k)
    (hper₁ : ∀ x : ℕ, 1 ≤ x → x + A < span R₁ → x % A ≠ 0 →
      wordA R₁ ((x + A : ℕ) : ℤ) = wordA R₁ x)
    (hper₂ : ∀ x : ℕ, 1 ≤ x → x + B < span R₂ → wordA R₂ ((x + B : ℕ) : ℤ) = wordA R₂ x) :
    IsLine R₁ := by
  have hBs : B < span R₂ := by rw [hsp₂]; nlinarith
  rcases (words_bits hR₂ (k := (B : ℤ)) (by omega) (by exact_mod_cast hBs)).1 with h0 | h1
  · -- no cut at `B`: the second ribbon is a row
    obtain ⟨κ, k1, k2, k3⟩ := ribbon_chart_empty hR₁ hI₁ hm hA hsp₁ hper₁
    have hr := periodic_ribbon_row hRC hR₁ hI₁ hR₂ hI₂ hs k1 k2 hB
      (by rw [k3]; simpa using hcop) hj hk1 hkB hsp₂ hper₂ h0
    obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hR₂ (Or.inl hr) hR₁.1 hs
    left; rw [ht]; exact isRowDiagram_translate t hr
  · -- a cut at `B`: pass to the antitransposes
    have hR₁a := isConnectedSkew_antitranspose hR₁
    have hR₂a := isConnectedSkew_antitranspose hR₂
    have hI₁a := (interior_antitranspose_eq_empty hR₁.1).2 hI₁
    have hI₂a := (interior_antitranspose_eq_empty hR₂.1).2 hI₂
    have hsa : cellSchur (antitranspose R₁) = cellSchur (antitranspose R₂) := by
      rw [cellSchur_antitranspose, cellSchur_antitranspose, hs]
    have hsp₁a : span (antitranspose R₁) = m * A := by rw [span_antitranspose, hsp₁]
    have hsp₂a : span (antitranspose R₂) = j * B + k := by rw [span_antitranspose, hsp₂]
    obtain ⟨κ, k1, k2, k3⟩ := ribbon_chart_empty hR₁a hI₁a hm hA hsp₁a (fun x h1 h2 h0 => by
      rw [span_antitranspose] at h2
      rw [wordA_anti_ribbon hR₁ hI₁ (by omega) h2, wordA_anti_ribbon hR₁ hI₁ h1 (by omega),
        hper₁ x h1 h2 h0])
    have hr := periodic_ribbon_row hRC hR₁a hI₁a hR₂a hI₂a hsa k1 k2 hB
      (by rw [k3]; simpa using hcop) hj hk1 hkB hsp₂a (fun x h1 h2 => by
        rw [span_antitranspose] at h2
        rw [wordA_anti_ribbon hR₂ hI₂ (by omega) h2, wordA_anti_ribbon hR₂ hI₂ h1 (by omega),
          hper₂ x h1 h2])
      (by rw [wordA_anti_ribbon hR₂ hI₂ (by omega) hBs, h1]; norm_num)
    obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hR₂a (Or.inl hr) hR₁a.1 hsa
    have hr₁ : IsRowDiagram (antitranspose R₁) := by rw [ht]; exact isRowDiagram_translate t hr
    right
    have := isColumnDiagram_antitranspose hr₁
    rwa [antitranspose_antitranspose] at this

/-- A row that is also a column is a single cell. -/
theorem isLine_row_col {R : Diagram} (hr : IsRowDiagram R)
    (hc : IsColumnDiagram R) : R.card ≤ 1 := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hc
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  exact Prod.ext (by rw [ha x hx, ha y hy]) (by rw [hb x hx, hb y hy])

/-- The words of a line ribbon are constant. -/
theorem words_line {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅) (hl : IsLine R)
    {x : ℕ} (h1 : 1 ≤ x) (h2 : x < span R) : wordA R x = 0 ∧ IsRowDiagram R ∨
      wordA R x = 1 ∧ IsColumnDiagram R := by
  rcases hl with hr | hc
  · exact Or.inl ⟨(words_row hR hr (by exact_mod_cast h1) (by exact_mod_cast h2)).1, hr⟩
  · right
    refine ⟨?_, hc⟩
    have hra := isRowDiagram_antitranspose hc
    have := (words_row (isConnectedSkew_antitranspose hR) hra (k := (x : ℤ))
      (by exact_mod_cast h1) (by rw [span_antitranspose]; exact_mod_cast h2)).1
    rw [wordA_anti_ribbon hR hI h1 h2] at this
    omega

/-- **A cut set with an `A`-periodic seam word and a coprime `B`-periodic mate is empty or full**
(`lem:one-coincident-entry`, "Choose any class that occurs.  Its indicator has a cut, so it is the
whole column").  `C` is `A`-periodic away from the multiples of `A`, `C'` is `B`-periodic,
`L = m A = j B + k` with `1 ≤ k < B`, and the two ribbons have one canonical polynomial. -/
theorem coprime_cuts_whole (hRC : RibbonClassification) {A B L m j k : ℕ} {C C' : Finset ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hcop : Nat.Coprime A B) (hm : 2 ≤ m) (hj : 2 ≤ j) (hk1 : 1 ≤ k)
    (hkB : k < B) (hLA : L = m * A) (hLB : L = j * B + k)
    (hC : ∀ i, 0 < i → i + A < L → i % A ≠ 0 → (i ∈ C ↔ i + A ∈ C))
    (hC' : PeriodicCuts B L C') (h : ribQ C L = ribQ C' L) :
    (∀ i, 0 < i → i < L → i ∉ C) ∨ (∀ i, 0 < i → i < L → i ∈ C) := by
  have hL : 0 < L := by rw [hLA]; positivity
  have hR₁ := cutRibbon_conn (C := C) hL
  have hR₂ := cutRibbon_conn (C := C') hL
  have hsp₁ := span_cutRibbon (C := C) hL
  have hsp₂ := span_cutRibbon (C := C') hL
  have hw : ∀ {D : Finset ℕ} {x : ℕ}, 1 ≤ x → x < L → wordA (cutRibbon L D) x = cutWord D x :=
    fun h1 h2 => wordA_cutRibbon hL h1 h2
  have hl := coprime_ribbons_line hRC hR₁ (interior_cutRibbon hL) hR₂ (interior_cutRibbon hL)
    (cellSchur_cutRibbon_eq hL h) hA hB hcop hm hj hk1 hkB (by rw [hsp₁, hLA])
    (by rw [hsp₂, hLB])
    (fun x h1 h2 h0 => by
      rw [hsp₁] at h2
      rw [hw (by omega) h2, hw h1 (by omega)]
      simp only [cutWord, (hC x (by omega) h2 h0).symm])
    (fun x h1 h2 => by
      rw [hsp₂] at h2
      rw [hw (by omega) h2, hw h1 (by omega)]
      simp only [cutWord, (hC' x (by omega) h2).symm])
  have hL1 : 1 < L := by rw [hLA]; nlinarith
  rcases words_line hR₁ (interior_cutRibbon hL) hl (x := 1) le_rfl (by rw [hsp₁]; exact hL1) with
    ⟨-, hr⟩ | ⟨-, hc⟩
  · left
    intro i hi hiL hiC
    have := (words_line hR₁ (interior_cutRibbon hL) hl (x := i) hi (by rw [hsp₁]; exact hiL))
    rw [hw hi hiL] at this
    simp only [cutWord, hiC, ite_true] at this
    rcases this with ⟨h0, -⟩ | ⟨-, hc⟩
    · norm_num at h0
    · exact absurd (isLine_row_col hr hc) (by rw [card_cutRibbon hL]; omega)
  · right
    intro i hi hiL
    by_contra hiC
    have := (words_line hR₁ (interior_cutRibbon hL) hl (x := i) hi (by rw [hsp₁]; exact hiL))
    rw [hw hi hiL] at this
    simp only [cutWord, hiC, ite_false] at this
    rcases this with ⟨-, hr⟩ | ⟨h0, -⟩
    · exact absurd (isLine_row_col hr hc) (by rw [card_cutRibbon hL]; omega)
    · norm_num at h0

end SkewRibbonPeriod
