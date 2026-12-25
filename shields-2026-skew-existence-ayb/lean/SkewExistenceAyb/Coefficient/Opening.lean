/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.Gauss

/-!
# The first coefficient: highest letter, simple zero or pole

`lem:first-coefficient` of `shields-2026-skew-existence-ayb.tex` in full: the first input
difference of two connected words of one span has a simple zero or pole in its highest proper
letter, of index at least the opening `l`; the highest index is `l` for two neutral letters,
`l + s` for a change of positive class with largest span `s`, `l + s - k` within one class of
span `s` and intrinsic lag `k < l`, and otherwise there is a simple pole in `h_s`; and its Gauss
valuation is zero at every prime.
-/

namespace SkewExistenceAyb.Coefficient

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

/-! ## Simple zeros and poles in a letter -/

/-- No letter above `h_a` occurs in `x`. -/
def HighestLetter (a : ℕ+) (x : HField) : Prop := ∀ b : ℕ+, a < b → dh b x = 0

/-- `x` is affine in `h_a`, with a nonzero slope: a simple zero in `h_a`. -/
def SimpleZero (a : ℕ+) (x : HField) : Prop :=
  ∃ u w : HField, dh a u = 0 ∧ dh a w = 0 ∧ u ≠ 0 ∧ x = u * hK a + w

/-- `x` is a term free of `h_a` plus a nonzero residue over a monic linear polynomial in `h_a`:
a simple pole in `h_a`. -/
def SimplePole (a : ℕ+) (x : HField) : Prop :=
  ∃ z u w : HField, dh a z = 0 ∧ dh a u = 0 ∧ dh a w = 0 ∧ u ≠ 0 ∧ x = z + u / (hK a + w)

theorem dh_hK_self (a : ℕ+) : dh a (hK a) = 1 := by
  rw [dh_hK]; exact ite_eq_left rfl

theorem simpleZero_of_dh {a : ℕ+} {x : HField} (h1 : dh a x ≠ 0) (h2 : dh a (dh a x) = 0) :
    SimpleZero a x := by
  refine ⟨dh a x, x - dh a x * hK a, h2, ?_, h1, by ring⟩
  rw [dh_sub, dh_mul, h2, dh_hK_self]
  ring

/-! ## The input just after a cut -/

/-- The three possible inputs just after a cut: a vacancy, a unit, a positive item. -/
def AtCut {A : Diagram} (hA : IsConnectedSkew A) {P : Diagram} (hP : IsConnectedSkew P)
    (l : ℕ) : Prop :=
  uA hA l = 0 ∨ uA hA l = -chi hP ∨
    ∃ (s : ℕ) (C : Diagram) (hC : ItemOf A l s C), 0 < s ∧
      uA hA l = -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC.connected))
        / chi hC.connected)

/-- **`eq:opening`**, with the two neutral alternatives. -/
theorem atCut {A P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P) {l : ℕ}
    (hl : 1 ≤ l) (hlN : l < span A) (hcut : IsCut A (l - 1)) (hPs : span P = l)
    (hPu : ∀ i < l, uA hP i = uA hA i) : AtCut hA hP l := by
  have hcw := closedWord_wordX_wordY hA
  have hbin := hcw.binary l hl hlN
  have hpos := hcw.height_pos l hlN
  have hstep : wordHeight (wordX A) (wordY A) l = 1 + (wordY A l - wordX A l) := by
    have h := wordHeight_succ (wordX A) (wordY A) (l - 1)
    rw [show l - 1 + 1 = l by omega] at h
    have h1 : wordHeight (wordX A) (wordY A) (l - 1) = 1 := hcut.2
    rw [h, h1]
  have vac : wordY A l = 0 → uA hA l = 0 := fun hY =>
    (isInput_uA hA).support l fun hm => by
      simp only [boundaryY, Finset.mem_filter] at hm
      rw [hY] at hm
      exact zero_ne_one hm.2
  rcases hbin.1 with hX | hX <;> rcases hbin.2 with hY | hY
  · exact Or.inl (vac hY)
  · have hH : wordHeight (wordX A) (wordY A) l = 2 := by rw [hstep, hX, hY]; norm_num
    have hcut1 : wordHeight (wordX A) (wordY A) (l - 1) = 1 := hcut.2
    rcases exists_item_of_cut hcw hl hlN hcut1 with h | ⟨b, hb, hitem⟩
    · have := h.2.2
      omega
    obtain ⟨C, hC⟩ := exists_itemOf hA hitem hb
    have hlt := hitem.lt
    exact Or.inr (Or.inr ⟨b - l, C, hC, by omega, uA_opening hA hP hC hPs hPu⟩)
  · exfalso
    rw [hstep, hX, hY] at hpos
    omega
  · refine Or.inr (Or.inl ?_)
    have htest : heat (uA hA) l = 0 := by
      refine (isInput_uA hA).test l ?_ (by omega)
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hX⟩
    have hchi : heat (uA hP) l = chi hP := by rw [← hPs]; exact vA_span hP
    have h0 : hK 0 = 1 := by simp [hK]
    have e : heat (uA hA) l = heat (uA hP) l + uA hA l := by
      unfold heat
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, one_mul, one_mul,
        uA_of_le hP hPs.le, add_zero]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
        rw [hPu j (Finset.mem_range.mp hj)])
    rw [e, hchi] at htest
    exact eq_neg_of_add_eq_zero_right htest

/-! ## The three cases -/

section Cases

variable {P C C' : Diagram} (hP : IsConnectedSkew P) (hC : IsConnectedSkew C)
  (hC' : IsConnectedSkew C') {l s s' : ℕ}

/-- The item input. -/
noncomputable def itemInput (l s : ℕ) : HField :=
  -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC)) / chi hC)

include hP hC in
theorem dh_item (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) (a : ℕ+)
    (ha : l + s ≤ a) :
    dh a (itemInput hP hC l s) = if (a : ℕ) = l + s then -(chi hC)⁻¹ else 0 := by
  have hC'' := isConnectedSkew_rotate hC
  have hchi : dh a (chi hC) = 0 := by
    rw [dh_chi hC (by omega), ite_eq_right (by omega)]
  have hcoeff : dh a (coeff (l + s) (hS * uS hP * uS hC''))
      = if (a : ℕ) = l + s then 1 else 0 := by
    rw [dh_coeff_hS_mul a (dS_uS_eq_zero hP (by omega))
      (dS_uS_eq_zero hC'' (by rw [span_rotate]; omega))]
    split_ifs with h1 h2 h2
    · rw [h2, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
    · omega
    · omega
    · rfl
  have hne := chi_ne_zero hC
  rw [itemInput, dh_neg, dh_quot a hne, hchi, hcoeff, mul_zero, sub_zero]
  split_ifs
  · field_simp
  · rw [zero_mul, zero_div, neg_zero]

include hP in
theorem dh_unit (hl : 1 ≤ l) (hPs : span P = l) (a : ℕ+) (ha : l ≤ a) :
    dh a (-chi hP) = if (a : ℕ) = l then -1 else 0 := by
  rw [dh_neg, dh_chi hP (by omega), hPs]
  split_ifs <;> simp

include hP in
/-- **Two neutral letters**: the highest letter is `h_l`, in which the difference has a simple
zero. -/
theorem neutral_pair (hl : 1 ≤ l) (hPs : span P = l) {x y : HField} (hx : x = 0)
    (hy : y = -chi hP) (ε : HField) (hε : ε = y - x ∨ ε = x - y) :
    HighestLetter ⟨l, hl⟩ ε ∧ SimpleZero ⟨l, hl⟩ ε := by
  have key : HighestLetter ⟨l, hl⟩ (-chi hP) ∧ dh ⟨l, hl⟩ (-chi hP) = -1 := by
    refine ⟨fun b hb => ?_, ?_⟩
    · have hb' : l < (b : ℕ) := hb
      rw [dh_unit hP hl hPs b hb'.le, ite_eq_right (by omega)]
    · rw [dh_unit hP hl hPs ⟨l, hl⟩ le_rfl]
      exact ite_eq_left rfl
  have e : ε = -chi hP ∨ ε = chi hP := by
    rcases hε with h | h <;> rw [h, hx, hy]
    · left; rw [sub_zero]
    · right; rw [zero_sub, neg_neg]
  have h1 : dh ⟨l, hl⟩ (1 : HField) = 0 := by simpa using dh_algebraMap ⟨l, hl⟩ 1
  have hm1 : dh ⟨l, hl⟩ (-1 : HField) = 0 := by erw [dh_neg, h1, neg_zero]
  rcases e with rfl | rfl
  · exact ⟨key.1, simpleZero_of_dh (by rw [key.2]; exact neg_ne_zero.mpr one_ne_zero)
      (by rw [key.2, hm1])⟩
  · have v : ∀ b : ℕ+, l ≤ b → dh b (chi hP) = if (b : ℕ) = l then 1 else 0 := by
      intro b hb
      rw [dh_chi hP (by omega), hPs]
    refine ⟨fun b hb => ?_, simpleZero_of_dh ?_ ?_⟩
    · have hb' : l < (b : ℕ) := hb
      rw [v b hb'.le, ite_eq_right (by omega)]
    · rw [v ⟨l, hl⟩ le_rfl]
      change (if l = l then (1 : HField) else 0) ≠ 0
      rw [ite_eq_left rfl]
      exact one_ne_zero
    · rw [v ⟨l, hl⟩ le_rfl]
      change dh ⟨l, hl⟩ (if l = l then (1 : HField) else 0) = 0
      rw [ite_eq_left rfl, h1]

include hP hC in
/-- **A positive item against a neutral letter**: the highest letter is `h_{l+s}`, in which the
difference has a simple zero. -/
theorem item_neutral (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) (hs : 0 < s)
    {x : HField} (hx : x = 0 ∨ x = -chi hP) (ε : HField)
    (hε : ε = itemInput hP hC l s - x ∨ ε = x - itemInput hP hC l s) :
    HighestLetter ⟨l + s, by omega⟩ ε ∧ SimpleZero ⟨l + s, by omega⟩ ε := by
  set a : ℕ+ := ⟨l + s, by omega⟩ with ha
  have hx0 : ∀ b : ℕ+, a ≤ b → dh b x = 0 := by
    intro b hb
    have hb' : l + s ≤ (b : ℕ) := hb
    rcases hx with rfl | rfl
    · exact dh_zero b
    · rw [dh_unit hP hl hPs b (by omega), ite_eq_right (by omega)]
  have val : dh a (itemInput hP hC l s - x) = -(chi hC)⁻¹ := by
    rw [dh_sub, hx0 a le_rfl, sub_zero, dh_item hP hC hl hPs hCs a le_rfl]
    exact ite_eq_left rfl
  have high : HighestLetter a (itemInput hP hC l s - x) := by
    intro b hb
    have hb' : l + s < (b : ℕ) := hb
    rw [dh_sub, hx0 b hb.le, sub_zero, dh_item hP hC hl hPs hCs b hb'.le,
      ite_eq_right (by omega)]
  have free : dh a (-(chi hC)⁻¹) = 0 := by
    have h1 : dh a (chi hC) = 0 := by
      rw [dh_chi hC (by change span C ≤ l + s; omega),
        ite_eq_right (show ¬ (a : ℕ) = span C by change ¬ l + s = span C; omega)]
    have h2 : dh a (1 : HField) = 0 := by simpa using dh_algebraMap a 1
    rw [dh_neg, inv_eq_one_div, dh_quot a (chi_ne_zero hC), h1, h2]
    simp
  have ne : -(chi hC)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (chi_ne_zero hC))
  rcases hε with rfl | rfl
  · exact ⟨high, simpleZero_of_dh (by rw [val]; exact ne) (by rw [val, free])⟩
  · have e : x - itemInput hP hC l s = -(itemInput hP hC l s - x) := by ring
    rw [e]
    refine ⟨fun b hb => by rw [dh_neg, high b hb, neg_zero], simpleZero_of_dh ?_ ?_⟩
    · rw [dh_neg, val]; exact neg_ne_zero.mpr ne
    · rw [dh_neg _ (itemInput hP hC l s - x), val, dh_neg, free, neg_zero]

include hP hC hC' in
/-- **A change of positive class**: two items which are not in one class have the highest letter
`h_{l+s}`, `s` the larger span, and a simple zero in it. -/
theorem class_change (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) (hCs' : span C' = s')
    (hss : s ≤ s') (hs' : 0 < s') (hcls : cellSchur C ≠ cellSchur C') (ε : HField)
    (hε : ε = itemInput hP hC' l s' - itemInput hP hC l s ∨
      ε = itemInput hP hC l s - itemInput hP hC' l s') :
    HighestLetter ⟨l + s', by omega⟩ ε ∧ SimpleZero ⟨l + s', by omega⟩ ε := by
  set a : ℕ+ := ⟨l + s', by omega⟩ with ha
  have h1 : dh a (1 : HField) = 0 := by simpa using dh_algebraMap a 1
  have free : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E ≤ s' →
      dh a (chi hE)⁻¹ = 0 := by
    intro E hE hEs
    have h0 : dh a (chi hE) = 0 := by
      rw [dh_chi hE (by change span E ≤ l + s'; omega),
        ite_eq_right (show ¬ (a : ℕ) = span E by change ¬ l + s' = span E; omega)]
    rw [inv_eq_one_div, dh_quot a (chi_ne_zero hE), h0, h1]
    simp
  set d := itemInput hP hC' l s' - itemInput hP hC l s with hd
  have val : dh a d = -(chi hC')⁻¹ - (if s = s' then -(chi hC)⁻¹ else 0) := by
    rw [hd, dh_sub, dh_item hP hC' hl hPs hCs' a le_rfl,
      dh_item hP hC hl hPs hCs a (by change l + s ≤ l + s'; omega),
      ite_eq_left (show (a : ℕ) = l + s' from rfl)]
    congr 1
    change (if l + s' = l + s then _ else _) = _
    by_cases h : s = s'
    · rw [ite_eq_left h, ite_eq_left (show l + s' = l + s by omega)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ l + s' = l + s by omega)]
  have ne : dh a d ≠ 0 := by
    rw [val]
    split_ifs with h
    · intro hz
      rw [sub_eq_zero, neg_inj, _root_.inv_inj] at hz
      exact hcls (cellSchur_eq_of_chi_eq hC hC' (by omega) hz.symm)
    · rw [sub_zero]
      exact neg_ne_zero.mpr (inv_ne_zero (chi_ne_zero hC'))
  have free2 : dh a (dh a d) = 0 := by
    rw [val, dh_sub, dh_neg, free hC' hCs'.le, neg_zero, zero_sub, neg_eq_zero]
    split_ifs
    · rw [dh_neg, free hC (by omega), neg_zero]
    · exact dh_zero a
  have high : HighestLetter a d := by
    intro b hb
    have hb' : l + s' < (b : ℕ) := hb
    rw [hd, dh_sub, dh_item hP hC' hl hPs hCs' b hb'.le,
      dh_item hP hC hl hPs hCs b (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), sub_zero]
  have e : itemInput hP hC l s - itemInput hP hC' l s' = -d := by rw [hd]; ring
  rcases hε with rfl | rfl
  · exact ⟨high, simpleZero_of_dh ne free2⟩
  · rw [e]
    refine ⟨fun b hb => by rw [dh_neg, high b hb, neg_zero], simpleZero_of_dh ?_ ?_⟩
    · rw [dh_neg]; exact neg_ne_zero.mpr ne
    · rw [dh_neg _ d, dh_neg, free2, neg_zero]

include hP hC hC' in
/-- **Within one positive class** of span `s`, with intrinsic lag `k`: for `k < l` the highest
letter is `h_{l+s-k}` and the difference has a simple zero in it; otherwise the highest letter is
`h_s` and there is a simple pole in it. -/
theorem same_class (hl : 1 ≤ l) (hPs : span P = l) (hCs : span C = s) (hCs' : span C' = s)
    (hs : 0 < s) (hcls : cellSchur C = cellSchur C') {k : ℕ} (hk1 : 1 ≤ k) (hks : k < s)
    (hku : ∀ i < k, uA (isConnectedSkew_rotate hC) i = uA (isConnectedSkew_rotate hC') i)
    (hkne : uA (isConnectedSkew_rotate hC) k ≠ uA (isConnectedSkew_rotate hC') k) :
    (∀ _ : k < l, HighestLetter ⟨l + s - k, by omega⟩
        (itemInput hP hC' l s - itemInput hP hC l s) ∧
      SimpleZero ⟨l + s - k, by omega⟩ (itemInput hP hC' l s - itemInput hP hC l s)) ∧
    (l ≤ k → HighestLetter ⟨s, hs⟩ (itemInput hP hC' l s - itemInput hP hC l s) ∧
      SimplePole ⟨s, hs⟩ (itemInput hP hC' l s - itemInput hP hC l s)) := by
  set E := rotate C with hE
  set E' := rotate C' with hE'
  have hEc : IsConnectedSkew E := isConnectedSkew_rotate hC
  have hEc' : IsConnectedSkew E' := isConnectedSkew_rotate hC'
  have hEs : span E = s := span_rotate.trans hCs
  have hEs' : span E' = s := span_rotate.trans hCs'
  have hschE : cellSchur E = cellSchur E' := by
    rw [hE, hE', cellSchur_rotate, cellSchur_rotate, hcls]
  obtain ⟨hwin, -, hcut1, -, hcut2⟩ := cutWindow E E' hEc hEc' hschE k (by omega) hku hkne
  rw [hEs] at hwin hcut1 hcut2
  set D : PowerSeries HField := uS hEc - uS hEc' with hD
  have hDc : ∀ i, coeff i D = uA hEc i - uA hEc' i := fun i => by
    simp only [hD, uS, map_sub, PowerSeries.coeff_mk]
  have hDS : ∀ a : ℕ+, s - k < a → dS a D = 0 := by
    intro a ha
    ext i
    simp only [dS, PowerSeries.coeff_mk, map_zero, hDc]
    exact dh_class_diff hEc hEc' hEs hEs' (fun i hi h => hwin i hi (Or.inr h)) hcut1 hcut2 hku
      a ha i
  have hDfree : ∀ (a : ℕ+), s - k < a → ∀ i, dh a (coeff i D) = 0 := by
    intro a ha i
    have := congrArg (coeff i) (hDS a ha)
    simpa only [dS, PowerSeries.coeff_mk, map_zero] using this
  have hDlow : ∀ i < k, coeff i D = 0 := fun i hi => by rw [hDc, hku i hi, sub_self]
  have hDk : coeff k D ≠ 0 := by rw [hDc]; exact sub_ne_zero.mpr hkne
  have hPD : ∀ n ≤ k, coeff n (uS hP * D) = coeff n D := by
    intro n hn
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.constantCoeff_mk,
        uA_zero, one_mul]
    · intro p hp hpne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : p.2 < k := by
        have : p.1 ≠ 0 := fun h => hpne (Prod.ext h (show p.2 = n by omega))
        omega
      rw [hDlow _ this, mul_zero]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) h
  set B := coeff (l + s) (hS * uS hP * D) with hB
  have hchi : chi hC' = chi hC := by
    have hL : lastLetter hC' = lastLetter hC := Subtype.ext (hCs'.trans hCs.symm)
    simp only [chi, hL, hcls]
  have hdiff : itemInput hP hC' l s - itemInput hP hC l s = B / chi hC := by
    rw [itemInput, itemInput, hchi, hB, hD, mul_sub, map_sub, sub_div]
    change -(coeff (l + s) (hS * uS hP * uS hEc') / chi hC)
      - -(coeff (l + s) (hS * uS hP * uS hEc) / chi hC) = _
    ring
  -- the derivatives of the numerator
  have hBd : ∀ a : ℕ+, s - k < a → l ≤ a →
      dh a B = if (a : ℕ) ≤ l + s then coeff (l + s - a) (uS hP * D) else 0 := by
    intro a h1 h2
    rw [hB]
    exact dh_coeff_hS_mul a (dS_uS_eq_zero hP (by omega)) (hDS a h1) _
  have hBlow : ∀ a : ℕ+, s - k < a → l ≤ a → l + s - a < k → dh a B = 0 := by
    intro a h1 h2 h3
    rw [hBd a h1 h2]
    split_ifs
    · rw [hPD _ h3.le, hDlow _ h3]
    · rfl
  have hne := chi_ne_zero hC
  have hchifree : ∀ a : ℕ+, s < a → dh a (chi hC) = 0 := by
    intro a ha
    rw [dh_chi hC (by omega), ite_eq_right (by omega)]
  set a1 : ℕ+ := ⟨l + s - k, by omega⟩ with ha1
  have hB1 : dh a1 B = coeff k D := by
    rw [hBd a1 (by change s - k < l + s - k; omega) (by change l ≤ l + s - k; omega),
      ite_eq_left (show (a1 : ℕ) ≤ l + s by change l + s - k ≤ l + s; omega)]
    change coeff (l + s - (l + s - k)) (uS hP * D) = _
    rw [show l + s - (l + s - k) = k by omega, hPD k le_rfl]
  have hB0 : B ≠ 0 := fun h => hDk (by rw [← hB1, h, dh_zero])
  rw [hdiff]
  constructor
  · intro hkl
    have val : dh a1 (B / chi hC) = coeff k D / chi hC := by
      rw [dh_quot a1 hne, hB1, hchifree a1 (by change s < l + s - k; omega), mul_zero, sub_zero,
        pow_two, mul_div_mul_right _ _ hne]
    refine ⟨fun b hb => ?_, simpleZero_of_dh ?_ ?_⟩
    · have hb' : l + s - k < (b : ℕ) := hb
      rw [dh_quot b hne, hBlow b (by omega) (by omega) (by omega),
        hchifree b (by omega)]
      simp
    · rw [val]; exact div_ne_zero hDk hne
    · rw [val, dh_quot a1 hne, hDfree a1 (by change s - k < l + s - k; omega),
        hchifree a1 (by change s < l + s - k; omega)]
      simp
  · intro hlk
    set as : ℕ+ := ⟨s, hs⟩ with has
    have has' : s - k < (as : ℕ) := by change s - k < s; omega
    have chi1 : dh as (chi hC) = 1 := by
      rw [dh_chi hC (by change span C ≤ s; omega),
        ite_eq_left (show (as : ℕ) = span C from hCs.symm)]
    set Z := coeff l D with hZ
    have hBs : dh as B = Z := by
      rw [hBd as has' (by change l ≤ s; omega),
        ite_eq_left (show (as : ℕ) ≤ l + s by change s ≤ l + s; omega)]
      change coeff (l + s - s) (uS hP * D) = _
      rw [Nat.add_sub_cancel, hPD l hlk]
    have Zfree : dh as Z = 0 := hDfree as has' l
    set u := B - Z * chi hC with hu
    have ufree : dh as u = 0 := by
      rw [hu, dh_sub, dh_mul, hBs, Zfree, chi1]
      ring
    have une : u ≠ 0 := by
      rcases hlk.lt_or_eq with h | h
      · have : Z = 0 := hDlow l h
        rw [hu, this, zero_mul, sub_zero]
        exact hB0
      · intro h0
        have hEne : ¬ IsTranslate E E' := by
          intro ht
          exact hkne (congrFun (uA_congr hEc hEc' (hEs.trans hEs'.symm)
            fun j hj => words_of_isTranslate hEc ht hj) k)
        obtain ⟨k', -, -, -, -, hku', a0, ha0, hd0, -⟩ :=
          first_difference_unconditional hEc hEc' hEs hEs' hEne
        have hkk : k' = k := by
          rcases lt_trichotomy k' k with c | c | c
          · exact absurd (by rw [hku k' c, sub_self, dh_zero]) hd0
          · exact c
          · exact absurd (hku' k c) hkne
        rw [hkk] at ha0 hd0
        refine no_cancellation hP hC hC' hl hPs hCs hCs' hcls a0 (h ▸ ha0) ?_ ?_
        · intro h1
          refine hd0 ?_
          rw [← neg_sub, dh_neg]
          subst h
          rw [h1, neg_zero]
        · have e1 : B = coeff (l + s) (hS * uS hP * uS hEc)
              - coeff (l + s) (hS * uS hP * uS hEc') := by
            rw [hB, hD, mul_sub, map_sub]
          have e2 := sub_eq_zero.mp h0
          subst h
          rw [hZ, hDc] at e2
          exact e1.symm.trans e2
    have wfree : dh as (chi hC - hK as) = 0 := by
      rw [dh_sub, chi1, dh_hK_self, sub_self]
    refine ⟨fun b hb => ?_, Z, u, chi hC - hK as, Zfree, ufree, wfree, une, ?_⟩
    · have hb' : s < (b : ℕ) := hb
      rw [dh_quot b hne, hBlow b (by omega) (by omega) (by omega), hchifree b hb']
      simp
    · rw [add_sub_cancel, hu, sub_div, mul_div_assoc, div_self hne, mul_one]
      ring

end Cases

/-! ## The lemma -/

/-- **`lem:first-coefficient`.**  Two connected words of span `N` that are not translates have a
first opening `l` after a common prefix: the inputs agree below `l`, the difference at `l` has a
simple zero or pole in its highest letter `h_a`, `a ≥ l`, and its Gauss valuation is zero at
every prime.  The index `a` in each case is given by `neutral_pair`, `item_neutral`,
`class_change` and `same_class`. -/
theorem first_coefficient {N : ℕ} {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hAN : span A = N) (hBN : span B = N) (hne : ¬ IsTranslate A B) :
    ∃ l, 1 ≤ l ∧ l < N ∧ IsCut A (l - 1) ∧
      (∀ k < l, wordX B k = wordX A k ∧ wordY B k = wordY A k) ∧
      (∀ i < l, uA hA i = uA hB i) ∧
      (∃ a : ℕ+, l ≤ a ∧ HighestLetter a (uA hB l - uA hA l) ∧
        (SimpleZero a (uA hB l - uA hA l) ∨ SimplePole a (uA hB l - uA hA l))) ∧
      GaussUnit (uA hB l - uA hA l) := by
  obtain ⟨l, hl1, hlN, hcut, hw, hu, a0, -, hd0, -⟩ :=
    first_difference_unconditional hA hB hAN hBN hne
  have hne' : uA hA l ≠ uA hB l := fun h => hd0 (by rw [h, sub_self, dh_zero])
  refine ⟨l, hl1, hlN, hcut, hw, hu, ?_,
    gaussUnit_first_difference hA hB (hAN.trans hBN.symm) hu hne'⟩
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA hcut
  have hPs' : span P = l := by omega
  have hcutB : IsCut B (l - 1) := by
    refine ⟨by omega, ?_⟩
    have e : heightB B (l - 1) = heightB A (l - 1) := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [(hw i (by omega)).1, (hw i (by omega)).2]
    rw [e]; exact hcut.2
  have atA := atCut hA hP hl1 (hAN ▸ hlN) hcut hPs' fun i hi => hPu i (by omega)
  have atB := atCut hB hP hl1 (hBN ▸ hlN) hcutB hPs' fun i hi =>
    (hPu i (by omega)).trans (hu i hi)
  have done : ∀ (a : ℕ+), l ≤ a →
      HighestLetter a (uA hB l - uA hA l) ∧ SimpleZero a (uA hB l - uA hA l) →
      ∃ a : ℕ+, l ≤ a ∧ HighestLetter a (uA hB l - uA hA l) ∧
        (SimpleZero a (uA hB l - uA hA l) ∨ SimplePole a (uA hB l - uA hA l)) :=
    fun a ha h => ⟨a, ha, h.1, Or.inl h.2⟩
  have two : ∀ {x y : HField}, (x = 0 ∨ x = -chi hP) → (y = 0 ∨ y = -chi hP) →
      uA hA l = x → uA hB l = y → ∃ a : ℕ+, l ≤ a ∧ HighestLetter a (uA hB l - uA hA l) ∧
        (SimpleZero a (uA hB l - uA hA l) ∨ SimplePole a (uA hB l - uA hA l)) := by
    intro x y hx hy ex ey
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd (ex.trans ey.symm) hne'
    · exact done _ le_rfl (neutral_pair hP hl1 hPs' ex ey _ (Or.inl rfl))
    · exact done _ le_rfl (neutral_pair hP hl1 hPs' ey ex _ (Or.inr rfl))
    · exact absurd (ex.trans ey.symm) hne'
  rcases atA with a0A | a1A | ⟨s, C, hC, hs, eA⟩ <;>
    rcases atB with a0B | a1B | ⟨s', C', hC', hs', eB⟩
  · exact two (Or.inl rfl) (Or.inl rfl) a0A a0B
  · exact two (Or.inl rfl) (Or.inr rfl) a0A a1B
  · exact done _ (by change l ≤ l + s'; omega) (item_neutral hP hC'.connected hl1 hPs'
      hC'.span_eq hs' (Or.inl a0A) _ (Or.inl (by rw [eB]; rfl)))
  · exact two (Or.inr rfl) (Or.inl rfl) a1A a0B
  · exact two (Or.inr rfl) (Or.inr rfl) a1A a1B
  · exact done _ (by change l ≤ l + s'; omega) (item_neutral hP hC'.connected hl1 hPs'
      hC'.span_eq hs' (Or.inr a1A) _ (Or.inl (by rw [eB]; rfl)))
  · exact done _ (by change l ≤ l + s; omega) (item_neutral hP hC.connected hl1 hPs'
      hC.span_eq hs (Or.inl a0B) _ (Or.inr (by rw [eA]; rfl)))
  · exact done _ (by change l ≤ l + s; omega) (item_neutral hP hC.connected hl1 hPs'
      hC.span_eq hs (Or.inr a1B) _ (Or.inr (by rw [eA]; rfl)))
  have hA' : uA hA l = itemInput hP hC.connected l s := eA
  have hB' : uA hB l = itemInput hP hC'.connected l s' := eB
  by_cases hsame : cellSchur C = cellSchur C' ∧ s = s'
  swap
  · have hcls : cellSchur C ≠ cellSchur C' := by
      intro h
      refine hsame ⟨h, ?_⟩
      rw [← hC.span_eq, ← hC'.span_eq]
      exact (coequal_invariants hC.connected hC'.connected h).1
    rcases le_total s s' with h | h
    · exact done _ (by change l ≤ l + s'; omega) (class_change hP hC.connected hC'.connected hl1
        hPs' hC.span_eq hC'.span_eq h hs' hcls _ (Or.inl (by rw [hA', hB'])))
    · exact done _ (by change l ≤ l + s; omega) (class_change hP hC'.connected hC.connected hl1
        hPs' hC'.span_eq hC.span_eq h hs (Ne.symm hcls) _ (Or.inr (by rw [hA', hB'])))
  obtain ⟨hcls, rfl⟩ := hsame
  have hCc := hC.connected
  have hCc' := hC'.connected
  have hEc := isConnectedSkew_rotate hCc
  have hEc' := isConnectedSkew_rotate hCc'
  have hEs : span (rotate C) = s := span_rotate.trans hC.span_eq
  have hEs' : span (rotate C') = s := span_rotate.trans hC'.span_eq
  have hEne : ¬ IsTranslate (rotate C) (rotate C') := by
    intro ht
    have hu' := uA_congr hEc hEc' (hEs.trans hEs'.symm) fun j hj => words_of_isTranslate hEc ht hj
    have hchi : chi hCc' = chi hCc := by
      have hL : lastLetter hCc' = lastLetter hCc :=
        Subtype.ext (hC'.span_eq.trans hC.span_eq.symm)
      simp only [chi, hL, hcls]
    have hS' : uS hEc = uS hEc' := by
      ext i
      simp only [uS, PowerSeries.coeff_mk, hu']
    apply hne'
    rw [hA', hB', itemInput, itemInput, hchi]
    exact congrArg (fun f => -(coeff (l + s) (hS * uS hP * f) / chi hCc)) hS'
  obtain ⟨k, hk1, hks, -, -, hku, a1, -, hd1, -⟩ :=
    first_difference_unconditional hEc hEc' hEs hEs' hEne
  have hkne : uA hEc k ≠ uA hEc' k := fun h => hd1 (by rw [h, sub_self, dh_zero])
  have h := same_class hP hCc hCc' hl1 hPs' hC.span_eq hC'.span_eq hs hcls hk1 hks hku hkne
  rw [hA', hB']
  rcases lt_or_ge k l with c | c
  · obtain ⟨h1, h2⟩ := h.1 c
    exact ⟨_, by change l ≤ l + s - k; omega, h1, Or.inl h2⟩
  · obtain ⟨h1, h2⟩ := h.2 c
    exact ⟨_, by change l ≤ s; omega, h1, Or.inr h2⟩

end SkewExistenceAyb.Coefficient
