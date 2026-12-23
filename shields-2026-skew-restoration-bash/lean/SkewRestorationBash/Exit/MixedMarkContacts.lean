/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSplitInputs
import SkewRestorationBash.TerminalNativeSpectrum
import SkewRestorationBash.OrdinaryPinch
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite

/-!
# The contacts of a legal case-(c) mark, and the cuts of its zero board

The legal contacts of a case-(c) mark satisfy \(X_W(s)=1\) (the row \(s\) is a row of \(W\)) and
\(X_W(t)=0\) (the row \(t\) is not): the zero board \((R\setminus\{s\})\cup\{t\},C\) of
`a27geometry:head-table` removes a row of \(W\) and adds a row it does not have.  The rotated mark is
case (d), where the contact flags are `terminal_mixed_native_port_slots`.

With these, every square cut of the interior zero board lies in \((t,s]\): the prefix height of the
connected mark is at least one, and replacing the row \(s\) by the row \(t\) raises the prefix
height by \(1_{s<L}-1_{t<L}\).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The contacts of a legal case-(d) mark, as flags of the terminal band
(`terminal_mixed_mark_contacts`, restated because that lemma is private). -/
theorem mixed_d_mark_contacts {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) :
    s ∉ terminalClosedCols ω.W 0 ω.widthZ ∧ t ∈ terminalClosedCols ω.W 0 ω.widthZ := by
  let O : Diagram := {(0, 0)}
  have hO : IsConnectedSkew O := isConnectedSkew_singleton _
  have hspan : span O = 1 := by decide
  have he := terminal_mixed_native_port_slots h hO hd hp
    (j := (span O : ℤ)) (by positivity) le_rfl
  rw [show ω.compose O = ω.E from compose_zero_cell ω, Xw_span (span_pos hO),
    Yw_span (span_pos hO), hspan, Nat.cast_one, one_mul, sub_self] at he
  have hs : 0 ≤ s := by have := hp.1; omega
  have ht := hp.2.2.1
  have htw := hp.2.2.2.1.le
  have hst : s ≠ t := (h.phases_lt (Or.inr hd) hp).ne'
  have hx := (native_upper_mark_words h hp hs hp.2.1).2
  have hy := (native_upper_mark_words h hp ht htw).2
  simp [hd, he.1, hst] at hx
  simp [hd, he.2] at hy
  exact ⟨by simp [terminalClosedCols, terminalWordFlags, hx],
    by simp [terminalClosedCols, terminalWordFlags, ht, htw, hy]⟩

/-- **The contacts of a legal case-(c) mark.** -/
theorem mixed_c_mark_contacts {ω : MarkedInner} (h : ω.IsLegalNonempty) (hc : ω.case = .c)
    {s t : ℤ} (hp : ω.IsPhases s t) :
    Xw ω.W s = 1 ∧ Xw ω.W t = 0 := by
  have hr := h.rotate
  have hd : ω.rotate.case = .d := by
    change ω.case.rotate = .d; rw [hc]; rfl
  have hpr := h.isPhases_rotate hp
  obtain ⟨h1, h2⟩ := mixed_d_mark_contacts hr hd hpr
  have hW : IsConnectedSkew ω.W := h.nonemptyMark.2.1
  have hspan : (span ω.W : ℤ) = ω.widthZ := rfl
  have hs0 := hp.1
  have hsw := hp.2.1
  have ht0 := hp.2.2.1
  have htw := hp.2.2.2.1
  have hwz : ω.rotate.widthZ = ω.widthZ := by simp [MarkedInner.widthZ, MarkedInner.width, MarkedInner.rotate, MarkedInner.upper, span_translate, span_rotate]
  have hrot : ω.rotate.W = translate (-ω.v) (rotate ω.W) := by
    change rotate (translate ω.v ω.W) = _
    exact rotate_translate_eq _ _
  have hYrot : ∀ k : ℤ, 0 ≤ k → k ≤ ω.widthZ → Yw ω.rotate.W k = Yw (rotate ω.W) k := by
    intro k hk0 hk1
    rw [hrot]
    exact (translate_words_closed (isConnectedSkew_rotate hW) (-ω.v) hk0
      (by rw [span_rotate]; exact hk1)).2
  have hrefl := fun x (hx0 : 0 ≤ x) (hx1 : x ≤ ω.widthZ) =>
    terminal_closed_words_rotate hW (x := x) hx0 hx1
  simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc,
    zero_add, hwz] at h1 h2
  have hbit := fun x (hx0 : 0 ≤ x) (hx1 : x ≤ ω.widthZ) => Xw_bit hW hx0 (by rw [← hspan] at hx1; exact hx1)
  refine ⟨?_, ?_⟩
  · have hm := h2.2
    rw [hYrot _ (by omega) (by omega)] at hm
    have e := (hrefl s (by omega) hsw).2
    have e2 : ω.widthZ - s = (span (ω.W) : ℤ) - s := by rw [hspan]
    rw [e2] at hm
    rw [← e]; exact hm
  · have hm := h1
    have hn : Yw (rotate ω.W) (ω.widthZ - t) ≠ 1 := by
      intro hh; exact hm ⟨⟨by omega, by omega⟩, by rw [hYrot _ (by omega) (by omega)]; exact hh⟩
    have e := (hrefl t ht0 htw.le).2
    have e2 : ω.widthZ - t = (span (ω.W) : ℤ) - t := by rw [hspan]
    rw [e2, e] at hn
    rcases hbit t ht0 htw.le with h0 | h1'
    · exact h0
    · exact absurd h1' hn

/-- The prefix word counts of a connected diagram are its flag prefix counts. -/
theorem word_prefix_card_eq {W : Diagram} (hW : IsConnectedSkew W) {L : ℕ} (hL : L ≤ span W) :
    ((Finset.univ.filter fun x : Fin (span W + 1) => x.val < L ∧ Xw W (x.val : ℤ) = 1).card : ℤ) -
      (Finset.univ.filter fun x : Fin (span W + 1) => x.val < L ∧ Yw W (x.val : ℤ) = 1).card =
    -(SkewRibbonPeriod.height (ordinaryFullRows W) (ordinaryFullCols W) ((L : ℤ) - 1)) := by
  classical
  have hbX := SkewRibbonPeriod.mem_betaX_iff_Xw hW
  have hbY := SkewRibbonPeriod.mem_betaY_iff_Yw hW
  rw [← asym_betaX_eq_fullRows hW, ← asym_betaY_eq_fullCols hW]
  unfold SkewRibbonPeriod.height
  have hinj : Function.Injective (fun x : Fin (span W + 1) => (x.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have eX : (Finset.univ.filter fun x : Fin (span W + 1) => x.val < L ∧ Xw W (x.val : ℤ) = 1).image
      (fun x => (x.val : ℤ)) = (SkewRibbonPeriod.betaX W).filter (· ≤ (L : ℤ) - 1) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hbX]
    constructor
    · rintro ⟨x, ⟨hx, hX⟩, rfl⟩
      have hx0 : 1 ≤ (x.val : ℤ) := by
        by_contra h
        have : x.val = 0 := by omega
        rw [this] at hX
        simp [Xw_zero] at hX
      exact ⟨⟨hx0, by have := x.isLt; omega, hX⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨y.toNat, by omega⟩, ⟨by simp only; omega, by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ y)] using h3⟩,
        by simp only; omega⟩
  have eY : (Finset.univ.filter fun x : Fin (span W + 1) => x.val < L ∧ Yw W (x.val : ℤ) = 1).image
      (fun x => (x.val : ℤ)) = (SkewRibbonPeriod.betaY W).filter (· ≤ (L : ℤ) - 1) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hbY]
    constructor
    · rintro ⟨x, ⟨hx, hY⟩, rfl⟩
      exact ⟨⟨by omega, by omega, hY⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨y.toNat, by omega⟩, ⟨by simp only; omega, by simpa [Int.toNat_of_nonneg h1] using h3⟩,
        by simp only; omega⟩
  have cX := congrArg Finset.card eX
  have cY := congrArg Finset.card eY
  rw [Finset.card_image_of_injective _ hinj] at cX cY
  rw [cX, cY]; ring

/-- The number of positions equal to a given one below the cut. -/
theorem sum_single_below {w L : ℕ} {a : ℤ} (h0 : 0 ≤ a) (hw : a ≤ w) :
    ∑ x : Fin (w + 1), (if (x.val : ℤ) = a ∧ x.val < L then (1 : ℤ) else 0) =
      if a < (L : ℤ) then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (⟨a.toNat, by omega⟩ : Fin (w + 1))]
  · have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h0
    by_cases hL : a < (L : ℤ)
    · simp [this, hL, show a.toNat < L by omega]
    · simp [this, hL, show ¬ a.toNat < L by omega]
  · intro x _ hx
    have : (x.val : ℤ) ≠ a := by
      intro h; apply hx; apply Fin.ext; simp only; omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Every square cut of the interior zero board lies in \((t,s]\).**  The zero board has rows
\((R\setminus\{s\})\cup\{t\}\) and the columns \(C\) of the mark; the prefix height of the
connected mark is at least one, and the row replacement \(s\mapsto t\) changes the prefix height by
\(1_{s<L}-1_{t<L}\), so a cut forces \(t<L\le s\). -/
theorem mixed_c_cut_location {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L : ℕ} (hL1 : 1 ≤ L) (hLw : L ≤ χ.ω.width)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    t < (L : ℤ) ∧ (L : ℤ) ≤ s := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hs1, ht0⟩ := mixed_c_mark_contacts hω hc hph
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  have hsp : span χ.ω.W = χ.ω.width := rfl
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  have hs0 := hph.1
  have hsw := hph.2.1
  have hty0 := hph.2.2.1
  have htw := hph.2.2.2.1
  have hst : t < s := hω.phases_lt (Or.inl hc) hph
  have hpf := fun (x : Fin (χ.ω.width + 1)) =>
    mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) (k := x.val) (Nat.lt_succ_iff.mp x.isLt)
  have hpos := ordinary_flag_height_pos hWc (k := (L : ℤ) - 1) (by omega) (by omega)
  have hcnt : ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1).card : ℤ) -
      (Finset.univ.filter fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1).card =
      -(SkewRibbonPeriod.height (ordinaryFullRows χ.ω.W) (ordinaryFullCols χ.ω.W) ((L : ℤ) - 1)) :=
    word_prefix_card_eq hWc (L := L) (by omega)
  -- the columns of the interior board are the columns of the mark
  have hcol : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1) := by
    apply Finset.filter_congr
    intro x _
    rw [(hpf x).2]
  rw [hcol] at hsplit
  -- the rows
  have hind : ∀ x : Fin (χ.ω.width + 1),
      (if x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 then (1 : ℤ) else 0) =
      (if x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1 then 1 else 0) -
        (if (x.val : ℤ) = s ∧ x.val < L then 1 else 0) +
        (if (x.val : ℤ) = t ∧ x.val < L then 1 else 0) := by
    intro x
    have hxw := hpf x
    have hi1 := hxw.1
    have hXs : (x.val : ℤ) = s → Xw χ.ω.W (x.val : ℤ) = 1 := fun h => by rw [h]; exact hs1
    have hXt : (x.val : ℤ) = t → ¬ Xw χ.ω.W (x.val : ℤ) = 1 := fun h => by rw [h, ht0]; simp
    have hno : ¬ ((x.val : ℤ) = s ∧ (x.val : ℤ) = t) := fun h => by omega
    split_ifs <;> first | (norm_num; done) | (exfalso; simp_all) | (exfalso; aesop)
  have hrowsum : ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card : ℤ) =
      ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1).card : ℤ)
        - (if s < (L : ℤ) then 1 else 0) + (if t < (L : ℤ) then 1 else 0) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl fun x _ => hind x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_single_below (by omega) (by omega), sum_single_below (by omega) (by omega)]
  rw [hsplit] at hrowsum
  have hLs : (L : ℤ) ≤ s ∧ t < (L : ℤ) := by
    by_cases a : s < (L : ℤ) <;> by_cases b : t < (L : ℤ)
    all_goals first
      | (simp only [a, b, if_true, if_false] at hrowsum; omega)
      | (simp only [a, b, if_true, if_false] at hrowsum; omega)
  exact ⟨hLs.2, hLs.1⟩

/-- **The cap starts lie beyond the contacts, from any square cut of the interior zero board.** -/
theorem mixed_starts_of_cut {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    {L : ℕ} (hL1 : 1 ≤ L) (hLw : L ≤ χ.ω.width)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    t < (cf.val : ℤ) ∧ (χ.ω.width : ℤ) - s < ct.val := by
  obtain ⟨h1, h2⟩ := mixed_c_cut_location hχ hW hc hI hph hF hNF hAE hL1 hLw hsplit
  exact ⟨mixed_forward_start_gt_t hχ hW hc hI hph hF hNF hFTop hAE hcut hcf h1 h2 hsplit,
    mixed_turned_start_gt hχ hW hc hI hph hF hNF hFTop hGr hAE hcutr hct h1 h2 hsplit⟩

end SkewRestorationBash
