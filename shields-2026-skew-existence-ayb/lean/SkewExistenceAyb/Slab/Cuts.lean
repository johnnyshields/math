/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.CornerItem
import SkewExistenceAyb.Boundary.Half

/-!
# The cuts around a varying corner, on every slab

`lem:slab-corner`, between windows at different positions.  Two windows whose inclusive upper
triangles differ only at corners `(x, x + c)`, `d ∣ φ + x`, `c < d`.

* `literal_of_wide_at`: items of width above `c` at two positions of two words, with equal
  monics, equal upper entries off the corners and common units, are translates.
* `eq_of_wide_item`: hence a corner inside such an item does not vary.
* `corner_cuts`: where a corner varies, every window agreeing with the two off the corners is
  cut on both sides of it.

**Differs from the paper's route**: the cuts pass to the other slabs because no corner straddles
them, so that the block of entries across the cut is common.
-/

namespace SkewExistenceAyb.Slab

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N M n s s' c d φ : ℕ} {A B : Diagram}

private theorem constantCoeff_uS_one {D : Diagram} (hD : IsConnectedSkew D) :
    PowerSeries.constantCoeff (uS hD) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]

private theorem gauge_ne {f g u v : PowerSeries HField} {t : ℕ}
    (hfg : ∀ k < t, coeff k f = coeff k g) (hne : coeff t f ≠ coeff t g)
    (huv : ∀ k ≤ t, coeff k u = coeff k v) (hu : PowerSeries.constantCoeff u = 1)
    (hv : PowerSeries.constantCoeff v = 1) : coeff t (f * u⁻¹) ≠ coeff t (g * v⁻¹) := by
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by rw [hu]; exact one_ne_zero
  have hv0 : PowerSeries.constantCoeff v ≠ 0 := by rw [hv]; exact one_ne_zero
  have hinv : Agree t u⁻¹ v⁻¹ := Agree.inv huv hu0 hv0
  intro e
  have e1 : coeff t (g * v⁻¹) = coeff t (g * u⁻¹) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [hinv p.2 (by omega)]
  rw [e1, ← sub_eq_zero, ← map_sub, ← sub_mul] at e
  have h2 : coeff t ((f - g) * u⁻¹)
      = coeff t (f - g) * PowerSeries.constantCoeff u⁻¹ := by
      rw [PowerSeries.coeff_mul, sum_eq_single (t, 0),
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      · intro p hp hne
        have h0 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have : p.1 < t := by
          by_contra c'
          exact hne (Prod.ext (by change p.1 = t; omega) (by change p.2 = 0; omega))
        rw [map_sub, hfg _ this, sub_self, zero_mul]
      · exact fun c' => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero t)) c'
  rw [h2, PowerSeries.constantCoeff_inv, hu, inv_one, mul_one, map_sub, sub_eq_zero] at e
  exact hne e

/-- **Wider items at two positions are literal.** -/
theorem literal_of_wide_at (hA : IsConnectedSkew A) (hN : span A = N) (hB : IsConnectedSkew B)
    (hM : span B = M) {a a' l e : ℕ} {D D' : Diagram} (hD : ItemOf A a l D)
    (hD' : ItemOf B a' l D') (hcd : c < d) (hchi : chi hD'.connected = chi hD.connected)
    (hU : ∀ k ≤ l, uA hA k = uA hB k)
    (hUr : ∀ k ≤ l, uA (isConnectedSkew_rotate hA) k = uA (isConnectedSkew_rotate hB) k)
    (upper : ∀ i j, i ≤ j → j ≤ l → ¬(j = i + c ∧ d ∣ e + i) →
      ent (cM hA hN) (a + i) (N - (a + j)) = ent (cM hB hM) (a' + i) (M - (a' + j))) :
    ∃ v, D' = SkewGluing.translate v D := by
  have hspan : span D = span D' := by rw [hD.span_eq, hD'.span_eq]
  have hschur : cellSchur D = cellSchur D' :=
    cellSchur_eq_of_chi_eq hD.connected hD'.connected hspan hchi.symm
  by_contra hne
  have hex : ∃ t, uA hD.connected t ≠ uA hD'.connected t := by
    by_contra c'
    push Not at c'
    exact hne (eq_translate_of_uA_eq hD.connected hD'.connected hspan (funext c'))
  classical
  set t := Nat.find hex with ht
  have htne : uA hD.connected t ≠ uA hD'.connected t := Nat.find_spec hex
  have hbelow : ∀ k < t, uA hD.connected k = uA hD'.connected k := fun k hk =>
    not_not.1 (Nat.find_min hex hk)
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun z => htne (by rw [z, uA_zero, uA_zero])
  have h2t : 2 * t < l := by
    have := eq_half hD.connected hD'.connected hschur
      (fun ⟨v, hv⟩ => hne ⟨v, hv⟩) ht0 hbelow htne
    rwa [hD.span_eq] at this
  have htl : t ≤ l := by omega
  have paired : ∀ m ≤ t, pairedW hD.connected m = pairedW hD'.connected m := fun m hm =>
    paired_input hD.connected hD'.connected hschur (by rw [hD.span_eq]; omega)
  have rot : ∀ m ≤ t, uA (isConnectedSkew_rotate hD.connected) m
      - uA (isConnectedSkew_rotate hD'.connected) m
        = -(uA hD.connected m - uA hD'.connected m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hp := paired m hm
      unfold pairedW at hp
      have hz : ∀ k ∈ range (m + 1), k ≠ 0 → k ≠ m →
          uA hD.connected k * uA (isConnectedSkew_rotate hD.connected) (m - k)
            = uA hD'.connected k * uA (isConnectedSkew_rotate hD'.connected) (m - k) := by
        intro k hk hk0 hkm
        rw [mem_range] at hk
        have h1 := ih (m - k) (by omega) (by omega)
        rw [hbelow (m - k) (by omega), sub_self, neg_zero, sub_eq_zero] at h1
        rw [hbelow k (by omega), h1]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [uA_zero, uA_zero, uA_zero, uA_zero, sub_self, neg_zero]
      have split : ∀ f : ℕ → HField, ∑ k ∈ range (m + 1), f k
          = f 0 + f m + ∑ k ∈ (range (m + 1)).erase 0 |>.erase m, f k := fun f => by
        rw [← add_sum_erase _ f (mem_range.2 (Nat.succ_pos m)),
          ← add_sum_erase _ f (mem_erase.2 ⟨hm0.ne', self_mem_range_succ m⟩), add_assoc]
      rw [split, split] at hp
      have hrest : ∑ k ∈ (range (m + 1)).erase 0 |>.erase m,
            uA hD.connected k * uA (isConnectedSkew_rotate hD.connected) (m - k)
          = ∑ k ∈ (range (m + 1)).erase 0 |>.erase m,
            uA hD'.connected k * uA (isConnectedSkew_rotate hD'.connected) (m - k) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨hkm, hk'⟩ := mem_erase.1 hk
        obtain ⟨hk0, hkr⟩ := mem_erase.1 hk'
        exact hz k hkr hk0 hkm
      simp only [hrest, Nat.sub_zero, Nat.sub_self, uA_zero, one_mul, mul_one] at hp
      linear_combination hp
  have rbelow : ∀ k < t, uA (isConnectedSkew_rotate hD.connected) k
      = uA (isConnectedSkew_rotate hD'.connected) k := fun k hk => by
    have := rot k hk.le
    rwa [hbelow k hk, sub_self, neg_zero, sub_eq_zero] at this
  have rne : uA (isConnectedSkew_rotate hD.connected) t
      ≠ uA (isConnectedSkew_rotate hD'.connected) t := fun z => by
    have := rot t le_rfl
    rw [z, sub_self, eq_comm, neg_eq_zero, sub_eq_zero] at this
    exact htne this
  have cS : ∀ {E : Diagram} (hE : IsConnectedSkew E) k, coeff k (uS hE) = uA hE k := fun hE k => by
    rw [uS, PowerSeries.coeff_mk]
  have nuNe : coeff t (hD.nu hA) ≠ coeff t (hD'.nu hB) := by
    refine gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_one _) (constantCoeff_uS_one _)
    · rw [cS, cS, hbelow k hk]
    · rw [cS, cS, hU k (by omega)]
  have muNe : coeff t (hD.mu hA) ≠ coeff t (hD'.mu hB) := by
    refine gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_one _) (constantCoeff_uS_one _)
    · rw [cS, cS, rbelow k hk]
    · rw [cS, cS, hUr k (by omega)]
  have hchi0 : (chi hD.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero _)
  have col : l - t = c ∧ d ∣ e + t := by
    by_contra hc
    have z := upper t l htl le_rfl (fun k => hc ⟨by omega, k.2⟩)
    rw [hD.closing_col hA hN htl, hD'.closing_col hB hM htl, hchi, neg_inj] at z
    exact nuNe (mul_right_cancel₀ hchi0 z)
  have row : d ∣ e := by
    by_contra hc
    have z := upper 0 (l - t) (Nat.zero_le _) (Nat.sub_le _ _) (fun k => hc k.2)
    rw [Nat.add_zero, Nat.add_zero, ← Nat.add_sub_assoc htl, ← Nat.add_sub_assoc htl,
      hD.opening_row hA hN htl, hD'.opening_row hB hM htl, hchi,
      neg_inj] at z
    exact muNe (mul_right_cancel₀ hchi0 z)
  have hdt : d ∣ t := (Nat.dvd_add_right row).1 col.2
  have := Nat.le_of_dvd ht0 hdt
  omega

/-! ## Items inside a window -/

private theorem items_nested {X Y : ℕ → ℤ} {a b a' b' : ℕ} (h : IsPositiveItem X Y a b)
    (h' : IsPositiveItem X Y a' b') (ha : a' ≤ a) (hb : b ≤ b') : a' = a ∧ b' = b := by
  have e : a' = a := by
    by_contra hne
    have h1 := h'.above (a - 1) (by omega) (by have := h.lt; omega)
    rw [h.cut] at h1
    exact lt_irrefl _ h1
  subst e
  exact ⟨rfl, IsPositiveItem.end_unique h' h⟩

/-- An item does not contain a cut: it lies on one side of it. -/
private theorem item_side {E : Diagram} {a b q : ℕ} (h : IsPositiveItem (wordX E) (wordY E) a b)
    (cut : IsCut E q) : q < a ∨ b ≤ q := by
  by_contra c'
  rw [not_or, not_lt, not_le] at c'
  have h1 := h.above q c'.1 c'.2
  have h2 : wordHeight (wordX E) (wordY E) q = 1 := cut.2
  rw [h2] at h1
  exact lt_irrefl _ h1

variable {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

/-- The entry of a window kernel as an entry of the word. -/
private theorem wK_at (w : Window hA hN s n) (i j : Fin n) {x y : ℕ} (hx : x = s + 1 + i.val)
    (hy : y = s + 1 + j.val) : wK w i j = ent (cM hA hN) x (N - y) := by
  subst hx hy
  rfl

/-- **A corner inside an item wider than `c` does not vary.** -/
theorem eq_of_wide_item (w : Window hA hN s n) (w' : Window hB hM s' n)
    (hU : CommonUnits hA hB n) (hcd : c < d) (vis : CornersOnly w w' c d φ)
    (_hs : IsCut A s) (hsn : IsCut A (s + n)) (hs' : IsCut B s') (hsn' : IsCut B (s' + n))
    {a b : ℕ} (hpos : IsPositiveItem (wordX A) (wordY A) a b) (hbA : b < span A)
    (inA : s < a) (inA' : b ≤ s + n) (wide : c < b - a) (x y : Fin n)
    (hx : a ≤ s + 1 + x.val) (hy : s + 1 + y.val ≤ b) (hxy : x.val ≤ y.val) :
    wK w x y = wK w' x y := by
  have ab := hpos.lt
  set l := b - a with hl
  set i₀ := a - s - 1 with hi₀
  have k0n : i₀ + l < n := by omega
  set I : Fin n := ⟨i₀, by omega⟩ with hI
  set K : Fin n := ⟨i₀ + l, k0n⟩ with hK
  -- agreement off the corners, on upper entries
  have agree : ∀ i j : Fin n, i.val ≤ j.val → ¬(j.val = i.val + c ∧ d ∣ φ + i.val) →
      wK w i j = wK w' i j := by
    intro i j ij nc
    by_contra c'
    exact nc (vis i j (by rw [Fin.le_def]; exact ij) (by rwa [Matrix.sub_apply, sub_ne_zero]))
  obtain ⟨D, hD⟩ := exists_itemOf hA hpos hbA
  have ext : wK w I K = -(chi hD.connected)⁻¹ := by
    rw [wK_at w I K (x := a) (y := a + l) (by change a = s + 1 + i₀; omega)
      (by change a + l = s + 1 + (i₀ + l); omega)]
    exact hD.extreme hA hN
  have ne0 : ∀ {E : Diagram} (hE : IsConnectedSkew E), -(chi hE)⁻¹ ≠ (0 : HField) := fun hE =>
    neg_ne_zero.2 (inv_ne_zero (chi_ne_zero _))
  have extB : wK w' I K = wK w I K :=
    (agree I K (by change i₀ ≤ i₀ + l; omega)
      (fun z => by have := z.1; change i₀ + l = i₀ + c at this; omega)).symm
  have ltM : s' + n < M := hM ▸ hsn'.1
  have ne' : ent (cM hB hM) (s' + 1 + i₀) (M - (s' + 1 + (i₀ + l))) ≠ 0 := by
    have : wK w' I K ≠ 0 := by rw [extB, ext]; exact ne0 _
    exact this
  obtain ⟨a', b', ha', hb', hpos', hbB⟩ := exists_item_of_cM_ne_zero hB hM
    (u := s' + 1 + i₀) (v := s' + 1 + (i₀ + l)) (by omega) (by omega) (by omega) ne'
  have in1 : s' < a' := by
    rcases item_side hpos' hs' with h | h
    · exact h
    · omega
  have in2 : b' ≤ s' + n := by
    rcases item_side hpos' hsn' with h | h
    · omega
    · exact h
  have ab' := hpos'.lt
  obtain ⟨D', hD'⟩ := exists_itemOf hB hpos' hbB
  set l' := b' - a' with hl'
  set I' : Fin n := ⟨a' - s' - 1, by omega⟩ with hI'
  set K' : Fin n := ⟨a' - s' - 1 + l', by omega⟩ with hK'
  have ext' : wK w' I' K' = -(chi hD'.connected)⁻¹ := by
    rw [wK_at w' I' K' (x := a') (y := a' + l') (by change a' = s' + 1 + (a' - s' - 1); omega)
      (by change a' + l' = s' + 1 + (a' - s' - 1 + l'); omega)]
    exact hD'.extreme hB hM
  have back : wK w I' K' = wK w' I' K' :=
    agree I' K' (by change a' - s' - 1 ≤ a' - s' - 1 + l'; omega)
      (fun z => by have := z.1; change a' - s' - 1 + l' = a' - s' - 1 + c at this; omega)
  have neA : ent (cM hA hN) (s + 1 + (a' - s' - 1)) (N - (s + 1 + (a' - s' - 1 + l'))) ≠ 0 := by
    have : wK w I' K' ≠ 0 := by rw [back, ext']; exact ne0 _
    exact this
  have ltN : s + n < N := hN ▸ hsn.1
  obtain ⟨a₂, b₂, ha₂, hb₂, hpos₂, -⟩ := exists_item_of_cM_ne_zero hA hN
    (u := s + 1 + (a' - s' - 1)) (v := s + 1 + (a' - s' - 1 + l')) (by omega) (by omega)
    (by omega) neA
  have same := items_nested hpos hpos₂ (by omega) (by omega)
  have ea : a' = s' + 1 + i₀ := by omega
  have el : l' = l := by omega
  have hD'' : ItemOf B a' l D' := el ▸ hD'
  have hchi : chi hD''.connected = chi hD.connected := by
    have e1 := hD''.extreme hB hM
    have e2 : wK w' I K = ent (cM hB hM) a' (M - (a' + l)) :=
      wK_at w' I K (by change a' = s' + 1 + i₀; omega)
        (by change a' + l = s' + 1 + (i₀ + l); omega)
    rw [← e2, extB, ext, neg_inj, _root_.inv_inj] at e1
    exact e1.symm
  obtain ⟨v, hv⟩ := literal_of_wide_at (c := c) (d := d) (e := φ + i₀) hA hN hB hM hD hD'' hcd
    hchi (fun k hk => hU.left k (by omega)) (fun k hk => hU.right k (by omega))
    (fun i j ij jl nc => by
      have h := agree ⟨i₀ + i, by omega⟩ ⟨i₀ + j, by omega⟩ (by change i₀ + i ≤ i₀ + j; omega)
        (fun z => nc (by
          have := z.1
          change i₀ + j = i₀ + i + c at this
          refine ⟨by omega, ?_⟩
          rw [Nat.add_assoc]
          exact z.2))
      rw [wK_at w _ _ (x := a + i) (y := a + j) (by change a + i = s + 1 + (i₀ + i); omega)
          (by change a + j = s + 1 + (i₀ + j); omega),
        wK_at w' _ _ (x := a' + i) (y := a' + j) (by change a' + i = s' + 1 + (i₀ + i); omega)
          (by change a' + j = s' + 1 + (i₀ + j); omega)] at h
      exact h)
  have htr : IsTranslate D D' := ⟨v, hv⟩
  have hDB : ItemOf B a' l D :=
    ⟨hD.connected, hD.span_eq, hD''.one_le, hD''.cut_left, hD''.cut_right,
      fun k hk => by
        rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).1]
        exact hD''.wordX_eq k hk,
      fun k hk => by
        rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).2]
        exact hD''.wordY_eq k hk⟩
  have inv : ∀ (f : PowerSeries HField) {E E' : Diagram} (hE : IsConnectedSkew E)
      (hE' : IsConnectedSkew E'), (∀ k < n, uA hE k = uA hE' k) → ∀ k < n,
      coeff k (f * (uS hE)⁻¹) = coeff k (f * (uS hE')⁻¹) := by
    intro f E E' hE hE' same k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_uS_inv_congr hE hE' same p.2 (by omega)]
  set x₀ := s + 1 + x.val - a with hx₀
  set y₀ := b - (s + 1 + y.val) with hy₀
  have hx₀l : x₀ ≤ l := by
    have := hxy
    omega
  have hy₀l : y₀ ≤ l := by
    have := hxy
    omega
  have h1 := hD.local_block hA hN (x := x₀) (y := y₀) hx₀l hy₀l
  have h2 := hDB.local_block hB hM (x := x₀) (y := y₀) hx₀l hy₀l
  rw [wK_at w x y (x := a + x₀) (y := a + l - y₀) (by omega) (by omega),
    wK_at w' x y (x := a' + x₀) (y := a' + l - y₀) (by omega) (by omega), h1, h2]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [mem_range] at hp hq
  have e1 : coeff (x₀ - p) (hD.nu hA) = coeff (x₀ - p) (hDB.nu hB) :=
    inv _ hA hB hU.left _ (by omega)
  have e2 : coeff (y₀ - q) (hD.mu hA) = coeff (y₀ - q) (hDB.mu hB) :=
    inv _ (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) hU.right _ (by omega)
  rw [e1, e2]

/-! ## The cuts around a varying corner -/

variable {P t : ℕ} {E : Diagram} {hE : IsConnectedSkew E} {hP : span E = P}

/-- **A cut which no corner straddles passes to every window** agreeing off the corners. -/
theorem cut_transfer (w : Window hA hN s n) (v : Window hE hP t n)
    (vis : CornersOnly w v c d φ) (ht : IsCut E t) (htn : IsCut E (t + n)) {r : ℕ}
    (rn : r + 1 < n) (cut : IsCut A (s + 1 + r))
    (straddle : ∀ i k, i ≤ r → r < k → ¬(k = i + c ∧ d ∣ φ + i)) : IsCut E (t + 1 + r) := by
  have ltP : t + n < P := hP ▸ htn.1
  refine by_contra fun nc => ?_
  obtain ⟨a, b, ha, hb, hpos, -⟩ := exists_covering_item hE (u := t + 1 + r) (v := t + 1 + r + 1)
    (by omega) (by omega) (by omega) fun q h1 h2 hc => nc (by
      have e : q = t + 1 + r := by omega
      rwa [e] at hc)
  have in1 : t < a := by
    rcases item_side hpos ht with h | h
    · exact h
    · omega
  have in2 : b ≤ t + n := by
    rcases item_side hpos htn with h | h
    · omega
    · exact h
  have ab := hpos.lt
  have hbP : b < span E := by omega
  obtain ⟨D, hD⟩ := exists_itemOf hE hpos hbP
  set I : Fin n := ⟨a - t - 1, by omega⟩ with hI
  set K : Fin n := ⟨b - t - 1, by omega⟩ with hK
  have ext : wK v I K ≠ 0 := by
    rw [wK_at v I K (x := a) (y := a + (b - a)) (by change a = t + 1 + (a - t - 1); omega)
      (by change a + (b - a) = t + 1 + (b - t - 1); omega)]
    exact hD.extreme_ne_zero hE hP
  have same : wK w I K = wK v I K := by
    by_contra c'
    exact straddle (a - t - 1) (b - t - 1) (by omega) (by omega)
      (vis I K (by rw [Fin.le_def]; change a - t - 1 ≤ b - t - 1; omega)
        (by rwa [Matrix.sub_apply, sub_ne_zero]))
  have zero : wK w I K = 0 := by
    have : s + n ≤ N := w.le
    exact cM_eq_zero_of_cut hA hN cut (i := s + 1 + (a - t - 1)) (j := s + 1 + (b - t - 1))
      (by omega) (by omega) (by omega)
  exact ext (same ▸ zero)

/-- A varying corner whose entry on `A` is nonzero is cut on both sides on `A`. -/
private theorem own_cuts (w : Window hA hN s n) (w' : Window hB hM s' n)
    (hU : CommonUnits hA hB n) (hcd : c < d) (vis : CornersOnly w w' c d φ)
    (hs : IsCut A s) (hsn : IsCut A (s + n)) (hs' : IsCut B s') (hsn' : IsCut B (s' + n))
    {x y : Fin n} (hxy : y.val = x.val + c) (ne : wK w x y ≠ wK w' x y) (nz : wK w x y ≠ 0) :
    (0 < x.val → IsCut A (s + x.val)) ∧ (y.val + 1 < n → IsCut A (s + 1 + y.val)) := by
  have ltN : s + n < N := hN ▸ hsn.1
  have xn := x.isLt
  have yn := y.isLt
  -- no cut inside the corner
  have inside : ∀ q, s + 1 + x.val ≤ q → q < s + 1 + y.val → ¬IsCut A q := by
    intro q h1 h2 cut
    exact nz (cM_eq_zero_of_cut hA hN cut h1 h2 (by omega))
  have wide : ∀ u v, s + x.val ≤ u → u < v → 1 ≤ u → v ≤ s + n →
      (∀ q, u ≤ q → q < v → ¬IsCut A q) → u ≤ s + 1 + x.val → s + 1 + y.val ≤ v →
      c < v - u → False := by
    intro u v _ uv u1 vn nc ux vy wd
    obtain ⟨a, b, ha, hb, hpos, hbA⟩ := exists_covering_item hA u1 uv (by omega) nc
    have in1 : s < a := by
      rcases item_side hpos hs with h | h
      · exact h
      · omega
    have in2 : b ≤ s + n := by
      rcases item_side hpos hsn with h | h
      · omega
      · exact h
    exact ne (eq_of_wide_item w w' hU hcd vis hs hsn hs' hsn' hpos hbA in1 in2 (by omega) x y
      (by omega) (by omega) (by omega))
  constructor
  · intro x0
    refine by_contra fun nc => ?_
    refine wide (s + x.val) (s + 1 + y.val) le_rfl (by omega) (by omega) (by omega)
      (fun q h1 h2 cut => ?_) (by omega) le_rfl (by omega)
    rcases eq_or_lt_of_le h1 with h | h
    · exact nc (h ▸ cut)
    · exact inside q (by omega) h2 cut
  · intro yn'
    refine by_contra fun nc => ?_
    refine wide (s + 1 + x.val) (s + 1 + y.val + 1) (by omega) (by omega) (by omega) (by omega)
      (fun q h1 h2 cut => ?_) le_rfl (by omega) (by omega)
    rcases eq_or_lt_of_le (show q ≤ s + 1 + y.val by omega) with h | h
    · exact nc (h ▸ cut)
    · exact inside q h1 h cut

/-- **The cuts hold on every slab** (`lem:slab-corner`): where a corner varies between two
windows, every window agreeing with both off the corners is cut on both sides of it. -/
theorem corner_cuts (w : Window hA hN s n) (w' : Window hB hM s' n) (hU : CommonUnits hA hB n)
    (hcd : c < d) (vis : CornersOnly w w' c d φ) (hs : IsCut A s) (hsn : IsCut A (s + n))
    (hs' : IsCut B s') (hsn' : IsCut B (s' + n)) {x y : Fin n} (hxy : y.val = x.val + c)
    (dx : d ∣ φ + x.val) (ne : wK w x y ≠ wK w' x y) (v : Window hE hP t n)
    (vis₁ : CornersOnly w v c d φ) (vis₂ : CornersOnly w' v c d φ) (ht : IsCut E t)
    (htn : IsCut E (t + n)) : IsCut E (t + x.val) ∧ IsCut E (t + 1 + y.val) := by
  have xn := x.isLt
  have yn := y.isLt
  -- no corner straddles the two cuts
  have spaced : ∀ i, d ∣ φ + i → ∀ j, i < j → d ∣ φ + j → d ≤ j - i := by
    intro i di j ij dj
    have := Nat.dvd_sub dj di
    rw [show φ + j - (φ + i) = j - i by omega] at this
    exact Nat.le_of_dvd (by omega) this
  have right : ∀ i k, i ≤ y.val → y.val < k → ¬(k = i + c ∧ d ∣ φ + i) := by
    rintro i k h1 h2 ⟨rfl, di⟩
    have := spaced x.val dx i (by omega) di
    omega
  have left : 0 < x.val → ∀ i k, i ≤ x.val - 1 → x.val - 1 < k → ¬(k = i + c ∧ d ∣ φ + i) := by
    rintro x0 i k h1 h2 ⟨rfl, di⟩
    have := spaced i di x.val (by omega) dx
    omega
  -- one of the two words has a nonzero entry there
  have key : ∀ {M N s s' : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = N}
      {hB : IsConnectedSkew B} {hM : span B = M} (w : Window hA hN s n)
      (w' : Window hB hM s' n), CommonUnits hA hB n → CornersOnly w w' c d φ →
      CornersOnly w v c d φ → IsCut A s → IsCut A (s + n) → IsCut B s' → IsCut B (s' + n) →
      wK w x y ≠ wK w' x y → wK w x y ≠ 0 → IsCut E (t + x.val) ∧ IsCut E (t + 1 + y.val) := by
    intro M N s s' A B hA hN hB hM w w' hU vis vis₁ hs hsn hs' hsn' ne nz
    obtain ⟨c1, c2⟩ := own_cuts w w' hU hcd vis hs hsn hs' hsn' hxy ne nz
    constructor
    · rcases Nat.eq_zero_or_pos x.val with x0 | x0
      · rwa [x0, Nat.add_zero]
      have cut : IsCut A (s + 1 + (x.val - 1)) := by
        rw [show s + 1 + (x.val - 1) = s + x.val by omega]
        exact c1 x0
      have := cut_transfer w v vis₁ ht htn (r := x.val - 1) (by omega) cut (left x0)
      rwa [show t + 1 + (x.val - 1) = t + x.val by omega] at this
    · rcases eq_or_lt_of_le (show y.val + 1 ≤ n by omega) with yl | yl
      · rwa [show t + 1 + y.val = t + n by omega]
      exact cut_transfer w v vis₁ ht htn yl (c2 yl) right
  by_cases nz : wK w x y = 0
  · have vis' : CornersOnly w' w c d φ := fun i j ij h => vis i j ij (by
      rw [Matrix.sub_apply] at h ⊢
      exact fun z => h (sub_eq_zero.2 (sub_eq_zero.1 z).symm))
    exact key w' w ⟨fun k hk => (hU.left k hk).symm, fun k hk => (hU.right k hk).symm⟩ vis' vis₂
      hs' hsn' hs hsn ne.symm fun z => ne (nz.trans z.symm)
  · exact key w w' hU vis vis₁ hs hsn hs' hsn' ne nz

end SkewExistenceAyb.Slab
