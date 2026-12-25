/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SmallRes.SlabCornerFull

/-!
# The surviving corner, on two slab squares

`lem:slab-corner` with every hypothesis local to the two slabs.  The two words may have different
spans and the slabs sit at independent positions `s`, `s'`.  Each slab is bounded by actual cuts,
the lower units agree through the slab width, and the inclusive upper triangles of the two slab
squares agree except at corners `(x, x + c)` with `D ∣ φ + x`, in the coordinates of the slab.
-/

namespace SkewExistenceAyb.SmallRes

open SkewGluing SkewRestorationClock.Words Finset Matrix SkewExistenceAyb.Slab Components
open PowerSeries (coeff)

variable {N M c Dv φ n s s' : ℕ} {A B : Diagram}

/-- Two cut slabs of width `n` whose squares have the same inclusive upper triangle except at the
corners `(x, x + c)`, `Dv ∣ φ + x`. -/
structure LocalPair (hA : IsConnectedSkew A) (hN : span A = N) (hB : IsConnectedSkew B)
    (hM : span B = M) (s s' n c Dv φ : ℕ) : Prop where
  left : CutSlab A N s n
  right : CutSlab B M s' n
  c_pos : 0 < c
  c_lt : c < Dv
  upper : ∀ i j, i ≤ j → j < n → ¬(j = i + c ∧ Dv ∣ φ + i) →
    ent (cM hA hN) (s + 1 + i) (N - (s + 1 + j))
      = ent (cM hB hM) (s' + 1 + i) (M - (s' + 1 + j))

variable {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

theorem LocalPair.symm (h : LocalPair hA hN hB hM s s' n c Dv φ) :
    LocalPair hB hM hA hN s' s n c Dv φ :=
  ⟨h.right, h.left, h.c_pos, h.c_lt, fun i j h1 h2 h3 => (h.upper i j h1 h2 h3).symm⟩

/-- An item which reaches a cut slab lies inside it. -/
lemma CutSlab.inside (h : CutSlab A N s n) (hA : IsConnectedSkew A) (hN : span A = N) {a b : ℕ}
    (hpos : IsPositiveItem (wordX A) (wordY A) a b) (hsb : s < b) (ha : a ≤ s + n) :
    s < a ∧ b ≤ s + n := by
  have hcut : ∀ p, IsCut A p → a ≤ p → p < b → False := by
    intro p hp h1 h2
    have h3 := hpos.above p h1 h2
    have h4 : heightB A p = 1 := hp.2
    unfold heightB at h4
    omega
  constructor
  · by_contra hsa
    rcases h.left with e | e
    · have := hpos.one_le
      omega
    · exact hcut s e (by omega) hsb
  · by_contra hbs
    rcases h.right with e | e
    · have h3 := hpos.above N (by omega) (by omega)
      have h4 := (closedWord_wordX_wordY hA).height_span
      rw [hN] at h4
      omega
    · exact hcut _ e ha (by omega)

/-- The opening of a word is a cut. -/
lemma isCut_zero (hA : IsConnectedSkew A) (hN : span A = N) (h0 : 0 < N) : IsCut A 0 := by
  have hc := (closedWord_wordX_wordY hA).cap_zero
  refine ⟨hN ▸ h0, ?_⟩
  unfold heightB
  rw [wordHeight_zero, hc.1, hc.2]
  norm_num

private theorem item_eq_of_le {X Y : ℕ → ℤ} {a b a' b' : ℕ} (h : IsPositiveItem X Y a b)
    (h' : IsPositiveItem X Y a' b') (ha : a' ≤ a) (hb : b ≤ b') : a' = a ∧ b' = b := by
  have e : a' = a := by
    by_contra hne
    have h1 := h'.above (a - 1) (by omega) (by have := h.lt; omega)
    rw [h.cut] at h1
    exact lt_irrefl _ h1
  subst e
  exact ⟨rfl, (IsPositiveItem.end_unique h' h)⟩

/-- With agreement of the ambient units through `l`, the gauge `ν` of an item sees the first
difference of the intrinsic inputs. -/
private theorem coeff_gauge_ne {f g u v : PowerSeries HField} {t : ℕ}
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
  have e2 : coeff t ((f - g) * u⁻¹) = coeff t (f - g) := by
    rw [PowerSeries.coeff_mul, sum_eq_single (t, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hu,
        inv_one, mul_one]
    · intro p hp hne'
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h1 : p.1 < t := by
        refine lt_of_le_of_ne (by omega) fun c => hne' (Prod.ext c (by simp only; omega))
      rw [map_sub, hfg p.1 h1, sub_self, zero_mul]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero t)) hn
  refine hne (sub_eq_zero.1 ?_)
  rw [← map_sub, ← e2, sub_mul, map_sub, e, e1, sub_self]

private theorem constantCoeff_uS_eq_one {D : Diagram} (hD : IsConnectedSkew D) :
    PowerSeries.constantCoeff (uS hD) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]

private lemma coeff_mul_inv_congr (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : ∀ k < n, uA hA k = uA hB k) (f : PowerSeries HField) {k : ℕ} (hk : k < n) :
    coeff k (f * (uS hA)⁻¹) = coeff k (f * (uS hB)⁻¹) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [coeff_uS_inv_congr hA hB h p.2 (by omega)]

/-- **Wider pieces match**: an item of the first slab of width above `c` is an item of the second
at the same place in the slab, with the same monic. -/
theorem LocalPair.item_of_wide (h : LocalPair hA hN hB hM s s' n c Dv φ) {a l : ℕ} {D : Diagram}
    (hD : ItemOf A a l D) (hpos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (hl : c < l)
    (hsa : s < a) (han : a + l ≤ s + n) :
    ∃ D', ∃ hD' : ItemOf B (s' + 1 + (a - s - 1)) l D', chi hD'.connected = chi hD.connected := by
  obtain ⟨r, rfl⟩ : ∃ r, a = s + 1 + r := ⟨a - s - 1, by omega⟩
  rw [show s + 1 + r - s - 1 = r by omega]
  have hrl : r + l < n := by omega
  have e0 := h.upper r (r + l) (by omega) hrl (fun k => by omega)
  rw [show s + 1 + (r + l) = s + 1 + r + l by omega,
    show s' + 1 + (r + l) = s' + 1 + r + l by omega] at e0
  have ext : ent (cM hB hM) (s' + 1 + r) (M - (s' + 1 + r + l)) ≠ 0 := by
    rw [← e0]
    exact hD.extreme_ne_zero hA hN
  have hsn' := h.right.le
  have hlt : s' + 1 + r + l < M := lt_of_le_of_ne (by omega) fun e => ext (by
    rw [e, Nat.sub_self]
    exact ent_cM_col_zero hB hM _)
  obtain ⟨a', b', ha', hb', hposB, hbM⟩ := exists_item_of_cM_ne_zero hB hM
    (u := s' + 1 + r) (v := s' + 1 + r + l) (by omega) (by omega) hlt ext
  obtain ⟨sa', bn'⟩ := h.right.inside hB hM hposB (by omega) (by omega)
  obtain ⟨p, rfl⟩ : ∃ p, a' = s' + 1 + p := ⟨a' - s' - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b' = s' + 1 + q := ⟨b' - s' - 1, by have := hposB.lt; omega⟩
  obtain ⟨D', hD'⟩ := exists_itemOf hB hposB hbM
  have hpq := hposB.lt
  have hab : s' + 1 + p + (s' + 1 + q - (s' + 1 + p)) = s' + 1 + q := by omega
  have extB : ent (cM hB hM) (s' + 1 + p) (M - (s' + 1 + q)) ≠ 0 := by
    have := hD'.extreme_ne_zero hB hM
    rwa [hab] at this
  have e1 := h.upper p q (by omega) (by omega) (fun k => by omega)
  have extA : ent (cM hA hN) (s + 1 + p) (N - (s + 1 + q)) ≠ 0 := e1 ▸ extB
  have hsn := h.left.le
  have hqN : s + 1 + q < N := lt_of_le_of_ne (by omega) fun e => extA (by
    rw [e, Nat.sub_self]
    exact ent_cM_col_zero hA hN _)
  obtain ⟨a'', b'', ha'', hb'', hposA, -⟩ := exists_item_of_cM_ne_zero hA hN
    (u := s + 1 + p) (v := s + 1 + q) (by omega) (by omega) hqN extA
  obtain ⟨f1, f2⟩ := item_eq_of_le hpos hposA (by omega) (by omega)
  have ep : p = r := by omega
  have eq : q = r + l := by omega
  subst ep eq
  have el : s' + 1 + (p + l) - (s' + 1 + p) = l := by omega
  rw [el] at hD'
  refine ⟨D', hD', ?_⟩
  have h1 := hD.extreme hA hN
  have h2 := hD'.extreme hB hM
  rw [show s' + 1 + p + l = s' + 1 + (p + l) by omega, ← e1,
    show s + 1 + (p + l) = s + 1 + p + l by omega, h1] at h2
  exact inv_injective (neg_injective h2.symm)

/-- **Wider pieces are literal**: with common units through the slab width, the two intrinsic
words of an item matched with the same monic are translates. -/
theorem LocalPair.literal_of_wide (h : LocalPair hA hN hB hM s s' n c Dv φ)
    (hU : CommonUnits hA hB n) {a l r : ℕ} {D D' : Diagram} (ha : a = s + 1 + r)
    (hrl : r + l < n) (hD : ItemOf A a l D) (hD' : ItemOf B (s' + 1 + r) l D')
    (hchi : chi hD'.connected = chi hD.connected) :
    ∃ v, D' = SkewGluing.translate v D := by
  have hUl : ∀ k ≤ l, uA hA k = uA hB k := fun k hk => hU.left k (by omega)
  have hUr : ∀ k ≤ l, uA (isConnectedSkew_rotate hA) k = uA (isConnectedSkew_rotate hB) k :=
    fun k hk => hU.right k (by omega)
  have hlt : a + l < N := hN ▸ hD.lt_span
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
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun e => htne (by rw [e, uA_zero, uA_zero])
  have h2t : 2 * t < l := by
    have := eq_half hD.connected hD'.connected hschur
      (fun ⟨v, hv⟩ => hne ⟨v, hv⟩) ht0 hbelow htne
    rwa [hD.span_eq] at this
  have htl : t ≤ l := by omega
  -- the turned inputs first differ at the same index
  have paired : ∀ m ≤ t, pairedW hD.connected m = pairedW hD'.connected m := fun m hm =>
    paired_input hD.connected hD'.connected hschur (by rw [hD.span_eq]; omega)
  have rot : ∀ m ≤ t, uA (isConnectedSkew_rotate hD.connected) m
      - uA (isConnectedSkew_rotate hD'.connected) m = -(uA hD.connected m - uA hD'.connected m)
          := by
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
      ≠ uA (isConnectedSkew_rotate hD'.connected) t := fun e => by
    have := rot t le_rfl
    rw [e, sub_self, eq_comm, neg_eq_zero, sub_eq_zero] at this
    exact htne this
  have cS : ∀ {E : Diagram} (hE : IsConnectedSkew E) k, coeff k (uS hE) = uA hE k := fun hE k => by
    rw [uS, PowerSeries.coeff_mk]
  have nuNe : coeff t (hD.nu hA) ≠ coeff t (hD'.nu hB) := by
    refine coeff_gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_eq_one _) (constantCoeff_uS_eq_one _)
    · rw [cS, cS, hbelow k hk]
    · rw [cS, cS, hUl k (by omega)]
  have muNe : coeff t (hD.mu hA) ≠ coeff t (hD'.mu hB) := by
    refine coeff_gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_eq_one _) (constantCoeff_uS_eq_one _)
    · rw [cS, cS, rbelow k hk]
    · rw [cS, cS, hUr k (by omega)]
  have hchi0 : (chi hD.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero _)
  -- the two borders differ, so both sit at exceptional corners
  have col : l - t = c ∧ Dv ∣ φ + (r + t) := by
    by_contra hc
    have e := h.upper (r + t) (r + l) (by omega) hrl (fun k => hc ⟨by omega, k.2⟩)
    rw [show s + 1 + (r + t) = a + t by omega, show s + 1 + (r + l) = a + l by omega,
      show s' + 1 + (r + t) = s' + 1 + r + t by omega,
      show s' + 1 + (r + l) = s' + 1 + r + l by omega,
      hD.closing_col hA hN htl, hD'.closing_col hB hM htl, hchi, neg_inj] at e
    exact nuNe (mul_right_cancel₀ hchi0 e)
  have row : Dv ∣ φ + r := by
    by_contra hc
    have e := h.upper r (r + l - t) (by omega) (by omega) (fun k => hc k.2)
    rw [show s + 1 + r = a by omega, show s + 1 + (r + l - t) = a + l - t by omega,
      show s' + 1 + (r + l - t) = s' + 1 + r + l - t by omega,
      hD.opening_row hA hN htl, hD'.opening_row hB hM htl, hchi, neg_inj] at e
    exact muNe (mul_right_cancel₀ hchi0 e)
  have hdt : Dv ∣ t := (Nat.dvd_add_right row).1 (by rw [add_assoc]; exact col.2)
  have := Nat.le_of_dvd ht0 hdt
  have := h.c_lt
  omega

/-- **The cuts hold on every copy**: where the first slab has an item of width `c` at a corner,
the second is cut at both ends of the corresponding place (its far end may be the end of the
word). -/
theorem LocalPair.cuts (h : LocalPair hA hN hB hM s s' n c Dv φ) {i : ℕ} {D : Diagram}
    (hic : i + c < n) (hD : ItemOf A (s + 1 + i) c D) (hdi : Dv ∣ φ + i) :
    IsCut B (s' + i) ∧ (IsCut B (s' + 1 + i + c) ∨ s' + 1 + i + c = M) := by
  have hc := h.c_pos
  have hcD := h.c_lt
  have hsn := h.left.le
  have hsn' := h.right.le
  -- an item of the second word crossing a cut of the first is a corner containing the cut
  have cross : ∀ p0, IsCut A (s + p0) → 0 < p0 → p0 < n → ¬IsCut B (s' + p0) →
      ∃ x, Dv ∣ φ + x ∧ x + 1 ≤ p0 ∧ p0 < x + 1 + c := by
    intro p0 hcutA h1 h2 hnB
    have h3 : s' + p0 + 1 < M := by
      refine lt_of_le_of_ne (by omega) fun e => hnB ?_
      have hcw := closedWord_wordX_wordY hB
      have h4 : s' + p0 = span B - 1 := by rw [hM]; omega
      exact ⟨by rw [hM]; omega, h4 ▸ hcw.height_pred⟩
    obtain ⟨a', b', ha', hb', hpos, hbM⟩ := exists_covering_item hB (u := s' + p0)
      (v := s' + p0 + 1) (by omega) (by omega) (by rw [hM]; exact h3) (fun c' k1 k2 => by
        obtain rfl : c' = s' + p0 := by omega
        exact hnB)
    obtain ⟨sa, bn⟩ := h.right.inside hB hM hpos (by omega) (by omega)
    obtain ⟨p, rfl⟩ : ∃ p, a' = s' + 1 + p := ⟨a' - s' - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, b' = s' + 1 + q := ⟨b' - s' - 1, by have := hpos.lt; omega⟩
    obtain ⟨E, hE⟩ := exists_itemOf hB hpos hbM
    have hpq := hpos.lt
    have hab : s' + 1 + p + (s' + 1 + q - (s' + 1 + p)) = s' + 1 + q := by omega
    have hne : ent (cM hB hM) (s' + 1 + p) (M - (s' + 1 + q)) ≠ 0 := by
      have := hE.extreme_ne_zero hB hM
      rwa [hab] at this
    have hzero : ent (cM hA hN) (s + 1 + p) (N - (s + 1 + q)) = 0 :=
      cM_eq_zero_of_cut hA hN hcutA (by omega) (by omega) (by omega)
    have hexc : q = p + c ∧ Dv ∣ φ + p := by
      by_contra k
      exact hne (hzero ▸ (h.upper p q (by omega) (by omega) k).symm)
    exact ⟨p, hexc.2, by omega, by omega⟩
  have hDc : 0 < Dv := by omega
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases h.right.left with e | e
      · rw [e]
        exact isCut_zero hB hM (by omega)
      · simpa using e
    by_contra hn
    have cutA : IsCut A (s + i) := by
      have := hD.cut_left
      rwa [show s + 1 + i - 1 = s + i by omega] at this
    obtain ⟨x, hx, h1, h2⟩ := cross i cutA hi (by omega) hn
    have h3 : Dv ∣ i - x := by
      have := Nat.dvd_sub hdi hx
      rwa [show φ + i - (φ + x) = i - x by omega] at this
    have := Nat.le_of_dvd (by omega) h3
    omega
  · rcases eq_or_lt_of_le (show i + 1 + c ≤ n by omega) with e | hin
    · rcases h.right.right with e' | e'
      · exact Or.inr (by omega)
      · exact Or.inl (by rwa [show s' + 1 + i + c = s' + n by omega])
    refine Or.inl ?_
    by_contra hn
    have cutA : IsCut A (s + (i + 1 + c)) := by
      have := hD.cut_right
      rwa [show s + 1 + i + c = s + (i + 1 + c) by omega] at this
    obtain ⟨x, hx, h1, h2⟩ := cross (i + 1 + c) cutA (by omega) hin
      (by rwa [show s' + (i + 1 + c) = s' + 1 + i + c by omega])
    have h3 : Dv ∣ x - i := by
      have := Nat.dvd_sub hx hdi
      rwa [show φ + x - (φ + i) = x - i by omega] at this
    have := Nat.le_of_dvd (by omega) h3
    omega

/-- **The item at a varying corner**: one of the two slabs has an item of width `c` there. -/
theorem LocalPair.corner_item (h : LocalPair hA hN hB hM s s' n c Dv φ)
    (hU : CommonUnits hA hB n) {i : ℕ} (hic : i + c < n)
    (hne : ent (cM hA hN) (s + 1 + i) (N - (s + 1 + i + c))
      ≠ ent (cM hB hM) (s' + 1 + i) (M - (s' + 1 + i + c))) :
    (∃ D, ItemOf A (s + 1 + i) c D) ∨ ∃ D, ItemOf B (s' + 1 + i) c D := by
  have key : ∀ {N M s s' : ℕ} {A B : Diagram} {hA : IsConnectedSkew A} {hN : span A = N}
      {hB : IsConnectedSkew B} {hM : span B = M} (_ : LocalPair hA hN hB hM s s' n c Dv φ)
      (_ : CommonUnits hA hB n),
      ent (cM hA hN) (s + 1 + i) (N - (s + 1 + i + c))
        ≠ ent (cM hB hM) (s' + 1 + i) (M - (s' + 1 + i + c)) →
      ent (cM hA hN) (s + 1 + i) (N - (s + 1 + i + c)) ≠ 0 →
      ∃ D, ItemOf A (s + 1 + i) c D := by
    intro N M s s' A B hA hN hB hM h hU hne hA0
    have hc := h.c_pos
    have hsn := h.left.le
    have hzN : s + 1 + i + c < N := lt_of_le_of_ne (by omega) fun e => hA0 (by
      rw [e, Nat.sub_self]
      exact ent_cM_col_zero hA hN _)
    obtain ⟨a, b, ha, hb, hpos, hbN⟩ := exists_item_of_cM_ne_zero hA hN
      (u := s + 1 + i) (v := s + 1 + i + c) (by omega) (by omega) hzN hA0
    obtain ⟨sa, bn⟩ := h.left.inside hA hN hpos (by omega) (by omega)
    obtain ⟨D, hD⟩ := exists_itemOf hA hpos hbN
    have hab : a + (b - a) = b := by have := hpos.lt; omega
    rcases eq_or_lt_of_le (show c ≤ b - a by omega) with e | hwide
    · obtain rfl : a = s + 1 + i := by omega
      rw [← e] at hD
      exact ⟨D, hD⟩
    exfalso
    obtain ⟨D', hD', hchi⟩ := h.item_of_wide hD (hab.symm ▸ hpos) hwide sa (by omega)
    obtain ⟨r, hr⟩ : ∃ r, a = s + 1 + r := ⟨a - s - 1, by omega⟩
    have er : a - s - 1 = r := by omega
    rw [er] at hD'
    obtain ⟨v, hv⟩ := h.literal_of_wide hU hr (by omega) hD hD' hchi
    have htr : IsTranslate D D' := ⟨v, hv⟩
    have hDB : ItemOf B (s' + 1 + r) (b - a) D :=
      ⟨hD.connected, hD.span_eq, hD'.one_le, hD'.cut_left, hD'.cut_right,
        fun k hk => by
          rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).1]
          exact hD'.wordX_eq k hk,
        fun k hk => by
          rw [← (words_of_isTranslate hD.connected htr (by rw [hD.span_eq]; exact hk)).2]
          exact hD'.wordY_eq k hk⟩
    have h1 := hD.local_block hA hN (x := s + 1 + i - a) (y := b - (s + 1 + i + c))
      (by omega) (by omega)
    have h2 := hDB.local_block hB hM (x := s + 1 + i - a) (y := b - (s + 1 + i + c))
      (by omega) (by omega)
    rw [show a + (s + 1 + i - a) = s + 1 + i by omega,
      show a + (b - a) - (b - (s + 1 + i + c)) = s + 1 + i + c by omega] at h1
    rw [show s' + 1 + r + (s + 1 + i - a) = s' + 1 + i by omega,
      show s' + 1 + r + (b - a) - (b - (s + 1 + i + c)) = s' + 1 + i + c by omega] at h2
    refine hne ?_
    rw [h1, h2]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    rw [mem_range] at hp hq
    have e1 : coeff (s + 1 + i - a - p) (hD.nu hA) = coeff (s + 1 + i - a - p) (hDB.nu hB) :=
      coeff_mul_inv_congr hA hB hU.left _ (by omega)
    have e2 : coeff (b - (s + 1 + i + c) - q) (hD.mu hA)
        = coeff (b - (s + 1 + i + c) - q) (hDB.mu hB) :=
      coeff_mul_inv_congr (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hB) hU.right _
        (by omega)
    rw [e1, e2]
  by_cases hA0 : ent (cM hA hN) (s + 1 + i) (N - (s + 1 + i + c)) = 0
  · exact Or.inr (key h.symm ⟨fun k hk => (hU.left k hk).symm, fun k hk => (hU.right k hk).symm⟩
      hne.symm fun e => hne (hA0.trans e.symm))
  · exact Or.inl (key h hU hne hA0)

/-- **`lem:slab-corner`.**  On two cut slabs with common lower units through their width, whose
squares have the same inclusive upper triangle except at corners `(x, x + c)`, `Dv ∣ φ + x`:

1. at each varying corner an item of width `c` occurs on one of the slabs, and both cuts hold on
both (the far end of a slab may be the end of the word);
2. a nonzero difference at adjusted length below `Dv` factors through a unique varying corner
(`eq:corner-factor`). -/
theorem slab_corner_local (h : LocalPair hA hN hB hM s s' n c Dv φ) (hU : CommonUnits hA hB n) :
    let w := h.left.window hA hN
    let w' := h.right.window hB hM
    (∀ i j : Fin n, j.val = i.val + c → (wK w - wK w') i j ≠ 0 →
      Dv ∣ φ + i.val ∧
      ((∃ E, ItemOf A (s + 1 + i) c E) ∨ ∃ E, ItemOf B (s' + 1 + i) c E) ∧
      (IsCut A (s + i) ∧ (IsCut A (s + 1 + i + c) ∨ s + 1 + i + c = N)) ∧
      (IsCut B (s' + i) ∧ (IsCut B (s' + 1 + i + c) ∨ s' + 1 + i + c = M))) ∧
    (∀ i j : Fin n, (wK w - wK w') i j ≠ 0 → j.val ≤ i.val + c → i.val + c - j.val < Dv →
      ∃ x y : Fin n, y.val = x.val + c ∧ Dv ∣ φ + x.val ∧ j.val ≤ x.val + c ∧ x.val ≤ i.val ∧
        (wK w - wK w') i j * (wK w - wK w') x y
          = (wK w - wK w') i y * (wK w - wK w') x j ∧
        (wK w - wK w') x y ≠ 0 ∧ (wK w - wK w') i y ≠ 0 ∧ (wK w - wK w') x j ≠ 0 ∧
        ∀ x' : Fin n, Dv ∣ φ + x'.val → j.val ≤ x'.val + c → x'.val ≤ i.val → x' = x) := by
  intro w w'
  have vis : CornersOnly w w' c Dv φ := by
    intro a b hab hdiff
    rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_ne_zero] at hdiff
    by_contra k
    exact hdiff (h.upper _ _ hab b.isLt k)
  refine ⟨fun i j hj hne => ?_, fun i j hne hj hD =>
    (Slab.slab_corner w w' hU vis hne).2 hj hD⟩
  have hjn := j.isLt
  have hic : i.val + c < n := by omega
  have hdi := (vis i j (by rw [Fin.le_def]; omega) hne).2
  rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_ne_zero, hj,
    show s + 1 + (i.val + c) = s + 1 + i.val + c by omega,
    show s' + 1 + (i.val + c) = s' + 1 + i.val + c by omega] at hne
  have item := h.corner_item hU hic hne
  have own : ∀ {N : ℕ} {A : Diagram} {s : ℕ} {E : Diagram}, span A = N →
      ItemOf A (s + 1 + i.val) c E →
      IsCut A (s + i.val) ∧ (IsCut A (s + 1 + i.val + c) ∨ s + 1 + i.val + c = N) := by
    intro N A s E _ hE
    have := hE.cut_left
    exact ⟨by rwa [show s + 1 + i.val - 1 = s + i.val by omega] at this, Or.inl hE.cut_right⟩
  refine ⟨hdi, item, ?_⟩
  rcases item with ⟨E, hE⟩ | ⟨E, hE⟩
  · exact ⟨own hN hE, h.cuts hic hE hdi⟩
  · exact ⟨h.symm.cuts hic hE hdi, own hM hE⟩

/-- **The hypotheses are satisfiable with a varying corner**: the coequal pair of span `7`,
`c = 1`, `Dv = 2`, the slabs of width `2` after position `1`. -/
theorem slab_corner_local_nonvacuous :
    ∃ (A B : Diagram) (hA : IsConnectedSkew A) (hN : span A = 7) (hB : IsConnectedSkew B)
      (hM : span B = 7) (h : LocalPair hA hN hB hM 1 1 2 1 2 2), CommonUnits hA hB 2 ∧
      (wK (h.left.window hA hN) - wK (h.right.window hB hM)) 0 1 ≠ 0 := by
  obtain ⟨A, B, h, -, -, hU, sA, sB, hne⟩ := slab_corner_nonvacuous
  refine ⟨A, B, h.left, h.span_left, h.right, h.span_right,
    ⟨sA, sB, one_pos, one_lt_two, fun i j hij hj hc => ?_⟩, hU, ?_⟩
  · exact h.upper _ _ (by omega) (by have := sA.le; omega) fun k => by
      obtain ⟨k1, k2⟩ := k
      exact hc ⟨by omega, by omega⟩
  · rw [Matrix.sub_apply, wK, wK, of_apply, of_apply, sub_ne_zero]
    exact hne

end SkewExistenceAyb.SmallRes
