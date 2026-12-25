/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Width
import SkewExistenceAyb.Boundary.LowerMatch
import SkewExistenceAyb.Boundary.Half
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Boundary.LocalBlock
import SkewExistenceAyb.Algebra.HeadRank

/-!
# The surviving corner

`lem:slab-corner`.  Two connected words `A`, `B` of span `N` whose individual kernels have equal
inclusive upper triangles except possibly at the corners `(x, x + c)`, `d ∣ x`, with
`0 < c < d`: this is `CornerPair`.

* `CornerPair.item_of_wide`: a positive item of width above `c` is an item of the other word with
  the same monic.
* `CornerPair.literal_of_wide`: with common units through its width, the two intrinsic words are
  translates.
* `CornerPair.cuts`: where a corner carries an item of width `c`, both cuts hold on the other word.
* `corner_factor`: `eq:corner-factor`, on any board of `lem:head-rank` with one visible
  difference.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N c d : ℕ} {A B : Diagram}

/-- Two words of span `N` whose inclusive upper triangles differ only at the corners
`(x, x + c)` with `d ∣ x`. -/
structure CornerPair (A B : Diagram) (N c d : ℕ) : Prop where
  left : IsConnectedSkew A
  right : IsConnectedSkew B
  span_left : span A = N
  span_right : span B = N
  c_pos : 0 < c
  c_lt : c < d
  upper : ∀ i j, i ≤ j → j ≤ N → ¬(j = i + c ∧ d ∣ i) →
    ent (cM left span_left) i (N - j) = ent (cM right span_right) i (N - j)

namespace CornerPair

theorem symm (h : CornerPair A B N c d) : CornerPair B A N c d :=
  ⟨h.right, h.left, h.span_right, h.span_left, h.c_pos, h.c_lt,
    fun i j hij hj hne => (h.upper i j hij hj hne).symm⟩

/-- A positive item is determined by any item containing it. -/
private theorem item_eq_of_le {X Y : ℕ → ℤ} {a b a' b' : ℕ} (h : IsPositiveItem X Y a b)
    (h' : IsPositiveItem X Y a' b') (ha : a' ≤ a) (hb : b ≤ b') : a' = a ∧ b' = b := by
  have e : a' = a := by
    by_contra hne
    have h1 := h'.above (a - 1) (by omega) (by have := h.lt; omega)
    rw [h.cut] at h1
    exact lt_irrefl _ h1
  subst e
  exact ⟨rfl, (IsPositiveItem.end_unique h' h)⟩

/-- **Wider items match**: an item of `A` of width above `c` is an item of `B` with the same
endpoints and monic. -/
theorem item_of_wide (h : CornerPair A B N c d) {a l : ℕ} {D : Diagram} (hD : ItemOf A a l D)
    (hpos : IsPositiveItem (wordX A) (wordY A) a (a + l)) (hl : c < l) :
    ∃ D', ∃ hD' : ItemOf B a l D', IsPositiveItem (wordX B) (wordY B) a (a + l) ∧
      chi hD'.connected = chi hD.connected := by
  have hlt : a + l < N := h.span_left ▸ hD.lt_span
  have ha1 := hD.one_le
  -- the extreme is nonzero and not exceptional
  have ext : ent (cM h.right h.span_right) a (N - (a + l)) ≠ 0 := by
    rw [← h.upper a (a + l) (by omega) (by omega) (fun k => by omega)]
    exact hD.extreme_ne_zero h.left h.span_left
  obtain ⟨a', b', ha', hb', hposB, hbN⟩ := exists_item_of_cM_ne_zero h.right h.span_right
    (u := a) (v := a + l) ha1 (by omega) hlt ext
  obtain ⟨D', hD'⟩ := exists_itemOf h.right hposB hbN
  have hab : a' + (b' - a') = b' := by have := hposB.lt; omega
  have hbN' : b' < N := h.span_right ▸ hbN
  have extA : ent (cM h.left h.span_left) a' (N - b') ≠ 0 := by
    have := hposB.lt
    rw [h.upper a' b' (by omega) (by omega) (fun k => by omega)]
    have := hD'.extreme_ne_zero h.right h.span_right
    rwa [hab] at this
  obtain ⟨a'', b'', ha'', hb'', hposA, -⟩ := exists_item_of_cM_ne_zero h.left h.span_left
    (u := a') (v := b') hposB.one_le hposB.lt hbN' extA
  obtain ⟨e1, e2⟩ := item_eq_of_le hpos hposA (by omega) (by omega)
  have ea : a' = a := by omega
  have eb : b' = a + l := by omega
  subst ea
  have el : b' - a' = l := by omega
  rw [el] at hD'
  refine ⟨D', hD', eb ▸ hposB, ?_⟩
  have h1 := hD.extreme h.left h.span_left
  have h2 := hD'.extreme h.right h.span_right
  rw [h.upper a' (a' + l) (by omega) (by omega) (fun k => by omega), h2] at h1
  exact inv_injective (neg_injective h1)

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

/-- **Wider items are literal**: with common ambient units through its width, the intrinsic words
of a matched item of width above `c` are translates. -/
theorem literal_of_wide (h : CornerPair A B N c d) {a l : ℕ} {D D' : Diagram}
    (hD : ItemOf A a l D) (hD' : ItemOf B a l D') (hl : c < l)
    (hchi : chi hD'.connected = chi hD.connected)
    (hU : ∀ k ≤ l, uA h.left k = uA h.right k)
    (hUr : ∀ k ≤ l, uA (isConnectedSkew_rotate h.left) k
      = uA (isConnectedSkew_rotate h.right) k) :
    ∃ v, D' = SkewGluing.translate v D := by
  have hlt : a + l < N := h.span_left ▸ hD.lt_span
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
      - uA (isConnectedSkew_rotate hD'.connected) m = -(uA hD.connected m - uA hD'.connected m) := by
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
  have nuNe : coeff t (hD.nu h.left) ≠ coeff t (hD'.nu h.right) := by
    refine coeff_gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_eq_one _) (constantCoeff_uS_eq_one _)
    · rw [cS, cS, hbelow k hk]
    · rw [cS, cS, hU k (by omega)]
  have muNe : coeff t (hD.mu h.left) ≠ coeff t (hD'.mu h.right) := by
    refine coeff_gauge_ne (fun k hk => ?_) (by rwa [cS, cS]) (fun k hk => ?_)
      (constantCoeff_uS_eq_one _) (constantCoeff_uS_eq_one _)
    · rw [cS, cS, rbelow k hk]
    · rw [cS, cS, hUr k (by omega)]
  have hchi0 : (chi hD.connected)⁻¹ ≠ 0 := inv_ne_zero (chi_ne_zero _)
  -- the two borders differ, so both sit at exceptional corners
  have col : l - t = c ∧ d ∣ a + t := by
    by_contra hc
    have e := h.upper (a + t) (a + l) (by omega) (by omega)
      (fun k => hc ⟨by omega, k.2⟩)
    rw [hD.closing_col h.left h.span_left htl, hD'.closing_col h.right h.span_right htl, hchi,
      neg_inj] at e
    exact nuNe (mul_right_cancel₀ hchi0 e)
  have row : d ∣ a := by
    by_contra hc
    have e := h.upper a (a + l - t) (by omega) (by omega) (fun k => hc k.2)
    rw [hD.opening_row h.left h.span_left htl, hD'.opening_row h.right h.span_right htl, hchi,
      neg_inj] at e
    exact muNe (mul_right_cancel₀ hchi0 e)
  have hdt : d ∣ t := (Nat.dvd_add_right row).1 col.2
  have := Nat.le_of_dvd ht0 hdt
  have := h.c_lt
  omega

/-- **The cuts hold on every copy**: where `A` has an item of width `c` at a corner, `B` is cut at
both its ends. -/
theorem cuts (h : CornerPair A B N c d) {z : ℕ} {D : Diagram} (hD : ItemOf A z c D)
    (hz : d ∣ z) : IsCut B (z - 1) ∧ IsCut B (z + c) := by
  have hlt : z + c < N := h.span_left ▸ hD.lt_span
  have hz1 := hD.one_le
  have hc := h.c_pos
  have hcd := h.c_lt
  have hzd : d ≤ z := Nat.le_of_dvd hz1 hz
  -- an item of `B` crossing a cut of `A` is an exceptional corner containing the cut
  have cross : ∀ c0, IsCut A c0 → 1 ≤ c0 → c0 < N → ¬IsCut B c0 →
      ∃ x, d ∣ x ∧ x ≤ c0 ∧ c0 < x + c := by
    intro c0 hcutA h1 h2 hnB
    have h3 : c0 + 1 < N := by
      refine lt_of_le_of_ne h2 fun e => hnB ?_
      have hcw := closedWord_wordX_wordY h.right
      have h4 : c0 = span B - 1 := by rw [h.span_right]; omega
      exact ⟨by rw [h.span_right]; exact h2, h4 ▸ hcw.height_pred⟩
    obtain ⟨a', b', ha', hb', hpos, hbN⟩ := exists_covering_item h.right (u := c0) (v := c0 + 1) h1
      (by omega) (by rw [h.span_right]; exact h3) (fun c' k1 k2 => by
        obtain rfl : c' = c0 := by omega
        exact hnB)
    obtain ⟨E, hE⟩ := exists_itemOf h.right hpos hbN
    have hbN' : b' < N := h.span_right ▸ hbN
    have hab : a' + (b' - a') = b' := by have := hpos.lt; omega
    have hne : ent (cM h.right h.span_right) a' (N - b') ≠ 0 := by
      have := hE.extreme_ne_zero h.right h.span_right
      rwa [hab] at this
    have hzero : ent (cM h.left h.span_left) a' (N - b') = 0 :=
      cM_eq_zero_of_cut h.left h.span_left hcutA (by omega) (by omega) (by omega)
    have hexc : b' = a' + c ∧ d ∣ a' := by
      by_contra k
      exact hne (hzero ▸ (h.upper a' b' (by omega) (by omega) k).symm)
    exact ⟨a', hexc.2, ha', by omega⟩
  constructor
  · by_contra hn
    obtain ⟨x, hx, h1, h2⟩ := cross (z - 1) hD.cut_left (by omega) (by omega) hn
    have := Nat.le_of_dvd (by omega : 0 < z - x) (Nat.dvd_sub hz hx)
    omega
  · by_contra hn
    obtain ⟨x, hx, h1, h2⟩ := cross (z + c) hD.cut_right (by omega) (by omega) hn
    have := Nat.le_of_dvd (by omega : 0 < x - z) (Nat.dvd_sub hx hz)
    omega

end CornerPair

/-- **`eq:corner-factor`.**  On a board of `lem:head-rank` whose visible difference vanishes away
from the single position `(z, w)`, the difference has rank at most one, so it factors through that
corner. -/
theorem corner_factor {K : Type*} [Field K] {n : ℕ} {T D E LA LB : Matrix (Fin n) (Fin n) K}
    {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}
    (h : HeadRankData T D E LA LB SA PA SB PB H Z c) {z w : Fin n}
    (vis : ∀ i j, i ≤ j → i ∉ H → j ∉ Z → ¬(i = z ∧ j = w) →
      (D * LB * E - D * LA * E) i j = 0)
    {i j : Fin n} (hi : i ∉ H) (hj : j ∉ Z) (hz : z ∉ H) (hw : w ∉ Z) :
    (D * LB * E - D * LA * E) i j * (D * LB * E - D * LA * E) z w
      = (D * LB * E - D * LA * E) i w * (D * LB * E - D * LA * E) z j := by
  set M := D * LB * E - D * LA * E with hM
  have hrank : rectRank M Hᶜ Zᶜ ≤ 1 := by
    have h1 := h.le_completion_rank (Matrix.single z w (M z w)) (fun i j hij hi hj => by
      rw [← hM, Matrix.single_apply]
      split_ifs with c'
      · rw [c'.1, c'.2]
      · exact (vis i j hij hi hj fun k => c' ⟨k.1.symm, k.2.symm⟩).symm)
    have h2 : rectRank (Matrix.single z w (M z w)) Hᶜ Zᶜ ≤ 1 := by
      unfold rectRank
      have : (Matrix.single z w (M z w)).submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
          (Subtype.val : (Zᶜ : Finset _) → Fin n)
          = vecMulVec (fun a : (Hᶜ : Finset _) => if (a : Fin n) = z then M z w else 0)
              (fun b : (Zᶜ : Finset _) => if (b : Fin n) = w then 1 else 0) := by
        ext a b
        rw [submatrix_apply, Matrix.single_apply, vecMulVec_apply]
        by_cases ha : (a : Fin n) = z
        swap
        · rw [ite_eq_right ha, zero_mul]
          exact ite_eq_right fun k => ha k.1.symm
        by_cases hb : (b : Fin n) = w
        swap
        · rw [ite_eq_right hb, mul_zero]
          exact ite_eq_right fun k => hb k.2.symm
        rw [ite_eq_left ha, ite_eq_left hb, mul_one]
        exact ite_eq_left ⟨ha.symm, hb.symm⟩
      rw [this]
      exact rank_vecMulVec_le _ _
    exact h.head_rank_le.trans (h1.trans h2)
  by_contra hne
  have hdet : (M.submatrix (![i, z] : Fin 2 → Fin n) (![j, w] : Fin 2 → Fin n)).det ≠ 0 := by
    rw [det_fin_two]
    simp only [submatrix_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    exact sub_ne_zero.2 hne
  have h2 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  have mem1 : ∀ k : Fin 2, (![i, z] : Fin 2 → Fin n) k ∈ Hᶜ := fun k => by
    fin_cases k
    exacts [mem_compl.2 hi, mem_compl.2 hz]
  have mem2 : ∀ k : Fin 2, (![j, w] : Fin 2 → Fin n) k ∈ Zᶜ := fun k => by
    fin_cases k
    exacts [mem_compl.2 hj, mem_compl.2 hw]
  have h3 := rank_submatrix_le (M.submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
    (Subtype.val : (Zᶜ : Finset _) → Fin n)) (fun k => ⟨_, mem1 k⟩) (fun k => ⟨_, mem2 k⟩)
  have h4 : (M.submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
      (Subtype.val : (Zᶜ : Finset _) → Fin n)).submatrix (fun k => ⟨_, mem1 k⟩)
      (fun k => ⟨_, mem2 k⟩)
      = M.submatrix (![i, z] : Fin 2 → Fin n) (![j, w] : Fin 2 → Fin n) := rfl
  rw [h4, h2, Fintype.card_fin] at h3
  unfold rectRank at hrank
  omega

end SkewExistenceAyb
