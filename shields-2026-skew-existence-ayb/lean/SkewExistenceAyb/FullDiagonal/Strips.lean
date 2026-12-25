/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Aligned
import SkewExistenceAyb.FullDiagonal.CutWords

/-!
# The end strips of the domains, and the letters of the profiles

`shields-2026-skew-existence-ayb.tex`, `subsec:full-ordered`.

* `cM_strip`: two words with equal potentials below `g` from both ends have the same individual
  entries on the intervals which close below `g`.
* `uA_low`: the potentials of grade `k < g` of a word with aligned items involve no letter beyond
  `h_{k+g}`.
* `Lists.letters`: `dh n (Φ v z) = 0` for `n > g + v`.

**Differs from the paper's route.**  The strips are compared through the first difference of the
two words, one of them extended by neutral letters.
-/

namespace SkewExistenceAyb.FullDiagonal

open Finset SkewExistenceAyb SkewExistenceAyb.Placements SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {g H N l d : ℕ} {A D : Diagram}

/-- Every positive item wider than `g` starts and ends on multiples of `g`. -/
def AlignedItems (A : Diagram) (g : ℕ) : Prop :=
  ∀ a l, IsPositiveItem (wordX A) (wordY A) a (a + l) → a + l < span A → g < l → g ∣ a ∧ g ∣ l

/-- A gauge which is one below `g` means equal coefficients below `g`. -/
theorem coeff_of_gauge {K : Type*} [Field K] {P Q : PowerSeries K}
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (h : ∀ s, 0 < s → s < g → coeff s (P * Q⁻¹) = 0) : ∀ m < g, coeff m P = coeff m Q := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ]
  have low : ∀ t < m, coeff t (P * Q⁻¹) = if t = 0 then 1 else 0 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_inv, hP, hQ, inv_one, mul_one]
    · rw [ite_eq_right t0.ne', h t t0 (by omega)]
  have c := (coeff_of_quot hQ m0 low).2
  rwa [h m m0 hm, sub_eq_zero] at c

/-- A word of span `l` is continued by neutral letters to any larger span, with the same
potentials below `l`. -/
theorem exists_extension (hD : IsConnectedSkew D) (hDl : span D = l) (lN : l ≤ N) :
    ∃ (E : Diagram) (hE : IsConnectedSkew E), span E = N ∧
      (∀ k < l, wordX E k = wordX D k ∧ wordY E k = wordY D k) ∧
      ∀ k < l, uA hE k = uA hD k := by
  have cw := closedWord_wordX_wordY hD
  have l0 : 0 < l := hDl ▸ cw.pos
  have last : wordHeight (wordX D) (wordY D) (l - 1) = 1 := hDl ▸ cw.height_pred
  set X' : ℕ → ℤ := fun k => if k < l then wordX D k else if k < N then 0 else 1 with hX
  set Y' : ℕ → ℤ := fun k => if k < l then wordY D k else 0 with hY
  have hh : ∀ k < l, wordHeight X' Y' k = wordHeight (wordX D) (wordY D) k := by
    intro k hk
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp only [hX, hY, ite_eq_left (show i < l by omega)]
  have mid : ∀ k, l - 1 ≤ k → k < N → wordHeight X' Y' k = 1 := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [hh _ (by omega), last]
    | succ k hk ih =>
      intro kN
      rw [wordHeight_succ, ih (by omega), hX, hY]
      simp only [ite_eq_right (show ¬k + 1 < l by omega), ite_eq_left kN, sub_self, add_zero]
  have hword : ClosedWord N X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · simpa [hX, hY, l0] using cw.cap_zero
    · simp [hX, hY, show ¬N < l by omega]
    · rcases lt_or_ge k l with c | c
      · simp only [hX, hY, ite_eq_left c]
        exact cw.binary k h1 (by omega)
      · simp [hX, hY, show ¬k < l by omega, h2]
    · rcases lt_or_ge k l with c | c
      · rw [hh k c]
        exact cw.height_pos k (by omega)
      · rw [mid k (by omega) hk]
        exact one_pos
    · have e : N = (N - 1) + 1 := by omega
      rw [e, wordHeight_succ, ← e, mid (N - 1) (by omega) (by omega), hX, hY]
      simp [show ¬N < l by omega]
  obtain ⟨E, hE, Es, Ew, -⟩ := exists_connectedSkew_of_closedWord hword
  have words : ∀ k < l, wordX E k = wordX D k ∧ wordY E k = wordY D k := by
    intro k hk
    have := Ew k (by omega)
    simpa only [hX, hY, ite_eq_left hk] using this
  refine ⟨E, hE, Es, words, fun k hk => ?_⟩
  exact Induction.uA_eq_of_cut hD hE (c := l - 1) (by omega) (by omega) last
    (fun i hi => words i (by omega)) k (by omega)

/-- Equal potentials below `g` give equal words up to a cut at or beyond `g - 1`. -/
theorem exists_common_prefix (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    (hAN : span A = N) (hDl : span D = l) (lN : l ≤ N) (gl : g ≤ l)
    (u : ∀ t < g, uA hD t = uA hA t) :
    ∃ L, g ≤ L ∧ L ≤ l ∧ heightB D (L - 1) = 1 ∧
      ∀ k < L, wordX D k = wordX A k ∧ wordY D k = wordY A k := by
  obtain ⟨E, hE, Es, Ew, Eu⟩ := exists_extension hD hDl lN
  have l0 : 0 < l := hDl ▸ (closedWord_wordX_wordY hD).pos
  have last : heightB D (l - 1) = 1 := hDl ▸ (closedWord_wordX_wordY hD).height_pred
  by_cases tr : IsTranslate A E
  · refine ⟨l, gl, le_rfl, last, fun k hk => ?_⟩
    have w := words_of_isTranslate hA tr (k := k) (by omega)
    have e := Ew k hk
    exact ⟨e.1.symm.trans w.1, e.2.symm.trans w.2⟩
  obtain ⟨L, L1, LN, Lcut, Lw, Lu, a, -, hne, -⟩ :=
    first_difference_unconditional hA hE hAN Es tr
  have big : g ≤ L := by
    by_contra c
    refine hne ?_
    rw [Eu L (by omega), u L (by omega), sub_self]
    exact dh_zero _
  have words : ∀ k < min L l, wordX D k = wordX A k ∧ wordY D k = wordY A k := by
    intro k hk
    have e := Ew k (by omega)
    have w := Lw k (by omega)
    exact ⟨e.1.symm.trans w.1, e.2.symm.trans w.2⟩
  refine ⟨min L l, by omega, by omega, ?_, words⟩
  rcases le_or_gt l L with c | c
  · rw [Nat.min_eq_right c]
    exact last
  · rw [Nat.min_eq_left c.le] at words ⊢
    rw [Cut.heightB_words (n := L - 1) (fun i hi => words i (by omega)) (L - 1) le_rfl]
    exact Lcut.2

/-- **The strip at the opening** (`subsec:full-ordered`): the intervals closing below `g` have the
same entry in two words with equal potentials below `g` from both ends. -/
theorem cM_strip (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) (hAN : span A = N)
    (hDl : span D = l) (lN : l ≤ N) (gl : g ≤ l)
    (u : ∀ t < g, uA hD t = uA hA t)
    (urot : ∀ t < g, uA (isConnectedSkew_rotate hD) t = uA (isConnectedSkew_rotate hA) t)
    (al : AlignedItems A g) {x j : ℕ} (xj : x < j) (jg : j < g) :
    SkewExistenceAyb.ent (cM hD hDl) x (l - j) = SkewExistenceAyb.ent (cM hA hAN) x (N - j) := by
  obtain ⟨L, gL, Ll, Lcut, words⟩ := exists_common_prefix hA hD hAN hDl lN gl u
  have heights : ∀ k < L, heightB D k = heightB A k := fun k hk =>
    Cut.heightB_words (n := L - 1) (fun i hi => words i (by omega)) k (by omega)
  have cutA : IsCut A (L - 1) := ⟨by omega, by rw [← heights _ (by omega)]; exact Lcut⟩
  by_cases ex : ∃ c, x ≤ c ∧ c < j ∧ heightB A c = 1
  · obtain ⟨c, c1, c2, c3⟩ := ex
    have cD : IsCut D c := ⟨by omega, by rw [heights c (by omega)]; exact c3⟩
    rw [cM_eq_zero_of_cut hD hDl cD c1 c2 (by omega),
      cM_eq_zero_of_cut hA hAN ⟨by omega, c3⟩ c1 c2 (by omega)]
  have nocut : ∀ c, x ≤ c → c < j → heightB A c ≠ 1 := fun c c1 c2 e => ex ⟨c, c1, c2, e⟩
  obtain ⟨P, hP, Ps, Pw, -⟩ := exists_prefix hA cutA
  have Ph : ∀ k ≤ L - 1, heightB P k = heightB A k := Cut.heightB_words Pw
  obtain ⟨s, w, E, hE, pos, sx, xs⟩ := exists_item_cover hP (m := x) (by omega)
    (by rw [Ph x (by omega)]; exact nocut x le_rfl xj)
  have sw := hE.lt_span
  have s1 := hE.one_le
  have fit : j ≤ s + w := by
    by_contra c
    refine nocut (s + w) (by omega) (by omega) ?_
    rw [← Ph (s + w) (by omega)]
    exact hE.cut_right.2
  have cl : heightB A (s - 1) = 1 := by
    rw [← Ph (s - 1) (by omega)]
    exact hE.cut_left.2
  have cr : heightB A (s + w) = 1 := by
    rw [← Ph (s + w) (by omega)]
    exact hE.cut_right.2
  have wg : w ≤ g := by
    by_contra c
    have I : IsPositiveItem (wordX A) (wordY A) s (s + w) := by
      refine ⟨s1, pos.lt, cl, cr, fun k k1 k2 => ?_⟩
      have := pos.above k k1 k2
      change 1 < heightB P k at this
      rw [Ph k (by omega)] at this
      exact this
    have := (al s w I (by omega) (by omega)).1
    have := Nat.le_of_dvd (by omega) this
    omega
  have inA : ItemOf A s w E :=
    { connected := hE.connected
      span_eq := hE.span_eq
      one_le := s1
      cut_left := ⟨by omega, cl⟩
      cut_right := ⟨by omega, cr⟩
      wordX_eq := fun k hk => (hE.wordX_eq k hk).trans (Pw (s + k) (by omega)).1
      wordY_eq := fun k hk => (hE.wordY_eq k hk).trans (Pw (s + k) (by omega)).2 }
  have inD : ItemOf D s w E :=
    { connected := hE.connected
      span_eq := hE.span_eq
      one_le := s1
      cut_left := ⟨by omega, by rw [heights _ (by omega)]; exact cl⟩
      cut_right := ⟨by omega, by rw [heights _ (by omega)]; exact cr⟩
      wordX_eq := fun k hk => (inA.wordX_eq k hk).trans (words (s + k) (by omega)).1.symm
      wordY_eq := fun k hk => (inA.wordY_eq k hk).trans (words (s + k) (by omega)).2.symm }
  have e1 := inD.local_block hD hDl (x := x - s) (y := s + w - j) (by omega) (by omega)
  have e2 := inA.local_block hA hAN (x := x - s) (y := s + w - j) (by omega) (by omega)
  rw [show s + (x - s) = x by omega, show l - (s + w - (s + w - j)) = l - j by omega] at e1
  rw [show s + (x - s) = x by omega, show N - (s + w - (s + w - j)) = N - j by omega] at e2
  rw [e1, e2]
  -- the gauges agree below `g`
  have series : ∀ {P Q : PowerSeries HField}, PowerSeries.constantCoeff P = 1 →
      PowerSeries.constantCoeff Q = 1 → (∀ t < g, coeff t P = coeff t Q) →
      ∀ (R : PowerSeries HField), ∀ t < g, coeff t (R * P⁻¹) = coeff t (R * Q⁻¹) := by
    intro P Q hP hQ h R t ht
    have agr : Agree (g - 1) P Q := fun i hi => h i (by omega)
    have inv := agr.inv (by rw [hP]; exact one_ne_zero) (by rw [hQ]; exact one_ne_zero)
    exact (Agree.mul (fun i _ => rfl) inv) t (by omega)
  have one : ∀ {B : Diagram} (hB : IsConnectedSkew B), PowerSeries.constantCoeff (uS hB) = 1 :=
    fun hB => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have ν : ∀ t < g, coeff t (inD.nu hD) = coeff t (inA.nu hA) := by
    refine series (one hD) (one hA) (fun t ht => ?_) _
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, u t ht]
  have μ : ∀ t < g, coeff t (inD.mu hD) = coeff t (inA.mu hA) := by
    refine series (one _) (one _) (fun t ht => ?_) _
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, urot t ht]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [mem_range] at hp hq
  rw [ν (x - s - p) (by omega), μ (s + w - j - q) (by omega)]

/-- **The letters of the potentials below `g`**, for a word with aligned items. -/
theorem uA_low (hA : IsConnectedSkew A) (al : AlignedItems A g) {k : ℕ} (kg : k < g) (n : ℕ+)
    (hn : k + g < n) : dh n (uA hA k) = 0 := by
  rcases le_or_gt (span A) n with big | small
  · exact dh_uA hA big k
  -- a cut at or after `k`, within `g`
  have cut : ∃ c, IsCut A c ∧ k ≤ c ∧ c ≤ k + g := by
    by_cases h : heightB A k = 1
    · exact ⟨k, ⟨by omega, h⟩, le_rfl, by omega⟩
    obtain ⟨s, w, E, hE, pos, sk, ks⟩ := exists_item_cover hA (m := k) (by omega) h
    have sw := hE.lt_span
    have s1 := hE.one_le
    have wg : w ≤ g := by
      by_contra c
      have := Nat.le_of_dvd (by omega) (al s w pos sw (by omega)).1
      omega
    exact ⟨s + w, hE.cut_right, by omega, by omega⟩
  obtain ⟨c, hc, kc, cg⟩ := cut
  obtain ⟨P, hP, Ps, -, Pu⟩ := exists_prefix hA hc
  rw [← Pu k kc]
  exact dh_uA hP (by omega) k

/-- The turned word of a word with aligned items has aligned items. -/
theorem AlignedItems.rotate (hA : IsConnectedSkew A) (al : AlignedItems A g)
    (hN : g ∣ span A) : AlignedItems (rotate A) g := by
  intro a l I hb gl
  have hsp : span (SkewGluing.rotate A) = span A := span_rotate
  rw [hsp] at hb
  have a1 := I.one_le
  have h : ∀ k < span A, heightB (SkewGluing.rotate A) k = heightB A (span A - 1 - k) :=
    fun k hk => Induction.heightB_rotate hA hk
  have J : IsPositiveItem (wordX A) (wordY A) (span A - (a + l))
      (span A - (a + l) + l) := by
    refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
    · have := I.ret
      change heightB (SkewGluing.rotate A) (a + l) = 1 at this
      rw [h _ hb] at this
      rwa [show span A - (a + l) - 1 = span A - 1 - (a + l) by omega]
    · have := I.cut
      change heightB (SkewGluing.rotate A) (a - 1) = 1 at this
      rw [h _ (by omega)] at this
      rwa [show span A - (a + l) + l = span A - 1 - (a - 1) by omega]
    · have := I.above (span A - 1 - k) (by omega) (by omega)
      change 1 < heightB (SkewGluing.rotate A) (span A - 1 - k) at this
      rw [h _ (by omega), show span A - 1 - (span A - 1 - k) = k by omega] at this
      exact this
  obtain ⟨d1, d2⟩ := al _ l J (by omega) gl
  refine ⟨?_, d2⟩
  have e : a = span A - (span A - (a + l)) - l := by omega
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_sub hN d1) d2

/-- The items of the first word of the pair are aligned. -/
theorem Lists.alignedItems [NeZero g] {F G : Diagram} {h : Coequal F G N}
    {Φ : ℕ → ZMod g → HField} {B : ZMod d → HField} (L : Lists h H g Φ) (C : Chain H d g B Φ)
    (hN : g ∣ N) : AlignedItems F g := by
  intro a l I hb gl
  have lz : (N : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hN
  obtain ⟨al, dl, -⟩ := L.wide C lz (itemWord_spec h.left I hb) I gl
  exact ⟨al, dl⟩

/-- **The letters of the profiles** (`eq:reach-bound` on the raw log rows): the profile of grade
`v` involves no letter beyond `h_{g+v}`. -/
theorem Lists.letters [NeZero g] {F G : Diagram} {h : Coequal F G N} {Φ : ℕ → ZMod g → HField}
    {B : ZMod d → HField} (L : Lists h H g Φ) (C : Chain H d g B Φ) (hN : g ∣ N)
    (two : 2 * g ≤ N) {v : ℕ} (vg : v < g) (z : ZMod g) (off : z ≠ 0 ∨ v ≠ H) (n : ℕ+)
    (hn : g + v < n) : dh n (Φ v z) = 0 := by
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have Hg : H < g := lt_of_lt_of_le C.lt (Nat.le_of_dvd g0 C.dvd)
  -- a representative whose row is bounded by the grade
  obtain ⟨i, iz, i1, ig, iv, vi⟩ | vz : (∃ i : ℕ, (i : ZMod g) = z ∧ 1 ≤ i ∧ i ≤ 2 * g ∧
      i + H < g + v + 1 ∧ v < i + H) ∨ Φ v z = 0 := by
    rcases le_or_gt H v with c | c
    · set lo := v - H + 1 with hlo
      set r := (z - (lo : ZMod g)).val with hr
      have rg := (z - (lo : ZMod g)).val_lt
      refine Or.inl ⟨lo + r, ?_, by omega, by omega, by omega, by omega⟩
      rw [Nat.cast_add, hr, ZMod.natCast_zmod_val]
      ring
    have zv := ZMod.natCast_zmod_val z
    have zg := z.val_lt
    by_cases z0 : z.val = 0
    · refine Or.inr ?_
      rw [← zv, z0]
      have := L.blank v c 0 (by omega) le_rfl
      simpa using this
    by_cases zb : g - (H - v) ≤ z.val
    · refine Or.inr ?_
      have e : z = (((z.val : ℤ) - g : ℤ) : ZMod g) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero, zv]
      rw [e]
      exact L.blank v c _ (by omega) (by omega)
    exact Or.inl ⟨z.val, zv, by omega, by omega, by omega, by omega⟩
  swap
  · rw [vz]
    exact dh_zero _
  have iN : i ≤ N := by omega
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J + v = i + H := ⟨i + H - v, by omega⟩
  have J1 : 1 ≤ J := by omega
  have JN : J ≤ N := by omega
  -- the profile is an entry of the difference
  have val : SkewExistenceAyb.ent h.xM i (N - J) = Φ v z := by
    rw [show N - J = N + v - H - i by omega, ← iz]
    exact L.arms v vg i (by omega) iN (by omega) (by rwa [iz])
  -- the raw log rows
  set δ : ℕ+ → HField := fun ℓ => coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) with hδ
  set Δ : PowerSeries HField := PowerSeries.mk fun K => SkewExistenceAyb.ent h.xM i K with hΔ
  set W : PowerSeries HField := wS h.left with hW
  have cW : PowerSeries.constantCoeff W = 1 := by
    rw [hW, wS, map_mul, uS, uS, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk,
      uA_zero, uA_zero, mul_one]
  have row : ∀ K (hK : K + 1 ≤ N), coeff K (Δ * W) = δ ⟨N - K, by omega⟩ := by
    intro K hK
    rw [show δ ⟨N - K, by omega⟩ = _ from
      h.log_row ⟨N - K, by omega⟩ (by change N - K ≤ N; omega) iN]
    change _ = ∑ a ∈ range (N - (N - K) + 1),
      SkewExistenceAyb.ent h.xM i a * coeff (N - (N - K) - a) (wS h.left)
    rw [show N - (N - K) = K by omega, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => coeff p Δ * coeff q W) K]
    exact sum_congr rfl fun a _ => by rw [hΔ, PowerSeries.coeff_mk]
  have inv : Φ v z = ∑ m ∈ range (N - J + 1), coeff m W⁻¹ * coeff (N - J - m) (Δ * W) := by
    have e : W⁻¹ * (Δ * W) = Δ := by
      rw [mul_comm Δ, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [cW]; exact one_ne_zero),
        one_mul]
    rw [← val, show SkewExistenceAyb.ent h.xM i (N - J) = coeff (N - J) Δ by
      rw [hΔ, PowerSeries.coeff_mk]]
    conv_lhs => rw [← e]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q => coeff p W⁻¹ * coeff q (Δ * W)) (N - J)]
  -- beyond the grade the rows vanish
  have vX : VanishesBelow (SkewExistenceAyb.ent h.xM) N (N - H) := fun p q _ _ c =>
    L.reach p q (by omega)
  have far : ∀ ℓ : ℕ+, i + H < ℓ → δ ℓ = 0 := by
    intro ℓ hℓ
    rcases le_or_gt (ℓ : ℕ) N with c | c
    · exact h.reach_bound vX ℓ c iN (by omega)
    have z : ∀ {X : Diagram} (hX : IsConnectedSkew X), span X = N → qS hX ℓ = 0 := by
      intro X hX hs
      rw [qS, dS_uS_eq_zero hX (by omega), zero_mul]
    change coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = 0
    rw [z h.right h.span_right, z h.left h.span_left, sub_self]
  -- the letter of the profile does not meet the rows
  have dnat : ∀ (a : ℕ+) (m : ℕ), dh a (m : HField) = 0 := fun a m => by
    have := dh_algebraMap a (m : Lambda)
    simpa only [map_natCast, Derivation.map_natCast, map_zero] using this
  have drow : ∀ ℓ : ℕ+, dh n (δ ℓ) = 0 := by
    intro ℓ
    have e : ∀ a : ℕ+, dh a (coeff i (zlog h.right) - coeff i (zlog h.left)) = i * δ a := by
      intro a
      rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, mul_sub]
    have c := dh_comm n ℓ (coeff i (zlog h.right) - coeff i (zlog h.left))
    rw [e, e, far n (by omega), mul_zero, dh_mul, dnat, zero_mul, zero_add, dh_zero] at c
    exact (mul_eq_zero.1 c).resolve_left (Nat.cast_ne_zero.2 (by omega))
  -- nor do the weights through the grade
  have al := L.alignedItems C hN
  have alr : AlignedItems (rotate F) g := al.rotate h.left (by rw [h.span_left]; exact hN)
  have dW : ∀ m ≤ v, dh n (coeff m W⁻¹) = 0 := by
    have du : ∀ {X : Diagram} (hX : IsConnectedSkew X), AlignedItems X g →
        (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n (uS hX) := by
      intro X hX alX
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
      exact uA_low hX alX (by omega) n (by omega)
    have d1 : (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n W := by
      rw [hW, wS, dS_mul]
      exact dvd_add (Dvd.dvd.mul_right (du _ al) _) (Dvd.dvd.mul_left (du _ alr) _)
    have d2 : (PowerSeries.X : PowerSeries HField) ^ (v + 1) ∣ dS n W⁻¹ := by
      have one : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [cW]; exact one_ne_zero)
      have d0 : dS n (1 : PowerSeries HField) = 0 := by
        ext m
        rw [dS, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
        split_ifs
        exacts [dh_one n, dh_zero n]
      have c := congrArg (dS n) one
      rw [dS_mul, d0] at c
      have e : dS n W⁻¹ = -(W⁻¹ * (dS n W * W⁻¹)) := by
        have key : W⁻¹ * (dS n W * W⁻¹ + W * dS n W⁻¹) = 0 := by rw [c, mul_zero]
        rw [mul_add, ← mul_assoc W⁻¹ W,
          PowerSeries.inv_mul_cancel _ (by rw [cW]; exact one_ne_zero), one_mul] at key
        exact eq_neg_of_add_eq_zero_right key
      rw [e]
      exact (dvd_neg).2 (Dvd.dvd.mul_left (Dvd.dvd.mul_right d1 _) _)
    intro m hm
    have := PowerSeries.X_pow_dvd_iff.1 d2 m (by omega)
    rwa [dS, PowerSeries.coeff_mk] at this
  -- the sum, term by term
  rw [inv, dh_sum]
  refine sum_eq_zero fun m hm => ?_
  rw [mem_range] at hm
  have r := row (N - J - m) (by omega)
  have z := drow ⟨N - (N - J - m), by omega⟩
  rw [r, dh_mul, z, mul_zero, add_zero]
  rcases le_or_gt m v with c | c
  · rw [dW m c, zero_mul]
  have z' := far ⟨N - (N - J - m), by omega⟩ (by change i + H < N - (N - J - m); omega)
  rw [z', mul_zero]

end SkewExistenceAyb.FullDiagonal
