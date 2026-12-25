/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.Slab.Copy
import SkewExistenceAyb.Slab.CornerItem

/-!
# The first-strip copy

The first comparison of `prop:upper-chain`.  Let `[A, A + L]` be a positive item of `F` with
intrinsic word `D`, both gauges one below `n`.

* `strip_agree`: the words of `F` and `D` agree through a cut at some `l - 1 ≥ n - 1`.
* `item_of_strip`, `item_to_strip`: the positive items opening before `n` are the same on `F` and
  on `D`.
* `first_strip_copy`: for `0 < x < n` and a reach `T > w - n`, where `w` bounds the widths of the
  items opening before `n`, the individual entries of `F` at `(x, x + T)` and at
  `(A + x, A + x + T)` agree.
* `first_strip_copy_all`: the same when the interval reaches the end of the item or passes it,
  both entries then being zero.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {N A L a e l n w x T : ℕ} {F D : Diagram}

/-- A closed word has height one just before its span. -/
private lemma height_pred (hD : IsConnectedSkew D) (hL : span D = L) : heightB D (L - 1) = 1 := by
  subst hL
  exact (closedWord_wordX_wordY hD).height_pred

private lemma span_pos' (hD : IsConnectedSkew D) : 0 < span D := (closedWord_wordX_wordY hD).pos

private lemma heightB_congr {A B : Diagram} {k : ℕ}
    (h : ∀ i ≤ k, wordX B i = wordX A i ∧ wordY B i = wordY A i) : heightB B k = heightB A k := by
  unfold heightB wordHeight
  refine sum_congr rfl fun i hi => ?_
  have := h i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [this.1, this.2]

/-- The word `D` continued by neutral positions up to the span `N`. -/
private lemma exists_padded (hD : IsConnectedSkew D) (hL : span D = L) (hLN : L < N) :
    ∃ G : Diagram, IsConnectedSkew G ∧ span G = N ∧
      (∀ k < L, wordX G k = wordX D k ∧ wordY G k = wordY D k) ∧
      ∀ k, L - 1 ≤ k → k < N → heightB G k = 1 := by
  have cw := closedWord_wordX_wordY hD
  rw [hL] at cw
  have hL0 : 0 < L := cw.pos
  set X : ℕ → ℤ := fun k => if k < L then wordX D k else if k = N then 1 else 0 with hX
  set Y : ℕ → ℤ := fun k => if k < L then wordY D k else 0 with hY
  have low : ∀ k < L, X k = wordX D k ∧ Y k = wordY D k := fun k hk => by
    simp only [hX, hY, ite_eq_left hk, and_self]
  have hlow : ∀ k < L, wordHeight X Y k = wordHeight (wordX D) (wordY D) k := fun k hk => by
    unfold wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(low i (by omega)).1, (low i (by omega)).2]
  have hpred : wordHeight (wordX D) (wordY D) (L - 1) = 1 := height_pred hD hL
  have hflat : ∀ k, L - 1 ≤ k → k < N → wordHeight X Y k = 1 := by
    intro k hk hkN
    induction k, hk using Nat.le_induction with
    | base => rw [hlow _ (by omega), hpred]
    | succ k hk ih =>
      rw [wordHeight_succ, ih (by omega), show X (k + 1) = 0 by
          simp only [hX]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)],
        show Y (k + 1) = 0 by
          simp only [hY]
          rw [ite_eq_right (by omega)]]
      norm_num
  have closed : ClosedWord N X Y := by
    refine
      { pos := by omega
        cap_zero := by
          rw [(low 0 hL0).1, (low 0 hL0).2]
          exact cw.cap_zero
        cap_span := by
          simp only [hX, hY]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
          exact ⟨rfl, rfl⟩
        binary := fun k h1 h2 => ?_
        height_pos := fun k hk => ?_
        height_span := ?_ }
    · by_cases hk : k < L
      · rw [(low k hk).1, (low k hk).2]
        exact cw.binary k h1 hk
      · simp only [hX, hY]
        rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (by omega)]
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    · by_cases hkL : k < L
      · rw [hlow k hkL]
        exact cw.height_pos k hkL
      · rw [hflat k (by omega) hk]
        exact one_pos
    · have h := wordHeight_succ X Y (N - 1)
      rw [show N - 1 + 1 = N by omega, hflat (N - 1) (by omega) (by omega)] at h
      rw [h]
      simp only [hX, hY]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_true]
      norm_num
  obtain ⟨G, hG, hs, hw, -⟩ := exists_connectedSkew_of_closedWord closed
  refine ⟨G, hG, hs, fun k hk => ?_, fun k hk hkN => ?_⟩
  · rw [(hw k (by omega)).1, (hw k (by omega)).2]
    exact low k hk
  · unfold heightB
    rw [← hflat k hk hkN]
    unfold wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(hw i (by omega)).1, (hw i (by omega)).2]

/-- **The first-strip words.**  Inputs agreeing below `n` give words agreeing through a cut at
some `l - 1 ≥ n - 1`. -/
theorem strip_agree (hF : IsConnectedSkew F) (hFN : span F = N) (hD : IsConnectedSkew D)
    (hL : span D = L) (hLN : L < N) (hn : n ≤ L) (hU : ∀ k < n, uA hD k = uA hF k) :
    ∃ l, n ≤ l ∧ l ≤ N ∧ heightB F (l - 1) = 1 ∧
      ∃ G : Diagram, (∀ k < l, wordX G k = wordX F k ∧ wordY G k = wordY F k) ∧
        (∀ k < L, wordX G k = wordX D k ∧ wordY G k = wordY D k) ∧
        ∀ k, L - 1 ≤ k → k < N → heightB G k = 1 := by
  obtain ⟨G, hG, hGN, hGD, hflat⟩ := exists_padded (N := N) hD hL hLN
  have hL0 : 0 < L := hL ▸ span_pos' hD
  have uG : ∀ k ≤ L - 1, uA hG k = uA hD k :=
    Induction.uA_eq_of_cut hD hG (by omega) (by omega) (height_pred hD hL)
      (fun k hk => hGD k (by omega))
  by_cases htr : IsTranslate F G
  · refine ⟨N, by omega, le_rfl, height_pred hF hFN, G, fun k hk => ?_, hGD, hflat⟩
    exact words_of_isTranslate hF htr (by omega)
  obtain ⟨l, hl1, hlN, hcut, hwords, -, q, -, hne, -⟩ :=
    first_difference cutWindow hF hG hFN hGN htr
  have hnl : n ≤ l := by
    by_contra c
    push Not at c
    refine hne ?_
    rw [uG l (by omega), hU l c, sub_self]
    exact map_zero (dhHom _)
  exact ⟨l, hnl, hlN.le, hcut.2, G, hwords, hGD, hflat⟩

/-- An item does not cross a position of height one. -/
private lemma item_end_le {X Y : ℕ → ℤ} (h : IsPositiveItem X Y a e) {c : ℕ}
    (hc : wordHeight X Y c = 1) (hac : a ≤ c) : e ≤ c := by
  by_contra h'
  exact absurd hc (ne_of_gt (h.above c hac (by omega)))

private lemma item_congr {X Y X' Y' : ℕ → ℤ} (h : IsPositiveItem X Y a e)
    (hw : ∀ k ≤ e, wordHeight X' Y' k = wordHeight X Y k) : IsPositiveItem X' Y' a e := by
  have := h.lt
  have := h.one_le
  exact ⟨h.one_le, h.lt, by rw [hw _ (by omega)]; exact h.cut, by rw [hw _ le_rfl]; exact h.ret,
    fun k h1 h2 => by rw [hw _ h2.le]; exact h.above k h1 h2⟩

private lemma wordHeight_congr_lt {X Y X' Y' : ℕ → ℤ} {l k : ℕ}
    (h : ∀ i < l, X' i = X i ∧ Y' i = Y i) (hk : k < l) :
    wordHeight X' Y' k = wordHeight X Y k := by
  unfold wordHeight
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [(h i (by omega)).1, (h i (by omega)).2]

/-- **The items of the first strip.**  The positive items of `F` and of `D` opening before `n`
are the same, with the same letters. -/
theorem items_of_strip (hF : IsConnectedSkew F) (hFN : span F = N) (hD : IsConnectedSkew D)
    (hL : span D = L) (hLN : L < N) (hn : n ≤ L) (hU : ∀ k < n, uA hD k = uA hF k)
    (han : a < n) :
    (IsPositiveItem (wordX F) (wordY F) a e →
      IsPositiveItem (wordX D) (wordY D) a e ∧ e < L ∧
        ∀ k ≤ e, wordX D k = wordX F k ∧ wordY D k = wordY F k) ∧
    (IsPositiveItem (wordX D) (wordY D) a e → e < L →
      IsPositiveItem (wordX F) (wordY F) a e ∧
        ∀ k ≤ e, wordX D k = wordX F k ∧ wordY D k = wordY F k) := by
  obtain ⟨l, hnl, hlN, hcut, G, hGF, hGD, hflat⟩ := strip_agree hF hFN hD hL hLN hn hU
  have hcut' : wordHeight (wordX F) (wordY F) (l - 1) = 1 := hcut
  have gf : ∀ k < l, wordHeight (wordX G) (wordY G) k = wordHeight (wordX F) (wordY F) k :=
    fun k hk => wordHeight_congr_lt hGF hk
  have gd : ∀ k < L, wordHeight (wordX G) (wordY G) k = wordHeight (wordX D) (wordY D) k :=
    fun k hk => wordHeight_congr_lt hGD hk
  have words : e < l → e < L → ∀ k ≤ e, wordX D k = wordX F k ∧ wordY D k = wordY F k := by
    intro h1 h2 k hk
    have a1 := hGF k (by omega)
    have a2 := hGD k (by omega)
    exact ⟨a2.1.symm.trans a1.1, a2.2.symm.trans a1.2⟩
  refine ⟨fun h => ?_, fun h heL => ?_⟩
  · have hel : e ≤ l - 1 := item_end_le h hcut' (by omega)
    have heL : e < L := by
      by_contra c
      have h1 := h.above (L - 1) (by omega) (by omega)
      rw [← gf (L - 1) (by omega)] at h1
      have h2 : wordHeight (wordX G) (wordY G) (L - 1) = 1 := hflat (L - 1) le_rfl (by omega)
      omega
    have helt : e < l := by
      have := h.lt
      omega
    refine ⟨item_congr h fun k hk => ?_, heL, words helt heL⟩
    rw [← gd k (by omega), gf k (by omega)]
  · have hg : IsPositiveItem (wordX G) (wordY G) a e :=
      item_congr h fun k hk => gd k (by omega)
    have hel : e ≤ l - 1 := item_end_le hg (by rw [gf _ (by omega)]; exact hcut') (by omega)
    have helt : e < l := by
      have := h.lt
      omega
    exact ⟨item_congr hg fun k hk => (gf k (by omega)).symm, words helt heL⟩

/-- A gauge of a word agreeing with the ambient one below `n` is one there. -/
private lemma coeff_gauge {P Q : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    (h : ∀ k < n, uA hP k = uA hQ k) {k : ℕ} (hk : k < n) :
    coeff k (uS hP * (uS hQ)⁻¹) = if k = 0 then 1 else 0 := by
  have e : coeff k (uS hP * (uS hQ)⁻¹) = coeff k (uS hQ * (uS hQ)⁻¹) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h p.1 (by omega)]
  rw [e, uS_mul_inv, PowerSeries.coeff_one]

private lemma coeff_ratio_congr {P Q Q' : Diagram} (hP : IsConnectedSkew P)
    (hQ : IsConnectedSkew Q) (hQ' : IsConnectedSkew Q') (h : ∀ k < n, uA hQ k = uA hQ' k)
    {k : ℕ} (hk : k < n) :
    coeff k (uS hP * (uS hQ)⁻¹) = coeff k (uS hP * (uS hQ')⁻¹) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [coeff_uS_inv_congr hQ hQ' h p.2 (by omega)]

/-- **The first-strip copy** (`prop:upper-chain`, first comparison).  `[A, A + L]` is a positive
item of `F` with intrinsic word `D`; both gauges are one below `n`; the items of `D` opening
before `n` have width at most `w`.  Then at `0 < x < n` and reach `T > w - n` the individual
entry of `F` at `(x, x + T)` equals the one at `(A + x, A + x + T)`. -/
theorem first_strip_copy (hF : IsConnectedSkew F) (hFN : span F = N) (hI : ItemOf F A L D)
    (hn : n ≤ L) (hU : ∀ k < n, uA hI.connected k = uA hF k)
    (hU' : ∀ k < n, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate hF) k)
    (width : ∀ a e, IsPositiveItem (wordX D) (wordY D) a e → a < n → e < L → e - a ≤ w)
    (hx : 0 < x) (hxn : x < n) (hT : 0 < T) (hwT : w < n + T) (hxT : x + T < L) :
    ent (cM hF hFN) x (N - (x + T)) = ent (cM hF hFN) (A + x) (N - (A + x + T)) := by
  have hD := hI.connected
  have hDL := hI.span_eq
  have hAL : A + L < N := hFN ▸ hI.lt_span
  have hLN : L < N := by omega
  -- the copy inside the item
  have inside : ent (cM hF hFN) (A + x) (N - (A + x + T))
      = ent (cM hD hDL) x (L - (x + T)) := by
    have h := hI.local_block hF hFN (x := x) (y := L - (x + T)) (by omega) (by omega)
    rw [show A + L - (L - (x + T)) = A + x + T by omega] at h
    rw [h, sum_eq_single_of_mem x (self_mem_range_succ x), sum_eq_single_of_mem (L - (x + T))
      (self_mem_range_succ _)]
    · have nu0 : coeff 0 (hI.nu hF) = 1 := by
        rw [ItemOf.nu, coeff_gauge _ _ hU (by omega), ite_eq_left rfl]
      have mu0 : coeff 0 (hI.mu hF) = 1 := by
        rw [ItemOf.mu, coeff_gauge _ _ hU' (by omega), ite_eq_left rfl]
      rw [Nat.sub_self, Nat.sub_self, nu0, mu0, ite_eq_right (by omega), sub_zero, one_mul,
        one_mul]
    · intro q hq hne
      have hq' := mem_range.1 hq
      rw [ite_eq_right (by omega), sub_zero]
      by_cases hk : L - (x + T) - q < n
      · have : coeff (L - (x + T) - q) (hI.mu hF) = 0 := by
          rw [ItemOf.mu, coeff_gauge _ _ hU' hk, ite_eq_right (by omega)]
        rw [this, mul_zero, zero_mul]
      have z : ent (cM hD hDL) x q = 0 := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · exact ent_cM_col_zero hD hDL _
        by_contra c
        have c' : ent (cM hD hDL) x (L - (L - q)) ≠ 0 := by
          rwa [show L - (L - q) = q by omega]
        obtain ⟨a, b, ha, hb, hpos, hbL⟩ := exists_item_of_cM_ne_zero hD hDL (u := x)
          (v := L - q) hx (by omega) (by omega) c'
        have := width a b hpos (by omega) (hDL ▸ hbL)
        omega
      rw [z, mul_zero]
    · intro p hp hne
      have hp' := mem_range.1 hp
      have : coeff (x - p) (hI.nu hF) = 0 := by
        rw [ItemOf.nu, coeff_gauge _ _ hU (by omega), ite_eq_right (by omega)]
      exact sum_eq_zero fun q _ => by rw [this, zero_mul, zero_mul]
  -- the initial pair
  have initial : ent (cM hF hFN) x (N - (x + T)) = ent (cM hD hDL) x (L - (x + T)) := by
    have both : ∀ a b, a ≤ x → x + T ≤ b → IsPositiveItem (wordX F) (wordY F) a b →
        IsPositiveItem (wordX D) (wordY D) a b → b < L →
        (∀ k ≤ b, wordX D k = wordX F k ∧ wordY D k = wordY F k) →
        ent (cM hF hFN) x (N - (x + T)) = ent (cM hD hDL) x (L - (x + T)) := by
      intro a b ha hb hpF hpD hbL hw
      have habl := hpF.lt
      have ha1 := hpF.one_le
      obtain ⟨E, hE⟩ := exists_itemOf hF hpF (by omega)
      have hab : a + (b - a) = b := by omega
      have hED : ItemOf D a (b - a) E :=
        ⟨hE.connected, hE.span_eq, ha1, ⟨by omega, hpD.cut⟩,
          ⟨by omega, by rw [hab]; exact hpD.ret⟩,
          fun k hk => by rw [hE.wordX_eq k hk, (hw (a + k) (by omega)).1],
          fun k hk => by rw [hE.wordY_eq k hk, (hw (a + k) (by omega)).2]⟩
      have h1 := hE.local_block hF hFN (x := x - a) (y := b - (x + T)) (by omega) (by omega)
      have h2 := hED.local_block hD hDL (x := x - a) (y := b - (x + T)) (by omega) (by omega)
      rw [show a + (x - a) = x by omega, show a + (b - a) - (b - (x + T)) = x + T by omega]
        at h1 h2
      rw [h1, h2]
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
      have hp' := mem_range.1 hp
      have hq' := mem_range.1 hq
      have hbw : b - a ≤ w := width a b hpD (by omega) hbL
      have e1 : coeff (x - a - p) (hE.nu hF) = coeff (x - a - p) (hED.nu hD) :=
        coeff_ratio_congr _ _ _ (fun k hk => (hU k hk).symm) (by omega)
      have e2 : coeff (b - (x + T) - q) (hE.mu hF) = coeff (b - (x + T) - q) (hED.mu hD) :=
        coeff_ratio_congr _ _ _ (fun k hk => (hU' k hk).symm) (by omega)
      rw [e1, e2]
    by_cases hz : ent (cM hF hFN) x (N - (x + T)) = 0
    swap
    · obtain ⟨a, b, ha, hb, hpos, -⟩ := exists_item_of_cM_ne_zero hF hFN (u := x) (v := x + T)
        hx (by omega) (by omega) hz
      obtain ⟨h1, h2, h3⟩ := (items_of_strip hF hFN hD hDL hLN hn hU (by omega)).1 hpos
      exact both a b ha hb hpos h1 h2 h3
    by_cases hz' : ent (cM hD hDL) x (L - (x + T)) = 0
    · rw [hz, hz']
    obtain ⟨a, b, ha, hb, hpos, hbL⟩ := exists_item_of_cM_ne_zero hD hDL (u := x) (v := x + T)
      hx (by omega) (by omega) hz'
    obtain ⟨h1, h2⟩ := (items_of_strip hF hFN hD hDL hLN hn hU (by omega)).2 hpos (hDL ▸ hbL)
    exact both a b ha hb h1 hpos (hDL ▸ hbL) h2
  rw [initial, inside]

/-- **The first-strip copy, at every end.**  An interval from the first strip reaching the end
of the item or beyond has zero entry at both positions, so the copy holds whenever the copied
interval stays in the word. -/
theorem first_strip_copy_all (hF : IsConnectedSkew F) (hFN : span F = N) (hI : ItemOf F A L D)
    (hn : n ≤ L) (hU : ∀ k < n, uA hI.connected k = uA hF k)
    (hU' : ∀ k < n, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate hF) k)
    (width : ∀ a e, IsPositiveItem (wordX D) (wordY D) a e → a < n → e < L → e - a ≤ w)
    (hx : 0 < x) (hxn : x < n) (hT : 0 < T) (hwT : w < n + T) (hxT : A + x + T ≤ N) :
    ent (cM hF hFN) x (N - (x + T)) = ent (cM hF hFN) (A + x) (N - (A + x + T)) := by
  rcases lt_or_ge (x + T) L with h | h
  · exact first_strip_copy hF hFN hI hn hU hU' width hx hxn hT hwT h
  have hD := hI.connected
  have hDL := hI.span_eq
  have hAL : A + L < N := hFN ▸ hI.lt_span
  have hA := hI.one_le
  have initial : ent (cM hF hFN) x (N - (x + T)) = 0 := by
    by_cases hN : x + T < N
    swap
    · rw [show N - (x + T) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    by_contra c
    obtain ⟨a, b, ha, hb, hpos, -⟩ := exists_item_of_cM_ne_zero hF hFN (u := x) (v := x + T)
      hx (by omega) hN c
    obtain ⟨-, hbL, -⟩ :=
      (items_of_strip hF hFN hD hDL (by omega) hn hU (by omega)).1 hpos
    omega
  have copied : ent (cM hF hFN) (A + x) (N - (A + x + T)) = 0 := by
    rcases lt_or_eq_of_le h with h | h
    · rcases lt_or_eq_of_le hxT with hN | hN
      · exact cM_eq_zero_of_cut hF hFN hI.cut_right (by omega) (by omega) hN.le
      · rw [show N - (A + x + T) = 0 by omega]
        exact ent_cM_col_zero _ _ _
    · have e := hI.closing_col hF hFN (x := x) (by omega)
      rw [show A + x + T = A + L by omega, e]
      have : coeff x (hI.nu hF) = 0 := by
        rw [ItemOf.nu, coeff_gauge _ _ hU hxn, ite_eq_right (by omega)]
      rw [this, zero_mul, neg_zero]
  rw [initial, copied]

/-! ### An instance -/

/-- Two rows overlapping in three columns. -/
def longOverlap : Diagram :=
  {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)}

private def threeRow : Diagram := {(0, 0), (0, 1), (0, 2)}

private lemma walk_connected {m : ℕ} (f : Fin (m + 1) → ℤ × ℤ) (E : Diagram)
    (hE : E = univ.image f) (hs : IsSkew E)
    (adj : ∀ i : Fin m, CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc)) :
    IsConnectedSkew E := by
  refine ⟨hs, ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ E ∧ b ∈ E ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ E := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin (m + 1),
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

/-- **The hypotheses of `first_strip_copy` are satisfiable** (`A = 2`, `L = 3`, `n = 2`,
`x = T = 1`, no item inside `D`). -/
theorem first_strip_copy_nonvacuous :
    ∃ (F D : Diagram) (hF : IsConnectedSkew F) (hI : ItemOf F 2 3 D), span F = 8 ∧
      (∀ k < 2, uA hI.connected k = uA hF k) ∧
      (∀ k < 2, uA (isConnectedSkew_rotate hI.connected) k
        = uA (isConnectedSkew_rotate hF) k) ∧
      ∀ a e, IsPositiveItem (wordX D) (wordY D) a e → a < 2 → e < 3 → e - a ≤ 0 := by
  have hF : IsConnectedSkew longOverlap :=
    walk_connected (m := 11)
      ![(1, 1), (1, 2), (0, 2), (0, 3), (1, 3), (1, 4), (1, 5), (0, 5), (0, 4), (0, 5), (0, 6),
        (0, 7)] _ (by unfold longOverlap; decide) (by unfold longOverlap; decide)
      (by unfold CellAdj; decide)
  have hD : IsConnectedSkew threeRow :=
    walk_connected (m := 2) ![(0, 0), (0, 1), (0, 2)] _ (by unfold threeRow; decide)
      (by unfold threeRow; decide) (by unfold CellAdj; decide)
  have sF : span longOverlap = 8 := by unfold longOverlap; decide
  have sD : span threeRow = 3 := by unfold threeRow; decide
  have words : ∀ k ≤ 3, wordX threeRow k = wordX longOverlap (2 + k) ∧
      wordY threeRow k = wordY longOverlap (2 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold threeRow longOverlap
      decide
  have hI : ItemOf longOverlap 2 3 threeRow := by
    refine ⟨hD, sD, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fun k hk => (words k hk).1,
      fun k hk => (words k hk).2⟩ <;>
    · unfold longOverlap heightB wordHeight
      decide
  have one : 1 ∉ boundaryY longOverlap ∧ 1 ∉ boundaryY threeRow ∧
      1 ∉ boundaryY (rotate longOverlap) ∧ 1 ∉ boundaryY (rotate threeRow) := by
    unfold longOverlap threeRow
    decide
  have zero : ∀ {E : Diagram} (hE : IsConnectedSkew E), 1 ∉ boundaryY E → uA hE 1 = 0 := by
    intro E hE h
    by_contra c
    exact h ((uA_ne_zero_iff hE).1 c)
  refine ⟨longOverlap, threeRow, hF, hI, sF, fun k hk => ?_, fun k hk => ?_,
    fun a e h ha he => ?_⟩
  · interval_cases k
    · rw [uA_zero, uA_zero]
    · rw [zero _ one.2.1, zero _ one.1]
  · interval_cases k
    · rw [uA_zero, uA_zero]
    · rw [zero _ one.2.2.2, zero _ one.2.2.1]
  · have h1 := h.lt
    have h2 := h.one_le
    obtain rfl : a = 1 := by omega
    have h3 := h.above 1 le_rfl h1
    have h4 : wordHeight (wordX threeRow) (wordY threeRow) 1 = 1 := by
      unfold threeRow wordHeight
      decide
    omega

end SkewExistenceAyb.Slab
