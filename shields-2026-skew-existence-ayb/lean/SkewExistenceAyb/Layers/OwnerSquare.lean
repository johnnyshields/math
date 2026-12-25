/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.HolderEnlarged

/-!
# The owner square

`eq:owner-square` of `lem:holder-price`, item 3.  With no angular change below `b`, the input of
the enlarged word agrees there with that of `F`.  A solve on the owner's item differs from the
solve of the enlarged word by a multiple of that input, which the unit of `F` kills at positive
depths.  The enlarged word, extended by vacancies to the span of `F`, has its first different
item at or after `b` (`lem:first-coefficient`), so the two proper solves agree through a common
cut.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

/-- **Two solves through a common cut.**  Words agreeing through a cut have the same solve
there, for one head and one force. -/
theorem agree_through_cut {A B : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (hc : IsCut A c)
    (words : ∀ k ≤ c, wordX B k = wordX A k ∧ wordY B k = wordY A k) (cB : c < span B)
    (u v : ℕ → HField) (su : ∀ k, k ∉ boundaryY A → u k = 0)
    (sv : ∀ k, k ∉ boundaryY B → v k = 0) (head : u 0 = v 0)
    (test : ∀ k ≤ c, k ∈ boundaryX A → heat u k = heat v k) : ∀ k ≤ c, u k = v k := by
  obtain ⟨P, hP, sP, wP, -⟩ := exists_prefix hA hc
  have cA := hc.1
  set q : ℕ → HField := fun k => if k ≤ c then u k - v k else 0 with hq
  have shift : ∀ k ≤ c, heat q k = heat u k - heat v k := by
    intro k hk
    unfold heat
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [hq]
    rw [if_pos (by omega)]
    ring
  have hom : ∀ k, q k = q 0 * uA hP k := by
    refine homogeneous_eq hP q (fun k hk => ?_) fun k hk hne => ?_
    · simp only [hq]
      split_ifs with kc
      swap
      · rfl
      have memY : ∀ (C : Diagram), c < span C → wordY C k = wordY P k → k ∉ boundaryY C := by
        intro C cC e m
        refine hk (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
        rw [← e]
        exact (mem_filter.1 m).2
      rw [su k (memY A cA (wP k kc).2.symm),
        sv k (memY B cB ((words k kc).2.trans (wP k kc).2.symm)), sub_self]
    · have kl := boundary_le (A := P) (Or.inl hk)
      have kc : k ≤ c := by omega
      have m : k ∈ boundaryX A := by
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        rw [← (wP k kc).1]
        exact (mem_filter.1 hk).2
      rw [shift k kc, test k kc m, sub_self]
  have q0 : q 0 = 0 := by
    simp only [hq]
    rw [if_pos (Nat.zero_le _), head, sub_self]
  intro k hk
  have := hom k
  rw [q0, zero_mul] at this
  simp only [hq] at this
  rw [if_pos hk, sub_eq_zero] at this
  exact this

/-- A word extended by vacancies to a longer span. -/
theorem exists_vacancies {W : Diagram} (hW : IsConnectedSkew W) {N : ℕ} (lt : span W < N) :
    ∃ V : Diagram, IsConnectedSkew V ∧ span V = N ∧
      ∀ k < span W, wordX V k = wordX W k ∧ wordY V k = wordY W k := by
  have cw := closedWord_wordX_wordY hW
  set s := span W with hs
  set X : ℕ → ℤ := fun k => if k < s then wordX W k else if k < N then 0 else 1 with hX
  set Y : ℕ → ℤ := fun k => if k < s then wordY W k else 0 with hY
  have low : ∀ k < s, wordHeight X Y k = wordHeight (wordX W) (wordY W) k := by
    intro k hk
    unfold wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [hX, hY]
    rw [if_pos (by omega), if_pos (by omega)]
  have s0 : 0 < s := cw.pos
  have top : wordHeight X Y (s - 1) = 1 := by
    rw [low _ (by omega)]
    exact cw.height_pred
  have mid : ∀ k, s - 1 ≤ k → k < N → wordHeight X Y k = 1 := by
    intro k k1
    induction k, k1 using Nat.le_induction with
    | base => exact fun _ => top
    | succ k k1 ih =>
      intro kN
      rw [wordHeight_succ, ih (by omega)]
      simp only [hX, hY]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      ring
  have word : ClosedWord N X Y := by
    refine ⟨by omega, ?_, ?_, fun k _ k2 => ?_, fun k hk => ?_, ?_⟩
    · simp only [hX, hY]
      rw [if_pos s0, if_pos s0]
      exact cw.cap_zero
    · simp only [hX, hY]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl, rfl⟩
    · simp only [hX, hY]
      split_ifs with c
      · exact cw.binary_le (by omega)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · by_cases c : k < s
      · rw [low k c]
        exact cw.height_pos k c
      · rw [mid k (by omega) hk]
        exact Int.one_pos
    · have e : N = (N - 1) + 1 := by omega
      rw [e, wordHeight_succ, ← e, mid (N - 1) (by omega) (by omega)]
      simp only [hX, hY]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  obtain ⟨V, hV, sV, wV, -⟩ := exists_connectedSkew_of_closedWord word
  refine ⟨V, hV, sV, fun k hk => ?_⟩
  obtain ⟨e1, e2⟩ := wV k (by omega)
  rw [e1, e2]
  simp only [hX, hY]
  rw [if_pos hk, if_pos hk]
  exact ⟨rfl, rfl⟩

/-- **A common cut** (`lem:holder-price`, item 3).  An enlarged word whose input agrees with
that of `F` below `b` agrees with `F` in its letters through a cut `c` of both, with
`b - 1 ≤ c ≤ H`, and so has the same solves there. -/
theorem common_cut {F W : Diagram} (hF : IsConnectedSkew F) (hW : IsConnectedSkew W)
    {N H b : ℕ} (hN : span F = N) (bH : b ≤ H) (HN : H + 1 < N)
    (sW : span W = H ∨ span W = H + 1) (b1 : 1 < b)
    (inputs : ∀ i < b, uA hW i = uA hF i) :
    ∃ c, b - 1 ≤ c ∧ c ≤ H ∧ c < span W ∧ IsCut F c ∧
      (∀ k ≤ c, wordX W k = wordX F k ∧ wordY W k = wordY F k) ∧ ∀ (u v : ℕ → HField),
      (∀ k, k ∉ boundaryY F → u k = 0) → (∀ k, k ∉ boundaryY W → v k = 0) → u 0 = v 0 →
      (∀ k ≤ c, k ∈ boundaryX F → heat u k = heat v k) → ∀ k ≤ c, u k = v k := by
  have cwW := closedWord_wordX_wordY hW
  have cwF := closedWord_wordX_wordY hF
  have sN : span W < N := by omega
  obtain ⟨V, hV, sV, wV⟩ := exists_vacancies hW sN
  have cutW : IsCut W (span W - 1) := ⟨by omega, cwW.height_pred⟩
  have heights : ∀ (A B : Diagram) (c : ℕ),
      (∀ k ≤ c, wordX B k = wordX A k ∧ wordY B k = wordY A k) → heightB B c = heightB A c := by
    intro A B c e
    unfold heightB wordHeight
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [(e j (by omega)).1, (e j (by omega)).2]
  have VW : ∀ k ≤ span W - 1, wordX V k = wordX W k ∧ wordY V k = wordY W k :=
    fun k hk => wV k (by omega)
  have cutV : IsCut V (span W - 1) :=
    ⟨by omega, by rw [heights W V _ VW]; exact cutW.2⟩
  -- the input of the extended word below `b`
  have Vin : ∀ i < b, uA hV i = uA hF i := by
    intro i hi
    have e := agree_through_cut hW cutW VW (by omega) (uA hW) (uA hV)
      (isInput_uA hW).support (isInput_uA hV).support (by rw [uA_zero, uA_zero])
      (fun k hk m => by
        have m' : k ∈ boundaryX V := by
          refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
          rw [(VW k hk).1]
          exact (mem_filter.1 m).2
        change vA hW k = vA hV k
        rw [vA_test hW m (by omega), vA_test hV m' (by omega)]) i (by omega)
    rw [← e, inputs i hi]
  -- the words of `F` and of the extended word agree through a late cut
  obtain ⟨l, bl, cutl, words⟩ : ∃ l, b ≤ l ∧ IsCut F (l - 1) ∧
      ∀ k < l, wordX V k = wordX F k ∧ wordY V k = wordY F k := by
    by_cases tr : IsTranslate F V
    · refine ⟨N, by omega, ⟨by omega, ?_⟩, fun k hk => words_of_isTranslate hF tr (by omega)⟩
      rw [← hN]
      exact cwF.height_pred
    obtain ⟨l, l1, lN, cut, words, -, a, -, diff, -⟩ :=
      first_difference cutWindow hF hV hN sV tr
    refine ⟨l, ?_, cut, words⟩
    by_contra c
    rw [Vin l (by omega), sub_self] at diff
    exact diff (dhHom a).map_zero
  set c := min (l - 1) (span W - 1) with hc
  have cVF : ∀ k ≤ c, wordX V k = wordX F k ∧ wordY V k = wordY F k :=
    fun k hk => words k (by omega)
  have cWF : ∀ k ≤ c, wordX W k = wordX F k ∧ wordY W k = wordY F k := by
    intro k hk
    have e1 := VW k (by omega)
    have e2 := cVF k hk
    exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
  have cutF : IsCut F c := by
    rcases le_total (l - 1) (span W - 1) with o | o
    · rw [show c = l - 1 by omega]
      exact cutl
    · have e : c = span W - 1 := by omega
      refine ⟨by omega, ?_⟩
      rw [← heights F W c cWF, e]
      exact cutW.2
  exact ⟨c, by omega, by omega, by omega, cutF, cWF, fun u v su sv head test =>
    agree_through_cut hF cutF cWF (by omega) u v su sv head test⟩

/-- A change trivial below `b` does not move a series there. -/
theorem coeff_trivial_mul {b : ℕ} {T : PowerSeries HField} (T0 : constantCoeff T = 1)
    (trivial : ∀ k, 0 < k → k < b → coeff k T = 0) (n : ℕ) (U : PowerSeries HField) :
    ∀ k < b, coeff k (T ^ n * U) = coeff k U := by
  intro k hk
  have T1 : PowerSeries.X ^ b ∣ T - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with e
    · rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply, T0, sub_self]
    · rw [trivial m (by omega) hm, sub_zero]
  have dv : PowerSeries.X ^ b ∣ T ^ n - 1 := by
    have := sub_dvd_pow_sub_pow T 1 n
    rw [one_pow] at this
    exact T1.trans this
  have z := PowerSeries.X_pow_dvd_iff.1 (dv.mul_right U) k hk
  rwa [sub_mul, one_mul, map_sub, sub_eq_zero] at z

/-- **The owner square from a word with the input of `F`** (`eq:owner-square`).  A word of span
`H` or `H + 1` with the slots of the owner's item and at most one more, whose input agrees with
that of `F` below `b`, gives the square. -/
theorem owner_square_of_word {F G D W : Diagram} {N a H b : ℕ} (h : Coequal F G N)
    (I : ItemOf F a H D) (b1 : 1 < b) (bH : b ≤ H) (hW : IsConnectedSkew W)
    (E : Enlarges F a H W) (inputs : ∀ k < b, uA hW k = uA h.left k) :
    ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
      ent (cM h.left h.span_left) (a + i) (N - (a + j))
          = ent (cM h.left h.span_left) i (N - j) ∧
        (H < j → ent (cM h.left h.span_left) i (N - j) = 0) := by
  intro i j i0 ib j0 jN
  have a1 := I.one_le
  have room : a + H < N := h.span_left ▸ I.lt_span
  have cutl : IsCut F (a + H) := I.cut_right
  have cutx : heightB F (a - 1) = 1 := I.cut_left.2
  have HN : H + 1 < N := by omega
  obtain ⟨c, bc, cH, cW, cutc, words, agree⟩ :=
    common_cut h.left hW h.span_left bH HN E.span_eq b1 inputs
  -- both entries vanish past the common cut
  by_cases jH : H < j
  · have z1 : ent (cM h.left h.span_left) (a + i) (N - (a + j)) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cutl (by omega) (by omega) (by omega)
    have z2 : ent (cM h.left h.span_left) i (N - j) = 0 :=
      cM_eq_zero_of_cut h.left h.span_left cutc (by omega) (by omega) (by omega)
    exact ⟨z1.trans z2.symm, fun _ => z2⟩
  refine ⟨?_, fun c => absurd c jH⟩
  -- the column `k` is read off the solve of the force `U_{F*}⁻¹ z^k`
  set UR := (uS (isConnectedSkew_rotate h.left))⁻¹ with hUR
  have column : ∀ r ≤ N, ∀ k ≤ N, ∀ v : ℕ → HField,
      Solves F N (fun m => coeff m (UR * PowerSeries.X ^ k)) v →
      ent (cM h.left h.span_left) r (N - k)
        = -coeff r ((uS h.left)⁻¹ * PowerSeries.mk v) := by
    intro r hr k hk v Sv
    set f : ℕ → HField := fun m => if m = k then 1 else 0 with hf
    have mkf : PowerSeries.mk f = PowerSeries.X ^ k := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    have R := cM_response h.left h.span_left f (v := v) (by rw [mkf]; exact Sv) hr
    rw [← R, sum_eq_single k]
    · simp only [hf, if_true, mul_one]
    · intro m _ ne
      simp only [hf, if_neg ne, mul_zero]
    · intro c
      exact absurd (mem_range.2 (by omega)) c
  set g : PowerSeries HField := UR * PowerSeries.X ^ j with hg
  have ga : UR * PowerSeries.X ^ (a + j) = PowerSeries.X ^ a * g := by
    rw [hg, pow_add]
    ring
  obtain ⟨v, Sv⟩ := solves_exists h.left h.span_left
    (fun m => coeff m (UR * PowerSeries.X ^ (a + j)))
  obtain ⟨v', Sv'⟩ := solves_exists h.left h.span_left (fun m => coeff m g)
  obtain ⟨s, Ss⟩ := solves_exists hW (N := span W) rfl (fun m => coeff m g)
  rw [column (a + i) (by omega) (a + j) (by omega) v Sv,
    column i (by omega) j (by omega) v' Sv', neg_inj]
  -- the solve of `z^a g` vanishes before the item
  have vlow : ∀ k < a, v k = 0 := fun k hk =>
    solves_cut h.left h.span_left (show a - 1 < N by omega) cutx Sv
      (fun m hm => by
        rw [ga, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]) k (by omega)
  set w : ℕ → HField := fun k => v (a + k) with hw
  have vw : PowerSeries.mk v = PowerSeries.X ^ a * PowerSeries.mk w := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with c
    · rw [PowerSeries.coeff_mk]
      simp only [hw]
      rw [Nat.add_sub_cancel' c]
    · exact vlow k (by omega)
  have heatw : ∀ k, heat w k = heat v (a + k) := by
    intro k
    have split := sum_range_add (fun m => hK (a + k - m) * v m) a (k + 1)
    have zero : ∑ m ∈ range a, hK (a + k - m) * v m = 0 := sum_eq_zero fun m hm => by
      rw [mem_range] at hm
      rw [vlow m hm, mul_zero]
    rw [zero, zero_add] at split
    unfold heat
    rw [show a + k + 1 = a + (k + 1) by omega, split]
    refine sum_congr rfl fun m _ => ?_
    rw [show a + k - (a + m) = k - m by omega]
  -- on the item it is the solve of the enlarged word plus a multiple of its input
  have sW := E.span_eq
  set q : ℕ → HField := fun k => if k ≤ H then w k - s k else 0 with hq
  have qheat : ∀ k ≤ H, heat q k = heat w k - heat s k := by
    intro k hk
    unfold heat
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    simp only [hq]
    rw [if_pos (by omega)]
    ring
  have hom : ∀ k, q k = q 0 * uA hW k := by
    refine homogeneous_eq hW q (fun k hk => ?_) fun k hk hne => ?_
    · simp only [hq]
      split_ifs with kH
      swap
      · rfl
      have vk : w k = 0 := Sv.support _ fun d => hk (E.inputs k kH d)
      rw [vk, Ss.support k hk, sub_self]
    · have kl := boundary_le (A := W) (Or.inl hk)
      have kH : k ≤ H := by omega
      have m := E.outputs k kH hk
      rw [qheat k kH, heatw, Sv.test _ m (by omega), Ss.test k hk hne, ga,
        PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left, sub_self]
  -- the multiple is killed by the unit of `F` at positive depth
  have line : PowerSeries.X ^ b ∣ PowerSeries.mk w - PowerSeries.mk s
      - PowerSeries.C (q 0) * uS h.left := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    have e := hom k
    have qk : q k = w k - s k := by
      simp only [hq]
      rw [if_pos (by omega)]
    rw [inputs k hk, qk] at e
    rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      uS, PowerSeries.coeff_mk, sub_eq_zero]
    exact e
  have unit : (uS h.left)⁻¹ * uS h.left = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [uS_coeff_zero]; exact one_ne_zero)
  have first : coeff i ((uS h.left)⁻¹ * PowerSeries.mk w)
      = coeff i ((uS h.left)⁻¹ * PowerSeries.mk s) := by
    have z := PowerSeries.X_pow_dvd_iff.1 (line.mul_left (uS h.left)⁻¹) i ib
    have e : (uS h.left)⁻¹ * (PowerSeries.mk w - PowerSeries.mk s
        - PowerSeries.C (q 0) * uS h.left)
        = (uS h.left)⁻¹ * PowerSeries.mk w - (uS h.left)⁻¹ * PowerSeries.mk s
          - PowerSeries.C (q 0) := by
      linear_combination (-PowerSeries.C (q 0)) * unit
    rw [e, map_sub, map_sub, PowerSeries.coeff_C, if_neg (by omega), sub_zero, sub_eq_zero] at z
    exact z
  -- the solve of the enlarged word is that of `F` below `b`
  have same : ∀ k ≤ c, v' k = s k := by
    refine agree v' s Sv'.support Ss.support (by rw [Sv'.head, Ss.head]) fun k hk m => ?_
    have kN : k ≠ N := by omega
    have mW : k ∈ boundaryX W := by
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      rw [(words k hk).1]
      exact (mem_filter.1 m).2
    rw [Sv'.test k m kN, Ss.test k mW (by omega)]
  have second : coeff i ((uS h.left)⁻¹ * PowerSeries.mk v')
      = coeff i ((uS h.left)⁻¹ * PowerSeries.mk s) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, same p.2 (by omega)]
  rw [vw, show (uS h.left)⁻¹ * (PowerSeries.X ^ a * PowerSeries.mk w)
      = PowerSeries.X ^ a * ((uS h.left)⁻¹ * PowerSeries.mk w) by ring,
    add_comm a i, PowerSeries.coeff_X_pow_mul, first, second]

/-- **The owner square** (`eq:owner-square`).  With no angular change below `b`, the square of
`C_F` strictly inside the rows of the owner's item is the initial one, and both entries vanish
past the width. -/
theorem owner_square {N a H b lag : ℕ} {T : PowerSeries HField} {F G D : Diagram}
    {h : Coequal F G N} (S : Side N a H b lag T h D) (T0 : constantCoeff T = 1) (b1 : 1 < b)
    (bH : b ≤ H) (Hlag : H < lag) (trivial : ∀ k, 0 < k → k < b → coeff k T = 0) :
    ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
      ent (cM h.left h.span_left) (a + i) (N - (a + j))
          = ent (cM h.left h.span_left) i (N - j) ∧
        (H < j → ent (cM h.left h.span_left) i (N - j) = 0) := by
  obtain ⟨W, hW, E, value⟩ := S.enlarged T0 b1 bH Hlag
  exact owner_square_of_word h S.item b1 bH hW E fun k hk =>
    (value k hk).trans (coeff_trivial_mul T0 trivial a _ k hk |>.trans
      (by rw [uS, PowerSeries.coeff_mk]))

/-- **`eq:owner-square` on both headings**: from the two readings, at `a` and on the turn at
`z₀ > a`. -/
theorem owner_square_of_readings {N a z₀ H b lag : ℕ} {T : PowerSeries HField}
    {F G D D' : Diagram} {h₁ : Coequal F G N} {h₂ : Coequal (rotate F) (rotate G) N}
    (S₁ : Side N a H b lag T h₁ D) (S₂ : Side N z₀ H b lag T h₂ D') (T0 : constantCoeff T = 1)
    (a0 : 0 < a) (az : a < z₀) (b1 : 1 < b) (bH : b ≤ H) (Hlag : H < lag) :
    (∀ i j, 0 < i → i < b → 0 < j → j ≤ N - a →
      ent (cM h₁.left h₁.span_left) (a + i) (N - (a + j))
          = ent (cM h₁.left h₁.span_left) i (N - j) ∧
        (H < j → ent (cM h₁.left h₁.span_left) i (N - j) = 0)) ∧
      ∀ i j, 0 < i → i < b → 0 < j → j ≤ N - z₀ →
        ent (cM h₂.left h₂.span_left) (z₀ + i) (N - (z₀ + j))
            = ent (cM h₂.left h₂.span_left) i (N - j) ∧
          (H < j → ent (cM h₂.left h₂.span_left) i (N - j) = 0) :=
  have trivial := angular_trivial S₁ S₂ T0 a0 az b1 bH Hlag
  ⟨owner_square S₁ T0 b1 bH Hlag trivial, owner_square S₂ T0 b1 bH Hlag trivial⟩

end SkewExistenceAyb.Layers
