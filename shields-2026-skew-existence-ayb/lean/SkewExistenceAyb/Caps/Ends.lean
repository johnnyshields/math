/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Caps.Heads
import SkewExistenceAyb.Boundary.Diagonals

/-!
# The end pieces of `lem:cap-input`

The union and intersection of the two weak heads at `t` and at `n - t`, the end fragments of `P`
and `Z`, and the unit assertion `U_Z = U_P` below `z^b`.  Here `n = N - c`, so
`n - t = N - (t + c)`, the initial fragment `U` is `labels F 0 c` and the final fragment `L` is
`labels F (N - c) c`.
-/

namespace SkewExistenceAyb.Caps

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers Finset Matrix
open PowerSeries (coeff X)

variable {F G : Diagram} {N t c : ℕ}

/-- The data of `lem:cap-input` shared by the two readings: a coequal pair with true lag `t`, and
the two cut heads on each heading, with a single gain. -/
structure EndData (F G : Diagram) (N t c : ℕ) : Prop where
  pair : Coequal F G N
  width : c < t
  room : t + c < N
  lag : uA pair.left t ≠ uA pair.right t
  heads : Heads F G t c
  turned : Heads (rotate F) (rotate G) t c
  one : ∑ i ∈ range (c + 1), gain F G (t + i) = 1
  one_turned : ∑ i ∈ range (c + 1), gain (rotate F) (rotate G) (t + i) = 1

/-- The initial mask of `Z` is the union of the heads at `n - t`. -/
theorem labels_turned {P Zs : Diagram} (h : Coequal F G N) (D : CapData F G P Zs N t c)
    (one_turned : ∑ i ∈ range (c + 1), gain (rotate F) (rotate G) (t + i) = 1) :
    labels (rotate Zs) 0 c = labels F (N - (t + c)) c ∪ labels G (N - (t + c)) c := by
  have room := D.room
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  have sZ : span Zs = t + c := D.capFs.span_P
  have interT := labels_inter (isConnectedSkew_rotate h.left) (isConnectedSkew_rotate h.right)
    D.right D.capFs D.capGs one_turned
  ext ⟨i, x⟩
  by_cases hi : i ≤ c
  · have z := mem_labels_rotate D.right (p := 0) (c := c) (by omega) hi x
    have f := mem_labels_rotate h.left (p := t) (c := c) (i := c - i) (by omega) (by omega) (!x)
    have g := mem_labels_rotate h.right (p := t) (c := c) (i := c - i) (by omega) (by omega) (!x)
    rw [show span Zs - (0 + c) = t by omega, interT, mem_inter, f, g, Bool.not_not,
      show c - (c - i) = i by omega, sF, sG] at z
    rw [mem_union, z, not_and_or, not_not, not_not]
  · rw [mem_union]
    exact iff_of_false (fun m => hi (le_of_mem_labels m))
      fun m => m.elim (fun m => hi (le_of_mem_labels m)) fun m => hi (le_of_mem_labels m)

/-- **`lem:cap-input`, the end fragments.**  When the transverse entries `Y_{t,n-t+j}`,
`0 < j < b`, vanish, `P` and `Z` are coequal end pieces with `U_Z = U_P` below `z^b`; `P` ends
with the final fragment `L`, `Z` begins with the initial fragment `U`, the heads at `t` have
intersection `L`, and the heads at `n - t` have union `U`. -/
theorem end_pieces (E : EndData F G N t c) {b : ℕ} (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0) :
    ∃ (P Zs : Diagram) (D : CapData F G P Zs N t c),
      (∀ j < b, uA (isConnectedSkew_rotate D.right) j = uA D.left j) ∧
      labels P t c = labels F (N - c) c ∧
      labels (rotate Zs) 0 c = labels F 0 c ∧
      labels F t c ∩ labels G t c = labels F (N - c) c ∧
      labels F (N - (t + c)) c ∪ labels G (N - (t + c)) c = labels F 0 c := by
  have h := E.pair
  have ct := E.width
  have room := E.room
  have ht : 0 < t := by omega
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  obtain ⟨P, Zs, D⟩ := cap_input_words h room E.lag E.heads E.turned
  have sP := D.capF.span_P
  have sZ : span Zs = t + c := D.capFs.span_P
  obtain ⟨coeq, α, α0, -, -, -, amp⟩ := cap_input D
  -- the unit assertion
  obtain ⟨before, -⟩ := row_lag h D.left D.capF D.capG room E.lag
  obtain ⟨-, row⟩ := amp before
  have unit := cap_unit D.left (isConnectedSkew_rotate D.right) (b := b) α α0
    (fun j => ent h.xM t (N - (t + c) + j)) (fun j hj => row j (by omega)) transverse
  have dvd : X ^ b ∣ uS (isConnectedSkew_rotate D.right) - uS D.left := by
    have inv : uS D.left * (uS D.left)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (uS_ne_zero D.left)
    have r : X ^ b ∣ uS (isConnectedSkew_rotate D.right) * (uS D.left)⁻¹ - 1 :=
      PowerSeries.X_pow_dvd_iff.2 fun j hj => by rw [map_sub, unit j hj, sub_self]
    have e : uS (isConnectedSkew_rotate D.right) - uS D.left
        = (uS (isConnectedSkew_rotate D.right) * (uS D.left)⁻¹ - 1) * uS D.left := by
      linear_combination (-(uS (isConnectedSkew_rotate D.right))) * inv
    rw [e]
    exact r.mul_right _
  have units : ∀ j < b, uA (isConnectedSkew_rotate D.right) j = uA D.left j := fun j hj => by
    have := PowerSeries.X_pow_dvd_iff.1 dvd j hj
    rwa [map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  -- the initial fragment of `Z`
  have sZr : span (rotate Zs) = t + c := by rw [span_rotate, sZ]
  have initP : labels P 0 c = labels F 0 c :=
    labels_of_agree (t := t) (by rw [sF]; omega) (by omega) ct fun k hk => D.capF.agree k hk
  have initZ : labels (rotate Zs) 0 c = labels F 0 c :=
    (labels_of_uA_eq (isConnectedSkew_rotate D.right) D.left (by omega) (by omega)
      fun k hk => units k (by omega)).trans initP
  -- the paired input identifies the turns
  have turnP : labels (rotate P) 0 c = labels (rotate F) 0 c := by
    have low : X ^ (c + 1) ∣ wS D.left - wS (isConnectedSkew_rotate D.right) :=
      PowerSeries.X_pow_dvd_iff.2 fun k hk => by
        rw [map_sub, coeff_wS, coeff_wS,
          paired_input D.left (isConnectedSkew_rotate D.right) coeq.schur (by omega), sub_self]
    have inits : X ^ (c + 1) ∣ uS (isConnectedSkew_rotate D.right) - uS D.left :=
      dvd_trans (pow_dvd_pow _ (by omega)) dvd
    have prod : X ^ (c + 1) ∣ (uS (isConnectedSkew_rotate D.left) - uS D.right) * uS D.left := by
      have e : (uS (isConnectedSkew_rotate D.left) - uS D.right) * uS D.left
          = (wS D.left - wS (isConnectedSkew_rotate D.right))
            + (uS (isConnectedSkew_rotate D.right) - uS D.left) * uS D.right := by
        unfold wS
        rw [rotate_rotate_uS D.right]
        ring
      rw [e]
      exact dvd_add low (inits.mul_right _)
    have d : X ^ (c + 1) ∣ uS (isConnectedSkew_rotate D.left) - uS D.right := by
      have inv : uS D.left * (uS D.left)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (uS_ne_zero D.left)
      have := prod.mul_right (uS D.left)⁻¹
      rwa [mul_assoc, inv, mul_one] at this
    have e1 : labels (rotate P) 0 c = labels Zs 0 c :=
      labels_of_uA_eq (isConnectedSkew_rotate D.left) D.right (by rw [span_rotate]; omega)
        (by omega) fun k hk => by
        have := PowerSeries.X_pow_dvd_iff.1 d k (by omega)
        rwa [map_sub, sub_eq_zero, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    rw [e1]
    exact labels_of_agree (t := t) (by rw [span_rotate, sF]; omega) (by omega) ct
      fun k hk => D.capFs.agree k hk
  have endP : labels P t c = labels F (N - c) c := by
    ext ⟨i, x⟩
    by_cases hi : i ≤ c
    · have a := mem_labels_rotate D.left (p := 0) (c := c) (i := c - i) (by omega) (by omega) (!x)
      have f := mem_labels_rotate h.left (p := 0) (c := c) (i := c - i) (by omega) (by omega) (!x)
      rw [turnP, Bool.not_not, show c - (c - i) = i by omega,
        show span P - (0 + c) = t by omega] at a
      rw [Bool.not_not, show c - (c - i) = i by omega, show span F - (0 + c) = N - c by omega] at f
      exact not_iff_not.1 (a.symm.trans f)
    · exact iff_of_false (fun m => hi (le_of_mem_labels m)) fun m => hi (le_of_mem_labels m)
  have inter : labels F t c ∩ labels G t c = labels F (N - c) c := by
    rw [← labels_inter h.left h.right D.left D.capF D.capG E.one, endP]
  refine ⟨P, Zs, D, units, endP, initZ, inter, ?_⟩
  exact initZ.symm.trans (labels_turned h D E.one_turned) |>.symm

/-- **`lem:cap-input`, the unions and intersections.**  With moreover the leading response on the
heads (the rows `t + i`, `0 < i ≤ c`, of the contrast vanish through column `n - t`), the two weak
heads have union `U` and intersection `L`, at `t` and at `n - t`. -/
theorem heads_union_inter (E : EndData F G N t c) {b : ℕ} (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0) :
    labels F t c ∪ labels G t c = labels F 0 c ∧
      labels F t c ∩ labels G t c = labels F (N - c) c ∧
      labels F (N - (t + c)) c ∪ labels G (N - (t + c)) c = labels F 0 c ∧
      labels F (N - (t + c)) c ∩ labels G (N - (t + c)) c = labels F (N - c) c := by
  have h := E.pair
  have ct := E.width
  have room := E.room
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  obtain ⟨P, Zs, D, -, -, -, inter, union'⟩ := end_pieces E cb bt transverse
  obtain ⟨-, lead⟩ := row_lag h D.left D.capF D.capG room E.lag
  have lag : ∀ k < t, uA h.right k = uA h.left k := fun k hk => by
    rw [uA_agree h.right D.left D.capG hk, uA_agree h.left D.left D.capF hk]
  have union := labels_union h D.left D.capF D.capG ct room lag lead response E.one
  -- the turned pair
  have lagT : ∀ k < t, uA h.rot.right k = uA h.rot.left k := fun k hk => by
    change uA (isConnectedSkew_rotate h.right) k = uA (isConnectedSkew_rotate h.left) k
    rw [uA_agree _ D.right D.capGs hk, uA_agree _ D.right D.capFs hk]
  have unionT := labels_union h.rot D.right D.capFs D.capGs ct room lagT
    (by rw [h.ent_rot]; exact neg_ne_zero.2 lead)
    (fun i i0 ic => by rw [h.ent_rot, response i i0 ic, neg_zero]) E.one_turned
  refine ⟨union, inter, union', ?_⟩
  ext ⟨i, x⟩
  by_cases hi : i ≤ c
  · have f := mem_labels_rotate h.left (p := t) (c := c) (i := c - i) (by omega) (by omega) (!x)
    have g := mem_labels_rotate h.right (p := t) (c := c) (i := c - i) (by omega) (by omega) (!x)
    have z := mem_labels_rotate h.left (p := 0) (c := c) (i := c - i) (by omega) (by omega) (!x)
    rw [← unionT, mem_union, f, g, Bool.not_not, show c - (c - i) = i by omega, sF, sG,
      show N - (0 + c) = N - c by omega] at z
    rw [mem_inter, ← not_iff_not, not_and_or]
    exact z
  · rw [mem_inter]
    exact iff_of_false (fun m => hi (le_of_mem_labels m.1)) fun m => hi (le_of_mem_labels m)

/-! ### The order of the heads -/

/-- The coefficient `∂_{h_{p+c}} u_p` of a word with a weak head at `p` depends only on the mask
of the head. -/
theorem dh_head {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {p q c : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : p + c < span A) (hb : q + c < span B)
    (cA : heightB A (p - 1) = 1) (cA' : heightB A (p + c) = 1)
    (cB : heightB B (q - 1) = 1) (cB' : heightB B (q + c) = 1)
    (same : labels A p c = labels B q c) {ℓ m : ℕ+} (hℓ : (ℓ : ℕ) = p + c)
    (hm : (m : ℕ) = q + c) :
    dh ℓ (uA hA p) = dh m (uA hB q) ∧ coeff p (qS hA ℓ) = dh ℓ (uA hA p) := by
  rw [labels_eq_iff] at same
  -- the derivative of the input is a solution of the heat system with one source
  have system : ∀ {D : Diagram} (hD : IsConnectedSkew D) (ℓ : ℕ+) (r : ℕ), (ℓ : ℕ) = r + c →
      r + c < span D → 1 ≤ r → heightB D (r - 1) = 1 →
      (∀ k < r, dh ℓ (uA hD k) = 0) ∧ ∀ k ≤ r + c, k ∈ boundaryX D → 1 ≤ k →
        heat (fun j => dh ℓ (uA hD j)) k = if k = r + c then -1 else 0 := by
    intro D hD ℓ r hℓ hs hr cut
    have test : ∀ k ≤ r + c, k ∈ boundaryX D →
        heat (fun j => dh ℓ (uA hD j)) k = if k = r + c then -1 else 0 := by
      intro k hk kx
      have d := dh_heat ℓ (uA hD) k
      rw [(isInput_uA hD).test k kx (by omega), dh_zero] at d
      split_ifs with e
      · rw [if_pos (by omega), show k - ℓ = 0 by omega, uA_zero] at d
        linear_combination -d
      · rw [if_neg (by omega), add_zero] at d
        exact d.symm
    refine ⟨fun k hk => ?_, fun k hk kx _ => test k hk kx⟩
    refine (weak_system hD (m := r - 1) (by omega) cut 0).2 (fun j => dh ℓ (uA hD j))
      (by change dh ℓ (uA hD 0) = 0; rw [uA_zero, dh_one])
      (fun j _ h => by
        change dh ℓ (uA hD j) = 0
        rw [(isInput_uA hD).support j h, dh_zero])
      (fun j hj => ?_) k (by omega)
    have m := mem_upTo.1 hj
    exact (test j (by omega) m.2.2).trans (ite_eq_right (by omega))
  obtain ⟨lowA, testA⟩ := system hA ℓ p hℓ ha hp cA
  obtain ⟨lowB, testB⟩ := system hB m q hm hb hq cB
  refine ⟨?_, coeff_qS_of_low hA lowA⟩
  set w : ℕ → HField := fun j => dh m (uA hB j) with hw
  set v : ℕ → HField := fun j => if p ≤ j then w (j - p + q) else 0 with hv
  have shift : ∀ i, heat v (p + i) = heat w (q + i) := by
    intro i
    unfold heat
    rw [show p + i + 1 = p + (i + 1) by omega, show q + i + 1 = q + (i + 1) by omega,
      sum_range_add (fun j => hK (p + i - j) * v j) p (i + 1),
      sum_range_add (fun j => hK (q + i - j) * w j) q (i + 1),
      sum_eq_zero (s := range p) fun j hj => by
        rw [mem_range] at hj
        rw [hv]
        simp only [if_neg (not_le.2 hj), mul_zero],
      sum_eq_zero (s := range q) fun j hj => by
        rw [mem_range] at hj
        rw [hw]
        simp only [lowB j hj, mul_zero]]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [hv]
    simp only [if_pos (Nat.le_add_right p j)]
    rw [show p + j - p + q = q + j by omega, show p + i - (p + j) = q + i - (q + j) by omega]
  have key := (weak_system hA ha cA' 0).2 (fun j => dh ℓ (uA hA j) - v j) ?_ ?_ ?_ p (by omega)
  · rw [hv, sub_eq_zero] at key
    simp only [le_refl, if_true, Nat.sub_self, zero_add] at key
    exact key
  · change dh ℓ (uA hA 0) - v 0 = 0
    rw [uA_zero, dh_one, hv]
    simp only [if_neg (show ¬ p ≤ 0 by omega), sub_zero]
  · intro j hj hjY
    change dh ℓ (uA hA j) - v j = 0
    rw [(isInput_uA hA).support j hjY, dh_zero, hv]
    dsimp only
    split_ifs with pj
    · have e := (same (j - p) (by omega)).1
      rw [show p + (j - p) = j by omega, show q + (j - p) = j - p + q by omega] at e
      rw [hw]
      simp only [(isInput_uA hB).support _ (fun m => hjY (e.2 m)), dh_zero, sub_zero]
    · rw [sub_zero]
  · intro k hk
    have mk := mem_upTo.1 hk
    have split : heat (fun j => dh ℓ (uA hA j) - v j) k
        = heat (fun j => dh ℓ (uA hA j)) k - heat v k := by
      unfold heat
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [split, testA k mk.2.1 mk.2.2 mk.1]
    rcases lt_or_ge k p with kp | pk
    · rw [if_neg (by omega), zero_sub, neg_eq_zero]
      exact sum_eq_zero fun j hj => by
        rw [mem_range] at hj
        rw [hv]
        simp only [if_neg (show ¬ p ≤ j by omega), mul_zero]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le pk
      have e := (same i (by omega)).2
      rw [shift, testB (q + i) (by omega) (e.1 mk.2.2) (by omega)]
      split_ifs <;> first | omega | ring

/-- **`lem:cap-input`, the reversal.**  The ordered pair of weak heads at `n - t` is the reverse
of the pair at `t`. -/
theorem heads_reverse (E : EndData F G N t c) {b : ℕ} (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0) :
    labels F (N - (t + c)) c = labels G t c ∧ labels G (N - (t + c)) c = labels F t c := by
  have h := E.pair
  have ct := E.width
  have room := E.room
  have ht : 0 < t := by omega
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  obtain ⟨u1, i1, u2, i2⟩ := heads_union_inter E cb bt transverse response
  obtain ⟨P, Zs, D, -⟩ := end_pieces E cb bt transverse
  obtain ⟨before, lead⟩ := row_lag h D.left D.capF D.capG room E.lag
  have above : ∀ a < t, ent h.xM a (N - (t + c)) = 0 := fun a ha =>
    rows_below h D.left D.capF D.capG room a ha _ (by omega)
  -- the cuts of the heads at `n - t`
  have cuts : ∀ {A : Diagram}, IsConnectedSkew A → span A = N →
      heightB (rotate A) (t - 1) = 1 → heightB (rotate A) (t + c) = 1 →
      heightB A (N - (t + c) - 1) = 1 ∧ heightB A (N - (t + c) + c) = 1 := by
    intro A hA sA x y
    rw [height_rotate hA (by omega), sA] at x y
    rw [show N - (t + c) + c = N - (t - 1) - 1 by omega,
      show N - (t + c) - 1 = N - (t + c) - 1 from rfl]
    exact ⟨y, x⟩
  have F2 := cuts h.left sF D.capFs.cut_before D.capFs.cut_after
  have G2 := cuts h.right sG D.capGs.cut_before D.capGs.cut_after
  have cF := card_head h.left (p := t) (c := c) ht (by omega) D.capF.cut_before D.capF.cut_after
  have cF' := card_head h.left (p := N - (t + c)) (c := c) (by omega) (by omega) F2.1 F2.2
  -- the two orders
  have order : (labels F (N - (t + c)) c = labels F t c ∧
        labels G (N - (t + c)) c = labels G t c) ∨
      (labels F (N - (t + c)) c = labels G t c ∧ labels G (N - (t + c)) c = labels F t c) := by
    have both : ∀ {A B C D : Finset (ℕ × Bool)}, A ∪ B = C ∪ D → A ∩ B = C ∩ D → A = C →
        B = D := by
      intro A B C D hu hi e
      subst e
      ext x
      have hu' := Finset.ext_iff.1 hu x
      have hi' := Finset.ext_iff.1 hi x
      simp only [mem_union, mem_inter] at hu' hi'
      tauto
    have U := u2.trans u1.symm
    have L := i2.trans i1.symm
    have gain1 : (labels F t c \ labels G t c).card = 1 := by
      have cG := card_head h.right (p := t) (c := c) ht (by omega) D.capG.cut_before
        D.capG.cut_after
      have g := sum_gain F G t c
      rw [E.one] at g
      have s := card_sdiff_add_card_inter (labels G t c) (labels F t c)
      have s' := card_sdiff_add_card_inter (labels F t c) (labels G t c)
      rw [inter_comm] at s
      omega
    obtain ⟨x, hx⟩ := card_eq_one.1 gain1
    by_cases m : x ∈ labels F (N - (t + c)) c
    · left
      have sub : labels F t c ⊆ labels F (N - (t + c)) c := by
        intro y hy
        by_cases g : y ∈ labels G t c
        · have : y ∈ labels F t c ∩ labels G t c := mem_inter.2 ⟨hy, g⟩
          rw [← L] at this
          exact (mem_inter.1 this).1
        · have : y ∈ labels F t c \ labels G t c := mem_sdiff.2 ⟨hy, g⟩
          rw [hx, mem_singleton] at this
          rwa [this]
      have e := (eq_of_subset_of_card_le sub (by omega)).symm
      exact ⟨e, both U L e⟩
    · right
      have xF : x ∈ labels F t c := by
        have : x ∈ labels F t c \ labels G t c := by rw [hx]; exact mem_singleton_self x
        exact (mem_sdiff.1 this).1
      have xG' : x ∈ labels G (N - (t + c)) c := by
        have : x ∈ labels F (N - (t + c)) c ∪ labels G (N - (t + c)) c := by
          rw [U]; exact mem_union_left _ xF
        exact (mem_union.1 this).resolve_left m
      have sub : labels F t c ⊆ labels G (N - (t + c)) c := by
        intro y hy
        by_cases g : y ∈ labels G t c
        · have : y ∈ labels F t c ∩ labels G t c := mem_inter.2 ⟨hy, g⟩
          rw [← L] at this
          exact (mem_inter.1 this).2
        · have : y ∈ labels F t c \ labels G t c := mem_sdiff.2 ⟨hy, g⟩
          rw [hx, mem_singleton] at this
          rwa [this]
      have cG' := card_head h.right (p := N - (t + c)) (c := c) (by omega) (by omega) G2.1 G2.2
      have e := (eq_of_subset_of_card_le sub (by omega)).symm
      refine ⟨both (A := labels G (N - (t + c)) c) (C := labels F t c) (D := labels G t c) ?_ ?_ e,
        e⟩
      · rw [union_comm, U]
      · rw [inter_comm, L]
  refine order.resolve_left fun ⟨eF, eG⟩ => ?_
  -- the same order would make the contrast symmetric at `(t, n - t)`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ+, (ℓ : ℕ) = t + c := ⟨⟨t + c, by omega⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = N - (t + c) + c := ⟨⟨N - t, by omega⟩, by
    change N - t = _; omega⟩
  have kF := dh_head h.left h.left (p := N - (t + c)) (q := t) (c := c) (by omega) ht (by omega)
    (by omega) F2.1 F2.2 D.capF.cut_before D.capF.cut_after eF hm hℓ
  have kG := dh_head h.right h.right (p := N - (t + c)) (q := t) (c := c) (by omega) ht (by omega)
    (by omega) G2.1 G2.2 D.capG.cut_before D.capG.cut_after eG hm hℓ
  have kF' := dh_head h.left h.left (p := t) (q := t) (c := c) ht ht (by omega)
    (by omega) D.capF.cut_before D.capF.cut_after D.capF.cut_before D.capF.cut_after rfl hℓ hℓ
  have kG' := dh_head h.right h.right (p := t) (q := t) (c := c) ht ht (by omega)
    (by omega) D.capG.cut_before D.capG.cut_after D.capG.cut_before D.capG.cut_after rfl hℓ hℓ
  have w0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS, pairedW, sum_range_one, uA_zero, uA_zero, mul_one]
  have near := h.log_row ℓ (by omega) (i := t) (by omega)
  have far := h.log_row m (by omega) (i := N - (t + c)) (by omega)
  rw [show N - (ℓ : ℕ) = N - (t + c) by omega, sum_range_succ, Nat.sub_self, w0, mul_one,
    sum_eq_zero fun a ha => by
      rw [mem_range] at ha
      rw [before a ha, zero_mul], zero_add, kG'.2, kF'.2] at near
  rw [show N - (m : ℕ) = t by omega, sum_range_succ, Nat.sub_self, w0, mul_one,
    sum_eq_zero fun a ha => by
      rw [mem_range] at ha
      rw [h.ent_skew, above a ha, neg_zero, zero_mul], zero_add, kG.2, kF.2, kG.1, kF.1,
    near, h.ent_skew (N - (t + c)) t] at far
  exact lead ((mul_eq_zero.1 (show (2 : HField) * ent h.xM t (N - (t + c)) = 0 by
    linear_combination far)).resolve_left two_ne_zero)

/-! ### The hypotheses from the grades, or from the unions -/

/-- The transverse zeros and the leading response are entries of the grades `1, …, b - 1`. -/
theorem of_grades (h : Coequal F G N) {b : ℕ} (cb : c < b) (bt : b ≤ t) (room : t + c < N)
    (grades : ∀ i j, i ≤ N → j ≤ N → N - c < i + j → i + j < N - c + b → ent h.xM i j = 0) :
    (∀ j, 0 < j → j < b → ent h.xM t (N - (t + c) + j) = 0) ∧
      ∀ i, 0 < i → i ≤ c → ent h.xM (t + i) (N - (t + c)) = 0 :=
  ⟨fun j j0 jb => grades _ _ (by omega) (by omega) (by omega) (by omega),
    fun i i0 ic => grades _ _ (by omega) (by omega) (by omega) (by omega)⟩

/-- **The response and the transverse zeros through `c` from the two unions.**  Both are
properties of the words: the unions of the heads at `t` and at `n - t` are `U`. -/
theorem of_unions (E : EndData F G N t c)
    (union : labels F t c ∪ labels G t c = labels F 0 c)
    (union' : labels F (N - (t + c)) c ∪ labels G (N - (t + c)) c = labels F 0 c) :
    (∀ j, 0 < j → j < c + 1 → ent E.pair.xM t (N - (t + c) + j) = 0) ∧
      ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0 := by
  have h := E.pair
  have ct := E.width
  have room := E.room
  have ht : 0 < t := by omega
  have sF : span F = N := h.span_left
  obtain ⟨P, Zs, D⟩ := cap_input_words h room E.lag E.heads E.turned
  have sP := D.capF.span_P
  have sZ : span Zs = t + c := D.capFs.span_P
  have sZr : span (rotate Zs) = t + c := by rw [span_rotate, sZ]
  obtain ⟨before, lead⟩ := row_lag h D.left D.capF D.capG room E.lag
  have lag : ∀ k < t, uA h.right k = uA h.left k := fun k hk => by
    rw [uA_agree h.right D.left D.capG hk, uA_agree h.left D.left D.capF hk]
  refine ⟨fun j j0 jc => ?_,
    response_of_union h D.left D.capF D.capG ct room lag lead E.one union⟩
  obtain ⟨-, α, -, -, -, -, amp⟩ := cap_input D
  obtain ⟨-, row⟩ := amp before
  have initP : labels P 0 c = labels F 0 c :=
    labels_of_agree (t := t) (by rw [sF]; omega) (by omega) ct fun k hk => D.capF.agree k hk
  have cutZ : heightB (rotate Zs) c = 1 := by
    rw [height_rotate D.right (by omega), show span Zs - c - 1 = t - 1 by omega,
      ← D.capFs.cut_before]
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(D.capFs.agree i (by omega)).1, (D.capFs.agree i (by omega)).2]
  have same := uA_eq_of_labels (isConnectedSkew_rotate D.right) D.left (c := c) (by omega)
    (by omega) cutZ (((labels_turned h D E.one_turned).trans union').trans initP.symm)
  have dvd : X ^ (c + 1) ∣ uS (isConnectedSkew_rotate D.right) - uS D.left :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk => by
      rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, same k (by omega),
        sub_self]
  have d' := dvd.mul_right (uS D.left)⁻¹
  rw [sub_mul, PowerSeries.mul_inv_cancel _ (uS_ne_zero D.left)] at d'
  have z := PowerSeries.X_pow_dvd_iff.1 d' j jc
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at z
  have r := row j (by omega)
  change ent h.xM t (N - (t + c) + j) = _ at r
  rw [r, z, mul_zero]

end SkewExistenceAyb.Caps
