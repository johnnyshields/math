/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.Domains
import SkewExistenceAyb.ClosingInternal.Periodic
import SkewExistenceAyb.ClosingInternal.Translation
import SkewExistenceAyb.ClosingInternal.Translates

/-!
# A joint witness for the domain inputs, with a step of the growth

* `lists_vanish_of_shared`: two orientations cannot carry the same lists, unless these vanish.
* `translateInputs_joint`: `TranslateInputs` holds with the same lists, windows `99` and `109`.
* `domainInputs_joint`: `DomainInputs` holds, with `d = 5 < b = 10`, a step `5 → 10` and nonzero
  lists, and `NestedUpper`, for the ribbon of span `100` with vertical steps `3, 4, 7, 9 mod 10`
  against its
  half-turn, on the windows at `39` and `49`.  The window differences vanish near the windows.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset
open PowerSeries (coeff)

/-- **The turned lists are the negated ones**: a `SlabDomains` for the pair and one for its turn
with the same `Q` force `Q` to vanish at every fitting position. -/
theorem lists_vanish_of_shared {F G F' G' : Diagram} {l l' e b c D D₁ n m p p' q q' : ℕ}
    {h : Coequal F G l} {h' : Coequal F' G' l'}
    {hreach : ∀ i j, i + j + e < l → SkewExistenceAyb.ent h.xM i j = 0}
    {hreach' : ∀ i j, i + j + e < l' → SkewExistenceAyb.ent h'.xM i j = 0}
    {Q : ℕ → ZMod b → HField}
    (S : SlabDomains h h' hreach hreach' b c D n p p' Q)
    (T : SlabDomains h.rot h'.rot (reach_rot hreach) (reach_rot hreach') b c D₁ m q q' Q)
    {u i : ℕ} (hu : u < b) (il : i ≤ l) (f1 : u ≤ i + e) (f2 : i + e ≤ l + u)
    (ex : ¬(0 < u ∧ (((c : ℤ) - e : ℤ) : ZMod b) + u = 0 ∧ (i : ZMod b) = 0)) :
    Q u ((i : ZMod b) - u) = 0 := by
  have a := S.reads u hu i il f1 f2 ex
  have a' := T.reads u hu i il f1 f2 ex
  have neg : (h.rot.board e (reach_rot hreach)).arm u i = -(h.board e hreach).arm u i := by
    change armF (SkewExistenceAyb.ent h.rot.xM) l e u i = -armF (SkewExistenceAyb.ent h.xM) l e u i
    unfold armF
    split_ifs
    exact h.ent_rot _ _
  rw [neg, a] at a'
  exact CharZero.neg_eq_self_iff.1 a'

private def S0 : Finset (ZMod 10) := {3, 4, 7, 9}
private def S1 : Finset (ZMod 10) := {7, 6, 3, 1}

/-- The leading list. -/
private def lead (s : ZMod 10) : ℤ := (if s ∈ S0 then 1 else 0) - (if s ∈ S1 then 1 else 0)

private theorem hK_one_ne : hK 1 ≠ 0 := fun h => by
  have d := dh_hK 1 1
  rw [h, dh_zero] at d
  exact zero_ne_one (d.trans (ite_eq_left rfl))

variable {b N : ℕ} {S S' : Finset (ZMod b)} {D D' : Diagram}

private theorem kappa_zero (R : Rib D N S) (R' : Rib D' N S') (i : ℕ) :
    kappa R R' i 0 = -(if i < N ∧ (i : ZMod b) ∈ S then 1 else 0) := by
  unfold kappa
  simp [aI_zero, lN_diag]

private theorem kappa_one (R : Rib D N S) (R' : Rib D' N S') (i : ℕ) (i1 : 1 ≤ i) :
    kappa R R' i 1 = -(lN R i (i - 1) + lN R i i * aI R' 1 + aI R 1 * lN R (i - 1) (i - 1)) := by
  unfold kappa
  simp [sum_range_succ, aI_zero, Nat.sub_add_cancel i1]

private theorem aI_one (R : Rib D N S) (N1 : 1 < N) :
    aI R 1 = if ((1 : ℕ) : ZMod b) ∈ S then hK 1 else 0 := by
  rw [aI_rec R one_pos, sum_range_one, show 1 - (0 + 1) = 0 from rfl, aI_zero R, mul_one,
    Nat.zero_add]
  split_ifs with h
  · have t := (R.tests 1).2 ⟨N1, h⟩
    have e := (isInput_uA R.connected).test 1 t.1 (R.span_eq.symm ▸ t.2)
    unfold heat at e
    rw [sum_range_succ, sum_range_one, uA_zero, Nat.sub_self, hK_zero_eq, one_mul, mul_one,
      Nat.sub_zero] at e
    rw [eq_neg_of_add_eq_zero_right e, neg_neg]
  · rw [(isInput_uA R.connected).support 1 fun c => h ((R.inputs 1).1 ⟨c, one_ne_zero⟩).2,
      neg_zero]

private theorem lN_sub (R : Rib D N S) (x : ℕ) (xN : x + 1 < N) :
    lN R (x + 1) x = if ((x + 1 : ℕ) : ZMod b) ∈ S ∧ (x : ZMod b) ∈ S then -hK 1 else 0 := by
  split_ifs with h
  · rw [lN_rec R x 1 ⟨xN, h.1⟩ ⟨by omega, h.2⟩, ite_eq_right one_ne_zero, sum_range_one,
      Nat.add_zero, lN_diag, ite_eq_left ⟨by omega, h.2⟩, mul_one, zero_sub]
  · by_contra ne
    unfold lN SkewExistenceAyb.ent at ne
    split_ifs at ne with c
    · obtain ⟨a, b'⟩ := (isProperInv_lM R.connected R.span_eq).support _ _ ne
      exact h ⟨((R.inputs (x + 1)).1 a).2, ((R.tests x).1 b').2⟩
    · exact ne rfl

/-- Upper entries of a domain of a ribbon vanish. -/
private theorem upper {F G : Diagram} {l e : ℕ} (g : Coequal F G l)
    (hg : ∀ i j, i + j + e < l → SkewExistenceAyb.ent g.xM i j = 0)
    (cut : ∀ y < l, IsCut F y) (x y : ℤ) (xy : x < y) : (g.board e hg).ent x y = 0 := by
  by_cases out : x < 0 ∨ (l : ℤ) < y
  · exact board_ent_outside out
  obtain ⟨x, rfl⟩ : ∃ x' : ℕ, x = x' := ⟨x.toNat, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℕ, y = y' := ⟨y.toNat, by omega⟩
  exact board_ent_cut (cut x (by omega)) le_rfl (by omega) (by omega)

set_option maxRecDepth 4000 in
/-- The ribbon pair of span `n`, `10 ∣ n`: lists with a step `5 → 10` and nonzero grade one. -/
private theorem ribbon_data (n : ℕ) (n40 : 40 ≤ n) (n0 : (n : ZMod 10) = 0) :
    ∃ (F : Diagram) (RF : Rib F n S0) (RG : Rib (SkewGluing.rotate F) n S1)
      (h : Coequal F (SkewGluing.rotate F) n)
      (hr : ∀ i j, i + j + 0 < n → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      SlabLists 10 5 0 0 Q ∧ IsSucc 0 0 Q 5 10 ∧ Q 1 2 ≠ Q 1 7 ∧
      (∀ v < 10, ∀ z : ZMod 10, ∀ m : ℕ, 10 + v < m → dh m.toPNat' (Q v z) = 0) ∧
      ReadsOff (h.board 0 hr) 10 ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) Q ∧
      ReadsOff (h.rot.board 0 (reach_rot hr)) 10 ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10)
        (fun u s => -Q u s) ∧
      (∀ i g : ℕ, g ≤ i → i ≤ n →
        SkewExistenceAyb.ent (cM h.left h.span_left) i (n - (i - g)) = kappa RF RG i g) := by
  obtain ⟨F, RF⟩ := exists_ribbon (b := 10) (N := n) (S := S0) (by omega) (by decide)
    (by rw [n0]; decide)
  have cutG : ∀ y < n, IsCut (SkewGluing.rotate F) y := by
    intro y hy
    refine ⟨by rw [span_rotate, RF.span_eq]; exact hy, ?_⟩
    rw [Induction.heightB_rotate RF.connected (by rw [RF.span_eq]; exact hy), RF.span_eq]
    exact (RF.cut (n - 1 - y) (by omega)).2
  have RG : Rib (SkewGluing.rotate F) n S1 := by
    have e : S0.image (fun r => ((n : ℕ) : ZMod 10) - r) = S1 := by
      rw [n0]
      decide
    exact e ▸ rotate_ribbon RF cutG
  have RF2 : Rib (SkewGluing.rotate (SkewGluing.rotate F)) n S0 := by
    rw [SkewGluing.rotate_rotate]
    exact RF
  let h : Coequal F (SkewGluing.rotate F) n :=
    ⟨RF.connected, RG.connected, (cellSchur_rotate F).symm, RF.span_eq⟩
  have CF : ∀ i g : ℕ, g ≤ i → i ≤ n →
      SkewExistenceAyb.ent (cM h.left h.span_left) i (n - (i - g)) = kappa RF RG i g :=
    fun i g gi iN => ent_eq_kappa RF RG gi iN
  have CG : ∀ i g : ℕ, g ≤ i → i ≤ n →
      SkewExistenceAyb.ent (cM h.right h.span_right) i (n - (i - g)) = kappa RG RF2 i g :=
    fun i g gi iN => ent_eq_kappa RG RF2 gi iN
  have xM : ∀ i j : ℕ, SkewExistenceAyb.ent h.xM i j
      = SkewExistenceAyb.ent (cM h.right h.span_right) i j
        - SkewExistenceAyb.ent (cM h.left h.span_left) i j := by
    intro i j
    unfold SkewExistenceAyb.ent Coequal.xM
    split_ifs
    exacts [rfl, (sub_zero 0).symm]
  have hr : ∀ i j : ℕ, i + j + 0 < n → SkewExistenceAyb.ent h.xM i j = 0 := by
    intro i j ij
    have z : ∀ {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = n),
        (∀ y < n, IsCut A y) → SkewExistenceAyb.ent (cM hA hN) i j = 0 := by
      intro A hA hN cut
      have := cM_eq_zero_of_cut hA hN (c := i) (i := i) (j := n - j) (cut i (by omega)) le_rfl
        (by omega) (by omega)
      rwa [show n - (n - j) = j by omega] at this
    rw [xM, z h.left h.span_left RF.cut, z h.right h.span_right cutG, sub_self]
  set δ : ℕ → ℕ → HField := fun i g => kappa RG RF2 i g - kappa RF RG i g with hδ
  have entX : ∀ i g : ℕ, g ≤ i → i ≤ n → SkewExistenceAyb.ent h.xM i (n - (i - g)) = δ i g :=
    fun i g gi iN => by rw [xM, CG i g gi iN, CF i g gi iN]
  have per : ∀ i i' g : ℕ, (i : ZMod 10) = i' → g ≤ i → g ≤ i' → i ≤ n → i' ≤ n →
      δ i g = δ i' g := fun i i' g r a a' c c' => by
    simp only [hδ]
    rw [kappa_periodic RG RF2 r a a' c c', kappa_periodic RF RG r a a' c c']
  set Q : ℕ → ZMod 10 → HField := fun u s => δ (s.val + u + 10) u with hQ
  have Qat : ∀ u : ℕ, u < 10 → ∀ i : ℕ, u ≤ i → i ≤ n → ∀ s : ZMod 10, (i : ZMod 10) = s + u →
      δ i u = Q u s := by
    intro u hu i ui il s r
    have := s.val_lt
    refine per _ _ _ ?_ ui (by omega) il (by omega)
    rw [r]
    push_cast
    rw [ZMod.natCast_zmod_val, show (10 : ZMod 10) = 0 by decide, add_zero]
  have arm : ∀ u i : ℕ, u ≤ i → i ≤ n → (h.board 0 hr).arm u i = δ i u := by
    intro u i ui il
    change armF (SkewExistenceAyb.ent h.xM) n 0 u i = _
    rw [armF, ite_eq_left (by omega), ← entX i u ui il,
      show n + u - 0 - i = n - (i - u) by omega]
  have reads : ReadsOff (h.board 0 hr) 10 ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) Q := by
    intro u hu i il f1 _ _
    change i ≤ n at il
    change u ≤ i + 0 at f1
    rw [arm u i (by omega) il]
    exact Qat u hu i (by omega) il _ (by ring)
  have reads' : ReadsOff (h.rot.board 0 (reach_rot hr)) 10
      ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) (fun u s => -Q u s) := by
    intro u hu i il f1 f2 ex
    have neg : (h.rot.board 0 (reach_rot hr)).arm u i = -(h.board 0 hr).arm u i := by
      change armF (SkewExistenceAyb.ent h.rot.xM) n 0 u i
        = -armF (SkewExistenceAyb.ent h.xM) n 0 u i
      unfold armF
      split_ifs <;> first | exact h.ent_rot _ _ | simp
    rw [neg]
    exact congrArg Neg.neg (reads u hu i il f1 f2 ex)
  -- the reflection of the difference
  have skewδ : ∀ i u : ℕ, u ≤ i → i ≤ n → δ i u = -δ (n - i + u) u := by
    intro i u ui il
    rw [← entX i u ui il, ← entX (n - i + u) u (by omega) (by omega), h.ent_skew,
      show n - (i - u) = n - i + u by omega, show n - (n - i + u - u) = i by omega]
  have skew : ∀ u : ℕ, u < 10 → ∀ s : ZMod 10, Q u (0 - u - s) = -Q u s := by
    intro u hu s
    have := s.val_lt
    have e := skewδ (s.val + u + 10) u (by omega) (by omega)
    have r : ((n - (s.val + u + 10) + u : ℕ) : ZMod 10) = (0 - u - s) + u := by
      rw [show n - (s.val + u + 10) + u = n - (s.val + 10) by omega, Nat.cast_sub (by omega),
        Nat.cast_add, ZMod.natCast_zmod_val, n0, show ((10 : ℕ) : ZMod 10) = 0 by decide,
        add_zero]
      ring
    rw [← Qat u hu _ (by omega) (by omega) _ r]
    change _ = -δ (s.val + u + 10) u
    rw [e, neg_neg]
  have Q0 : ∀ s, Q 0 s = (lead s : HField) := by
    intro s
    have := s.val_lt
    have r : ((s.val + 0 + 10 : ℕ) : ZMod 10) = s := by
      push_cast
      rw [ZMod.natCast_zmod_val, show (10 : ZMod 10) = 0 by decide, add_zero, add_zero]
    change kappa RG RF2 (s.val + 0 + 10) 0 - kappa RF RG (s.val + 0 + 10) 0 = _
    rw [kappa_zero, kappa_zero, r]
    have lt : s.val + 0 + 10 < n := by omega
    simp only [lt, true_and, lead]
    push_cast
    ring
  have lists : SlabLists 10 5 0 0 Q := by
    refine ⟨by omega, by decide, by omega, fun s => ?_, fun u s _ hu _ => ?_, fun s => ?_,
      fun t ht => ?_, fun i h1 h2 => by omega, fun i h1 h2 => by omega⟩
    · have := skew 0 (by omega) s
      rwa [show (((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) = 0 by simp, Int.cast_zero,
        show (0 : ZMod 10) - s = 0 - ((0 : ℕ) : ZMod 10) - s by simp]
    · rw [show (((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) = 0 by simp, Int.cast_zero]
      exact skew u hu s
    · have key : ∀ s : ZMod 10, lead (s + 5) = lead s := by decide
      rw [Q0, Q0]
      exact_mod_cast congrArg (Int.cast : ℤ → HField) (key s)
    · have key : ∀ t : ZMod 10, (∀ s, lead (s + t) = lead s) → t = 0 ∨ t = 5 := by decide
      have := key t fun s => by
        have e := ht s
        rw [Q0, Q0] at e
        exact_mod_cast e
      rcases this with z | z
      · exact (show 5 ∣ 10 by decide).trans ((ZMod.natCast_eq_zero_iff _ _).1 z)
      · have v := congrArg ZMod.val z
        rw [ZMod.val_natCast, show (5 : ZMod 10).val = 5 by decide] at v
        omega
  -- the two values of grade one
  have one : ((1 : ℕ) : ZMod 10) ∉ S0 := by decide
  have one' : ((1 : ℕ) : ZMod 10) ∈ S1 := by decide
  have aF : aI RF 1 = 0 := by rw [aI_one RF (by omega), ite_eq_right one]
  have aG : aI RG 1 = hK 1 := by rw [aI_one RG (by omega), ite_eq_left one']
  have aF2 : aI RF2 1 = 0 := by rw [aI_one RF2 (by omega), ite_eq_right one]
  have diag : ∀ {S : Finset (ZMod 10)} {A : Diagram} (R : Rib A n S) (x : ℕ), x < n →
      lN R x x = if (x : ZMod 10) ∈ S then 1 else 0 := by
    intro S A R x xN
    rw [lN_diag]
    simp only [xN, true_and]
  have Q12 : Q 1 2 = hK 1 := by
    change kappa RG RF2 13 1 - kappa RF RG 13 1 = _
    rw [kappa_one RG RF2 13 (by omega), kappa_one RF RG 13 (by omega), aF, aG, aF2,
      show (13 : ℕ) - 1 = 12 by rfl, show (13 : ℕ) = 12 + 1 by rfl,
      lN_sub RG 12 (by omega), lN_sub RF 12 (by omega), diag RG _ (by omega),
      diag RG _ (by omega), diag RF _ (by omega), diag RF _ (by omega),
      ite_eq_right (show ¬((((12 + 1 : ℕ)) : ZMod 10) ∈ S1 ∧ ((12 : ℕ) : ZMod 10) ∈ S1) by
        decide),
      ite_eq_right (show ¬((((12 + 1 : ℕ)) : ZMod 10) ∈ S0 ∧ ((12 : ℕ) : ZMod 10) ∈ S0) by
        decide),
      ite_eq_right (show ((12 : ℕ) : ZMod 10) ∉ S1 by decide),
      ite_eq_left (show ((12 + 1 : ℕ) : ZMod 10) ∈ S0 by decide)]
    ring
  have Q17 : Q 1 7 = -hK 1 := by
    change kappa RG RF2 18 1 - kappa RF RG 18 1 = _
    rw [kappa_one RG RF2 18 (by omega), kappa_one RF RG 18 (by omega), aF, aG, aF2,
      show (18 : ℕ) - 1 = 17 by rfl, show (18 : ℕ) = 17 + 1 by rfl,
      lN_sub RG 17 (by omega), lN_sub RF 17 (by omega), diag RG _ (by omega),
      diag RG _ (by omega), diag RF _ (by omega), diag RF _ (by omega),
      ite_eq_right (show ¬((((17 + 1 : ℕ)) : ZMod 10) ∈ S1 ∧ ((17 : ℕ) : ZMod 10) ∈ S1) by
        decide),
      ite_eq_right (show ¬((((17 + 1 : ℕ)) : ZMod 10) ∈ S0 ∧ ((17 : ℕ) : ZMod 10) ∈ S0) by
        decide),
      ite_eq_left (show ((17 : ℕ) : ZMod 10) ∈ S1 by decide),
      ite_eq_right (show ((17 + 1 : ℕ) : ZMod 10) ∉ S1 by decide),
      ite_eq_right (show ((17 + 1 : ℕ) : ZMod 10) ∉ S0 by decide)]
    ring
  have ne : Q 1 2 ≠ Q 1 7 := by
    rw [Q12, Q17]
    exact fun e => hK_one_ne (CharZero.eq_neg_self_iff.1 e)
  have succ : IsSucc 0 0 Q 5 10 := by
    refine ⟨by decide, dvd_rfl, fun u _ s _ => ?_, fun t ht pres => ?_⟩
    · rw [ZMod.natCast_self, add_zero]
    have two : t = 0 ∨ t = 5 := by
      have m := (mem_H_nat (b := 10) (show 5 ∣ 10 by decide) t.val).1
        (by rwa [ZMod.natCast_zmod_val])
      have := t.val_lt
      have v : t.val = 0 ∨ t.val = 5 := by omega
      rcases v with v | v
      · exact Or.inl ((ZMod.val_eq_zero t).1 v)
      · refine Or.inr ?_
        rw [← ZMod.natCast_zmod_val t, v]
        rfl
    rcases two with rfl | rfl
    · exact zero_mem _
    have p := pres 1 (by omega) 2 fun c => by
      have := c.1
      omega
    exact absurd (p.symm.trans (congrArg (Q 1) (show (2 : ZMod 10) + 5 = 7 by decide))) ne
  have letters : ∀ v < 10, ∀ z : ZMod 10, ∀ m : ℕ, 10 + v < m → dh m.toPNat' (Q v z) = 0 := by
    intro v hv z m hm
    have := z.val_lt
    refine low_sub (low_kappa RG RF2 ?_) (low_kappa RF RG ?_) m (by omega) <;> omega
  exact ⟨F, RF, RG, h, hr, Q, lists, succ, ne, letters, reads, reads', CF⟩

/-- The domains of a ribbon pair of span `n`, `10 ∣ n`. -/
private theorem ribbon_domains (n : ℕ) (n0 : (n : ZMod 10) = 0) {A B : Diagram}
    (g : Coequal A B n) (hg : ∀ i j, i + j + 0 < n → SkewExistenceAyb.ent g.xM i j = 0)
    (R : ℕ → ZMod 10 → HField) (p p' w : ℕ) (cut : ∀ y < n, IsCut A y)
    (rd : ReadsOff (g.board 0 hg) 10 ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) R)
    (l1 : 20 ≤ p + 1) (l2 : 20 ≤ p' + 1) (r1 : p + w + 20 ≤ n) (r2 : p' + w + 20 ≤ n) :
    SlabDomains g g hg hg 10 0 5 w p p' R := by
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).1 n0
  have heads : HeadCuts A n 10 0 :=
    ⟨⟨t, by omega⟩, fun i _ _ => cut _ (by omega), fun i _ => cut _ (by omega)⟩
  have up := upper g hg cut
  refine ⟨heads, heads, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rd, rd,
    fun j j' x y _ _ cx _ xy => ?_, fun x r hr' => ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    by omega, by omega, by omega, by omega⟩
  · rw [up _ _ (by push_cast; omega), up _ _ (by push_cast; omega)]
  · have := up x (x + r) (by omega)
    exact ⟨this, this⟩

/-- **All the domain inputs hold together**, with a step of the growth and nonzero lists. -/
theorem domainInputs_joint :
    ∃ (F G : Diagram) (h : Coequal F G 100)
      (hreach : ∀ i j, i + j + 0 < 100 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      DomainInputs h h hreach hreach 10 0 5 39 49 Q ∧ IsSucc 0 0 Q 5 10 ∧ Q 1 2 ≠ Q 1 7
        ∧ NestedUpper h 10 0 5 (atPos Q) := by
  obtain ⟨F, RF, RG, h, hr, Q, lists, succ, ne, letters, reads, reads', CF⟩ :=
    ribbon_data 100 (by omega) (by decide)
  have cutG := RG.cut
  have per : ∀ i i' g : ℕ, (i : ZMod 10) = i' → g ≤ i → g ≤ i' → i ≤ 100 → i' ≤ 100 →
      kappa RF RG i g = kappa RF RG i' g := fun i i' g r a a' c c' =>
    kappa_periodic RF RG r a a' c c'
  -- the individual differences vanish near the windows
  have zero : ∀ i j : ℤ, -35 ≤ i → i ≤ 45 → i - 5 ≤ j → winDiff h h hr hr 39 49 i j = 0 := by
    intro i j lo hi ij
    unfold winDiff
    by_cases up : i < j
    · rw [upper h hr RF.cut _ _ (by omega), upper h hr RF.cut _ _ (by omega), sub_self]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, ((39 : ℕ) : ℤ) + 1 + i = x := ⟨(40 + i).toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, ((39 : ℕ) : ℤ) + 1 + j = y := ⟨(40 + j).toNat, by omega⟩
    have hx' : ((49 : ℕ) : ℤ) + 1 + i = (x + 10 : ℕ) := by omega
    have hy' : ((49 : ℕ) : ℤ) + 1 + j = (y + 10 : ℕ) := by omega
    have at_ : ∀ x y : ℕ, y ≤ x → x ≤ 100 →
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kappa RF RG x (x - y) := by
      intro x y yx xl
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((100 : ℕ) - (y : ℤ)) = _
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show (((100 : ℕ) : ℤ) - (y : ℤ)).toNat = 100 - (x - (x - y)) by omega]
      exact CF x (x - y) (by omega) xl
    rw [hx, hy, hx', hy', at_ x y (by omega) (by omega), at_ (x + 10) (y + 10) (by omega)
      (by omega), show x + 10 - (y + 10) = x - y by omega, sub_eq_zero]
    refine per _ _ _ ?_ (by omega) (by omega) (by omega) (by omega)
    push_cast
    rw [show (10 : ZMod 10) = 0 by decide, add_zero]
  have dom : ∀ {A B : Diagram} (g : Coequal A B 100)
      (hg : ∀ i j, i + j + 0 < 100 → SkewExistenceAyb.ent g.xM i j = 0)
      (R : ℕ → ZMod 10 → HField) (p p' : ℕ), (∀ y < 100, IsCut A y) →
      ReadsOff (g.board 0 hg) 10 ((((0 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) R →
      20 ≤ p + 1 → 20 ≤ p' + 1 → p + 40 ≤ 100 → p' + 40 ≤ 100 →
      SlabDomains g g hg hg 10 0 5 (2 * 10) p p' R :=
    fun g hg R p p' cut rd l1 l2 r1 r2 =>
      ribbon_domains 100 (by decide) g hg R p p' _ cut rd l1 l2 (by omega) (by omega)
  have nested : NestedUpper h 10 0 5 (atPos Q) := by
    intro D _ y T _ yl _ moved
    have vanish : ∀ x, x + T ≤ 100 → cI h x (x + T) = 0 := fun x le =>
      cM_eq_zero_of_cut h.left h.span_left (c := x) (i := x) (j := x + T)
        (RF.cut x (by omega)) le_rfl (by omega) le
    exact absurd ((vanish y (by omega)).trans (vanish (y + 10) (by omega)).symm) moved
  refine ⟨F, _, h, hr, Q, ⟨lists, by omega, .succ .base succ, letters, by decide,
    by decide, fun i j hij ne' => ?_, fun D D' hD hs ltD _ => ?_⟩,
    succ, ne, nested⟩
  · unfold Internal at hij
    exact absurd (zero i j (by omega) (by omega) (by omega)) ne'
  obtain ⟨d5, d10⟩ := hD.dvd (show 5 ∣ 10 by decide)
  have D5 : D = 5 := by
    obtain ⟨k, hk⟩ := d5
    have : k = 1 := by
      have := Nat.pos_of_dvd_of_pos d10 (by omega)
      omega
    omega
  subst D5
  have short : ∀ i j : ℤ, ∀ a : ℕ, a < 5 → j + a = i + (0 % 5 : ℕ) → -(3 * (10 : ℕ) : ℤ) ≤ i →
      i < 3 * (10 : ℕ) → winDiff h h hr hr 39 49 i j = 0 ∧
        turned 0 (winDiff h h hr hr 39 49) i j = 0 ∧
        turned (10 + 0) (winDiff h h hr hr 39 49) i j = 0 := by
    intro i j a aD ha lo hi
    refine ⟨zero i j (by omega) (by omega) (by omega), ?_, ?_⟩ <;>
    exact zero _ _ (by push_cast at *; omega) (by push_cast at *; omega)
      (by push_cast at *; omega)
  refine ⟨by omega, dom h hr Q 39 49 RF.cut reads (by omega) (by omega) (by omega) (by omega),
    dom h.rot (reach_rot hr) _ _ _ cutG reads' (by omega) (by omega) (by omega) (by omega),
    dom h.rot (reach_rot hr) _ _ _ cutG reads' (by omega) (by omega) (by omega) (by omega),
    fun u hu u0 z => ?_, fun u hu u0 z => ?_, fun i j _ _ a b' => by omega,
    fun i j a aD ha lo hi _ ne' => absurd (short i j a aD ha lo hi).1 ne',
    fun i j a aD ha lo hi _ ne' => absurd (short i j a aD ha lo hi).2.1 ne',
    fun i j a aD ha lo hi _ ne' => absurd (short i j a aD ha lo hi).2.2 ne'⟩ <;>
  · have z' : ((u : ℕ) : ZMod 10) = 0 := by simpa using z
    rw [ZMod.natCast_eq_zero_iff] at z'
    have := Nat.le_of_dvd u0 z'
    omega

set_option maxRecDepth 4000 in
/-- **All the inputs of the comparisons of two translates hold together**, with a step of the
growth, nonzero lists and distinct windows.  The difference vanishes near the windows. -/
theorem translateInputs_joint :
    ∃ (F G : Diagram) (h : Coequal F G 300)
      (hreach : ∀ i j, i + j + 0 < 300 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      TranslateInputs h hreach 10 0 5 1 1 99 Q ∧ IsSucc 0 0 Q 5 10 ∧ Q 1 2 ≠ Q 1 7 := by
  obtain ⟨F, RF, RG, h, hr, Q, lists, succ, ne, letters, reads, reads', CF⟩ :=
    ribbon_data 300 (by omega) (by decide)
  have nested : NestedUpper h 10 0 5 (atPos Q) := by
    intro D _ y T _ yl _ moved
    have vanish : ∀ x, x + T ≤ 300 → cI h x (x + T) = 0 := fun x le =>
      cM_eq_zero_of_cut h.left h.span_left (c := x) (i := x) (j := x + T)
        (RF.cut x (by omega)) le_rfl (by omega) le
    exact absurd ((vanish y (by omega)).trans (vanish (y + 10) (by omega)).symm) moved
  have zero : ∀ i j : ℤ, -80 ≤ i → i ≤ 100 → i - 20 ≤ j →
      winDiff h h hr hr 99 (99 + 1 * 10) i j = 0 := by
    intro i j lo hi ij
    unfold winDiff
    by_cases up : i < j
    · rw [upper h hr RF.cut _ _ (by omega), upper h hr RF.cut _ _ (by omega), sub_self]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, ((99 : ℕ) : ℤ) + 1 + i = x := ⟨(100 + i).toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, ((99 : ℕ) : ℤ) + 1 + j = y := ⟨(100 + j).toNat, by omega⟩
    have hx' : (((99 + 1 * 10 : ℕ)) : ℤ) + 1 + i = (x + 10 : ℕ) := by omega
    have hy' : (((99 + 1 * 10 : ℕ)) : ℤ) + 1 + j = (y + 10 : ℕ) := by omega
    have at_ : ∀ x y : ℕ, y ≤ x → x ≤ 300 →
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kappa RF RG x (x - y) := by
      intro x y yx xl
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((300 : ℕ) - (y : ℤ)) = _
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show (((300 : ℕ) : ℤ) - (y : ℤ)).toNat = 300 - (x - (x - y)) by omega]
      exact CF x (x - y) (by omega) xl
    rw [hx, hy, hx', hy', at_ x y (by omega) (by omega), at_ (x + 10) (y + 10) (by omega)
      (by omega), show x + 10 - (y + 10) = x - y by omega, sub_eq_zero]
    refine kappa_periodic RF RG ?_ (by omega) (by omega) (by omega) (by omega)
    push_cast
    rw [show (10 : ZMod 10) = 0 by decide, add_zero]
  have zeroT : ∀ i j : ℤ, -80 ≤ 10 - j → 10 - j ≤ 100 → (10 - j) - 20 ≤ 10 - i →
      turned (0 + 1 * 10) (winDiff h h hr hr 99 (99 + 1 * 10)) i j = 0 :=
    fun i j a b c => zero _ _ a b c
  have collar : ∀ i : ℤ, Near 10 1 i → -80 ≤ i ∧ i < 90 := by
    intro i hi
    unfold Near at hi
    omega
  refine ⟨F, _, h, hr, Q, ⟨lists, by omega, .succ .base succ, letters, by decide, nested,
    by omega, by omega, fun i j ni r ne' => ?_, fun i j ni hin _ ne' => ?_,
    fun D D' hD _ ltD => ?_⟩, succ, ne⟩
  · have := collar i ni
    exact absurd (zero i j (by omega) (by omega) (by omega)) ne'
  · have := collar i ni
    have := hin.1
    exact absurd (zero i j (by omega) (by omega) (by omega)) ne'
  obtain ⟨d5, d10⟩ := hD.dvd (show 5 ∣ 10 by decide)
  have D5 : D = 5 := by
    obtain ⟨k, hk⟩ := d5
    have : k = 1 := by
      have := Nat.pos_of_dvd_of_pos d10 (by omega)
      omega
    omega
  subst D5
  refine ⟨ribbon_domains 300 (by decide) h hr Q 99 (99 + 1 * 10) _ RF.cut reads (by omega)
      (by omega) (by omega) (by omega),
    ribbon_domains 300 (by decide) h.rot (reach_rot hr) _ _ _ _ RG.cut reads' (by omega)
      (by omega) (by omega) (by omega),
    fun u hu u0 z => ?_, fun u hu u0 z => ?_, fun i j ni i0 ij js => ?_,
    fun i j ni i0 ij js => by omega, fun z α zM _ _ a0 aD => ?_,
    fun z α zM _ _ a0 aD => ?_⟩
  · have z' : ((u : ℕ) : ZMod 10) = 0 := by simpa using z
    rw [ZMod.natCast_eq_zero_iff] at z'
    have := Nat.le_of_dvd u0 z'
    omega
  · have z' : ((u : ℕ) : ZMod 10) = 0 := by simpa using z
    rw [ZMod.natCast_eq_zero_iff] at z'
    have := Nat.le_of_dvd u0 z'
    omega
  · omega
  · exact zero _ _ (by omega) (by omega) (by omega)
  · exact zeroT _ _ (by omega) (by omega) (by omega)

end SkewExistenceAyb.ClosingInternal
