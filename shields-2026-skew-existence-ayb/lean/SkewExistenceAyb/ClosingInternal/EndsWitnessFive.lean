/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.TranslatesEnds
import SkewExistenceAyb.ClosingInternal.Joint
import Batteries.Tactic.OpenPrivate

/-!
# A joint witness at `c = 5`, with the comparisons against the initial head

`translateEndInputs_joint_five` and `endInputs_joint_five`: `TranslateEndInputs` and `EndInputs`
hold with `b = 10`, `c = d = 5`, a step `5 → 10`, nonzero lists and distinct windows `99` and
`109`.  Here `D ≤ c`, so the comparisons of the heads with the initial head are asked.  The
individual entries are periodic up to both ends, so these comparisons and the difference near the
windows vanish.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words SkewExistenceAyb.LastColumn Finset
open PowerSeries (coeff)

open private upper kappa_zero kappa_one aI_one lN_sub hK_one_ne from
  SkewExistenceAyb.ClosingInternal.Joint

private def T0 : Finset (ZMod 10) := {2, 3, 4, 9}
private def T1 : Finset (ZMod 10) := {3, 2, 1, 6}
private def lead5 (s : ZMod 10) : ℤ :=
  (if s ∈ T0 then 1 else 0) - (if s ∈ T1 then 1 else 0)

/-- A ribbon whose individual entries are periodic agrees with its initial head. -/
private theorem against_initial {S S' : Finset (ZMod 10)} {A A' : Diagram} {n : ℕ}
    (R : Rib A n S) (R' : Rib A' n S') (hN : span A = n)
    (K : ∀ i g : ℕ, g ≤ i → i ≤ n →
      SkewExistenceAyb.ent (cM R.connected hN) i (n - (i - g)) = kappa R R' i g)
    (D H : ℕ) (bH : 10 ∣ H) (le : H + 5 ≤ n) : AgainstInitial R.connected hN 5 D H := by
  have up : ∀ x y : ℕ, x < y → y ≤ n → kernelEntry R.connected hN x y = 0 := fun x y xy yn =>
    cM_eq_zero_of_cut R.connected hN (c := x) (i := x) (j := y) (R.cut x (by omega)) le_rfl xy yn
  have diag : ∀ x : ℕ, x ≤ n → kernelEntry R.connected hN x x = kappa R R' x 0 := by
    intro x xn
    exact K x 0 (Nat.zero_le _) xn
  have same : ∀ i j : ℕ, i ≤ j → j ≤ 5 →
      kernelEntry R.connected hN (H + i) (H + j) = kernelEntry R.connected hN i j := by
    intro i j ij j5
    rcases ij.lt_or_eq with lt | rfl
    · rw [up _ _ (by omega) (by omega), up _ _ lt (by omega)]
    rw [diag _ (by omega), diag _ (by omega)]
    refine kappa_periodic R R' ?_ (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 bH, zero_add]
  exact ⟨fun i j _ ij j5 ne => absurd (same i j ij (by omega)) ne,
    fun i j ij j5 ne => absurd (same i j (by omega) j5) ne⟩

set_option maxRecDepth 4000 in
/-- The ribbon pair of span `n`, `n = 5` modulo `10`: lists at `c = 5` with a step `5 → 10` and
nonzero grade one. -/
private theorem ribbon_five (n : ℕ) (n40 : 40 ≤ n) (n5 : (n : ZMod 10) = 5) :
    ∃ (F : Diagram) (RF : Rib F n T0) (RG : Rib (SkewGluing.rotate F) n T1)
      (h : Coequal F (SkewGluing.rotate F) n)
      (hr : ∀ i j, i + j + 0 < n → SkewExistenceAyb.ent h.xM i j = 0)
      (RF2 : Rib (SkewGluing.rotate (SkewGluing.rotate F)) n T0)
      (Q : ℕ → ZMod 10 → HField),
      SlabLists 10 5 5 0 Q ∧ IsSucc 5 0 Q 5 10 ∧ Q 1 1 ≠ Q 1 6 ∧
      (∀ v < 10, ∀ z : ZMod 10, ∀ m : ℕ, 10 + v < m → dh m.toPNat' (Q v z) = 0) ∧
      ReadsOff (h.board 0 hr) 10 ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) Q ∧
      ReadsOff (h.rot.board 0 (reach_rot hr)) 10 ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10)
        (fun u s => -Q u s) ∧
      (∀ i g : ℕ, g ≤ i → i ≤ n →
        SkewExistenceAyb.ent (cM h.left h.span_left) i (n - (i - g)) = kappa RF RG i g) ∧
      (∀ i g : ℕ, g ≤ i → i ≤ n →
        SkewExistenceAyb.ent (cM h.right h.span_right) i (n - (i - g)) = kappa RG RF2 i g) ∧
      (∀ u < 10, (h.board 0 hr).arm u (n - 5) = -Q u (((5 : ℕ) : ZMod 10) - (0 : ℕ))) ∧
      (∀ u < 10, (h.rot.board 0 (reach_rot hr)).arm u (n - 5)
        = Q u (((5 : ℕ) : ZMod 10) - (0 : ℕ))) := by
  obtain ⟨F, RF⟩ := exists_ribbon (b := 10) (N := n) (S := T0) (by omega) (by decide)
    (by rw [n5]; decide)
  have cutG : ∀ y < n, IsCut (SkewGluing.rotate F) y := by
    intro y hy
    refine ⟨by rw [span_rotate, RF.span_eq]; exact hy, ?_⟩
    rw [Induction.heightB_rotate RF.connected (by rw [RF.span_eq]; exact hy), RF.span_eq]
    exact (RF.cut (n - 1 - y) (by omega)).2
  have RG : Rib (SkewGluing.rotate F) n T1 := by
    have e : T0.image (fun r => ((n : ℕ) : ZMod 10) - r) = T1 := by
      rw [n5]
      decide
    exact e ▸ rotate_ribbon RF cutG
  have RF2 : Rib (SkewGluing.rotate (SkewGluing.rotate F)) n T0 := by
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
  have reads : ReadsOff (h.board 0 hr) 10 ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) Q := by
    intro u hu i il f1 _ _
    change i ≤ n at il
    change u ≤ i + 0 at f1
    rw [arm u i (by omega) il]
    exact Qat u hu i (by omega) il _ (by ring)
  have reads' : ReadsOff (h.rot.board 0 (reach_rot hr)) 10
      ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) (fun u s => -Q u s) := by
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
  have skew : ∀ u : ℕ, u < 10 → ∀ s : ZMod 10, Q u (5 - u - s) = -Q u s := by
    intro u hu s
    have := s.val_lt
    have e := skewδ (s.val + u + 10) u (by omega) (by omega)
    have r : ((n - (s.val + u + 10) + u : ℕ) : ZMod 10) = (5 - u - s) + u := by
      rw [show n - (s.val + u + 10) + u = n - (s.val + 10) by omega, Nat.cast_sub (by omega),
        Nat.cast_add, ZMod.natCast_zmod_val, n5, show ((10 : ℕ) : ZMod 10) = 0 by decide,
        add_zero]
      ring
    rw [← Qat u hu _ (by omega) (by omega) _ r]
    change _ = -δ (s.val + u + 10) u
    rw [e, neg_neg]
  have Q0 : ∀ s, Q 0 s = (lead5 s : HField) := by
    intro s
    have := s.val_lt
    have r : ((s.val + 0 + 10 : ℕ) : ZMod 10) = s := by
      push_cast
      rw [ZMod.natCast_zmod_val, show (10 : ZMod 10) = 0 by decide, add_zero, add_zero]
    change kappa RG RF2 (s.val + 0 + 10) 0 - kappa RF RG (s.val + 0 + 10) 0 = _
    rw [kappa_zero, kappa_zero, r]
    have lt : s.val + 0 + 10 < n := by omega
    simp only [lt, true_and, lead5]
    push_cast
    ring
  have c5 : (((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ)) : ZMod 10) = 5 := by
    rw [Nat.cast_zero, sub_zero]
    rfl
  have lists : SlabLists 10 5 5 0 Q := by
    refine ⟨by omega, by decide, by omega, fun s => ?_, fun u s _ hu _ => ?_, fun s => ?_,
      fun t ht => ?_, fun i h1 h2 => by omega, fun i h1 h2 => by omega⟩
    · have := skew 0 (by omega) s
      rwa [c5, show (5 : ZMod 10) - s = 5 - ((0 : ℕ) : ZMod 10) - s by rw [Nat.cast_zero, sub_zero]]
    · rw [c5]
      exact skew u hu s
    · have key : ∀ s : ZMod 10, lead5 (s + 5) = lead5 s := by decide
      rw [Q0, Q0]
      exact_mod_cast congrArg (Int.cast : ℤ → HField) (key s)
    · have key : ∀ t : ZMod 10, (∀ s, lead5 (s + t) = lead5 s) → t = 0 ∨ t = 5 := by decide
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
  have one : ((1 : ℕ) : ZMod 10) ∉ T0 := by decide
  have one' : ((1 : ℕ) : ZMod 10) ∈ T1 := by decide
  have aF : aI RF 1 = 0 := by rw [aI_one RF (by omega), ite_eq_right one]
  have aG : aI RG 1 = hK 1 := by rw [aI_one RG (by omega), ite_eq_left one']
  have aF2 : aI RF2 1 = 0 := by rw [aI_one RF2 (by omega), ite_eq_right one]
  have diag : ∀ {S : Finset (ZMod 10)} {A : Diagram} (R : Rib A n S) (x : ℕ), x < n →
      lN R x x = if (x : ZMod 10) ∈ S then 1 else 0 := by
    intro S A R x xN
    rw [lN_diag]
    simp only [xN, true_and]
  have Q11 : Q 1 1 = hK 1 := by
    change kappa RG RF2 12 1 - kappa RF RG 12 1 = _
    rw [kappa_one RG RF2 12 (by omega), kappa_one RF RG 12 (by omega), aF, aG, aF2,
      show (12 : ℕ) - 1 = 11 by rfl, show (12 : ℕ) = 11 + 1 by rfl,
      lN_sub RG 11 (by omega), lN_sub RF 11 (by omega), diag RG _ (by omega),
      diag RG _ (by omega), diag RF _ (by omega), diag RF _ (by omega),
      ite_eq_left (show (((11 + 1 : ℕ)) : ZMod 10) ∈ T1 ∧ ((11 : ℕ) : ZMod 10) ∈ T1 by
        decide),
      ite_eq_right (show ¬((((11 + 1 : ℕ)) : ZMod 10) ∈ T0 ∧ ((11 : ℕ) : ZMod 10) ∈ T0) by
        decide),
      ite_eq_left (show ((11 : ℕ) : ZMod 10) ∈ T1 by decide),
      ite_eq_left (show ((11 + 1 : ℕ) : ZMod 10) ∈ T0 by decide)]
    ring
  have Q16 : Q 1 6 = -hK 1 := by
    change kappa RG RF2 17 1 - kappa RF RG 17 1 = _
    rw [kappa_one RG RF2 17 (by omega), kappa_one RF RG 17 (by omega), aF, aG, aF2,
      show (17 : ℕ) - 1 = 16 by rfl, show (17 : ℕ) = 16 + 1 by rfl,
      lN_sub RG 16 (by omega), lN_sub RF 16 (by omega), diag RG _ (by omega),
      diag RG _ (by omega), diag RF _ (by omega), diag RF _ (by omega),
      ite_eq_right (show ¬((((16 + 1 : ℕ)) : ZMod 10) ∈ T1 ∧ ((16 : ℕ) : ZMod 10) ∈ T1) by
        decide),
      ite_eq_right (show ¬((((16 + 1 : ℕ)) : ZMod 10) ∈ T0 ∧ ((16 : ℕ) : ZMod 10) ∈ T0) by
        decide),
      ite_eq_left (show ((16 : ℕ) : ZMod 10) ∈ T1 by decide),
      ite_eq_right (show ((16 + 1 : ℕ) : ZMod 10) ∉ T1 by decide),
      ite_eq_right (show ((16 + 1 : ℕ) : ZMod 10) ∉ T0 by decide)]
    ring
  have ne : Q 1 1 ≠ Q 1 6 := by
    rw [Q11, Q16]
    exact fun e => hK_one_ne (CharZero.eq_neg_self_iff.1 e)
  have succ : IsSucc 5 0 Q 5 10 := by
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
    have p := pres 1 (by omega) 1 fun c => by
      have := c.1
      omega
    exact absurd (p.symm.trans (congrArg (Q 1) (show (1 : ZMod 10) + 5 = 6 by decide))) ne
  have letters : ∀ v < 10, ∀ z : ZMod 10, ∀ m : ℕ, 10 + v < m → dh m.toPNat' (Q v z) = 0 := by
    intro v hv z m hm
    have := z.val_lt
    refine low_sub (low_kappa RG RF2 ?_) (low_kappa RF RG ?_) m (by omega) <;> omega
  have free : ∀ u < 10, (h.board 0 hr).arm u (n - 5) = -Q u (((5 : ℕ) : ZMod 10) - (0 : ℕ)) := by
    intro u hu
    have r : ((n - 5 : ℕ) : ZMod 10) = (0 - u) + u := by
      rw [Nat.cast_sub (by omega), n5, show ((5 : ℕ) : ZMod 10) = 5 from rfl]
      ring
    rw [arm u (n - 5) (by omega) (by omega), Qat u hu (n - 5) (by omega) (by omega) _ r]
    have := skew u hu 5
    rw [show (5 : ZMod 10) - u - 5 = 0 - u by ring] at this
    rw [this, Nat.cast_zero, sub_zero]
    rfl
  have free' : ∀ u < 10, (h.rot.board 0 (reach_rot hr)).arm u (n - 5)
      = Q u (((5 : ℕ) : ZMod 10) - (0 : ℕ)) := by
    intro u hu
    have neg : (h.rot.board 0 (reach_rot hr)).arm u (n - 5) = -(h.board 0 hr).arm u (n - 5) := by
      change armF (SkewExistenceAyb.ent h.rot.xM) n 0 u (n - 5)
        = -armF (SkewExistenceAyb.ent h.xM) n 0 u (n - 5)
      unfold armF
      split_ifs <;> first | exact h.ent_rot _ _ | simp
    rw [neg, free u hu, neg_neg]
  exact ⟨F, RF, RG, h, hr, RF2, Q, lists, succ, ne, letters, reads, reads', CF, CG, free, free'⟩

/-- The domains of a ribbon pair of span `n = 5` modulo `10`. -/
private theorem domains_five (n : ℕ) (n5 : (n : ZMod 10) = 5) {A B : Diagram}
    (g : Coequal A B n) (hg : ∀ i j, i + j + 0 < n → SkewExistenceAyb.ent g.xM i j = 0)
    (R : ℕ → ZMod 10 → HField) (p p' w : ℕ) (cut : ∀ y < n, IsCut A y)
    (rd : ReadsOff (g.board 0 hg) 10 ((((5 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 10) R)
    (l1 : 25 ≤ p + 1) (l2 : 25 ≤ p' + 1) (r1 : p + w + 25 ≤ n) (r2 : p' + w + 25 ≤ n) :
    SlabDomains g g hg hg 10 5 10 w p p' R := by
  have nm : n % 10 = 5 := by
    have := congrArg ZMod.val n5
    rwa [ZMod.val_natCast, show (5 : ZMod 10).val = 5 by decide] at this
  have heads : HeadCuts A n 10 5 :=
    ⟨⟨n / 10, by omega⟩, fun i _ _ => cut _ (by omega), fun i _ => cut _ (by omega)⟩
  have up := upper g hg cut
  refine ⟨heads, heads, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rd, rd,
    fun j j' x y _ _ cx _ xy => ?_, fun x r hr' => ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    by omega, by omega, by omega, by omega⟩
  · rw [up _ _ (by push_cast; omega), up _ _ (by push_cast; omega)]
  · have := up x (x + r) (by omega)
    exact ⟨this, this⟩

set_option maxRecDepth 4000 in
/-- **All the inputs of the comparisons of two translates hold together at `c = 5`**, with a step
of the growth, nonzero lists, distinct windows and `D ≤ c`. -/
theorem translateEndInputs_joint_five :
    ∃ (F G : Diagram) (h : Coequal F G 305)
      (hreach : ∀ i j, i + j + 0 < 305 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      TranslateEndInputs h hreach 10 5 5 1 1 99 Q ∧ IsSucc 5 0 Q 5 10 ∧ Q 1 1 ≠ Q 1 6 := by
  obtain ⟨F, RF, RG, h, hr, RF2, Q, lists, succ, ne, letters, reads, reads', CF, CG, free, free'⟩ :=
    ribbon_five 305 (by omega) (by decide)
  have nested : NestedUpper h 10 5 5 (atPos Q) := by
    intro D _ y T _ yl _ moved
    have vanish : ∀ x, x + T ≤ 305 → 0 < T → cI h x (x + T) = 0 := fun x le T0 =>
      cM_eq_zero_of_cut h.left h.span_left (c := x) (i := x) (j := x + T)
        (RF.cut x (by omega)) le_rfl (by omega) le
    have T0 : 0 < T := by omega
    exact absurd ((vanish y (by omega) T0).trans (vanish (y + 10) (by omega) T0).symm) moved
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
    have at_ : ∀ x y : ℕ, y ≤ x → x ≤ 305 →
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kappa RF RG x (x - y) := by
      intro x y yx xl
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((305 : ℕ) - (y : ℤ)) = _
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show (((305 : ℕ) : ℤ) - (y : ℤ)).toNat = 305 - (x - (x - y)) by omega]
      exact CF x (x - y) (by omega) xl
    rw [hx, hy, hx', hy', at_ x y (by omega) (by omega), at_ (x + 10) (y + 10) (by omega)
      (by omega), show x + 10 - (y + 10) = x - y by omega, sub_eq_zero]
    refine kappa_periodic RF RG ?_ (by omega) (by omega) (by omega) (by omega)
    push_cast
    rw [show (10 : ZMod 10) = 0 by decide, add_zero]
  have zeroT : ∀ i j : ℤ, -80 ≤ 15 - j → 15 - j ≤ 100 → (15 - j) - 20 ≤ 15 - i →
      turned (5 + 1 * 10) (winDiff h h hr hr 99 (99 + 1 * 10)) i j = 0 :=
    fun i j a b c => zero _ _ a b c
  have collar : ∀ i : ℤ, Near 10 1 i → -80 ≤ i ∧ i < 90 := by
    intro i hi
    unfold Near at hi
    omega
  have RGc : ∀ y < 305, IsCut (SkewGluing.rotate F) y := RG.cut
  refine ⟨F, _, h, hr, Q, ⟨lists, by omega, .succ .base succ, letters, by decide, nested,
    by omega, by omega, fun i j ni r ne' => ?_, fun i j ni hin _ ne' => ?_,
    fun D D' hD _ ltD _ => ?_⟩, succ, ne⟩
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
  refine ⟨domains_five 305 (by decide) h hr Q 99 (99 + 1 * 10) _ RF.cut reads (by omega)
      (by omega) (by omega) (by omega),
    domains_five 305 (by decide) h.rot (reach_rot hr) _ _ _ _ RGc reads' (by omega)
      (by omega) (by omega) (by omega),
    fun u hu _ _ => free u hu, fun u hu _ _ => free' u hu,
    fun _ => ⟨fun H bH _ le => ?_, fun H bH _ le => ?_, fun H bH _ le => ?_,
      fun H bH _ le => ?_⟩,
    fun lt => by omega, fun i j ni _ p q => ?_, fun i j ni _ p q => ?_⟩
  · exact against_initial RF RG h.span_left CF _ H bH (by omega)
  · exact against_initial RF RG h.span_left CF _ H bH (by omega)
  · exact against_initial RG RF2 h.rot.span_left CG _ H bH (by omega)
  · exact against_initial RG RF2 h.rot.span_left CG _ H bH (by omega)
  · have := collar i ni
    exact zero _ _ (by omega) (by omega) (by omega)
  · have := collar i ni
    exact zeroT _ _ (by omega) (by omega) (by omega)

/-- **All of `EndInputs` holds together at `c = 5`.** -/
theorem endInputs_joint_five :
    ∃ (F G : Diagram) (h : Coequal F G 305)
      (hreach : ∀ i j, i + j + 0 < 305 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      EndInputs h h hreach hreach 10 5 5 1 99 (99 + 1 * 10) Q ∧ IsSucc 5 0 Q 5 10
        ∧ Q 1 1 ≠ Q 1 6 := by
  obtain ⟨F, G, h, hr, Q, I, succ, ne⟩ := translateEndInputs_joint_five
  exact ⟨F, G, h, hr, Q, endInputs_of_translates I, succ, ne⟩

end SkewExistenceAyb.ClosingInternal
