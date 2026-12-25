/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Absolute

/-!
# `lem:losses`, assembled up to the literal cases

Two losses with both edited comparisons nonliteral give the oriented conclusion, from `E_{<N}`,
the relocation claim, the common template on the parents, and `lem:maximal`.  Hence `lem:losses`
follows from those and the cases in which an edited comparison is literal.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

private abbrev ab (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

theorem isNonrotationPair_rotate_right {C D : Diagram} (h : IsNonrotationPair C D) :
    IsNonrotationPair C (rotate D) := by
  refine ⟨h.left, isConnectedSkew_rotate h.right, h.coequal.trans (cellSchur_rotate D).symm,
    fun ⟨v, hv⟩ => h.not_turn ⟨-v, ?_⟩, fun ⟨v, hv⟩ => h.not_same ⟨-v, ?_⟩⟩
  · have := congrArg SkewGluing.rotate hv
    rwa [SkewGluing.rotate_rotate, rotate_translate_eq] at this
  · have := congrArg SkewGluing.rotate hv
    rwa [SkewGluing.rotate_rotate, rotate_translate_eq, SkewGluing.rotate_rotate] at this

/-- **Both members of a nonliteral edited pair are oriented words at one pitch.** -/
theorem exists_oriented_words {N : ℕ} (hE : OrientedBelow N) {C D : Diagram}
    (h : IsNonrotationPair C D) (hN : span C < N) :
    ∃ f, IsOrientedWord C h.left f ∧ IsOrientedWord D h.right f := by
  obtain ⟨B, hB, f, hBr, hf, hfN, ht, hlag⟩ := hE (span C) hN C D h rfl
  have hs : span C = span D := (coequal_invariants h.left h.right h.coequal).1
  refine ⟨f, ?_, ?_⟩
  · refine ⟨hf, hfN, B, hB, ?_, ht, hlag⟩
    rcases hBr with rfl | rfl
    exacts [h, isNonrotationPair_rotate_right h]
  have h' : IsNonrotationPair D C := by
    refine ⟨h.right, h.left, h.coequal.symm, fun ⟨v, hv⟩ => h.not_same ⟨-v, ?_⟩,
      fun ⟨v, hv⟩ => h.not_turn ⟨v, ?_⟩⟩
    · rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    · have := congrArg SkewGluing.rotate hv
      rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
      rw [this, SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  rcases hBr with rfl | rfl
  · refine ⟨hf, hs ▸ hfN, C, h.left, h', ht.symm, ?_⟩
    exact (lagLt_rotate_comm h.left h.right h.coequal (b := f) (by omega)).mp hlag
  · have ht' := commonTemplate_rotate h.left hB ht
    rw [SkewGluing.rotate_rotate] at ht'
    refine ⟨hf, hs ▸ hfN, rotate C, isConnectedSkew_rotate h.left,
      isNonrotationPair_rotate_right h', ht'.symm, ?_⟩
    have e1 : uA (isConnectedSkew_rotate hB) = uA h.right := uA_congr _ _ SkewGluing.rotate_rotate
    have e2 : uA (isConnectedSkew_rotate (isConnectedSkew_rotate h.left)) = uA h.left :=
      uA_congr _ _ SkewGluing.rotate_rotate
    unfold LagLt at hlag ⊢
    rw [e1] at hlag
    rw [e2]
    exact (lagLt_comm h.left h.right f).mp hlag

/-- **Both comparisons nonliteral** (`subsec:absolute`): the oriented conclusion, for a two-loss
pair with ordered sites. -/
theorem oriented_of_nonliteral {N : ℕ} (hE : OrientedBelow N) (hrel : RelocationStatement N)
    (hmax : MaximalPitchStatement N) {F G C D C' D' : Diagram} (hn : IsNonrotationPair F G)
    (hN : span F = N) {q : ℕ} (hq : IsLag hn.left hn.right q) {x w y z : Label × ℕ}
    (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w}) (h2 : losses G F = {y, z})
    (hxy : x.2 ≤ y.2) (hyz' : y.2 ≤ z.2) (hzw : z.2 ≤ w.2)
    (hd : y.2 - x.2 = w.2 - z.2) (rC : IsRemoval F C w.1 w.2 (span F - q))
    (rC' : IsRemoval G C' z.1 z.2 (span F - q))
    (rD : IsAddition G D x.1 x.2 q (span F - q)) (rD' : IsAddition F D' y.1 y.2 q (span F - q))
    (pL : IsNonrotationPair C D) (pR : IsNonrotationPair C' D') :
    OrientedConclusion F G hn.left := by
  have hF := hn.left
  have hG := hn.right
  obtain ⟨hq0, hqN, qx, wL, -⟩ :=
    edit_heights cutAtLag hF hG hn.coequal hq hxw hyz h1 h2 hxy hyz' hzw
  have hs : span F = span G := (coequal_invariants hF hG hn.coequal).1
  set L := span F - q with hL
  have bit : ∀ {A B : Diagram} {v : Label × ℕ}, v ∈ losses A B →
      ab A v.1 v.2 = 1 ∧ ab B v.1 v.2 = 0 := fun hv => (mem_losses.mp hv).2
  have mx := bit (h1 ▸ mem_insert_self x {w} : x ∈ losses F G)
  have mw := bit (h1 ▸ mem_insert_of_mem (mem_singleton_self w) : w ∈ losses F G)
  have my := bit (h2 ▸ mem_insert_self y {z} : y ∈ losses G F)
  have mz := bit (h2 ▸ mem_insert_of_mem (mem_singleton_self z) : z ∈ losses G F)
  have ne : ∀ {a b : Label × ℕ}, ab F a.1 a.2 = 1 → ab F b.1 b.2 = 0 → a ≠ b :=
    fun p r e => one_ne_zero (p.symm.trans (e ▸ r))
  have nxy : x ≠ y := ne mx.1 my.2
  have nxz : x ≠ z := ne mx.1 mz.2
  have nwy : w ≠ y := ne mw.1 my.2
  have nwz : w ≠ z := ne mw.1 mz.2
  have ov := fun (l : Label) (i : ℕ) (hi : i ≤ span F) =>
    (show ab F l i = min (ab F l i) (ab G l i) + (if (l, i) = x then 1 else 0)
          + (if (l, i) = w then 1 else 0) ∧
        ab G l i = min (ab F l i) (ab G l i) + (if (l, i) = y then 1 else 0)
          + (if (l, i) = z then 1 else 0) from
      support_eq_overlap hF hG hs hxw hyz h1 h2 l hi)
  have rem : ∀ (A E : Diagram) (v : Label × ℕ), IsRemoval A E v.1 v.2 L → ab A v.1 v.2 = 1 →
      ∀ (l : Label), ∀ i ≤ L, ab E l i = ab A l i - if (l, i) = v then 1 else 0 := by
    intro A E v r hb l i hi
    obtain ⟨vl, vi⟩ := v
    have r' := r.2 i hi
    unfold ab at hb ⊢
    simp only [Prod.mk.injEq] at hb ⊢
    cases l <;> cases vl <;>
      simp only [SkewRestorationClock.Words.support, r'.1, r'.2, removeX, removeY, reduceCtorEq,
        and_true, and_false, false_and, true_and, ite_false, sub_zero] at hb ⊢ <;>
      (split <;> first | omega | (subst_vars; omega))
  have add : ∀ (A E : Diagram) (v : Label × ℕ), IsAddition A E v.1 v.2 q L → ab A v.1 v.2 = 0 →
      ∀ (l : Label), ∀ k ≤ L, ab E l k = ab A l (q + k) + if (l, q + k) = v then 1 else 0 := by
    intro A E v r hb l k hk
    obtain ⟨vl, vi⟩ := v
    have r' := r.2 k hk
    unfold ab at hb ⊢
    simp only [Prod.mk.injEq] at hb ⊢
    cases l <;> cases vl <;>
      simp only [SkewRestorationClock.Words.support, r'.1, r'.2, addX, addY, reduceCtorEq,
        and_true, and_false, false_and, true_and, ite_false, add_zero] at hb ⊢ <;>
      (split <;> first | omega | (rename_i e; rw [e]; omega))
  have eC := rem F C w rC mw.1
  have eC' := rem G C' z rC' mz.1
  have eD := add G D x rD mx.2
  have eD' := add F D' y rD' my.2
  have sC : span C = L := rC.1
  have sC' : span C' = L := rC'.1
  have sD : span D = L := rD.1
  have sD' : span D' = L := rD'.1
  have LN : L < N := by omega
  -- the masks of the four words
  have vC : ∀ (l : Label), ∀ i ≤ L,
      ab C l i = min (ab F l i) (ab G l i) + (if (l, i) = x then 1 else 0) := by
    intro l i hi
    have a := eC l i hi
    have b := (ov l i (by omega)).1
    omega
  have vC' : ∀ (l : Label), ∀ i ≤ L,
      ab C' l i = min (ab F l i) (ab G l i) + (if (l, i) = y then 1 else 0) := by
    intro l i hi
    have a := eC' l i hi
    have b := (ov l i (by omega)).2
    omega
  have vD : ∀ (l : Label), ∀ k ≤ L, ab D l k = min (ab F l (q + k)) (ab G l (q + k))
      + (if (l, q + k) = y then 1 else 0) + (if (l, q + k) = z then 1 else 0)
      + (if (l, q + k) = x then 1 else 0) := by
    intro l k hk
    have a := eD l k hk
    have b := (ov l (q + k) (by omega)).2
    omega
  have vD' : ∀ (l : Label), ∀ k ≤ L, ab D' l k = min (ab F l (q + k)) (ab G l (q + k))
      + (if (l, q + k) = x then 1 else 0) + (if (l, q + k) = w then 1 else 0)
      + (if (l, q + k) = y then 1 else 0) := by
    intro l k hk
    have a := eD' l k hk
    have b := (ov l (q + k) (by omega)).1
    omega
  have mzero : ∀ (v : Label × ℕ), ab F v.1 v.2 = 0 ∨ ab G v.1 v.2 = 0 → v.2 ≤ span F →
      min (ab F v.1 v.2) (ab G v.1 v.2) = 0 := by
    intro v h hv
    have a : ab F v.1 v.2 = 0 ∨ ab F v.1 v.2 = 1 := support_binary (closedWord_wordX_wordY hF) _ hv
    have b : ab G v.1 v.2 = 0 ∨ ab G v.1 v.2 = 1 :=
      support_binary (closedWord_wordX_wordY hG) _ (hs ▸ hv)
    omega
  -- the two relocations
  have lossL : ∀ (A B : Diagram) (u v : Label × ℕ), span A = L → u.2 ≤ L → u ≠ v →
      min (ab F u.1 u.2) (ab G u.1 u.2) = 0 →
      (∀ (l : Label), ∀ i ≤ L, ab A l i = min (ab F l i) (ab G l i)
        + (if (l, i) = u then 1 else 0)) →
      (∀ (l : Label), ∀ i ≤ L, ab B l i = min (ab F l i) (ab G l i)
        + (if (l, i) = v then 1 else 0)) → losses A B = {u} := by
    intro A B u v sA uL uv mu eA eB
    ext ⟨l, i⟩
    rw [mem_losses, mem_singleton, sA]
    change _ ∧ ab A l i = 1 ∧ ab B l i = 0 ↔ _
    constructor
    · rintro ⟨hi, a, b⟩
      have hiL : i ≤ L := by omega
      rw [eA l i hiL] at a
      rw [eB l i hiL] at b
      have bin : 0 ≤ min (ab F l i) (ab G l i) := by
        have p : ab F l i = 0 ∨ ab F l i = 1 :=
          support_binary (closedWord_wordX_wordY hF) l (by omega)
        have r : ab G l i = 0 ∨ ab G l i = 1 :=
          support_binary (closedWord_wordX_wordY hG) l (by omega)
        omega
      by_contra h
      rw [ite_eq_right h] at a
      split at b <;> omega
    · rintro rfl
      refine ⟨by omega, ?_, ?_⟩
      · have m0 : min (ab F l i) (ab G l i) = 0 := mu
        rw [eA l i uL, ite_eq_left rfl, m0]; rfl
      · have m0 : min (ab F l i) (ab G l i) = 0 := mu
        rw [eB l i uL, ite_eq_right uv, m0]; rfl
  have xL : x.2 ≤ L := by omega
  have yL : y.2 ≤ L := by omega
  have l1 : losses C C' = {x} :=
    lossL C C' x y sC xL nxy (mzero x (Or.inr mx.2) (by omega)) vC vC'
  have l2 : losses C' C = {y} :=
    lossL C' C y x sC' yL nxy.symm (mzero y (Or.inl my.2) (by omega)) vC' vC
  have lossR : ∀ (A B : Diagram) (u v : Label × ℕ), span A = L → q ≤ u.2 → u.2 ≤ L →
      u ≠ v → (∀ (l : Label), ∀ k ≤ L, (l, q + k) = u → ab A l k = 1 ∧ ab B l k = 0) →
      (∀ (l : Label), ∀ k ≤ L, ab A l k = 1 → ab B l k = 0 → (l, q + k) = u) →
      losses A B = {(u.1, u.2 - q)} := by
    intro A B u v sA uq uL _ one only
    ext ⟨l, k⟩
    rw [mem_losses, mem_singleton, sA, Prod.mk.injEq]
    change _ ∧ ab A l k = 1 ∧ ab B l k = 0 ↔ _
    constructor
    · rintro ⟨hk, a, b⟩
      have := only l k (by omega) a b
      rw [← this]
      exact ⟨rfl, by dsimp only; omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, one _ _ (by omega)
        (Prod.ext rfl (show q + (u.2 - q) = u.2 by omega))⟩
  have zq : q ≤ z.2 := by omega
  have wq : q ≤ w.2 := by omega
  have zL : z.2 ≤ L := by omega
  have binD : ∀ (l : Label), ∀ k ≤ L, 0 ≤ min (ab F l (q + k)) (ab G l (q + k)) := by
    intro l k hk
    have p : ab F l (q + k) = 0 ∨ ab F l (q + k) = 1 :=
      support_binary (closedWord_wordX_wordY hF) l (by omega)
    have r : ab G l (q + k) = 0 ∨ ab G l (q + k) = 1 :=
      support_binary (closedWord_wordX_wordY hG) l (by omega)
    omega
  have excl : ∀ (P : Label × ℕ) (a b : Label × ℕ), a ≠ b → ¬ (P = a ∧ P = b) :=
    fun P a b h e => h (e.1.symm.trans e.2)
  have l3 : losses D D' = {(z.1, z.2 - q)} := by
    refine lossR D D' z w sD zq zL nwz.symm (fun l k hk e => ?_) (fun l k hk a b => ?_)
    · have m0 := mzero z (Or.inl mz.2) (by omega)
      have a := vD l k hk
      have b := vD' l k hk
      rw [e, ite_eq_right hyz.symm, ite_eq_left rfl, ite_eq_right nxz.symm] at a
      rw [e, ite_eq_right nxz.symm, ite_eq_right nwz.symm, ite_eq_right hyz.symm] at b
      have l1' : z.1 = l := by rw [← e]
      have l2' : z.2 = q + k := by rw [← e]
      rw [l1', l2'] at m0
      omega
    · rw [vD l k hk] at a
      rw [vD' l k hk] at b
      have := binD l k hk
      have := excl (l, q + k) x y nxy
      have := excl (l, q + k) w z nwz
      split_ifs at a b <;> first | omega
  have l4 : losses D' D = {(w.1, w.2 - q)} := by
    refine lossR D' D w z sD' wq wL nwz (fun l k hk e => ?_) (fun l k hk a b => ?_)
    · have m0 := mzero w (Or.inr mw.2) (by omega)
      have a := vD' l k hk
      have b := vD l k hk
      rw [e, ite_eq_right hxw.symm, ite_eq_left rfl, ite_eq_right nwy] at a
      rw [e, ite_eq_right nwy, ite_eq_right nwz, ite_eq_right hxw.symm] at b
      have l1' : w.1 = l := by rw [← e]
      have l2' : w.2 = q + k := by rw [← e]
      rw [l1', l2'] at m0
      omega
    · rw [vD' l k hk] at a
      rw [vD l k hk] at b
      have := binD l k hk
      have := excl (l, q + k) x y nxy
      have := excl (l, q + k) w z nwz
      split_ifs at a b <;> first | omega
  obtain ⟨f, oC, oD⟩ := exists_oriented_words hE pL (by omega)
  obtain ⟨e, oC', oD'⟩ := exists_oriented_words hE pR (by omega)
  have d1 : 2 * Nat.dist x.2 y.2 < span C := by
    rw [Nat.dist_eq_sub_of_le hxy, sC]
    omega
  have d2 : 2 * Nat.dist (z.2 - q) (w.2 - q) < span D := by
    rw [Nat.dist_eq_sub_of_le (by omega), sD]
    omega
  obtain ⟨g2, tL⟩ := hrel hE C C' pL.left pR.left f e (by rw [sC, sC']) (by omega) oC oC'
    x y l1 l2 d1
  obtain ⟨-, tR⟩ := hrel hE D D' pL.right pR.right f e (by rw [sD, sD']) (by omega) oD oD'
    (z.1, z.2 - q) (w.1, w.2 - q) l3 l4 d2
  set g := Nat.gcd f e with hg
  have gf : g ≤ f := Nat.le_of_dvd (by have := oC.1; omega) (Nat.gcd_dvd_left f e)
  have gL : 2 * g ≤ L := by
    have := oC.2.1
    omega
  have t := commonTemplate_parents hF hG pL.left pR.left pL.right pR.right hs.symm g2 hxw hyz
    h1 h2 ⟨qx, xL⟩ ⟨wq, wL⟩ ⟨by omega, yL⟩ ⟨zq, zL⟩ (by omega) gL rC rC' rD rD' tL tR
  obtain ⟨χ, hχ, hch, -⟩ := t.exists_chart hF g2 (by omega)
  have FM : FirstMarkBelow N := fun n hn' => (hE n hn').firstMarkAt
  exact orientedConclusion_of_chart hmax FM hn hN ⟨χ, hχ, Or.inl hch⟩

/-- The cases of `subsec:absolute` in which an edited comparison is literal.  Not proved. -/
def LiteralPhasesStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (F G C D C' D' : Diagram) (h : IsNonrotationPair F G), span F = N →
    ∀ q, IsLag h.left h.right q → ∀ x w y z : Label × ℕ, x ≠ w → y ≠ z →
      losses F G = {x, w} → losses G F = {y, z} → x.2 ≤ y.2 → y.2 ≤ z.2 → z.2 ≤ w.2 →
      y.2 - x.2 = w.2 - z.2 → IsRemoval F C w.1 w.2 (span F - q) →
      IsRemoval G C' z.1 z.2 (span F - q) → IsAddition G D x.1 x.2 q (span F - q) →
      IsAddition F D' y.1 y.2 q (span F - q) → IsConnectedSkew C → IsConnectedSkew D →
      IsConnectedSkew C' → IsConnectedSkew D' → cellSchur C = cellSchur D →
      cellSchur C' = cellSchur D' → IsTranslate C D ∨ IsTranslate C' D' →
      OrientedConclusion F G h.left

/-- **`lem:losses` up to the literal cases**: from `E_{<N}`, the relocation claim and
`lem:maximal`. -/
theorem oriented_of_two_losses {N : ℕ} (hE : OrientedBelow N) (hrel : RelocationStatement N)
    (hmax : MaximalPitchStatement N) (hlit : LiteralPhasesStatement N) (F G : Diagram)
    (hn : IsNonrotationPair F G) (hN : span F = N)
    (h : ∃ B : Diagram, (B = G ∨ B = rotate G) ∧ (losses F B).card = 2) :
    OrientedConclusion F G hn.left := by
  -- ordered sites, in either order of the two words
  have main : ∀ (A B : Diagram) (hn : IsNonrotationPair A B), span A = N →
      (losses A B).card = 2 → OrientedConclusion A B hn.left := by
    intro A B hn hN h2
    obtain ⟨F', G', swap, x, w, y, z, hxw, hyz, h1', h2', hxy, hyz', hzw, hd⟩ :=
      exists_ordered_sites hn.left hn.right hn.coequal h2
    have hs : span A = span B := (coequal_invariants hn.left hn.right hn.coequal).1
    have hn' : IsNonrotationPair F' G' := by
      rcases swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      refine ⟨hn.right, hn.left, hn.coequal.symm, fun ⟨v, hv⟩ => hn.not_same ⟨-v, ?_⟩,
        fun ⟨v, hv⟩ => hn.not_turn ⟨v, ?_⟩⟩
      · rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      · have := congrArg SkewGluing.rotate hv
        rw [rotate_translate_eq, SkewGluing.rotate_rotate] at this
        rw [this, SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
    have hN' : span F' = N := by
      rcases swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hN, hs ▸ hN]
    obtain ⟨q, -, hqN, hne, hag⟩ := exists_lag hn'.left hn'.right hn'.coequal hn'.not_same
    have hq : IsLag hn'.left hn'.right q := ⟨hqN, hag, hne⟩
    have res : OrientedConclusion F' G' hn'.left := by
      obtain ⟨⟨C, D, hC, hD, rC, rD, eq1⟩, C', D', hC', hD', rC', rD', eq2⟩ :=
        edited_comparisons hn'.left hn'.right hn'.coequal hq hxw hyz h1' h2' hxy hyz' hzw
      by_cases lit : IsTranslate C D ∨ IsTranslate C' D'
      · exact hlit hE F' G' C D C' D' hn' hN' q hq x w y z hxw hyz h1' h2' hxy hyz' hzw hd rC rC'
          rD rD' hC hD hC' hD' eq1 eq2 lit
      rw [not_or] at lit
      -- neither pair is a half-turn pair
      have hs' : span F' = span G' := (coequal_invariants hn'.left hn'.right hn'.coequal).1
      obtain ⟨-, hqN', qx, wL, -⟩ :=
        edit_heights cutAtLag hn'.left hn'.right hn'.coequal hq hxw hyz h1' h2' hxy hyz' hzw
      have bit : ∀ {P Q : Diagram} {v : Label × ℕ}, v ∈ losses P Q →
          SkewRestorationClock.Words.support (wordX P) (wordY P) v.1 v.2 = 1 ∧
            SkewRestorationClock.Words.support (wordX Q) (wordY Q) v.1 v.2 = 0 :=
        fun hv => (mem_losses.mp hv).2
      have mx := bit (h1' ▸ mem_insert_self x {w} : x ∈ losses F' G')
      have mw := bit (h1' ▸ mem_insert_of_mem (mem_singleton_self w) : w ∈ losses F' G')
      have my := bit (h2' ▸ mem_insert_self y {z} : y ∈ losses G' F')
      have mz := bit (h2' ▸ mem_insert_of_mem (mem_singleton_self z) : z ∈ losses G' F')
      have wings : ∀ i ≤ span F', i < q ∨ span F' - q < i →
          wordX G' i = wordX F' i ∧ wordY G' i = wordY F' i := by
        intro i hiN hi
        refine word_eq_of_no_loss hn'.left hn'.right hs' hiN fun l => ?_
        rw [h1', h2']
        constructor <;> intro hm <;> simp only [mem_insert, mem_singleton] at hm <;>
          rcases hm with e | e <;> have := congrArg Prod.snd e <;> dsimp only at this <;> omega
      have n1 : ¬ IsTranslate F' (rotate G') := by
        rintro ⟨v, hv⟩
        have := congrArg SkewGluing.rotate hv
        rw [SkewGluing.rotate_rotate, rotate_translate_eq] at this
        exact hn'.not_turn ⟨-v, this⟩
      have n2 : ¬ IsTranslate G' (rotate F') := by
        rintro ⟨v, hv⟩
        refine hn'.not_turn ⟨-v, ?_⟩
        rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
      have p1 : IsNonrotationPair C D := ⟨hC, hD, eq1, lit.1,
        not_turn_edits hn'.left hn'.right hC hn'.coequal n1 hqN' qx (by omega) wL mx.2 mw.1
          wings rC rD⟩
      have p2 : IsNonrotationPair C' D' := by
        refine ⟨hC', hD', eq2, lit.2, ?_⟩
        refine not_turn_edits hn'.right hn'.left hC' hn'.coequal.symm n2 (q := q) (x := y)
          (w := z) (by omega) (by omega) hyz' (by omega) my.2 mz.1 (fun i hi hc => ?_)
          (by rw [← hs']; exact rC') (by rw [← hs']; exact rD')
        have := wings i (by omega) (by omega)
        exact ⟨this.1.symm, this.2.symm⟩
      exact oriented_of_nonliteral hE hrel hmax hn' hN' hq hxw hyz h1' h2' hxy hyz' hzw hd rC
        rC' rD rD' p1 p2
    rcases swap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact res
    · exact orientedConclusion_symm hn.left hn.right hn.coequal res
  obtain ⟨B, hB, h2⟩ := h
  rcases hB with rfl | rfl
  · exact main F B hn hN h2
  obtain ⟨B', hB', b, hBr, hb, hbN, ht, hlag⟩ :=
    main F (rotate G) (isNonrotationPair_rotate_right hn) hN h2
  refine ⟨B', hB', b, ?_, hb, hbN, ht, hlag⟩
  rcases hBr with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl SkewGluing.rotate_rotate

/-- **`lem:losses`**, from the two cited companion statements, `lem:maximal` and the literal cases
of `subsec:absolute`. -/
theorem lossesStatement_of (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hmax : MaximalPitchStatement N)
    (hlit : LiteralPhasesStatement N) : LossesStatement N :=
  losses_of_two fun hF F G h hN h2 =>
    oriented_of_two_losses (orientedBelow_of_firstMarkBelow hmax hF)
      (relocationStatement_of_cited hfix hfaith N) hmax hlit F G h hN h2

end SkewExistenceAyb.Induction
