/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.InputSeparation
import SkewExistenceAyb.Forces.BorderDescent

/-!
# The equal-monic tie

Two first wholes `[0, k]` with equal entry `L_{0k} = 1/χ` against the force of date `a`.  Row zero
is `(e_k - ρ)/χ` with `ρ` over the letters below `k`, so unit triangularity reaches one column
further than without the common monic: the rows agree on every column `y ≥ k - a`.  Row zero
determines the mask of its whole, so for `k ≤ a` the two wholes are the same.

* `row_zero_low`: `χ L_{0y}` uses only the letters below `k`.
* `row_zero_determines`: rows zero determine the labels through `k`.
* `tie_rows_agree`: rows zero agree on the columns `y ≥ k - a`.
* `tie_same_whole`: for `k ≤ a` the two masks agree through `k`.
* `input_cut_before`: the cut before the first difference of two inputs, or a tie with `a < k`.

The tie with `a < k` is not excluded: there the turned inputs of the two wholes first differ
beyond `a`, and the paper uses the tied pole of `eq:opening`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **Row zero of a first whole over its monic** uses only the letters below `k`. -/
theorem row_zero_low (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (k : Fin (n + 1))
    (first : W.stopFrom 0 = k) (k0 : 0 < k.val) (y : Fin (n + 1)) :
    W.inverse 0 y / W.inverse 0 k ∈ lettersBefore k.val := by
  have ne : W.inverse 0 k ≠ 0 := first ▸ inverse_first_ne_zero W h0
  obtain ⟨V, j, jv, Vstop, VS, VP, KP⟩ := properMask_exists W h0 k first k0
  have stop : W.IsStop k := first ▸ (W.stopFrom_spec 0).2
  set C := W.cut k stop with hC
  have hL := C.isPaddedInverse
  have hV := V.isPaddedInverse
  have eC : ∀ z ≤ k, W.inverse 0 z = C.inverse 0 z := fun z hz =>
    (W.inverse_cut k stop 0 z (Fin.zero_le _) hz).symm
  rcases eq_or_ne y k with rfl | yk
  · rw [div_self ne]
    exact one_mem _
  by_cases yV : y ∈ V.P
  swap
  · have z : W.inverse 0 y = 0 := by
      rcases le_or_gt y k with h | h
      · rw [eC y h]
        by_contra c
        have m := mem_filter.1 (hL.support _ _ c).2
        exact yV ((VP y).2 ⟨m.1, lt_of_le_of_ne m.2 yk⟩)
      · exact inverse_eq_zero_of_stop W k stop 0 y (Fin.zero_le _) h
    rw [z, zero_div]
    exact zero_mem _
  obtain ⟨yW, ylt⟩ := (VP y).1 yV
  have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ k := fun s => mem_filter
  have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ k := fun p => mem_filter
  have kC : k ∈ C.P := (CP k).2 ⟨KP, le_rfl⟩
  have yC : y ∈ C.P := (CP y).2 ⟨yW, ylt.le⟩
  set col : Fin (n + 1) → HField := fun s => V.inverse s y with hcol
  set last : Fin (n + 1) → HField := fun s => C.inverse s k with hlast
  set r := (heatSquare n *ᵥ col) k with hr
  have zero : (fun s => C.inverse s y) - (col - r • last) = 0 := by
    refine eq_zero_of_paddedInverse hL _ (fun s hs => ?_) (fun p hp => ?_)
    · have a : C.inverse s y = 0 := by_contra fun c => hs (hL.support _ _ c).1
      have b : C.inverse s k = 0 := by_contra fun c => hs (hL.support _ _ c).1
      have d : V.inverse s y = 0 := by
        by_contra c
        obtain ⟨sW, _, sk⟩ := (VS s).1 (hV.support _ _ c).1
        exact hs ((CS s).2 ⟨sW, sk.le⟩)
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, hcol, hlast]
      simp only [a, b, d, smul_zero, sub_zero]
    · have c1 : (heatSquare n *ᵥ fun s => C.inverse s y) p = if p = y then 1 else 0 :=
        hL.right p hp y yC
      have c2 : (heatSquare n *ᵥ last) p = if p = k then 1 else 0 := hL.right p hp k kC
      rw [mulVec_sub, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
        c1, c2, smul_eq_mul]
      obtain ⟨pW, pk⟩ := (CP p).1 hp
      rcases eq_or_lt_of_le pk with e | e
      · rw [ite_eq_right (by rw [e]; exact ylt.ne'), ite_eq_left e, mul_one, e, ← hr, sub_self,
          sub_zero]
      · have pV : p ∈ V.P := (VP p).2 ⟨pW, e⟩
        have c3 : (heatSquare n *ᵥ col) p = if p = y then 1 else 0 := hV.right p pV y yV
        rw [c3, ite_eq_right e.ne, mul_zero, sub_zero, sub_self]
  have V0 : V.inverse 0 y = 0 := by
    by_contra c
    exact ((VS 0).1 (hV.support _ _ c).1).2.1 rfl
  have row : W.inverse 0 y = -(r * W.inverse 0 k) := by
    have := congrFun zero 0
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [eC y ylt.le, eC k le_rfl, this, hcol, hlast]
    change V.inverse 0 y - r * C.inverse 0 k = _
    rw [V0, zero_sub]
  rw [row, neg_div, mul_div_assoc, div_self ne, mul_one]
  refine neg_mem ?_
  change ∑ s, heatSquare n k s * V.inverse s y ∈ _
  refine sum_mem fun s _ => ?_
  by_cases hs : s ∈ V.S
  swap
  · rw [show V.inverse s y = 0 from by_contra fun c => hs (hV.support _ _ c).1, mul_zero]
    exact zero_mem _
  obtain ⟨_, s0, sk⟩ := (VS s).1 hs
  have s1 : 0 < s.val := Nat.pos_of_ne_zero fun c => s0 (Fin.ext c)
  have skv : s.val < k.val := sk
  refine mul_mem ?_ ?_
  · rw [heatSquare_eq_toep, toep, of_apply, ite_eq_left sk.le, hS, PowerSeries.coeff_mk]
    exact hK_mem_lettersBefore (by omega)
  · have sj : s ≤ j := by
      rw [Fin.le_def]
      omega
    have yj : y ≤ j := by
      have : y.val < k.val := ylt
      rw [Fin.le_def]
      omega
    exact lettersBefore_mono (by omega) (inverse_low V j Vstop s y sj yj)

/-- **Row zero determines its whole**: two first wholes with one end and one row zero have the
same labels through the end. -/
theorem row_zero_determines (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (k : Fin (n + 1)) (fA : A.stopFrom 0 = k)
    (fB : B.stopFrom 0 = k) (rows : A.inverse 0 = B.inverse 0) :
    A.S.filter (· ≤ k) = B.S.filter (· ≤ k) ∧ A.P.filter (· ≤ k) = B.P.filter (· ≤ k) := by
  -- the labels read off row zero
  have read : ∀ W : WeakMask n, (0 : Fin (n + 1)) ∈ W.S → W.stopFrom 0 = k →
      (∀ p ≤ k, (p ∈ W.P ↔ W.inverse 0 p ≠ 0)) ∧
        ∀ s ≤ k, s ≠ 0 → (s ∈ W.S ↔ (W.inverse 0 ᵥ* heatSquare n) s = 0) := by
    intro W h0 first
    have stop : W.IsStop k := first ▸ (W.stopFrom_spec 0).2
    set C := W.cut k stop with hC
    have hL := C.isPaddedInverse
    have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ k := fun s => mem_filter
    have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ k := fun p => mem_filter
    have h0C : (0 : Fin (n + 1)) ∈ C.S := (CS 0).2 ⟨h0, Fin.zero_le _⟩
    set r : Fin (n + 1) → HField := C.inverse 0 with hr
    have er : W.inverse 0 = r := by
      funext z
      rcases le_or_gt z k with h | h
      · exact (W.inverse_cut k stop 0 z (Fin.zero_le _) h).symm
      · rw [inverse_eq_zero_of_stop W k stop 0 z (Fin.zero_le _) h]
        exact by_contra fun c => not_le.2 h ((CP z).1 (hL.support _ _ (Ne.symm c)).2).2
    have left : ∀ s ∈ C.S, (r ᵥ* heatSquare n) s = if (0 : Fin (n + 1)) = s then 1 else 0 :=
      fun s hs => hL.left 0 h0C s hs
    have strict : ∀ i < k, (C.P.filter (· ≤ i)).card < (C.S.filter (· ≤ i)).card := by
      intro i hi
      have cut : ∀ B : Finset (Fin (n + 1)), (B.filter (· ≤ k)).filter (· ≤ i)
          = B.filter (· ≤ i) := by
        intro B
        rw [filter_filter]
        exact filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨le_trans h hi.le, h⟩⟩
      change ((W.P.filter (· ≤ k)).filter (· ≤ i)).card
        < ((W.S.filter (· ≤ k)).filter (· ≤ i)).card
      rw [cut, cut]
      refine lt_of_le_of_ne (W.weak i) fun c => ?_
      have : W.stopFrom 0 ≤ i := min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, c.symm⟩)
      exact not_le.2 hi (first ▸ this)
    have all : ∀ i, k ≤ i → ∀ B : Finset (Fin (n + 1)), (∀ x ∈ B, x ≤ k) →
        B.filter (· ≤ i) = B := fun i hi B hB =>
      filter_true_of_mem fun x hx => le_trans (hB x hx) hi
    have vanish : ∀ (V : WeakMask n), (∀ p, r p ≠ 0 → p ∈ V.P) →
        (∀ s ∈ V.S, (r ᵥ* heatSquare n) s = 0) → False := by
      intro V supp zero
      have hV := V.isPaddedInverse
      have e1 : (r ᵥ* heatSquare n) ᵥ* V.inverse = 0 := by
        funext y
        change ∑ s, (r ᵥ* heatSquare n) s * V.inverse s y = 0
        refine sum_eq_zero fun s _ => ?_
        by_cases hs : s ∈ V.S
        · rw [zero s hs, zero_mul]
        · rw [show V.inverse s y = 0 from by_contra fun c => hs (hV.support _ _ c).1, mul_zero]
      have r0 : r = 0 := by
        funext y
        by_cases hy : y ∈ V.P
        swap
        · exact by_contra fun c => hy (supp y c)
        have e2 : (r ᵥ* (heatSquare n * V.inverse)) y = r y := by
          change ∑ p, r p * (heatSquare n * V.inverse) p y = r y
          rw [sum_eq_single y]
          · rw [hV.right y hy y hy, ite_eq_left rfl, mul_one]
          · intro p _ hp
            by_cases hpP : p ∈ V.P
            · rw [hV.right p hpP y hy, ite_eq_right hp, mul_zero]
            · rw [show r p = 0 from by_contra fun c => hpP (supp p c), zero_mul]
          · exact fun c => absurd (mem_univ _) c
        rw [Pi.zero_apply, ← e2, ← vecMul_vecMul, e1, Pi.zero_apply]
      have one := left 0 h0C
      rw [r0, zero_vecMul, ite_eq_left rfl] at one
      exact zero_ne_one one
    have suppC : ∀ p, r p ≠ 0 → p ∈ C.P := fun p hp => (hL.support _ _ hp).2
    have le_S : ∀ x ∈ C.S.erase 0, x ≤ k := fun x hx => ((CS x).1 (mem_erase.1 hx).2).2
    have le_P : ∀ x ∈ C.P, x ≤ k := fun x hx => ((CP x).1 hx).2
    have eraseS : ∀ i, ((C.S.erase 0).filter (· ≤ i)).card = (C.S.filter (· ≤ i)).card - 1 := by
      intro i
      have m : (0 : Fin (n + 1)) ∈ C.S.filter (· ≤ i) := mem_filter.2 ⟨h0C, Fin.zero_le _⟩
      rw [filter_erase, card_erase_of_mem m]
    refine ⟨fun p pk => ?_, fun s sk s0 => ?_⟩
    · rw [er]
      refine ⟨fun hp c => ?_, fun c => ((CP p).1 (suppC p c)).1⟩
      have pC : p ∈ C.P := (CP p).2 ⟨hp, pk⟩
      have bal : (C.S.erase 0).card = (C.P.erase p).card := by
        rw [card_erase_of_mem h0C, card_erase_of_mem pC, C.card_eq]
      refine vanish ⟨C.S.erase 0, C.P.erase p, bal, fun i => ?_⟩ (fun q hq => ?_)
        fun s hs => ?_
      · rcases lt_or_ge i k with h | h
        · rw [eraseS]
          have := strict i h
          have := card_le_card (filter_subset_filter (· ≤ i) (erase_subset p C.P))
          omega
        · rw [all i h _ le_S, all i h _ fun x hx => le_P x (mem_erase.1 hx).2, bal]
      · exact mem_erase.2 ⟨fun e => hq (e ▸ c), suppC q hq⟩
      · obtain ⟨s0, sC⟩ := mem_erase.1 hs
        rw [left s sC, ite_eq_right s0.symm]
    · rw [er]
      constructor
      · intro hs
        rw [left s ((CS s).2 ⟨hs, sk⟩), ite_eq_right s0.symm]
      · intro c
        by_contra hs
        have sC : s ∉ C.S.erase 0 := fun h => hs ((CS s).1 (mem_erase.1 h).2).1
        have pos : 0 < C.S.card := card_pos.2 ⟨0, h0C⟩
        have bal : (insert s (C.S.erase 0)).card = C.P.card := by
          rw [card_insert_of_notMem sC, card_erase_of_mem h0C, ← C.card_eq]
          omega
        refine vanish ⟨insert s (C.S.erase 0), C.P, bal, fun i => ?_⟩ suppC fun t ht => ?_
        · rcases lt_or_ge i k with h | h
          · have := strict i h
            have := eraseS i
            have := card_le_card (filter_subset_filter (· ≤ i)
              (subset_insert s (C.S.erase 0)))
            omega
          · rw [all i h _ le_P, all i h _ fun x hx => ?_, bal]
            rcases mem_insert.1 hx with e | e
            · exact e ▸ sk
            · exact le_S x e
        · rcases mem_insert.1 ht with e | e
          · rw [e, c]
          · obtain ⟨t0, tC⟩ := mem_erase.1 e
            rw [left t tC, ite_eq_right t0.symm]
  obtain ⟨pA, sA⟩ := read A hA fA
  obtain ⟨pB, sB⟩ := read B hB fB
  constructor
  · ext s
    simp only [mem_filter]
    refine and_congr_left fun sk => ?_
    rcases eq_or_ne s 0 with rfl | s0
    · exact iff_of_true hA hB
    rw [sA s sk s0, sB s sk s0, rows]
  · ext p
    simp only [mem_filter]
    refine and_congr_left fun pk => ?_
    rw [pA p pk, pB p pk, rows]

/-- **The tie reaches one column further**: rows zero agree on the columns `y ≥ k - a`. -/
theorem tie_rows_agree (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (k : Fin (n + 1)) (fA : A.stopFrom 0 = k)
    (fB : B.stopFrom 0 = k) (k0 : 0 < k.val) (monic : A.inverse 0 k = B.inverse 0 k) {a : ℕ}
    (a0 : 0 < a) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hu : ∀ t < a, coeff t u ∈ lettersBefore a)
    (ψ : ((B.inverse - A.inverse) *ᵥ fun l : Fin (n + 1) => postForce u a l.val) 0 = 0)
    (y : Fin (n + 1)) (hy : k.val ≤ y.val + a) : A.inverse 0 y = B.inverse 0 y := by
  set χ := A.inverse 0 k with hχ
  have χ0 : χ ≠ 0 := by
    have := inverse_first_ne_zero A hA
    rwa [fA] at this
  set R : Fin (n + 1) → HField := fun y => B.inverse 0 y / χ - A.inverse 0 y / χ with hR
  have low : ∀ y, R y ∈ lettersBefore (max a k.val) := by
    intro y
    have l1 := row_zero_low A hA k fA k0 y
    have l2 := row_zero_low B hB k fB k0 y
    rw [← monic] at l2
    exact sub_mem (lettersBefore_mono (le_max_right _ _) l2)
      (lettersBefore_mono (le_max_right _ _) l1)
  have eq : ∑ l, R l * postForce u a l.val = 0 := by
    have e : ∑ l, R l * postForce u a l.val
        = ((B.inverse - A.inverse) *ᵥ fun l : Fin (n + 1) => postForce u a l.val) 0 / χ := by
      change _ = (∑ l, (B.inverse 0 l - A.inverse 0 l) * postForce u a l.val) / χ
      rw [sum_div]
      exact sum_congr rfl fun l _ => by
        rw [hR]
        ring
    rw [e, ψ, zero_div]
  have sep := force_separation_from a0 (le_max_left a k.val) u u0
    (fun t ht => lettersBefore_mono (le_max_left _ _) (hu t ht)) R low
    (by rw [eq]; exact zero_mem _) y (by omega)
  rw [hR] at sep
  have := sub_eq_zero.1 sep
  exact ((div_left_inj' χ0).1 this).symm

/-- **A tie with `k ≤ a` is no tie**: the two masks agree through `k`. -/
theorem tie_same_whole (A B : WeakMask n) (hA : (0 : Fin (n + 1)) ∈ A.S)
    (hB : (0 : Fin (n + 1)) ∈ B.S) (k : Fin (n + 1)) (fA : A.stopFrom 0 = k)
    (fB : B.stopFrom 0 = k) (k0 : 0 < k.val) (monic : A.inverse 0 k = B.inverse 0 k) {a : ℕ}
    (ka : k.val ≤ a) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (hu : ∀ t < a, coeff t u ∈ lettersBefore a)
    (ψ : ((B.inverse - A.inverse) *ᵥ fun l : Fin (n + 1) => postForce u a l.val) 0 = 0) :
    A.S.filter (· ≤ k) = B.S.filter (· ≤ k) ∧ A.P.filter (· ≤ k) = B.P.filter (· ≤ k) := by
  refine row_zero_determines A B hA hB k fA fB (funext fun y => ?_)
  exact tie_rows_agree A B hA hB k fA fB k0 monic (by omega) u u0 hu ψ y (by omega)

/-- A tie of length at most the start of the wholes forces the inputs to agree at `s`. -/
private theorem tie_agree {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}
    (h₁ : v₁ ∈ homog S₁ P₁) (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (s : Fin (n + 1))
    (agree : ∀ x : Fin (n + 1), x.val < s.val → v₁ x = v₂ x) (t : Fin (n + 1)) (a : ℕ)
    (ha : t.val + 1 = a) (as : a < s.val)
    (x₁ : (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1)
    (W₁ W₂ : WeakMask (n - a)) (k : Fin (n - a + 1))
    (S1 : W₁.S = window S₁ a _) (P1 : W₁.P = window P₁ a _)
    (S2 : W₂.S = window S₂ a _) (P2 : W₂.P = window P₂ a _)
    (f₁ : W₁.stopFrom 0 = k) (f₂ : W₂.stopFrom 0 = k) (long : s.val ≤ a + k.val)
    (monic : W₁.inverse 0 k = W₂.inverse 0 k) (short : k.val ≤ a) : v₁ s = v₂ s := by
  have sn := s.isLt
  have fit : a + (n - a) = n := by omega
  have k0 : 0 < k.val := by omega
  set V : (Fin (n + 1) → HField) → PowerSeries HField := fun v =>
    PowerSeries.mk fun x => if h : x < n + 1 then v ⟨x, h⟩ else 0 with hV
  have Vc : ∀ (v : Fin (n + 1) → HField) (x : Fin (n + 1)), coeff x.val (V v) = v x := by
    intro v x
    rw [hV, PowerSeries.coeff_mk, dite_eq_left x.isLt]
  have Vv : ∀ v : Fin (n + 1) → HField, vec n (V v) = v := fun v => funext fun x => Vc v x
  have inputs : ∀ (v : Fin (n + 1) → HField) (S P : Finset (Fin (n + 1)))
      (W : WeakMask (n - a)), v ∈ homog S P → W.S = window S a _ → W.P = window P a _ →
      vec (n - a) (PowerSeries.mk fun x => coeff (a + x) (V v))
        = -(W.inverse *ᵥ fun l => postForce (V v) a l) := by
    intro v S P W hv WS WP
    refine continuation_eq W.isPaddedInverse (V v) _ a (fun x hx => ?_) (fun p hp => ?_)
    · have xm := x.isLt
      have q : a + x.val < n + 1 := by omega
      rw [PowerSeries.coeff_mk, show a + x.val = (⟨a + x.val, q⟩ : Fin (n + 1)).val from rfl, Vc]
      refine (mem_homog.1 hv).1 _ fun c => hx ?_
      rw [WS, mem_window]
      exact ⟨_, c, rfl⟩
    · have whole : (PowerSeries.trunc a (V v) : PowerSeries HField)
          + PowerSeries.X ^ a * (PowerSeries.mk fun x => coeff (a + x) (V v)) = V v := by
        ext x
        rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
          PowerSeries.coeff_X_pow_mul']
        simp only [PowerSeries.coeff_mk]
        by_cases hx : x < a
        · rw [ite_eq_left hx, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right hx, ite_eq_left (by omega), zero_add,
            Nat.add_sub_cancel' (by omega)]
      rw [WP, mem_window] at hp
      obtain ⟨q, qP, qv⟩ := hp
      rw [whole, ← qv]
      have z := (mem_homog.1 hv).2 q qP
      rw [heatSquare_eq_toep, ← Vv v, toep_mulVec_vec] at z
      exact z
  have force : ∀ l, postForce (V v₂) a l = postForce (V v₁) a l := by
    intro l
    refine sum_congr rfl fun x hx => ?_
    have xa := mem_range.1 hx
    have q : x < n + 1 := by omega
    rw [show x = (⟨x, q⟩ : Fin (n + 1)).val from rfl, Vc, Vc, agree _ (by
      change x < s.val
      omega)]
  have i₁ := inputs v₁ S₁ P₁ W₁ h₁ S1 P1
  have i₂ := inputs v₂ S₂ P₂ W₂ h₂ S2 P2
  rw [show (fun l : Fin (n - a + 1) => postForce (V v₂) a l.val)
    = fun l : Fin (n - a + 1) => postForce (V v₁) a l.val from funext fun l => force l.val] at i₂
  -- the two first wholes are the same
  have h0 : ∀ W : WeakMask (n - a), W.stopFrom 0 = k → (0 : Fin (n - a + 1)) ∈ W.S := by
    intro W f
    by_contra c
    have z := (first_stop_of_not_input W c).1
    rw [f] at z
    rw [z] at k0
    exact lt_irrefl 0 k0
  have u0 : coeff 0 (V v₁) = 1 := by
    have := Vc v₁ 0
    rwa [Fin.val_zero, e₁] at this
  have low : ∀ x < a, coeff x (V v₁) ∈ lettersBefore a := by
    intro x hx
    have tn := t.isLt
    have mem : vec t.val (V v₁) ∈ homog (window S₁ 0 t.val) (window P₁ 0 t.val) := by
      have full := (vec_mem_homog_iff S₁ P₁ (V v₁)).1 (by rw [Vv]; exact h₁)
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun z hz => ?_, fun p hp => ?_⟩
      · have zt := z.isLt
        refine full.1 ⟨z.val, by omega⟩ fun c => hz (mem_window.2 ⟨_, c, ?_⟩)
        change z.val = 0 + z.val
        omega
      · obtain ⟨q, qP, qv⟩ := mem_window.1 hp
        have := full.2 q qP
        rwa [qv, zero_add] at this
    have cnt : ∀ B : Finset (Fin (n + 1)), (window B 0 t.val).card
        = (B.filter (· ≤ t)).card := by
      intro B
      refine card_bij (fun z _ => ⟨z.val, by have := z.isLt; omega⟩) (fun z hz => ?_)
        (fun a₁ _ a₂ _ e => Fin.ext (by simpa using congrArg Fin.val e)) fun q hq => ?_
      · obtain ⟨q, qB, qv⟩ := mem_window.1 hz
        have zt := z.isLt
        refine mem_filter.2 ⟨?_, ?_⟩
        · have e : (⟨z.val, by omega⟩ : Fin (n + 1)) = q := Fin.ext (by
            change z.val = q.val
            omega)
          exact e ▸ qB
        · rw [Fin.le_def]
          change z.val ≤ t.val
          omega
      · obtain ⟨qB, qt⟩ := mem_filter.1 hq
        have qt' : q.val ≤ t.val := qt
        refine ⟨⟨q.val, by omega⟩, mem_window.2 ⟨q, qB, ?_⟩, rfl⟩
        change q.val = 0 + q.val
        omega
    rw [← ha]
    exact homog_low (by rw [cnt, cnt]; exact x₁) mem (by
      change coeff (0 : Fin (t.val + 1)).val (V v₁) = 1
      rwa [Fin.val_zero]) ⟨x, by omega⟩
  have psi : ((W₂.inverse - W₁.inverse) *ᵥ
      fun l : Fin (n - a + 1) => postForce (V v₁) a l.val) 0 = 0 := by
    have r₁ := congrFun i₁ 0
    have r₂ := congrFun i₂ 0
    have eq0 : vec (n - a) (PowerSeries.mk fun x => coeff (a + x) (V v₁)) 0
        = vec (n - a) (PowerSeries.mk fun x => coeff (a + x) (V v₂)) 0 := by
      have q : a < n + 1 := by omega
      simp only [vec, PowerSeries.coeff_mk, Fin.val_zero, add_zero]
      rw [show a = (⟨a, q⟩ : Fin (n + 1)).val from rfl, Vc, Vc]
      exact agree _ as
    rw [eq0, r₂, Pi.neg_apply, Pi.neg_apply, neg_inj] at r₁
    rw [sub_mulVec, Pi.sub_apply]
    exact sub_eq_zero.2 r₁
  obtain ⟨sameS, sameP⟩ := tie_same_whole W₁ W₂ (h0 W₁ f₁) (h0 W₂ f₂) k f₁ f₂ k0 monic short
    (V v₁) u0 low psi
  have stop₁ : W₁.IsStop k := f₁ ▸ (W₁.stopFrom_spec 0).2
  have stop₂ : W₂.IsStop k := f₂ ▸ (W₂.stopFrom_spec 0).2
  have cuts : (W₁.cut k stop₁).inverse = (W₂.cut k stop₂).inverse := by
    refine (W₂.cut k stop₂).eq_inverse ?_
    change IsPaddedInverse (heatSquare (n - a)) (W₂.S.filter (· ≤ k)) (W₂.P.filter (· ≤ k))
      (W₁.cut k stop₁).inverse
    rw [← sameS, ← sameP]
    exact (W₁.cut k stop₁).isPaddedInverse
  set x : Fin (n - a + 1) := ⟨s.val - a, by omega⟩ with hx
  have xk : x ≤ k := by
    rw [Fin.le_def, hx]
    change s.val - a ≤ k.val
    omega
  have rows : ∀ l, W₁.inverse x l = W₂.inverse x l := by
    intro l
    rcases le_or_gt l k with h | h
    · rw [← W₁.inverse_cut k stop₁ x l xk h, ← W₂.inverse_cut k stop₂ x l xk h, cuts]
    · rw [inverse_eq_zero_of_stop W₁ k stop₁ x l xk h,
        inverse_eq_zero_of_stop W₂ k stop₂ x l xk h]
  have val : ∀ v : Fin (n + 1) → HField,
      vec (n - a) (PowerSeries.mk fun y => coeff (a + y) (V v)) x = v s := by
    intro v
    simp only [vec, PowerSeries.coeff_mk, hx]
    rw [show a + (s.val - a) = s.val by omega, Vc]
  have r₁ := congrFun i₁ x
  have r₂ := congrFun i₂ x
  rw [val] at r₁ r₂
  rw [r₁, r₂, Pi.neg_apply, Pi.neg_apply]
  congr 1
  change ∑ l, W₁.inverse x l * postForce (V v₁) a l.val
    = ∑ l, W₂.inverse x l * postForce (V v₁) a l.val
  exact sum_congr rfl fun l _ => by rw [rows l]

/-- **The cut before the first difference.**  Two masks of excess one with head-one inputs which
agree below `s` and differ at `s`.  With `t` the last position below `s` of excess one, either
`t = s - 1` or the next wholes form a tie whose length exceeds `t + 1`. -/
theorem input_cut_before {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1) (h₁ : v₁ ∈ homog S₁ P₁)
    (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1) (s : Fin (n + 1)) (s0 : 0 < s.val)
    (agree : ∀ x : Fin (n + 1), x.val < s.val → v₁ x = v₂ x) (differ : v₁ s ≠ v₂ s) :
    ∃ t : Fin (n + 1), t.val < s.val ∧
      (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1 ∧
      (S₂.filter (· ≤ t)).card = (P₂.filter (· ≤ t)).card + 1 ∧
      (t.val + 1 = s.val ∨
        ∃ (W₁ W₂ : WeakMask (n - (t.val + 1))) (k : Fin (n - (t.val + 1) + 1)),
          W₁.S = window S₁ (t.val + 1) _ ∧ W₁.P = window P₁ (t.val + 1) _ ∧
          W₂.S = window S₂ (t.val + 1) _ ∧ W₂.P = window P₂ (t.val + 1) _ ∧
          W₁.stopFrom 0 = k ∧ W₂.stopFrom 0 = k ∧ s.val ≤ t.val + 1 + k.val ∧
          W₁.inverse 0 k = W₂.inverse 0 k ∧ t.val + 1 < k.val) := by
  obtain ⟨t, ts, x₁, x₂, cut | ⟨W₁, W₂, k, S1, P1, S2, P2, f₁, f₂, long, monic⟩⟩ :=
    input_separation t₁ t₂ h₁ h₂ e₁ e₂ s.val s0 (Nat.lt_succ_iff.1 s.isLt) agree
  · exact ⟨t, ts, x₁, x₂, Or.inl cut⟩
  by_cases cut : t.val + 1 = s.val
  · exact ⟨t, ts, x₁, x₂, Or.inl cut⟩
  refine ⟨t, ts, x₁, x₂, Or.inr ⟨W₁, W₂, k, S1, P1, S2, P2, f₁, f₂, long, monic, ?_⟩⟩
  by_contra short
  rw [not_lt] at short
  exact differ (tie_agree h₁ h₂ e₁ s agree t (t.val + 1) rfl (by omega) x₁ W₁ W₂ k S1 P1 S2 P2
    f₁ f₂ long monic short)
end SkewExistenceAyb.Forces
