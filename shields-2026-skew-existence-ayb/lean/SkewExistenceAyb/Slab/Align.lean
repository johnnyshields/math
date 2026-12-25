/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LowerIdentities
import SkewExistenceAyb.Algebra.HeadRank
import SkewExistenceAyb.Slab.Copy

/-!
# Alignment of matched items, and the weak head with one added bit

* `matched_align`: in the proof of `prop:upper-chain`, a matched item `[a, a + l]` of a lower
  comparison whose leading diagonal is a list of least period `d`, odd about `c`, with `l ≥ d`,
  has `d ∣ a` and `l ≡ c (mod d)`.
* `weak_copy`: the comparison of a weak head with the board carrying one more input bit: the two
  normalized inverses agree on all rows but the first.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N a l d : ℕ} {F G D D' : Diagram}

/-- An increment vanishing on `l - 1 ≥ d - 1` consecutive positions vanishes everywhere. -/
lemma period_of_run {K : Type*} [Field K] [NeZero d] (B : ZMod d → K) (t x₀ : ZMod d)
    (hl : d ≤ l) (h : ∀ i, 0 < i → i < l → B (x₀ + i + t) = B (x₀ + i)) :
    ∀ x, B (t + x) = B x := by
  have off : ∀ x, x ≠ x₀ → B (x + t) - B x = 0 := by
    intro x hx
    have hv : 0 < (x - x₀).val := by
      refine Nat.pos_of_ne_zero fun e => hx ?_
      rw [ZMod.val_eq_zero] at e
      exact sub_eq_zero.1 e
    have h1 := h _ hv (lt_of_lt_of_le (ZMod.val_lt _) hl)
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
    rw [h1, sub_self]
  have total : ∑ x, (B (x + t) - B x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight t) B
  rw [sum_eq_single x₀ (fun x _ hx => off x hx) (fun c => absurd (mem_univ _) c)] at total
  intro x
  rw [add_comm]
  by_cases hx : x = x₀
  · rw [hx]
    exact sub_eq_zero.1 total
  · exact sub_eq_zero.1 (off x hx)

/-- The diagonal raw entry of a lower comparison is the diagonal difference. -/
lemma ent_dQ_diag (h : Coequal F G N) (hlow : h.Lower) {j : ℕ} (hj0 : 0 < j) (hj : j < N) :
    ent h.dQ j j = h.diagK j := by
  have hN : j < N + 1 := by omega
  rw [← h.xM_mul_hankelW, ent_of_lt _ hN hN, mul_apply,
    sum_eq_single (⟨N - j, by omega⟩ : Fin (N + 1))]
  · have e : hankelW N (wS h.left) ⟨N - j, by omega⟩ ⟨j, hN⟩ = 1 := by
      have r : (⟨N - j, by omega⟩ : Fin (N + 1)).rev = ⟨j, hN⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have w0 : coeff 0 (wS h.left) = 1 := by
        rw [coeff_wS, pairedW]
        simp [uA_zero]
      simp only [hankelW, submatrix_apply, r, id_eq, toep, of_apply, le_refl, ite_true,
        Nat.sub_self, w0]
    rw [e, mul_one, Coequal.diagK, ent_of_lt _ hN (by omega)]
  · intro n _ hn
    have hn' := n.isLt
    rcases lt_or_gt_of_ne (fun e : n.val = N - j => hn (Fin.ext e)) with hlt | hgt
    · have z : h.xM ⟨j, hN⟩ n = 0 := by
        have := hlow j (N - n.val) (by omega) (by omega)
        rw [show N - (N - n.val) = n.val by omega, ent_of_lt _ hN n.isLt] at this
        exact this
      rw [z, zero_mul]
    · have z : hankelW N (wS h.left) n ⟨j, hN⟩ = 0 := by
        simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def]
        exact ite_eq_right (by simp only [Fin.val_rev]; omega)
      rw [z, mul_zero]
  · exact fun c => absurd (mem_univ _) c

/-- **Alignment of a matched item** (`prop:upper-chain`): if the diagonal of a lower comparison
is the list `B` of least period `d`, odd about `c`, then a matched item of width at least `d`
starts on `d` and has width `c` modulo `d`. -/
theorem matched_align [NeZero d] {h : Coequal F G N} (M : Matched (D := D) (D' := D') h a l)
    (hlow : h.Lower) {B : ZMod d → HField} {c : ℕ}
    (diag : ∀ i, 0 < i → i < N → h.diagK i = B i)
    (refl : ∀ i, B (c - i) = -B i) (least : ∀ p, (∀ i, B (p + i) = B i) → p = 0)
    (hl : d ≤ l) : d ∣ a ∧ (l : ZMod d) = c := by
  have hlN := M.lt_top
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  -- the ambient diagonal repeats with shift `a` inside the item
  have shiftA : ∀ i, 0 < i → i < l → B (a + i) = B i := by
    intro i hi0 hi
    have hp := M.proper_period hlow (j := i) (v := 0) hi0 (by omega)
    rw [sum_range_one, Nat.add_zero, Nat.add_zero, Nat.sub_zero] at hp
    have c1 : coeff 0 (M.left.nu h.left) ≠ 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1]
      exact one_ne_zero
    have e := sub_eq_zero.1 ((mul_eq_zero.1 hp).resolve_left c1)
    rw [ent_dQ_diag h hlow (by omega) (by omega), ent_dQ_diag h hlow hi0 (by omega),
      diag _ (by omega) (by omega), diag _ hi0 (by omega), Nat.cast_add] at e
    exact e
  have ha : (a : ZMod d) = 0 := by
    refine least _ (period_of_run (l := l) B (a : ZMod d) 0 hl fun i hi0 hi => ?_)
    rw [zero_add, add_comm]
    exact shiftA i hi0 hi
  -- the intrinsic diagonal is skew
  have skewD : ∀ i ≤ l, M.coequal.diagK i = -M.coequal.diagK (l - i) := by
    intro i hi
    unfold Coequal.diagK
    rw [M.coequal.ent_skew, show l - (l - i) = i by omega]
  have mirror : ∀ i, 0 < i → i < l → B i = -B (l - i : ℕ) := by
    intro i hi0 hi
    have h1 := M.lower_diag hlow hi0 hi
    have h2 := M.lower_diag hlow (i := l - i) (by omega) (by omega)
    rw [diag _ (by omega) (by omega), Nat.cast_add, ha, zero_add] at h1
    rw [diag _ (by omega) (by omega), Nat.cast_add, ha, zero_add] at h2
    rw [h1, h2]
    exact skewD i hi.le
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).1 ha, ?_⟩
  have hc : (c : ZMod d) - l = 0 := by
    refine least _ (period_of_run (l := l) B _ 0 hl fun i hi0 hi => ?_)
    rw [zero_add]
    have h1 := mirror i hi0 hi
    rw [Nat.cast_sub hi.le] at h1
    rw [h1, ← refl ((l : ZMod d) - i)]
    congr 1
    ring
  exact (sub_eq_zero.1 hc).symm

/-- **The weak head with one added bit** (`prop:upper-chain`, third comparison).  If the board
`B` has no input beyond those of `A` and no fewer outputs, the two normalized inverses agree on
every retained row and column. -/
theorem weak_copy {K : Type*} [Field K] {n : ℕ} {T D E LA LB : Matrix (Fin n) (Fin n) K}
    {SA PA SB PB H Z : Finset (Fin n)} {c : Fin n}
    (h : HeadRankData T D E LA LB SA PA SB PB H Z c) (hS : SB ⊆ SA) (hP : PA ⊆ PB)
    {i j : Fin n} (hi : i ∉ H) (hj : j ∉ Z) : (D * LB * E) i j = (D * LA * E) i j := by
  have h0 := h.head_rank_le
  rw [sdiff_eq_empty_iff_subset.2 hS, sdiff_eq_empty_iff_subset.2 hP, card_empty] at h0
  by_contra hne
  unfold rectRank at h0
  set M := D * LB * E - D * LA * E with hM
  have h1 : (M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [det_fin_one, submatrix_apply, hM, Matrix.sub_apply]
    exact sub_ne_zero.2 hne
  have h2 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h1))
  have h3 := rank_submatrix_le (M.submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
    (Subtype.val : (Zᶜ : Finset _) → Fin n)) (fun _ : Fin 1 => ⟨i, mem_compl.2 hi⟩)
    (fun _ : Fin 1 => ⟨j, mem_compl.2 hj⟩)
  have h4 : (M.submatrix (Subtype.val : (Hᶜ : Finset _) → Fin n)
      (Subtype.val : (Zᶜ : Finset _) → Fin n)).submatrix
        (fun _ : Fin 1 => ⟨i, mem_compl.2 hi⟩) (fun _ : Fin 1 => ⟨j, mem_compl.2 hj⟩)
      = M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) := rfl
  rw [h4, h2, Fintype.card_fin] at h3
  omega

/-- The hypotheses of `matched_align` hold, degenerately, on a word compared with itself
(`d = 1`, zero diagonal). -/
theorem matched_align_nonvacuous :
    ∃ (F D : Diagram) (h : Coequal F F 7) (_ : Matched (D := D) (D' := D) h 2 1),
      h.Lower ∧ (∀ i, 0 < i → i < 7 → h.diagK i = (fun _ : ZMod 1 => (0 : HField)) i) := by
  obtain ⟨F, D, hF, hs, h2, -⟩ := ent_eq_of_items_nonvacuous
  let h : Coequal F F 7 := ⟨hF, hF, rfl, hs⟩
  have hX : h.xM = 0 := sub_self (cM h.left h.span_left)
  have z : ∀ i j, ent h.xM i j = 0 := fun i j => by
    unfold ent
    rw [hX]
    split <;> rfl
  exact ⟨F, D, h, ⟨h2, h2, rfl⟩, fun i j _ _ => z _ _, fun i _ _ => z _ _⟩

/-- The hypotheses of `weak_copy` hold with a board that drops an input bit. -/
theorem weak_copy_nonvacuous :
    HeadRankData (K := ℚ) (n := 2) 1 1 1 (Matrix.single 1 1 1) (Matrix.single 1 1 1)
      {0, 1} {1} {1} {1} {0} ∅ 0 := by
  have sq : IsPaddedInverse (1 : Matrix (Fin 2) (Fin 2) ℚ) {1} {1} (Matrix.single 1 1 1) := by
    refine ⟨fun x y h => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · rw [Matrix.single_apply] at h
      split_ifs at h with c
      · exact ⟨mem_singleton.2 c.1.symm, mem_singleton.2 c.2.symm⟩
      · exact absurd rfl h
    · rw [mem_singleton] at hx hx'
      subst hx hx'
      simp
    · rw [mem_singleton] at hy hy'
      subst hy hy'
      simp
  have tri : ∀ i j : Fin 2, i < j → (1 : Matrix (Fin 2) (Fin 2) ℚ) i j = 0 := fun i j h =>
    one_apply_ne h.ne
  have diag : ∀ i : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℚ) i i ≠ 0 := fun i => by simp
  refine
    { hT := tri
      hD := tri
      hD' := diag
      hE := tri
      hE' := diag
      squareA := by rwa [show ({0, 1} : Finset (Fin 2)) \ {0} = {1} by decide]
      squareB := by rwa [show ({1} : Finset (Fin 2)) \ ∅ = {1} by decide]
      head := fun z hz => ?_
      balA := by decide
      term := fun z hz => absurd hz (notMem_empty z)
      balB := fun h => absurd h.symm (singleton_ne_empty _)
      input := fun _ => ⟨Pi.single 0 1, fun x hx => ?_, fun p hp => ?_, fun z hz => ?_,
        fun x hx => ?_⟩
      unit := fun h => absurd h.symm (singleton_ne_empty _) }
  · rw [mem_singleton] at hz
    subst hz
    exact ⟨rfl, mem_insert_self _ _⟩
  · refine Pi.single_eq_of_ne (fun e => hx ?_) _
    rw [e]
    exact mem_insert_self _ _
  · rw [mem_singleton] at hp
    subst hp
    simp
  · rw [mem_singleton] at hz
    subst hz
    simp
  · rw [one_mulVec]
    exact Pi.single_eq_of_ne (fun c => hx (mem_singleton.2 c)) _

end SkewExistenceAyb.Slab
