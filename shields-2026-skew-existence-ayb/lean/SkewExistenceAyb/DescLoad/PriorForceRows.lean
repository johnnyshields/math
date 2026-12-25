/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorLowLoss
import SkewExistenceAyb.Forces.WholeForceColumns

/-!
# The zero rows of `LossPaid` from one level of `lem:whole-force`

One level: the only nonzero column row before the post `c + n` is `A = c - R`, and `a = z = R + n`.
`lem:whole-force` (`Forces.whole_force_one_placed`) compares the gap at the date `R + n` of the
initial word with the slab at `G + c + n` of the free head. The two placements of `LossPaid` are
`A` and a translate `b` of the initial word, with gaps at `A + a = c + n` and `b + a`:

* the gap at `c + n` carries the labels of the slab, by the agreement of the two windows, so the
  slab mask serves as `W₁`;
* the gap at `b + a` carries the labels of the gap at `a`, by the translation, so the gap mask
  serves as `W₂`. It is not cut off in the word: the window `[b, b + a)` has excess one.

So the two rows of `eq:post-row` agree in the zero run. The same translation and the cut at `a`
give the continuation of the initial unit and every property of the window at `b` in
`Window`; what remains of `eq:ending-inclusion` is the inclusion of the window at `A`.

The statements are for any connected diagram, hence apply to either heading. The case `a ≥ 2z`
is not treated.
-/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {X : Diagram} {N : ℕ} {hX : IsConnectedSkew X} {hN : span X = N}

/-- Labels which agree give equal supports and tests. -/
theorem gap_congr {s t m : ℕ}
    (Y : ∀ x ≤ m, (s + x ∈ boundaryY X ↔ t + x ∈ boundaryY X))
    (P : ∀ x ≤ m, (s + x ∈ boundaryX X ↔ t + x ∈ boundaryX X)) :
    gapS X s m = gapS X t m ∧ gapP X s m = gapP X t m := by
  constructor <;> ext k <;> simp only [gapS, gapP, mem_filter, mem_univ, true_and]
  · exact Y _ (by have := k.isLt; omega)
  · exact P _ (by have := k.isLt; omega)

/-- A gap no longer than the date has only short stops. -/
theorem short_of_le {s t M z : ℕ} (W : CutGap X s M) (S : CutGap X t M) (size : M ≤ z)
    (o : Fin (M + 1)) (o0 : 0 < o.val) :
    ((W.mask hX).stopFrom o).val < z + o.val ∧ ((S.mask hX).stopFrom o).val < z + o.val := by
  have h₁ := ((W.mask hX).stopFrom o).isLt
  have h₂ := ((S.mask hX).stopFrom o).isLt
  omega

/-- **The window at a translate of the initial word.** With a cut at `a - 1` and the labels of
`[0, a - 1]` repeated at `t`, the window at `t` has total excess one, is weak and carries the unit.
Only the inclusion of the window at `s` is left of `eq:ending-inclusion`. -/
theorem window_of_translate {s t a : ℕ} (cut : IsCut X (a - 1))
    (shiftY : ∀ x ≤ a - 1, (t + x ∈ boundaryY X ↔ x ∈ boundaryY X))
    (shiftX : ∀ x ≤ a - 1, (t + x ∈ boundaryX X ↔ x ∈ boundaryX X))
    (subS : gapS X s (a - 1) ⊆ gapS X 0 (a - 1))
    (subP : gapP X 0 (a - 1) ⊆ gapP X s (a - 1))
    (end₁ : s + (a - 1) < N) (end₂ : t + (a - 1) < N) :
    Window hX N s t a := by
  obtain ⟨S, P⟩ := gap_congr (X := X) (s := t) (t := 0) (m := a - 1)
    (fun x hx => by rw [zero_add]; exact shiftY x hx)
    (fun x hx => by rw [zero_add]; exact shiftX x hx)
  obtain ⟨u0, mem, total⟩ := initial_window hX cut
  refine ⟨S ▸ subS, P ▸ subP, by rw [S, P]; exact total, fun k => ?_, by rw [S, P]; exact mem,
    end₁, end₂⟩
  rw [S, P]
  exact (head_forces_excess mem (by rw [vec, Fin.val_zero, u0]; exact one_ne_zero) k).le

/-- **The zero rows at the two placements**, from one level of `lem:whole-force`. The head at `G`
and the column `col` carry the single nonzero row `col - R` before the post `col + dist`; `o` lies in
the zero run. The placements are `col - R` and `t`, the date `R + dist`. -/
theorem zeroRows_of_whole_force_one (hN : span X = N) {G n M R dist t : ℕ}
    (head : CutGap X G n) (initial : IsCut X n) (col : Fin (n + 1)) (Rc : R ≤ col.val)
    (dist0 : 0 < dist)
    (gap : CutGap X (R + dist) M) (slab : CutGap X (G + (col.val + dist)) M)
    (fits : col.val + dist + M ≤ n) (tN : t + (R + dist) + M < N)
    (sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY X ↔
      col.val + dist + x ∈ boundaryY X))
    (sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX X ↔
      col.val + dist + x ∈ boundaryX X))
    (post : columnDifference hX hN G n col (col.val + dist) ≠ 0)
    (lead : columnDifference hX hN G n col (col.val - R) ≠ 0)
    (chain : ∀ y < col.val + dist, y ≠ col.val - R → columnDifference hX hN G n col y = 0)
    (short : ∀ s : Fin (M + 1), 0 < s.val → s.val < R + dist →
      ((gap.mask hX).stopFrom s).val < R + dist + s.val ∧
        ((slab.mask hX).stopFrom s).val < R + dist + s.val)
    (o : Fin (M + 1)) (o0 : 0 < o.val) (oz : o.val < R + dist)
    (run : ∀ s, 0 < s → s ≤ o.val → columnDifference hX hN G n col (col.val + dist + s) = 0)
    (shiftY : ∀ x ≤ R + dist + M, (t + x ∈ boundaryY X ↔ x ∈ boundaryY X))
    (shiftX : ∀ x ≤ R + dist + M, (t + x ∈ boundaryX X ↔ x ∈ boundaryX X))
    (subS : gapS X (col.val - R) (R + dist - 1) ⊆ gapS X 0 (R + dist - 1))
    (subP : gapP X 0 (R + dist - 1) ⊆ gapP X (col.val - R) (R + dist - 1)) :
    ZeroRows hX N (col.val - R) t (R + dist) (slab.mask hX) (gap.mask hX) o := by
  have date : col.val - R + (R + dist) = col.val + dist := by omega
  have slabN : G + (col.val + dist) + M < N := hN ▸ slab.after.1
  have zero : ∀ s, 0 < s → s ≤ o.val →
      columnRatio (columnDifference hX hN G n col) (col.val + dist) s = 0 :=
    fun s s0 so => by rw [columnRatio, run s s0 so, zero_div]
  have whole := whole_force_one_placed hX hN head initial col Rc dist0 gap slab fits sameY sameX
    post lead chain short o.val o o0 le_rfl oz (short o o0 oz)
    (fun s s0 so => zero s s0 so.le) (by rw [zero _ o0 le_rfl]; exact zero_mem _)
  rw [zero _ o0 le_rfl, stopPostRow_eq, stopPostRow_eq] at whole
  obtain ⟨slabS, slabP⟩ := gap_congr (X := X) (s := col.val + dist) (t := G + (col.val + dist))
    (m := M) (fun x hx => (sameY x hx).symm) (fun x hx => (sameX x hx).symm)
  obtain ⟨gapS', gapP'⟩ := gap_congr (X := X) (s := t + (R + dist)) (t := R + dist) (m := M)
    (fun x hx => by rw [add_assoc]; exact shiftY _ (by omega))
    (fun x hx => by rw [add_assoc]; exact shiftX _ (by omega))
  have unit := gap.unit_continues hX
  refine ⟨by omega, window_of_translate gap.before (fun x hx => shiftY x (by omega))
    (fun x hx => shiftX x (by omega)) subS subP (by omega) (by omega),
    ?_, ?_, gapS'.symm, gapP'.symm, by omega, tN, unit.1, unit.2, whole.symm⟩
  · rw [date]; exact slabS.symm
  · rw [date]; exact slabP.symm

/-- **One loss below the date**, `p < n` or any `p` covered by equal preceding blocks: the zero rows
of `zeroRows_of_whole_force_one` with `negative_of_blocks` give `LossPaid`. -/
theorem lossPaid_of_whole_force_one {G n M R dist t Q p : ℕ}
    (head : CutGap X G n) (initial : IsCut X n) (col : Fin (n + 1)) (Rc : R ≤ col.val)
    (dist0 : 0 < dist)
    (gap : CutGap X (R + dist) M) (slab : CutGap X (G + (col.val + dist)) M)
    (fits : col.val + dist + M ≤ n) (tN : t + (R + dist) + M < N)
    (sameY : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryY X ↔
      col.val + dist + x ∈ boundaryY X))
    (sameX : ∀ x ≤ M, (G + (col.val + dist) + x ∈ boundaryX X ↔
      col.val + dist + x ∈ boundaryX X))
    (post : columnDifference hX hN G n col (col.val + dist) ≠ 0)
    (lead : columnDifference hX hN G n col (col.val - R) ≠ 0)
    (chain : ∀ y < col.val + dist, y ≠ col.val - R → columnDifference hX hN G n col y = 0)
    (short : ∀ s : Fin (M + 1), 0 < s.val → s.val < R + dist →
      ((gap.mask hX).stopFrom s).val < R + dist + s.val ∧
        ((slab.mask hX).stopFrom s).val < R + dist + s.val)
    (o : Fin (M + 1)) (o0 : 0 < o.val) (oz : o.val < R + dist)
    (run : ∀ s, 0 < s → s ≤ o.val → columnDifference hX hN G n col (col.val + dist + s) = 0)
    (shiftY : ∀ x ≤ R + dist + M, (t + x ∈ boundaryY X ↔ x ∈ boundaryY X))
    (shiftX : ∀ x ≤ R + dist + M, (t + x ∈ boundaryX X ↔ x ∈ boundaryX X))
    (subS : gapS X (col.val - R) (R + dist - 1) ⊆ gapS X 0 (R + dist - 1))
    (subP : gapP X 0 (R + dist - 1) ⊆ gapP X (col.val - R) (R + dist - 1))
    (room₁ : Q + 1 < col.val - R) (room₂ : Q + 1 < t)
    (cut₁₀ : IsCut X (col.val - R - Q - 2)) (cut₁₁ : IsCut X (col.val - R - 1))
    (cut₂₀ : IsCut X (t - Q - 2)) (cut₂₁ : IsCut X (t - 1))
    (blockS : gapS X (col.val - R - Q - 1) Q = gapS X (t - Q - 1) Q)
    (blockP : gapP X (col.val - R - Q - 1) Q = gapP X (t - Q - 1) Q)
    (p0 : 0 < p) (pQ : p ≤ Q + 1) :
    LossPaid hX hN (col.val - R) t (R + dist) p o.val := by
  have Z := zeroRows_of_whole_force_one hN head initial col Rc dist0 gap slab fits tN
    sameY sameX post lead chain short o o0 oz run shiftY shiftX subS subP
  have e₁ := cut₁₁.1
  have e₂ := cut₂₁.1
  exact ⟨Q, M, _, _, o, rfl, Z, room₁, room₂, cut₁₀, cut₂₀, p0, pQ,
    fun r r0 rQ => negative_of_blocks room₁ room₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ blockS blockP
      (by omega) (by omega) pQ r r0 rQ⟩

section Witness

private def exampleX (i : ℕ) : ℤ := if i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 32 ∨ i = 36 then 1 else 0
private def exampleY (i : ℕ) : ℤ := if i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 ∨ i = 28 then 1 else 0

private theorem exampleWord : ClosedWord 36 exampleX exampleY := by
  refine ⟨by decide, by decide, by decide, fun i _ _ => ?_, fun i hi => ?_, by decide⟩
  · unfold exampleX exampleY
    split_ifs <;> simp
  · exact (show ∀ i : Fin 36, 0 < wordHeight exampleX exampleY i by decide) ⟨i, hi⟩

/-- The hypotheses of `lossPaid_of_whole_force_one` hold together, with a nonzero column, a nonzero
post and a slab carrying an input and a test. Here `A = 4`, `b = 28`, `a = 2`, `p = 1`, `v = 1`. -/
example :
    ∃ (A : Diagram) (hA : IsConnectedSkew A) (hN : span A = 36) (S : CutGap A 22 1),
      (S.mask hA).S.Nonempty ∧ LossPaid hA hN 4 28 2 1 1 := by
  obtain ⟨A, hA, hN, labels, -⟩ := exists_connectedSkew_of_closedWord exampleWord
  have X (i : ℕ) (hi : i ≤ 36) :
      i ∈ boundaryX A ↔ i = 7 ∨ i = 20 ∨ i = 23 ∨ i = 32 ∨ i = 36 := by
    simp [boundaryX, hN, (labels i hi).1, exampleX, show i < 37 by omega]
    tauto
  have Y (i : ℕ) (hi : i ≤ 36) :
      i ∈ boundaryY A ↔ i = 0 ∨ i = 6 ∨ i = 20 ∨ i = 22 ∨ i = 28 := by
    simp [boundaryY, hN, (labels i hi).2, exampleY, show i < 37 by omega]
    tauto
  have cut (i : ℕ) (hi : i < 36) (H : wordHeight exampleX exampleY i = 1) : IsCut A i := by
    refine ⟨hN.symm ▸ hi, ?_⟩
    change wordHeight (wordX A) (wordY A) i = 1
    rw [← H]
    refine sum_congr rfl fun x hx => ?_
    have h := labels x (by have := mem_range.1 hx; omega)
    rw [h.1, h.2]
  have H : CutGap A 16 9 := ⟨by decide, cut 15 (by decide) (by decide),
    cut 25 (by decide) (by decide)⟩
  have I := cut 9 (by decide) (by decide)
  have W : CutGap A 2 1 := ⟨by decide, cut 1 (by decide) (by decide),
    cut 3 (by decide) (by decide)⟩
  have S : CutGap A 22 1 := ⟨by decide, cut 21 (by decide) (by decide),
    cut 23 (by decide) (by decide)⟩
  let C := columnDifference hA hN 16 9 (4 : Fin 10)
  let B : PowerSeries HField := PowerSeries.mk C
  have actual (y : Fin 10) :
      coeff y.val B = kernelEntry hA hN (16 + y.val) 20 - kernelEntry hA hN y.val 4 := by
    rw [show B = PowerSeries.mk C from rfl, PowerSeries.coeff_mk]
    exact ite_eq_left (Nat.lt_succ_iff.1 y.isLt)
  have atFour : C 4 = -1 := by
    have hc := cut 4 (by decide) (by decide)
    have hc' := cut 20 (by decide) (by decide)
    have h := head_entry hA hN (G := 16) (n := 4) (by decide) H.before hc' (by decide)
      (4 : Fin 5) (4 : Fin 5)
    obtain ⟨L, block, entry⟩ := initial_entry hA hN hc (by decide) (4 : Fin 5)
    have s0 (i : Fin 5) : i ∉ initialS A 4 := by
      intro hi
      obtain ⟨hy, hn⟩ := (mem_filter.1 hi).2
      have e := (Y i.val (by omega)).1 hy
      have := i.isLt
      omega
    have iz : L *ᵥ columnForcing hA 4 (4 : Fin 5) = 0 := by
      funext i
      change ∑ j, L i j * columnForcing hA 4 (4 : Fin 5) j = 0
      exact sum_eq_zero fun j _ => by
        rw [show L i j = 0 by
          by_contra nz
          exact s0 i (block.support i j nz).1, zero_mul]
    let J := gapMask (n := 4) hA (s := 16) (by decide) H.before hc'
    have ys (i : Fin 5) : i ∈ J.S ↔ i = 4 := by
      change i ∈ gapS A 16 4 ↔ i = 4
      rw [gapS, mem_filter, Y _ (by have := i.isLt; omega)]
      have := i.isLt
      simp only [mem_univ, true_and, Fin.ext_iff]
      change (16 + i.val = 0 ∨ 16 + i.val = 6 ∨ 16 + i.val = 20 ∨
        16 + i.val = 22 ∨ 16 + i.val = 28) ↔ i.val = 4
      omega
    have test : (4 : Fin 5) ∈ J.P := mem_filter.2 ⟨mem_univ _, (X 20 (by decide)).2 (by decide)⟩
    have diag : J.inverse (4 : Fin 5) (4 : Fin 5) = 1 := by
      have e := J.isPaddedInverse.right 4 test 4 test
      rw [ite_eq_left rfl, mul_apply, sum_eq_single (4 : Fin 5)] at e
      · rw [heatSquare_apply] at e
        change algebraMap Lambda HField (hh 0) * J.inverse 4 4 = 1 at e
        rwa [hh, ite_eq_right (by decide : ¬ (0 : ℤ) < 0), Int.toNat_zero, hPos_zero,
          map_one, one_mul] at e
      · intro i _ hi
        rw [show J.inverse i 4 = 0 by
          by_contra nz
          exact hi ((ys i).1 (J.isPaddedInverse.support i 4 nz).1), mul_zero]
      · simp
    have U0 (B : Diagram) (hB : IsConnectedSkew B) : coeff 0 (uS hB)⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero, inv_one]
    have force (i : Fin 5) : columnForcing hA 4 (4 : Fin 5) i = if i = 4 then 1 else 0 := by
      rw [columnForcing, toep, of_apply]
      rcases eq_or_ne i 4 with rfl | hi
      · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, U0]
      · rw [ite_eq_right hi, ite_eq_right]
        intro e
        exact hi (le_antisymm (Fin.le_last i) e)
    change kernelEntry hA hN 20 20 = (toep 4 (uS hA)⁻¹ *ᵥ -(J.inverse *ᵥ
      columnForcing hA 4 (4 : Fin 5))) 4 at h
    have solve (i : Fin 5) : (J.inverse *ᵥ columnForcing hA 4 (4 : Fin 5)) i =
        if i = 4 then 1 else 0 := by
      rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5), force, ite_eq_left rfl, mul_one]
      · split_ifs with e
        · rwa [e]
        · by_contra nz
          exact e ((ys i).1 (J.isPaddedInverse.support i 4 nz).1)
      · intro j _ hj
        rw [force, ite_eq_right hj, mul_zero]
      · simp
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 5)] at h
    · rw [Pi.neg_apply, solve, ite_eq_left rfl, toep, of_apply, ite_eq_left le_rfl,
        Nat.sub_self, U0, one_mul] at h
      have zero := entry (4 : Fin 5)
      rw [iz, neg_zero, mulVec_zero, Pi.zero_apply] at zero
      change kernelEntry hA hN 4 4 = 0 at zero
      have e := actual (4 : Fin 10)
      change coeff 4 (PowerSeries.mk C) = kernelEntry hA hN 20 20 - kernelEntry hA hN 4 4 at e
      rwa [PowerSeries.coeff_mk, zero, sub_zero, h] at e
    · intro i _ hi
      rw [Pi.neg_apply, solve, ite_eq_right hi, neg_zero, mul_zero]
    · simp
  obtain ⟨d, hd, hu⟩ := column_differences hA hN H.pos H.before H.after (by decide) I
    (4 : Fin 10) B actual
  have ds (i : Fin 10) (h4 : i ≠ 4) (h6 : i ≠ 6) : d i = 0 := by
    apply hd.1
    rw [mem_union, gapS, initialS, mem_filter, mem_filter, Y _ (by have := i.isLt; omega),
      Y _ (by have := i.isLt; omega)]
    have h4' : i.val ≠ 4 := fun q => h4 (Fin.ext q)
    have h6' : i.val ≠ 6 := fun q => h6 (Fin.ext q)
    have := i.isLt
    omega
  have uz (i : ℕ) (pos : 0 < i) (le : i ≤ 7) (h6 : i ≠ 6) : coeff i (uS hA) = 0 := by
    rw [uS, PowerSeries.coeff_mk]
    apply (isInput_uA hA).support
    rw [Y _ (by omega)]
    omega
  have coeffEq (y : Fin 10) (le : y.val ≤ 7)
      (early : ∀ k, k + 6 = y.val → C k = 0) : C y.val = -d y := by
    have e := congrFun hu y
    change coeff y.val (uS hA * B) = -d y at e
    rw [PowerSeries.coeff_mul, sum_eq_single (0, y.val)] at e
    · rw [uS, PowerSeries.coeff_mk, uA_zero, one_mul] at e
      simpa only [B, PowerSeries.coeff_mk] using e
    · intro p hp ne
      have sum := mem_antidiagonal.1 hp
      have p0 : 0 < p.1 := by
        by_contra h
        exact ne (Prod.ext (by omega) (by omega))
      by_cases p6 : p.1 = 6
      · rw [show coeff p.2 B = C p.2 from PowerSeries.coeff_mk _ _,
          early p.2 (by omega), mul_zero]
      · rw [uz p.1 p0 (by omega) p6, zero_mul]
    · simp
  have early (y : ℕ) (le : y < 6) (ne : y ≠ 4) : C y = 0 := by
    let i : Fin 10 := ⟨y, by omega⟩
    exact (coeffEq i (by change y ≤ 7; omega) (fun k hk => by change k + 6 = y at hk; omega)).trans
      (by rw [ds _ (fun e => ne (congrArg Fin.val e)) (fun e => by
        have := congrArg Fin.val e
        change y = 6 at this
        omega), neg_zero])
  have d4 : d (4 : Fin 10) = 1 := by
    have e := coeffEq (4 : Fin 10) (by decide) (fun k hk => by change k + 6 = 4 at hk; omega)
    change C 4 = -d (4 : Fin 10) at e
    rw [atFour] at e
    exact neg_injective e.symm
  have d6 : d (6 : Fin 10) ≠ 0 := by
    intro zero
    have seven : (7 : Fin 10) ∈ gapP A 16 9 ∩ gapP A 0 9 :=
      mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, (X 23 (by decide)).2 (by decide)⟩,
        mem_filter.2 ⟨mem_univ _, (X 7 (by decide)).2 (by decide)⟩⟩
    have e := hd.2 7 seven
    rw [mulVec, dotProduct, sum_eq_single (4 : Fin 10)] at e
    · rw [d4, mul_one, heatSquare_apply] at e
      change algebraMap Lambda HField (hh 3) = 0 at e
      rw [hh, ite_eq_right (by decide : ¬ (3 : ℤ) < 0)] at e
      change hK 3 = 0 at e
      have nz : hK 3 ≠ 0 := by
        intro bad
        have der := dh_hK 3 3
        rw [bad, dh_zero, ite_eq_left (by decide)] at der
        exact zero_ne_one der
      exact nz e
    · intro i _ hi
      by_cases e : i = 6
      · rw [e, zero, mul_zero]
      · rw [ds i hi e, mul_zero]
    · simp
  have post : C 6 ≠ 0 := by
    have e := coeffEq (6 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 6 at hk; omega) (by change k + 6 = 6 at hk; omega))
    change C 6 = -d (6 : Fin 10) at e
    rw [e]
    exact neg_ne_zero.mpr d6
  have ratio : columnRatio C 6 1 = 0 := by
    have e := coeffEq (7 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 7 at hk; omega) (by change k + 6 = 7 at hk; omega))
    change C 7 = -d (7 : Fin 10) at e
    rw [ds 7 (by decide) (by decide), neg_zero] at e
    rw [columnRatio, show 6 + 1 = 7 by rfl, e, zero_div]
  have stop : ((W.mask hA).stopFrom (1 : Fin 2)).val < 3 ∧
      ((S.mask hA).stopFrom (1 : Fin 2)).val < 3 :=
    ⟨Nat.lt_succ_of_lt ((W.mask hA).stopFrom 1).isLt,
      Nat.lt_succ_of_lt ((S.mask hA).stopFrom 1).isLt⟩
  have lead : C 4 ≠ 0 := atFour.trans_ne (neg_ne_zero.mpr one_ne_zero)
  have seven : C 7 = 0 := by
    have e := coeffEq (7 : Fin 10) (by decide) (fun k hk => early k (by
      change k + 6 = 7 at hk; omega) (by change k + 6 = 7 at hk; omega))
    change C 7 = -d (7 : Fin 10) at e
    rw [e, ds 7 (by decide) (by decide), neg_zero]
  have nonempty : (S.mask hA).S.Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_univ _, (Y 22 (by decide)).2 (by decide)⟩⟩
  refine ⟨A, hA, hN, S, nonempty, ?_⟩
  have low : ∀ x ≤ 3, (28 + x ∈ boundaryY A ↔ x ∈ boundaryY A) ∧
      (28 + x ∈ boundaryX A ↔ x ∈ boundaryX A) := by
    intro x hx
    rw [Y _ (by omega), Y x (by omega), X _ (by omega), X x (by omega)]
    omega
  have noY : ∀ x, x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 27 → x ∉ boundaryY A := by
    intro x hx
    rw [Y x (by omega)]
    omega
  have noX : ∀ x, x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 27 → x ∉ boundaryX A := by
    intro x hx
    rw [X x (by omega)]
    omega
  refine lossPaid_of_whole_force_one (G := 16) (n := 9) (M := 1) (R := 0) (dist := 2) (t := 28)
    (Q := 0) (p := 1) H I (4 : Fin 10) (by decide) (by decide) W S (by decide) (by decide)
    (fun x hx => by
      rw [Y _ (by change 16 + (4 + 2) + x ≤ 36; omega), Y _ (by change 4 + 2 + x ≤ 36; omega)]
      change (16 + (4 + 2) + x = 0 ∨ 16 + (4 + 2) + x = 6 ∨ 16 + (4 + 2) + x = 20 ∨
          16 + (4 + 2) + x = 22 ∨ 16 + (4 + 2) + x = 28) ↔
        (4 + 2 + x = 0 ∨ 4 + 2 + x = 6 ∨ 4 + 2 + x = 20 ∨ 4 + 2 + x = 22 ∨ 4 + 2 + x = 28)
      omega)
    (fun x hx => by
      rw [X _ (by change 16 + (4 + 2) + x ≤ 36; omega), X _ (by change 4 + 2 + x ≤ 36; omega)]
      change (16 + (4 + 2) + x = 7 ∨ 16 + (4 + 2) + x = 20 ∨ 16 + (4 + 2) + x = 23 ∨
          16 + (4 + 2) + x = 32 ∨ 16 + (4 + 2) + x = 36) ↔
        (4 + 2 + x = 7 ∨ 4 + 2 + x = 20 ∨ 4 + 2 + x = 23 ∨ 4 + 2 + x = 32 ∨ 4 + 2 + x = 36)
      omega)
    post lead early
    (fun s s0 s2 => by
      change s.val < 2 at s2
      have eq : s = (1 : Fin 2) := Fin.ext (by change s.val = 1; omega)
      subst s
      exact stop)
    (1 : Fin 2) (by decide) (by decide)
    (fun s s0 so => by
      change s ≤ 1 at so
      have eq : s = 1 := by omega
      subst s
      exact seven)
    (fun x hx => (low x hx).1) (fun x hx => (low x hx).2)
    (fun x hx => by
      have := x.isLt
      exact (noY _ (by change 4 + x.val = 3 ∨ 4 + x.val = 4 ∨ 4 + x.val = 5 ∨ 4 + x.val = 27; omega)
        (mem_filter.1 hx).2).elim)
    (fun x hx => by
      have := x.isLt
      exact (noX _ (by
        have h : x.val < 2 := x.isLt
        omega) (mem_filter.1 hx).2).elim)
    (by decide) (by decide) (cut 2 (by decide) (by decide)) (cut 3 (by decide) (by decide))
    (cut 26 (by decide) (by decide)) (cut 27 (by decide) (by decide)) ?_ ?_ (by decide) (by decide)
  · ext x
    fin_cases x
    simp only [gapS, mem_filter, mem_univ, true_and]
    exact iff_of_false (noY 3 (by omega)) (noY 27 (by omega))
  · ext x
    fin_cases x
    simp only [gapP, mem_filter, mem_univ, true_and]
    exact iff_of_false (noX 3 (by omega)) (noX 27 (by omega))

end Witness

end SkewExistenceAyb.DescLoad
