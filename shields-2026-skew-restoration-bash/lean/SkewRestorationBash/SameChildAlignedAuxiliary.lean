/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildWindowReceipt
import SkewRestorationBash.SameChildWindowRelabel

/-!
# The actual auxiliary on the actual child's physical labels

The same literal component determines a translation of every original
beta endpoint. Anchoring this translation at the true least column gives
a certified auxiliary window on the same local row and column embeddings
as the original occurrence.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewCornerDescent.Matrix

private theorem original_child_index_same_block {n : ℕ} (P : CornerGluing.Profile n)
    (i : Fin n) (j : Fin (interiorBlockLength P i + 1)) :
    interiorBlock P (originalChildIndex P i j) = interiorBlock P i := by
  have h := interiorBlock_slice_same P i j
  rw [originalBlockInterval_first] at h
  exact h.trans ((mem_interiorBlockFiber P i _).mp (interiorBlockFirst_mem P i))

private theorem original_child_index_last {n : ℕ} (P : CornerGluing.Profile n) (i : Fin n) :
    originalChildIndex P i (Fin.last _) = interiorBlockLast P i :=
  originalBlockInterval_last P i

private theorem auxiliary_equal_component_least_column {ω : MarkedInner} (hω : ω.IsLegal)
    (ha : ω.case = .a) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {m : ℕ} (Q : CornerGluing.Profile m) (j : Fin m)
    (hj : Q.zeta j.castSucc < Q.xi j.succ) (u : ℤ × ℤ)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells)
    (hLit : CornerGluing.translate u (interiorBlockCells Q j) = ω.compose D) :
    Q.zeta (interiorBlockLast Q j).castSucc = ω.period := by
  let F := ω.compose (thickenedCoarse D)
  let Y := ω.compose D
  let E := interiorBlockCells Q j
  have hminF : CornerGluing.minContent F = CornerGluing.content u := by
    change CornerGluing.minContent (ω.compose (thickenedCoarse D)) = _
    rw [hQ, CornerGluing.minContent_translate Q.isConnectedSkew_cells.2.1, Q.minContent_cells,
      zero_add]
  have hminY : CornerGluing.minContent Y = CornerGluing.minContent E + CornerGluing.content u :=
    (congrArg CornerGluing.minContent hLit).symm.trans
      (CornerGluing.minContent_translate (interiorBlockCells_connected Q j hj).2.1 u)
  have hstart : CornerGluing.minContent Y = CornerGluing.minContent F + ω.period :=
    (native_auxiliary_child_window hω ha hp hD).1
  have hcol : CornerGluing.minContent E = Q.zeta (interiorBlockLast Q j).castSucc :=
    interiorBlockCells_minContent Q j hj
  linarith only [hminF, hminY, hstart, hcol]

/-- The native auxiliary has a certified original residue window on the
same local physical flags as the given actual original occurrence. The
reference is the literal constructed auxiliary and its inverse is not
assumed. All positions in the child, including both extreme flags, use
identical local labels in the two complete readings. -/
theorem native_auxiliary_on_original_child_labels
    {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X} (c : SelectedCoordinate X hX)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hp : 2 ≤ ω.period) (hw : ω.widthZ ≤ 1)
    {D : Diagram} (hD : IsConnectedSkew D) (hhigh : ω.period ≤ (c.top : ℤ))
    (hchild : span (ω.compose D) < (c.top : ℕ))
    {n m N : ℕ} (P : CornerGluing.Profile n) (Q : CornerGluing.Profile m)
    (i : Fin n) (hi : P.zeta i.castSucc < P.xi i.succ) (u v : ℤ × ℤ)
    (hP : CornerGluing.translate v (interiorBlockCells P i) = ω.compose D)
    (hQ : ω.compose (thickenedCoarse D) = CornerGluing.translate u Q.cells)
    {r s : Fin (interiorBlockLength P i + 1) ↪ Fin (span (ω.compose D) + 1)}
    (W : ResidueChildWindow c N (span (ω.compose D) + 1) (Fin n)
      (Fin (interiorBlockLength P i + 1)) r s)
    (hIndex : W.index = originalChildIndex P i)
    (hRows : ∀ k, ((W.rows k).val : ℤ) = P.xi k.succ)
    (hCols : ∀ k, ((W.cols k).val : ℤ) = P.zeta k.castSucc)
    (hLeast : (W.cols (interiorBlockLast P i)).val = W.start) :
    NativeForwardWordReceipt ω Q.cells (span (thickenedCoarse D)) ω.widthZ 0 ∧
      ∃ U : ResidueChildWindow c ((Q.topVar : ℕ) + 1) (span (ω.compose D) + 1)
          (Fin m) (Fin (interiorBlockLength P i + 1)) r s,
        U.start = ω.period.toNat ∧
          U.rows = (Fin.succEmb m).trans (residueProbeRows Q) ∧
          U.cols = Fin.castSuccEmb.trans (residueProbeCols Q) := by
  obtain ⟨j, hj, hLit, hWords, R, S, W₀, hStart₀, hRows₀, hCols₀, hIndex₀⟩ :=
    native_auxiliary_residue_window_exists hω ha hp hw hD c hhigh hchild Q u hQ
  have hTrans : CornerGluing.translate (v - u) (interiorBlockCells P i) = interiorBlockCells Q j := by
    apply CornerGluing.translate_injective u
    rw [CornerGluing.translate_translate, show u + (v - u) = v by abel, hP, hLit]
  have hn := interiorBlockCells_translated_length P Q i j hi hj (v - u) hTrans
  let e := finCongr (congrArg (fun k : ℕ => k + 1) hn)
  have hFirst := (interiorBlockCells_translated_row_extremes P Q i j hi hj (v - u) hTrans).1
  have hEndpoints (k : Fin (interiorBlockLength P i + 1)) :
      Q.xi (originalChildIndex Q j (e k)).succ =
        P.xi (originalChildIndex P i k).succ + CornerGluing.content (v - u) ∧
      Q.zeta (originalChildIndex Q j (e k)).castSucc =
        P.zeta (originalChildIndex P i k).castSucc + CornerGluing.content (v - u) := by
    let x := originalChildIndex P i k
    let y := originalChildIndex Q j (e k)
    have hx : (x.val : ℤ) = ((interiorBlockFirst P i).val : ℤ) + k.val := by
      change (((interiorBlockFirst P i).val + k.val : ℕ) : ℤ) = _
      rw [Nat.cast_add]
    have hy : (y.val : ℤ) = ((interiorBlockFirst Q j).val : ℤ) + k.val := by
      change (((interiorBlockFirst Q j).val + (e k).val : ℕ) : ℤ) = _
      rw [Nat.cast_add, show (e k).val = k.val from rfl]
    have hxy : (y : ℤ) = (x : ℤ) + (v - u).1 := by
      change ((interiorBlockFirst Q j).val : ℤ) =
        ((interiorBlockFirst P i).val : ℤ) + (v - u).1 at hFirst
      change (y.val : ℤ) = (x.val : ℤ) + (v - u).1
      linarith only [hx, hy, hFirst]
    exact interiorBlockCells_translated_row_endpoints P Q i x j y hi hj
      (original_child_index_same_block P i k) (original_child_index_same_block Q j (e k))
      (v - u) hxy hTrans
  have hrows₀ (k : Fin m) : ((W₀.rows k).val : ℤ) = Q.xi k.succ := by
    rw [hRows₀]
    exact Int.toNat_of_nonneg (Q.xi_pos k.succ).le
  have hcols₀ (k : Fin m) : ((W₀.cols k).val : ℤ) = Q.zeta k.castSucc := by
    rw [hCols₀]
    exact Int.toNat_of_nonneg (Q.zeta_nonneg k.castSucc)
  have hr (k : Fin (interiorBlockLength P i + 1)) :
      ((W₀.rows (W₀.index (e k))).val : ℤ) =
        ((W.rows (W.index k)).val : ℤ) + CornerGluing.content (v - u) := by
    rw [hIndex, hIndex₀, hRows, hrows₀]
    exact (hEndpoints k).1
  have hs (k : Fin (interiorBlockLength P i + 1)) :
      ((W₀.cols (W₀.index (e k))).val : ℤ) =
        ((W.cols (W.index k)).val : ℤ) + CornerGluing.content (v - u) := by
    rw [hIndex, hIndex₀, hCols, hcols₀]
    exact (hEndpoints k).2
  let k := Fin.last (interiorBlockLength P i)
  have hk : e k = Fin.last (interiorBlockLength Q j) := Fin.ext hn
  have hLeast₀ : ((W₀.cols (interiorBlockLast Q j)).val : ℤ) = (W₀.start : ℤ) := by
    rw [hcols₀, hStart₀, Int.toNat_of_nonneg hω.period_pos.le]
    exact auxiliary_equal_component_least_column hω ha hp hD Q j hj u hQ hLit
  have hAnchor : ∃ k,
      (W.cols (W.index k)).val = W.start ∧ (W₀.cols (W₀.index (e k))).val = W₀.start := by
    refine ⟨k, ?_, ?_⟩
    · rw [hIndex]
      change (W.cols (originalChildIndex P i (Fin.last _))).val = _
      rw [original_child_index_last, hLeast]
    · rw [hIndex₀, hk, original_child_index_last]
      exact_mod_cast hLeast₀
  obtain ⟨U, hsU, hrU, hcU, _⟩ :=
    translated_original_child_windows_share_labels c W W₀ e (CornerGluing.content (v - u))
      hr hs hAnchor
  exact ⟨hWords, U, hsU.trans hStart₀, hrU.trans hRows₀, hcU.trans hCols₀⟩

end SkewRestorationBash
