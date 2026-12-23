/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopData.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeRunOf
import SkewRestorationClock.Cell.Pivot
import SkewRestorationClock.Cell.Statements
import SkewRestorationClock.Cell.FirstHeadAssembly
import SkewRestorationClock.Cell.FreeEdgeBoard
import SkewRestorationClock.Operators.UniqueEndUpper

/-!
# `lem:free-stop` from the head data of the run

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`, proof and the paragraph "Two free first heads").

`lem_free_stop_data`: for the free heads `1, …, k` of the mate, with `B_j^± - A^± = e f_j^± ± X_j`
(`lem:enter`, `X_j` the row-deleted deviation `e_0^t X_j = 0`), the first rows `f_j^+ - f_j^-` zero
beyond the signature span `d < w` (the first-row signature calculation at each preceding head),
`eq:free-first` for both reads at the head `1` with the two corners equal, `r = r_1(e_d) ≠ 0`,
`eq:free-edge` at `1 ≤ j < k` and the stop `X_k = 0`, `[z^c] X_1 e_w = 0`, `c = w - d`.

Derived here from those hypotheses: `eq:pivot` (`pivot_of_first_rows`), the zero constants of
`D e_d` and `X_1 e_d` (the first rows of `A_±` and `X_1` vanish), the order of `X_j e_w` at least
`c` (`upper_zero_above`: the local `eq:polar` bounds the displacements of `X_j` by `d`), and
`r_j(e_w) = 0` (the first row of `B_j^+ - B_j^-` vanishes beyond `d`).  The stop field is the
definition of the stop.  `lem_free_stop_data` takes `eq:free-edge` as a hypothesis;
`lem_free_stop_boards` produces it from the boards (`free_edge_of_boards`): the heads are the
principal projection blocks of the mate boards at the windows `j s`, the source heads at those
windows are `A_± + e g_j^±` with equal paired first rows, and the four boards have the cuts of
`EdgeCutSet`.  Together these are the paper's hypotheses of `lem:free-stop`: the output of
`lem:enter` at each free head, the first-row signature calculation (`hrz`, `hrd`), `eq:free-first`
in both reads at the head `1` with the equal corners, the source heads of the neutral choice, and
the stop `X_k = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

/-- The deviation `X_j = B_j^+ - A^+ - e f_j^+` of a head. -/
noncomputable def devOf (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  B - A - Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (B 0)

theorem devOf_first_row {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hA : ∀ j, A 0 j = 0) : ∀ j, devOf A B 0 j = 0 := by
  intro j
  simp [devOf, Matrix.vecMulVec_apply, coeffVec_one_eq_single, hA]

/-- **`lem:free-stop` from the head data of the run.** -/
theorem lem_free_stop_data {d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j ≤ k → ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (E.A 1) (Bp j) * mulMat w x * devOf (E.A 1) (Bp j)) =
        Matrix.trace ((mulMat w x * mulMat w (act (Bp j - Bm j) u) +
            mulMat w u * mulMat w (act (Bp j - Bm j) x)) * devOf (E.A 1) (Bp j)) -
          fapp ((Bp j - Bm j) 0) (x * act (devOf (E.A 1) (Bp j)) u))
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ m : Fin (w + 1), d < (m : ℕ) → (Bp j - Bm j) 0 m = 0)
    (hrd : (Bp 1 - Bm 1) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Bp 1 *ᵥ x = E.T 1 *ᵥ x)
    (hfreeM : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Bm 1 *ᵥ x = E.T (-1) *ᵥ x)
    (hcornerP : Bp 1 0 (Fin.last w) = E.T 1 0 (Fin.last w))
    (hcornerM : Bm 1 0 (Fin.last w) = E.T (-1) 0 (Fin.last w))
    (hedge : ∀ j, 1 ≤ j → j < k →
      InKe w (freeEdge (E.A 1 - E.A (-1)) (devOf (E.A 1) (Bp 1)) (devOf (E.A 1) (Bp j))
        (devOf (E.A 1) (Bp (j + 1))) (mono w d) (mono w w)
        ((Bp 1 0 - Bm 1 0) ⬝ᵥ mono w d) ((Bp j 0 - Bm j 0) ⬝ᵥ mono w w)))
    (hstop : devOf (E.A 1) (Bp k) = 0) :
    (devOf (E.A 1) (Bp 1) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  set X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun j => devOf (E.A 1) (Bp j)
    with hX
  have hdw : d ≤ w := by omega
  have hrz' : ∀ j, 1 ≤ j → j ≤ k → ∀ m : Fin (w + 1), d < (m : ℕ) →
      (Bp j 0 - Bm j 0) m = 0 := fun j h1 h2 m hm' => by
    simpa using hrz j h1 h2 m hm'
  -- the first rows of the heads of the minus read and `r`
  have hup : ∀ j, 1 ≤ j → j ≤ k → ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X j a b = 0 :=
    fun j h1 h2 => upper_zero_above (Bp j - Bm j) (X j) hdw (hrz j h1 h2)
      (devOf_first_row hAp) (hpolar j h1 h2)
  -- `eq:pivot`
  have hf1 : ∀ x, rhoRow w W ⬝ᵥ x = 0 → (Bp 1 - E.T 1) *ᵥ x = 0 := fun x hx => by
    rw [Matrix.sub_mulVec, hfreeP x hx, sub_self]
  have hf2 : ∀ x, rhoRow w W ⬝ᵥ x = 0 → (Bm 1 - E.T (-1)) *ᵥ x = 0 := fun x hx => by
    rw [Matrix.sub_mulVec, hfreeM x hx, sub_self]
  obtain ⟨cP, hcP⟩ := matrix_form_of_free hW _ hf1
  obtain ⟨cM, hcM⟩ := matrix_form_of_free hW _ hf2
  have fP : ∀ j, Bp 1 0 j = E.T 1 0 j := fun j =>
    first_row_of_free hW (Bp 1) (E.T 1) cP hcP hcornerP j
  have fM : ∀ j, Bm 1 0 j = E.T (-1) 0 j := fun j =>
    first_row_of_free hW (Bm 1) (E.T (-1)) cM hcM hcornerM j
  obtain ⟨p0, pc⟩ := pivot_of_first_rows hW E (fun σ j => if σ = 1 then Bp 1 0 j else Bm 1 0 j)
    (fun σ j => by
      by_cases h : σ = 1
      · subst h; simp [fP]
      · have : σ = -1 := by
          rcases Int.units_eq_one_or σ with h' | h'
          · exact absurd h' h
          · exact h'
        subst this
        have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [hne, fM]) hcd
    (fun j hj => by
      have := hrz 1 le_rfl hk j hj
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simpa [hne] using this)
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [ite_true, hne, ite_false] at pc
  -- the free run
  have hrjz : ∀ j, 1 ≤ j → j ≤ k → (Bp j 0 - Bm j 0) ⬝ᵥ mono w w = 0 := by
    intro j h1 h2
    have hlast := hrz' j h1 h2 (Fin.last w) (by simp; omega)
    simp only [dotProduct, mono, Pi.sub_apply]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp only [Pi.sub_apply] at hlast; simp [hlast]
    · intro b _ hb
      have : (b : ℕ) ≠ w := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  let R := freeRun_of_heads (K := LambdaField) (d := d) (c := c) (k := k) hcd hc hk
    (E.A 1) (E.A (-1)) X ((Bp 1 - Bm 1) 0 ⟨d, by omega⟩) (fun _ => 0) hrd hAp hAm
    (fun j => devOf_first_row hAp j) hup (fun _ => rfl) p0 (by rw [pc]; simp)
    (fun j h1 h2 => by
      have e := hedge j h1 h2
      have hr1 : (Bp 1 0 - Bm 1 0) ⬝ᵥ mono w d = (Bp 1 - Bm 1) 0 ⟨d, by omega⟩ := by
        simp only [dotProduct, mono, Pi.sub_apply, Matrix.sub_apply]
        rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin (w + 1))]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ d := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [hr1, hrjz j (by omega) (by omega)] at e
      exact e)
    (by
      have : X k = 0 := hstop
      simp [this])
  exact lem_free_stop R

theorem coeffVec_one_eq_e0_data : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
  rw [coeffVec_one_eq_single]; rfl

/-- **`lem:free-stop` with `eq:free-edge` produced from the boards.**  The heads `B_j^±` are the
principal projection blocks of the mate boards `L_H`, `antiT L_H` at the windows `j s`; the source
heads at the same windows are `A_± + e g_j^±` with the paired first rows equal to those of the
mate (`hsrc`); the cuts of the four boards at `s`, `j s`, `(j + 1) s` are `EdgeCutSet`; the
minus read decomposes as `B_j^- - A^- = e f_j^- - X_j` (`lem:enter`). -/
theorem lem_free_stop_boards {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries
      ((X : LambdaField⟦X⟧) ^ k))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet (antiT LH) w s (j * s))
    (hEA1 : E.A 1 = blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hsrc : ∀ j, 1 ≤ j → j ≤ k → ∃ gp gm : Fin (w + 1) → LambdaField,
      blk (projOp m LF jtSeries) (j * s) (j * s) (w + 1) =
        E.A 1 + Matrix.vecMulVec (e0 w) gp ∧
      blk (projOp m (antiT LF) jtSeries) (j * s) (j * s) (w + 1) =
        E.A (-1) + Matrix.vecMulVec (e0 w) gm ∧
      blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0 +
        blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0 = gp + gm)
    (hm : ∀ j, 1 ≤ j → j ≤ k → blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) -
        E.A (-1) = Matrix.vecMulVec (e0 w)
          (blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0) -
        devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j ≤ k → ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s)
          (w + 1)) * mulMat w x *
        devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) =
        Matrix.trace ((mulMat w x * mulMat w (act (blk (projOp m LH jtSeries) (j * s) (j * s)
            (w + 1) - blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) u) +
            mulMat w u * mulMat w (act (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
              blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) x)) *
          devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) -
          fapp ((blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
            blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0)
            (x * act (devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) u))
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
        blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0 i = 0)
    (hrd : (blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) -
      blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T 1 *ᵥ x)
    (hfreeM : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T (-1) *ᵥ x)
    (hcornerP : blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T 1 0 (Fin.last w))
    (hcornerM : blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T (-1) 0 (Fin.last w))
    (hstop : devOf (E.A 1) (blk (projOp m LH jtSeries) (k * s) (k * s) (w + 1)) = 0) :
    (devOf (E.A 1) (blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1)) *ᵥ mono w w)
      ⟨c, by omega⟩ = 0 := by
  refine lem_free_stop_data (d := d) (c := c) (k := k) hcd hc hk hW E
    (fun j => blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))
    (fun j => blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1))
    hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM ?_ hstop
  intro j h1 h2
  obtain ⟨gpn, gmn, sPn, sMn, hn⟩ := hsrc (j + 1) (by omega) (by omega)
  obtain ⟨gpc, gmc, sPc, sMc, hc'⟩ := hsrc j h1 (by omega)
  obtain ⟨gp1, gm1, sP1, sM1, h1'⟩ := hsrc 1 le_rfl (by omega)
  have e : (j + 1) * s = j * s + s := by ring
  have hwa : j * s + s + (w + 1) ≤ m + 1 := by rw [← e]; exact hwin (j + 1) (by omega) (by omega)
  have hws : s + (w + 1) ≤ m + 1 := by have := hwin 1 le_rfl (by omega); omega
  rw [e] at sPn sMn hn
  rw [one_mul] at sP1 sM1 h1'
  have hmn := hm (j + 1) (by omega) (by omega)
  have hmc := hm j h1 (by omega)
  have hm1 := hm 1 le_rfl (by omega)
  rw [e] at hmn
  rw [one_mul] at hm1
  have dec : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      B = A + Matrix.vecMulVec (e0 w) (B 0) + devOf A B := by
    intro A B
    unfold devOf
    rw [coeffVec_one_eq_e0_data]
    abel
  have decm : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (X : Matrix _ _ LambdaField),
      B - A = Matrix.vecMulVec (e0 w) (B 0) - X → B = A + Matrix.vecMulVec (e0 w) (B 0) - X := by
    intro A B X h
    calc B = A + (B - A) := by abel
      _ = A + (Matrix.vecMulVec (e0 w) (B 0) - X) := by rw [h]
      _ = A + Matrix.vecMulVec (e0 w) (B 0) - X := by abel
  have key := free_edge_of_boards (s := s) (a := j * s) hF hH h0F h0H hlastF hlastH hχ hws hwa
    (cF j h1 h2) (cG j h1 h2) (cH j h1 h2) (cK j h1 h2) hs1 hvar (E.A 1) (E.A (-1))
    (devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s + s) (j * s + s) (w + 1)))
    (devOf (E.A 1) (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (devOf (E.A 1) (blk (projOp m LH jtSeries) s s (w + 1)))
    (blk (projOp m LH jtSeries) (j * s + s) (j * s + s) (w + 1) 0)
    (blk (projOp m (antiT LH) jtSeries) (j * s + s) (j * s + s) (w + 1) 0)
    (blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0)
    (blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0)
    (blk (projOp m LH jtSeries) s s (w + 1) 0)
    (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0)
    gpn gmn gpc gmc gp1 gm1 (dec _ _) (dec _ _) (dec _ _) (decm _ _ _ hmn) (decm _ _ _ hmc)
    (decm _ _ _ hm1) sPn sPc sP1 sMn sMc sM1 hn hc' h1' (mono w d) (mono w w)
  simp only [one_mul, e]
  exact key

end SkewRestorationClock.Cell
