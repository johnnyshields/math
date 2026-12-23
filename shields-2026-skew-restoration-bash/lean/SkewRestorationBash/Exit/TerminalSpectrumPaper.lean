/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumLocal
import SkewRestorationBash.Exit.TerminalBoards
import SkewRestorationBash.Exit.TerminalBlockSolveAssembly

/-!
# The terminal spectrum, as one statement (`a12terminal:spectrum`, `a12terminal:rank-one`)

The ring of raws is `ℚ[h_n]`.  The selected raws `h_{q+j}`, `0 ≤ j ≤ w < q`, are the coordinates
of a polynomial ring over `CohField`, whose scalars carry every other raw as its physical letter,
so that the local matrix `(h_{i-c})` is the physical raw matrix and its weak minors are those of
`physicalRawMatrix`.  The boards `T` and `L`, the effective input `V_i = [z^{q+i}] H(z) γ(z)`, the
coframes `G_L`, `R_Y` at the positions `q + x`, the anchor prime `f` as a nonzero scalar multiple of
the terminal residual, and the modular observation are the hypotheses of the paper statement.  The
conclusion carries its five parts: the rank-one relation with the unique column, the literal
possibilities for `L`, feasibility and the modular observation of every displayed board, the count
`w + 2` with the terminal unit of the addition at `c = w`, and the rank and area table with its
determination.  The modular observation of a displayed board is stated in the polynomial ring of
the selected raws.

Sorry-free.
-/

namespace SkewRestorationBash

open MvPolynomial Finset
open SkewCoframeRigidity.Coframe (CohField)

/-- The selected-raw map for the physical raws. -/
noncomputable abbrev terminalPsi (w q : ℕ) (hq : w < q) :
    MvPolynomial ℕ+ ℚ →+* MvPolynomial (Fin (w + 1))ᵒᵈ CohField :=
  terminalRawMap (selectedDual w q hq) (fun n : ℕ+ => physicalLetters n.val)

/-- The local matrix `(h_{i-c})` of the raws, in natural coordinates. -/
noncomputable def spectrumLocalMatrix (w : ℕ) (i j : Fin (w + 1)) : MvPolynomial ℕ+ ℚ :=
  if j.val ≤ i.val then rawH (i.val - j.val) else 0

theorem spectrumLocalMatrix_toDual (w : ℕ) (i j : Fin (w + 1)) :
    localMatrix (w := w) (OrderDual.toDual i) (OrderDual.toDual j) = spectrumLocalMatrix w i j := by
  unfold localMatrix spectrumLocalMatrix
  by_cases h : j.val ≤ i.val <;> simp [h]

theorem spectrumPsi_rawH {w q : ℕ} (hq : w < q) {n : ℕ} (hn : n < q) :
    terminalPsi w q hq (rawH n) = C (physicalLetters n) := by
  by_cases h0 : 0 < n
  · simp only [rawH, dif_pos h0]
    apply terminalRawMap_other
    intro j hj
    have := congrArg PNat.val hj
    change q + (OrderDual.ofDual j).val = n at this
    omega
  · have : n = 0 := by omega
    subst this
    simp [rawH, physicalLetters]

theorem spectrumPsi_localMatrix {w q : ℕ} (hq : w < q) (i j : Fin (w + 1)) :
    terminalPsi w q hq (spectrumLocalMatrix w i j) = C (physicalRawMatrix (w + 1) i j) := by
  unfold spectrumLocalMatrix
  by_cases h : j.val ≤ i.val
  · rw [if_pos h, spectrumPsi_rawH hq (by have := i.isLt; omega)]
    congr 1
    rw [physicalRawMatrix, Shields.toeplitzLower_apply, if_pos h]
  · rw [if_neg h, map_zero]
    rw [physicalRawMatrix, Shields.toeplitzLower_apply, if_neg h, map_zero]

set_option maxHeartbeats 1600000 in
-- The five clauses of the theorem are assembled in one context.
/-- **The terminal spectrum (`a12terminal:spectrum`, `a12terminal:rank-one`).**  Let `q > w`.  The
anchor's remaining proper weak board is `T = (I, O)` with `I, O ⊆ {0, …, w-1}`, weakly feasible
and square; another actual prefix with the identical preceding forest has a complete square weak
board `L = (IL, OL)`.  The raws `h_n` are the variables of `ℚ[h]`; the selected raws `h_{q+j}` are
the coordinates of the polynomial ring over the field `CohField` of the other raws, whose weak
minors are those of the physical raw matrix.  `γ` is the coefficient list of the preceding
forest's coframe (the preceding rows lie below `q`, so through degree `q + w` its coefficients
avoid the selected raws), `V_i = [z^{q+i}] H(z) γ(z)` is `localInput γ q i`, and the coframes
`G_L`, `R_Y` solve the retained row equations of their boards at the positions `q + x`.  The anchor
prime `f` is a nonzero scalar `c` multiple of the terminal residual of `R_Y`.  Under the modular
observation `G_L ≡ R_Y (mod f, z^{q+w+1})`:

* the embedded inverses are `P_L = P_T + a r` with the unique column `a = P_L e_w`, and `r` the
  terminal row `e_w^t + e_w^t H P_T`;
* `L` is `T`, a row replacement `D_i(T)` or an addition `A_c(T)`;
* every such board is weakly feasible and satisfies the modular observation;
* there are exactly `w + 2` boards, the addition at `c = w` retaining the genuine terminal unit
  (the column `-e_w`);
* the rank and weak area of each board are those of the table, and determine it.

**Where the modular observation of a displayed board is stated.**  It is stated in the polynomial
ring `MvPolynomial (Fin (w + 1))ᵒᵈ CohField` of the selected raws over the field of the other raws,
the ring in which the proof of the paper solves the displayed boards (`terminalPsi` is the ring map
from `ℚ[h]`).  For a displayed board `B` it asserts a vector `y`, the local coframe of `B` at the
positions `q + k`, that vanishes off the outputs of `B`, solves the retained rows of `B` with the
input `V_i = ψ(localInput γ q i)`, and differs from `ψ` of the coefficient of `R_Y` at each position
by a multiple of `ψ f`.  The anchor prime enters as `ψ f = c · (terminal residual of R_Y)` with the
scalar `c ≠ 0` of the field of the other raws (`hf`, `hc`), so divisibility by `ψ f` is divisibility
by the terminal residual.  The coefficients below `q` are the common preceding forest and need no
statement.  The hypothesis `hcong` is the same congruence in the ring of all raws, for `L`. -/
theorem terminal_spectrum_theorem {w q : ℕ} (hq : w < q)
    (γ : ℕ → MvPolynomial ℕ+ ℚ) (hγ0 : γ 0 = 1)
    (hγ : ∀ m ≤ q + w, ∃ k : CohField, terminalPsi w q hq (γ m) = C k)
    (GLoc RAnc : PowerSeries (MvPolynomial ℕ+ ℚ)) (f : MvPolynomial ℕ+ ℚ) (c : CohField)
    (hc : c ≠ 0) (I O IL OL : Finset (Fin (w + 1)))
    (hIw : ∀ i ∈ I, i.val < w) (hCw : ∀ j ∈ O, j.val < w) (hTsq : I.card = O.card)
    (hTfeas : ∀ x, 0 ≤ PeriodBand.height (I.map Fin.valEmbedding) (O.map Fin.valEmbedding) x)
    (hLsq : IL.card = OL.card)
    (hLfeas : ∀ x, 0 ≤ PeriodBand.height (IL.map Fin.valEmbedding) (OL.map Fin.valEmbedding) x)
    (hTsupp : ∀ x : Fin (w + 1), x ∉ O → PowerSeries.coeff (q + x.val) RAnc = 0)
    (hTrow : ∀ i ∈ I, localInput γ q i.val + ∑ x, spectrumLocalMatrix w i x *
      PowerSeries.coeff (q + x.val) RAnc = 0)
    (hLsupp : ∀ x : Fin (w + 1), x ∉ OL → PowerSeries.coeff (q + x.val) GLoc = 0)
    (hLrow : ∀ i ∈ IL, localInput γ q i.val + ∑ x, spectrumLocalMatrix w i x *
      PowerSeries.coeff (q + x.val) GLoc = 0)
    (hf : terminalPsi w q hq f = C c * terminalPsi w q hq (localInput γ q w +
      ∑ x, spectrumLocalMatrix w (Fin.last w) x * PowerSeries.coeff (q + x.val) RAnc))
    (hcong : ∀ n < q + w + 1, PowerSeries.coeff n GLoc - PowerSeries.coeff n RAnc ∈
      Ideal.span {f}) :
    -- the embedded inverses exist, and differ by a column times the terminal row
    ((∃ PT : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
        IsBoardInverse (physicalRawMatrix (w + 1)) PT I O) ∧
      (∃ PL : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
        IsBoardInverse (physicalRawMatrix (w + 1)) PL IL OL) ∧
      ∀ PT PL : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
        IsBoardInverse (physicalRawMatrix (w + 1)) PT I O →
        IsBoardInverse (physicalRawMatrix (w + 1)) PL IL OL →
        (∀ x y, PL x y = PT x y + PL x (Fin.last w) *
          terminalRow (physicalRawMatrix (w + 1)) PT y) ∧
        ∀ a : Fin (w + 1) → CohField, (∀ x y, PL x y = PT x y +
          a x * terminalRow (physicalRawMatrix (w + 1)) PT y) →
          a = fun x => PL x (Fin.last w)) ∧
    -- the literal possibilities for `L`
    ((IL = I ∧ OL = O) ∨
      (∃ i ∈ I, IL = insert (Fin.last w) (I.erase i) ∧ OL = O) ∨
      ∃ c' ∉ O, IL = insert (Fin.last w) I ∧ OL = insert c' O) ∧
    -- every displayed board is weakly feasible and satisfies the modular observation
    (∀ B ∈ terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding),
      B.1.card = B.2.card ∧ (∀ x, 0 ≤ PeriodBand.height B.1 B.2 x) ∧
      ∃ y : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ CohField,
        (∀ x : Fin (w + 1), x.val ∉ B.2 → y x = 0) ∧
        (∀ i : Fin (w + 1), i.val ∈ B.1 → terminalPsi w q hq (localInput γ q i.val) +
          ∑ j, C (physicalRawMatrix (w + 1) i j) * y j = 0) ∧
        ∀ k : Fin (w + 1), terminalPsi w q hq f ∣
          y k - terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc)) ∧
    -- exactly `w + 2` boards
    (terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding)).card = w + 2 ∧
    -- the addition at `c = w` has the terminal unit
    (∃ PA, IsBoardInverse (physicalRawMatrix (w + 1)) PA (insert (Fin.last w) I)
        (insert (Fin.last w) O) ∧
      ∀ PA, IsBoardInverse (physicalRawMatrix (w + 1)) PA (insert (Fin.last w) I)
        (insert (Fin.last w) O) → ∀ x, PA x (Fin.last w) = -(if x = Fin.last w then 1 else 0)) ∧
    -- the rank and area table
    (∀ i ∈ I.map Fin.valEmbedding,
      (rowReplace w (I.map Fin.valEmbedding) i).card = (I.map Fin.valEmbedding).card ∧
      weakArea (rowReplace w (I.map Fin.valEmbedding) i) (O.map Fin.valEmbedding) =
        weakArea (I.map Fin.valEmbedding) (O.map Fin.valEmbedding) + w - i) ∧
    (∀ c' ∉ O.map Fin.valEmbedding,
      (insert w (I.map Fin.valEmbedding)).card = (I.map Fin.valEmbedding).card + 1 ∧
      (insert c' (O.map Fin.valEmbedding)).card = (O.map Fin.valEmbedding).card + 1 ∧
      weakArea (insert w (I.map Fin.valEmbedding)) (insert c' (O.map Fin.valEmbedding)) =
        weakArea (I.map Fin.valEmbedding) (O.map Fin.valEmbedding) + w - c') ∧
    -- rank and weak area determine the board
    (∀ B ∈ terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding),
      ∀ B' ∈ terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding),
        B.1.card = B'.1.card → weakArea B.1 B.2 = weakArea B'.1 B'.2 → B = B') := by
  classical
  have hI' : ∀ i ∈ I, i ≠ Fin.last w := fun i hi h => by
    have := hIw i hi
    rw [h] at this
    simp at this
  have hlast : Fin.last w ∉ I := fun h => hI' _ h rfl
  have hV : ∀ i : Fin (w + 1), ∃ qi : MvPolynomial (Fin (w + 1))ᵒᵈ CohField,
      (∀ m ∈ qi.vars, OrderDual.toDual i < m) ∧
        terminalPsi w q hq (localInput γ q i.val) = X (OrderDual.toDual i) + qi :=
    fun i => localInput_triangular hq _ γ hγ0 hγ i
  -- the retained-row solutions of the two boards, in the selected raws
  have hyT : ∀ x : Fin (w + 1), x ∉ O →
      terminalPsi w q hq (PowerSeries.coeff (q + x.val) RAnc) = 0 := fun x hx => by
    rw [hTsupp x hx, map_zero]
  have hyL : ∀ x : Fin (w + 1), x ∉ OL →
      terminalPsi w q hq (PowerSeries.coeff (q + x.val) GLoc) = 0 := fun x hx => by
    rw [hLsupp x hx, map_zero]
  have hrowT : ∀ i ∈ I, terminalPsi w q hq (localInput γ q i.val) +
      ∑ j, C (physicalRawMatrix (w + 1) i j) *
        terminalPsi w q hq (PowerSeries.coeff (q + j.val) RAnc) = 0 := by
    intro i hi
    have := congrArg (terminalPsi w q hq) (hTrow i hi)
    simpa only [map_add, map_sum, map_mul, map_zero, spectrumPsi_localMatrix hq] using this
  have hrowL : ∀ i ∈ IL, terminalPsi w q hq (localInput γ q i.val) +
      ∑ j, C (physicalRawMatrix (w + 1) i j) *
        terminalPsi w q hq (PowerSeries.coeff (q + j.val) GLoc) = 0 := by
    intro i hi
    have := congrArg (terminalPsi w q hq) (hLrow i hi)
    simpa only [map_add, map_sum, map_mul, map_zero, spectrumPsi_localMatrix hq] using this
  have hdiv : ∀ k : Fin (w + 1), terminalPsi w q hq f ∣
      terminalPsi w q hq (PowerSeries.coeff (q + k.val) GLoc) -
        terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc) := by
    intro k
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (hcong (q + k.val) (by have := k.isLt; omega))
    refine ⟨terminalPsi w q hq p, ?_⟩
    rw [← map_sub, ← hp, map_mul, mul_comm]
  have core : ∀ PT : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      IsBoardInverse (physicalRawMatrix (w + 1)) PT I O →
      (∀ k : Fin (w + 1), terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc) =
        ∑ j, C (PT k j) * terminalPsi w q hq (localInput γ q j.val)) ∧
      terminalPsi w q hq f = C c * ∑ j, C (terminalRow (physicalRawMatrix (w + 1)) PT j) *
        terminalPsi w q hq (localInput γ q j.val) := by
    intro PT hPT
    have hsolveT := fun k => IsBoardInverse.solve_ring (C : CohField →+* _) hPT
      (fun i : Fin (w + 1) => terminalPsi w q hq (localInput γ q i.val)) _ hyT hrowT k
    refine ⟨fun k => hsolveT k, ?_⟩
    rw [hf]
    congr 1
    simp only [map_add, map_sum, map_mul, spectrumPsi_localMatrix hq]
    have e1 : terminalPsi w q hq (localInput γ q w) =
        terminalPsi w q hq (localInput γ q (Fin.last w).val) := rfl
    rw [e1]
    have e2 : ∀ x, terminalPsi w q hq (PowerSeries.coeff (q + x.val) RAnc) =
        ∑ j, C (PT x j) * terminalPsi w q hq (localInput γ q j.val) := hsolveT
    simp only [e2]
    unfold terminalRow
    simp only [map_add, add_mul, Finset.sum_add_distrib, map_sum, map_mul, Finset.mul_sum]
    congr 1
    · simp [apply_ite C]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
  have rk_all : ∀ PT PL : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      IsBoardInverse (physicalRawMatrix (w + 1)) PT I O →
      IsBoardInverse (physicalRawMatrix (w + 1)) PL IL OL →
      ∀ x y, PL x y = PT x y + PL x (Fin.last w) *
        terminalRow (physicalRawMatrix (w + 1)) PT y := by
    intro PT PL hPT hPL
    exact terminal_local_rank_one hPT hPL hlast
      (fun i : Fin (w + 1) => terminalPsi w q hq (localInput γ q i.val)) hV _ _ hyT hrowT hyL
      hrowL c _ (core PT hPT).2 hdiv
  obtain ⟨PT, hPT⟩ := exists_boardInverse_of_feasible I O hTsq hTfeas
  obtain ⟨PL, hPL⟩ := exists_boardInverse_of_feasible IL OL hLsq hLfeas
  have hrk := rk_all PT PL hPT hPL
  obtain ⟨hsolveT, hF⟩ := core PT hPT
  have hr1 := terminalRow_last hPT hlast
  have hrs : ∀ y, terminalRow (physicalRawMatrix (w + 1)) PT y ≠ 0 →
      y = Fin.last w ∨ y ∈ inFlags PT := by
    intro y hy
    by_cases hyI : y ∈ inFlags PT
    · exact Or.inr hyI
    · left
      have h0 : ∀ x, PT x y = 0 := fun x => by
        by_contra hne; exact hyI (mem_inFlags.mpr ⟨x, hne⟩)
      by_contra hyl
      apply hy
      unfold terminalRow
      rw [if_neg hyl]
      simp [h0]
  have hTl : Fin.last w ∉ inFlags PT := by rw [hPT.inFlags_eq]; exact hlast
  have key := terminal_spectrum_flags PT PL (fun x => PL x (Fin.last w))
    (terminalRow (physicalRawMatrix (w + 1)) PT) hrk hr1 hrs hTl
    (by rw [hPT.inFlags_eq, hPT.outFlags_eq]; exact hTsq)
    (by rw [hPL.inFlags_eq, hPL.outFlags_eq]; exact hLsq)
  rw [hPT.inFlags_eq, hPT.outFlags_eq, hPL.inFlags_eq, hPL.outFlags_eq] at key
  have hPTl : ∀ x, PT x (Fin.last w) = 0 := fun x => by
    by_contra hne; exact hlast (hPT.supp x _ hne).2
  have hIn : I.map Fin.valEmbedding ⊆ Finset.range w := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_range.mpr (hIw x hx)
  have hOn : O.map Fin.valEmbedding ⊆ Finset.range w := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_range.mpr (hCw x hx)
  have hcardN : (I.map Fin.valEmbedding).card = (O.map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map]; exact hTsq
  have hfeasC := terminalCandidates_feasible hIn hTfeas hcardN
  have hwI : w ∉ I.map Fin.valEmbedding := fun h => by
    have := Finset.mem_range.mp (hIn h); omega
  have hwO : w ∉ O.map Fin.valEmbedding := fun h => by
    have := Finset.mem_range.mp (hOn h); omega
  -- a displayed board with its two lists
  have obs : ∀ (J D : Finset (Fin (w + 1))) (P' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField),
      IsBoardInverse (physicalRawMatrix (w + 1)) P' J D →
      (∀ x y, P' x y = PT x y + P' x (Fin.last w) *
        terminalRow (physicalRawMatrix (w + 1)) PT y) →
      ∃ y : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ CohField,
        (∀ x : Fin (w + 1), x ∉ D → y x = 0) ∧
        (∀ i : Fin (w + 1), i ∈ J → terminalPsi w q hq (localInput γ q i.val) +
          ∑ j, C (physicalRawMatrix (w + 1) i j) * y j = 0) ∧
        ∀ k : Fin (w + 1), terminalPsi w q hq f ∣
          y k - terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc) := by
    intro J D P' hP' hrank'
    obtain ⟨y, hy1, hy2, hy3⟩ := terminal_local_candidate hP' hrank'
      (fun i : Fin (w + 1) => terminalPsi w q hq (localInput γ q i.val)) c hc _ hF
    refine ⟨y, hy1, hy2, fun k => ?_⟩
    have := hy3 k
    rwa [← hsolveT k] at this
  have memJ : ∀ (J : Finset (Fin (w + 1))) (x : Fin (w + 1)),
      x.val ∈ J.map Fin.valEmbedding ↔ x ∈ J := fun J x =>
    Finset.mem_map' Fin.valEmbedding
  have hcand : ∀ B ∈ terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding),
      B.1.card = B.2.card ∧ (∀ x, 0 ≤ PeriodBand.height B.1 B.2 x) ∧
      ∃ y : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ CohField,
        (∀ x : Fin (w + 1), x.val ∉ B.2 → y x = 0) ∧
        (∀ i : Fin (w + 1), i.val ∈ B.1 → terminalPsi w q hq (localInput γ q i.val) +
          ∑ j, C (physicalRawMatrix (w + 1) i j) * y j = 0) ∧
        ∀ k : Fin (w + 1), terminalPsi w q hq f ∣
          y k - terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc) := by
    intro B hB
    refine ⟨(hfeasC B hB).1, (hfeasC B hB).2, ?_⟩
    have exB : ∀ J D : Finset (Fin (w + 1)), J.map Fin.valEmbedding = B.1 →
        D.map Fin.valEmbedding = B.2 → ∃ P', IsBoardInverse (physicalRawMatrix (w + 1)) P' J D := by
      intro J D hJ hD
      refine exists_boardInverse_of_feasible J D ?_ ?_
      · have := (hfeasC B hB).1
        rw [← hJ, ← hD, Finset.card_map, Finset.card_map] at this
        exact this
      · have := (hfeasC B hB).2
        rwa [← hJ, ← hD] at this
    have fin : ∀ (J D : Finset (Fin (w + 1))), J.map Fin.valEmbedding = B.1 →
        D.map Fin.valEmbedding = B.2 → ∀ P',
        IsBoardInverse (physicalRawMatrix (w + 1)) P' J D →
        (∀ x y, P' x y = PT x y + P' x (Fin.last w) *
          terminalRow (physicalRawMatrix (w + 1)) PT y) →
        ∃ y : Fin (w + 1) → MvPolynomial (Fin (w + 1))ᵒᵈ CohField,
          (∀ x : Fin (w + 1), x.val ∉ B.2 → y x = 0) ∧
          (∀ i : Fin (w + 1), i.val ∈ B.1 → terminalPsi w q hq (localInput γ q i.val) +
            ∑ j, C (physicalRawMatrix (w + 1) i j) * y j = 0) ∧
          ∀ k : Fin (w + 1), terminalPsi w q hq f ∣
            y k - terminalPsi w q hq (PowerSeries.coeff (q + k.val) RAnc) := by
      intro J D hJ hD P' hP' hrank'
      obtain ⟨y, hy1, hy2, hy3⟩ := obs J D P' hP' hrank'
      refine ⟨y, fun x hx => hy1 x ?_, fun i hi => hy2 i ?_, hy3⟩
      · rw [← hD, memJ] at hx; exact hx
      · rw [← hJ, memJ] at hi; exact hi
    have hBmem := hB
    unfold terminalCandidates at hBmem
    rcases Finset.mem_insert.mp hBmem with hB0 | hBmem
    · have hJ : I.map Fin.valEmbedding = B.1 := by rw [hB0]
      have hD : O.map Fin.valEmbedding = B.2 := by rw [hB0]
      exact fin I O hJ hD PT hPT (fun x y => by rw [hPTl x, zero_mul, add_zero])
    rcases Finset.mem_union.mp hBmem with hBm | hBm
    · obtain ⟨i', hi', hBe⟩ := Finset.mem_image.mp hBm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
      have hJ : (insert (Fin.last w) (I.erase i)).map Fin.valEmbedding = B.1 := by
        rw [← hBe, Finset.map_insert, Finset.map_erase]
        simp [rowReplace]
      have hD : O.map Fin.valEmbedding = B.2 := by rw [← hBe]
      obtain ⟨P', hP'⟩ := exB _ _ hJ hD
      exact fin _ _ hJ hD P' hP' (rowReplace_rank_one hPT hlast hi hP')
    · obtain ⟨c', hc', hBe⟩ := Finset.mem_image.mp hBm
      have hc1 := Finset.mem_sdiff.mp hc'
      have hcw : c' < w + 1 := Finset.mem_range.mp hc1.1
      have hJ : (insert (Fin.last w) I).map Fin.valEmbedding = B.1 := by
        rw [← hBe, Finset.map_insert]
        simp
      have hD : (insert (⟨c', hcw⟩ : Fin (w + 1)) O).map Fin.valEmbedding = B.2 := by
        rw [← hBe, Finset.map_insert]
        simp
      obtain ⟨P', hP'⟩ := exB _ _ hJ hD
      exact fin _ _ hJ hD P' hP' (addition_rank_one hPT hlast hP')
  refine ⟨⟨⟨PT, hPT⟩, ⟨PL, hPL⟩,
    fun PT' PL' hPT' hPL' => ⟨rk_all PT' PL' hPT' hPL', ?_⟩⟩, key, hcand,
    terminalCandidates_card hIn hOn hcardN, ?_, fun i hi => ?_, fun c' hc' => ?_,
    fun B hB B' hB' hr ha => terminalCandidates_determined hIn hB hB' hr ha⟩
  · intro a ha
    funext x
    have := ha x (Fin.last w)
    have hPTl' : PT' x (Fin.last w) = 0 := by
      by_contra hne; exact hlast (hPT'.supp x _ hne).2
    rw [terminalRow_last hPT' hlast, mul_one, hPTl', zero_add] at this
    exact this.symm
  · -- the terminal unit
    have hBw : ((insert w (I.map Fin.valEmbedding)), (insert w (O.map Fin.valEmbedding))) ∈
        terminalCandidates w (I.map Fin.valEmbedding) (O.map Fin.valEmbedding) :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hwO⟩, rfl⟩))
    have hJ : (insert (Fin.last w) I).map Fin.valEmbedding = insert w (I.map Fin.valEmbedding) := by
      rw [Finset.map_insert]; simp
    have hD : (insert (Fin.last w) O).map Fin.valEmbedding = insert w (O.map Fin.valEmbedding) := by
      rw [Finset.map_insert]; simp
    have hlO : Fin.last w ∉ O := fun h => by
      have := hCw _ h
      simp at this
    obtain ⟨PA, hPA⟩ := exists_boardInverse_of_feasible (insert (Fin.last w) I)
      (insert (Fin.last w) O)
      (by
        have := (hfeasC _ hBw).1
        rw [← hJ, ← hD, Finset.card_map, Finset.card_map] at this
        exact this)
      (by
        have := (hfeasC _ hBw).2
        simp only at this
        rwa [← hJ, ← hD] at this)
    have h0 : ∀ i, i ≠ Fin.last w → physicalRawMatrix (w + 1) i (Fin.last w) = 0 := by
      intro i hi
      rw [physicalRawMatrix, Shields.toeplitzLower_apply]
      have : ¬ (Fin.last w).val ≤ i.val := by
        have h1 : i.val ≠ w := fun h => hi (Fin.ext (by simpa using h))
        have h2 := i.isLt
        simp only [Fin.val_last]
        omega
      rw [if_neg this]
    have h1 : physicalRawMatrix (w + 1) (Fin.last w) (Fin.last w) = 1 := by
      rw [physicalRawMatrix, Shields.toeplitzLower_apply, if_pos le_rfl]
      simp [physicalLetters]
    exact ⟨PA, hPA, fun PA' hPA' => terminal_unit_column hPT hlast hPA' h0 h1⟩
  · exact rowReplace_card_area hIn hi
  · exact addBoard_card_area hIn hc'

set_option maxHeartbeats 800000 in
-- The hypotheses of the theorem are verified for one concrete instance.
/-- **Non-vacuity of `terminal_spectrum_theorem`.**  At `w = 1`, `q = 2`, the anchor board `T` is
empty, the preceding forest is empty (`γ = 1`), the anchor coframe is zero at the selected
positions, `f = h_3`, and the prefix coframe is `G_L = -h_3 z^3`, whose board `L = ({1}, {1})` is
the addition at `c = w`.  Every hypothesis holds, `L ≠ T`, and the theorem returns the terminal
unit `P_L e_w = -e_w` of that board. -/
theorem terminal_spectrum_instance :
    ∃ PL : Matrix (Fin 2) (Fin 2) CohField,
      IsBoardInverse (physicalRawMatrix 2) PL {Fin.last 1} {Fin.last 1} ∧
        PL (Fin.last 1) (Fin.last 1) = -1 := by
  classical
  have hq : 1 < 2 := by norm_num
  have hψ1 : ∀ n, n < 2 → terminalPsi 1 2 hq (rawH n) = C (physicalLetters n) :=
    fun n hn => spectrumPsi_rawH hq hn
  have hlast : (Fin.last 1 : Fin 2).val = 1 := rfl
  have key := terminal_spectrum_theorem (w := 1) (q := 2) hq
    (fun m => if m = 0 then 1 else 0) rfl
    (by
      intro m _
      by_cases hm : m = 0
      · exact ⟨1, by simp [hm]⟩
      · exact ⟨0, by simp [hm]⟩)
    (PowerSeries.monomial 3 (-rawH 3)) 0 (rawH 3) 1 one_ne_zero ∅ ∅ {Fin.last 1} {Fin.last 1}
    (by simp) (by simp) rfl
    (by intro x; simp [PeriodBand.height])
    rfl
    (by
      intro x
      simp only [Finset.map_singleton, Fin.valEmbedding_apply, hlast, PeriodBand.height]
      simp)
    (by intro x _; simp)
    (by simp)
    (by
      intro x hx
      have hx0 : x = 0 := by
        have : x ≠ Fin.last 1 := by simpa using hx
        fin_cases x
        · rfl
        · exact absurd rfl this
      subst hx0
      simp [PowerSeries.coeff_monomial])
    (by
      intro i hi
      have hi1 : i = Fin.last 1 := by simpa using hi
      subst hi1
      simp only [localInput, spectrumLocalMatrix, hlast]
      simp [PowerSeries.coeff_monomial, rawH])
    (by
      simp only [map_add, map_sum, map_mul]
      simp [localInput])
    (by
      intro n _
      rw [map_zero, sub_zero, PowerSeries.coeff_monomial]
      split_ifs
      · exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
      · exact Ideal.zero_mem _)
  obtain ⟨-, -, -, -, ⟨PA, hPA, hcol⟩, -⟩ := key
  have e : (insert (Fin.last 1) (∅ : Finset (Fin 2))) = {Fin.last 1} := by simp
  rw [e] at hPA hcol
  refine ⟨PA, hPA, ?_⟩
  have := hcol PA hPA (Fin.last 1)
  simpa using this

end SkewRestorationBash
