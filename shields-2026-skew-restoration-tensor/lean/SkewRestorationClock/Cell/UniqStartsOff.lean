/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqStartsOff.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.StartsFirstTerminal
import SkewRestorationClock.Operators.Tied2CapReduce

/-!
# The first head and the initial head start a color equally often off the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Before `c` on the `d`-diagonal it agrees with the terminal cap [...]
The opposite initial cap omits column zero and has no copy at `c`, so all its `m` starts lie strictly
between `0` and `c`. Reflection sends them to the `m` starts of the owning terminal cap before `c`."

`startsOff_of_caps`: for a color `s` of span `σ` (`c = w - σ ≥ 1`), the first head `HP`, the terminal
head `HT` and the initial head `H0P` of the plus reading of the mate and the initial head `H0M` of the
minus reading, the start indicators of `HP` and `H0P` agree at every local position `l ≥ 1`.  This holds
whichever reading owns the terminal occurrence; at the local position `0` the indicators agree only for
the owning reading.  The proof is the combination of

* the agreement of the first head and the terminal head before `c`, from `eq:free-first` and the
  vanishing of the last column of the gauged difference above the displacement `σ`
  (`starts_first_terminal_of_free`);
* the reflection of the terminal head into the minus initial head (`hturn`, `start_terminal_turn`);
* the agreement at `c` from `[z^c] X_1 e_w = 0` (`start_first_eq_terminal`);
* the source caps at the first head and its reflection: the initial head is the neutral head except at
  the local position `0` in both readings (`CapStarts`), the heads `1` and `M - 1` are one neutral
  choice (`hN`), and the starts of the plain reading at `M - 1` are the reflected starts of the turned
  reading at `1` (`turn_indicator`); the initial heads of the mate are those of the source (`hiniP`,
  `hiniT`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix

/-- **The initial heads of the two readings, off the ends.**  For `0 < x < c` the plain initial head of
the mate starts a color of span `σ` at `x` exactly when the turned initial head starts it at `c - x`. -/
theorem initial_shape_of_caps {m w p M σ c : ℕ} {CF IF : Finset (Fin (m + 1))} {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσc : σ + c = w) (hmM : m = M * p + w) (hM : 1 ≤ M)
    (hcutM : ∀ c' : CF, ((c' : Fin (m + 1)) : ℕ) < (M - 1) * p →
      ((eF c' : Fin (m + 1)) : ℕ) < (M - 1) * p)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor eF s ↔ (y ≠ 0 ∧ 1 * p + y ∈ startsColor eF s)))
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair eF) s ↔
      (y ≠ 0 ∧ 1 * p + y ∈ startsColor (turnPair eF) s)))
    (hN : ∀ y, y ≤ w → ((M - 1) * p + y ∈ startsColor eF s ↔ 1 * p + y ∈ startsColor eF s))
    {x : ℕ} (hx0 : 0 < x) (hxc : x < c) :
    x ∈ startsColor eF s ↔ c - x ∈ startsColor (turnPair eF) s := by
  have hm : m = 1 * p + (M - 1) * p + w := by
    rw [hmM]
    have : M * p = 1 * p + (M - 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hA : x ∈ startsColor eF s ↔ 1 * p + x ∈ startsColor eF s := by
    rw [hcapP x (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hD := turn_indicator heF hwF hs hCS (i := 1) (j := M - 1) (p := p) (w := w) hm (by omega)
    hcutM (l := c - x) (by omega)
  have hB : 1 * p + (c - x) ∈ startsColor (turnPair eF) s ↔ (M - 1) * p + x ∈ startsColor eF s := by
    rw [hD]
    have e1 : w - σ - (c - x) = x := by omega
    rw [e1]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hE : c - x ∈ startsColor (turnPair eF) s ↔ 1 * p + (c - x) ∈ startsColor (turnPair eF) s := by
    rw [hcapT (c - x) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hA, ← hN x (by omega), ← hB, ← hE]

/-- **The first head and the initial head of the plus reading start a color equally often off the
first row.** -/
theorem startsOff_of_caps {m w p M σ c : ℕ} {C I CF IF : Finset (Fin (m + 1))} {e : C ≃ I}
    {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (HP HT H0P H0M : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (E : PoleExp)
    (hb : (E.b : ℕ) = σ) (hCS : ColorSpan E.s σ) (hσc : σ + c = w) (hmM : m = M * p + w)
    (hM : 1 ≤ M)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) + σ < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (hturn : ∀ x, x ≤ c → (HT.start E.s x = 1 ↔ H0M.start E.s (c - x) = 1))
    (hvanA : ∀ a c' : Fin (w + 1), (a : ℕ) + σ < (c' : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a c' = 0)
    (hdiagA : dDiag (mulMat w u * (HP.L - H0P.L) * mulMat w v) σ c = 0)
    (hH0P : ∀ x, H0P.start E.s x = 1 ↔ (x ∈ startsColor e E.s ∧ x < w + 1))
    (hH0M : ∀ x, H0M.start E.s x = 1 ↔ (x ∈ startsColor (turnPair e) E.s ∧ x < w + 1))
    (hiniP : ∀ y, y ≤ w → (y ∈ startsColor e E.s ↔ y ∈ startsColor eF E.s))
    (hiniT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair e) E.s ↔ y ∈ startsColor (turnPair eF) E.s))
    (hcutM : ∀ c' : CF, ((c' : Fin (m + 1)) : ℕ) < (M - 1) * p →
      ((eF c' : Fin (m + 1)) : ℕ) < (M - 1) * p)
    (hcapP : ∀ y, y ≤ w → (y ∈ startsColor eF E.s ↔ (y ≠ 0 ∧ 1 * p + y ∈ startsColor eF E.s)))
    (hcapT : ∀ y, y ≤ w → (y ∈ startsColor (turnPair eF) E.s ↔
      (y ≠ 0 ∧ 1 * p + y ∈ startsColor (turnPair eF) E.s)))
    (hN : ∀ y, y ≤ w → ((M - 1) * p + y ∈ startsColor eF E.s ↔ 1 * p + y ∈ startsColor eF E.s)) :
    ∀ l, 1 ≤ l → HP.start E.s l = H0P.start E.s l := by
  intro l hl1
  rcases lt_trichotomy l c with hl | hl | hl
  · have h1 := starts_first_terminal_of_free HP HT u v hu hv E σ hb hW col hBT hlast l (by omega)
    have h2 := hturn l hl.le
    have hsh := initial_shape_of_caps heF hwF E.hirr.prime hCS hσc hmM hM hcutM hcapP hcapT hN
      (x := l) (by omega) hl
    have h3 : H0P.start E.s l = 1 ↔ H0M.start E.s (c - l) = 1 := by
      rw [hH0P, hH0M]
      constructor
      · rintro ⟨h, hlw⟩
        exact ⟨(hiniT _ (by omega)).mpr (hsh.mp ((hiniP l (by omega)).mp h)), by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨(hiniP l (by omega)).mpr (hsh.mpr ((hiniT _ (by omega)).mp h)), by omega⟩
    rw [h1]
    have c4 := headBoard_start_cases HT E.s l
    have c5 := headBoard_start_cases H0M E.s (c - l)
    have c6 := headBoard_start_cases H0P E.s l
    omega
  · subst hl
    exact start_first_eq_terminal HP H0P u v hu hv E σ hb hvanA l hdiagA
  · have z : ∀ H : HeadBoard w, H.start E.s l = 0 := by
      intro H
      classical
      unfold HeadBoard.start
      rw [if_neg]
      intro hcs
      have := colorStart_lt H E.hs hcs
      omega
    rw [z HP, z H0P]

end SkewRestorationClock.Cell
