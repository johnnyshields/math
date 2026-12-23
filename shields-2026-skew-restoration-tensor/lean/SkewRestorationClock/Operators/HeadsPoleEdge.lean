/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPoleEdge.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.PoleEv
import SkewRestorationClock.Operators.HeadsEdgePair

/-!
# The pole of the paired edge block: `B_1 - B_k` vanishes at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): "Use `z^{sp+w}` on the edge `1 → k` ... the paired
residue on
either board is the individual difference `B_1 - B_k` in that board's spanning read at the pole.  On
the
source it vanishes ... The corresponding individual mate matrices therefore coincide at this heat."

For `Z = κ I + R` the edge block is `κ (B_j - B_k) + edge(B_k, B_j, R, T)` (`edgeBlock_pole`).  The
column `e_w` of a head `B` is `B_{0,w} e_0` plus a part whose entries are the entries of `B` below
the
first row; `M_{B e_w} = B_{0,w} I + R` with `R` regular when the entries of the last column below
the first
row are (`mulMat_act_pole`).  `pole_value_eq` assembles the paired edge identity: if the mate's
spanning
read has `κ` with a pole, every other matrix is regular, and the source heads at `j` and `k` agree,
the
values at the pole of `B_j` and `B_k` agree.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix PowerSeries

variable {w : ℕ}

/-- All entries of a matrix over `Λ`-field are regular after the expansion `ι`. -/
def RegM (ι : LambdaField →+* LaurentSeries KK) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    :
    Prop := ∀ i j, Regular (ι (X i j))

section
variable {ι : LambdaField →+* LaurentSeries KK} {X Y : Matrix (Fin (w + 1)) (Fin (w + 1))
    LambdaField}

theorem RegM.add (hX : RegM ι X) (hY : RegM ι Y) : RegM ι (X + Y) := fun i j => by
  rw [Matrix.add_apply, map_add]; exact Regular.add (hX i j) (hY i j)

theorem RegM.sub (hX : RegM ι X) (hY : RegM ι Y) : RegM ι (X - Y) := fun i j => by
  rw [Matrix.sub_apply, map_sub]; exact Regular.sub (hX i j) (hY i j)

theorem RegM.mul (hX : RegM ι X) (hY : RegM ι Y) : RegM ι (X * Y) := fun i j => by
  rw [Matrix.mul_apply, map_sum]
  exact sum_mem fun k _ => by rw [map_mul]; exact Regular.mul (hX i k) (hY k j)

theorem regM_one : RegM ι (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · rw [map_one]; exact Regular.one
  · rw [map_zero]; exact Regular.zero

theorem regM_zero : RegM ι (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) := fun i j => by
  rw [Matrix.zero_apply, map_zero]; exact Regular.zero

theorem RegM.smul {a : LambdaField} (ha : Regular (ι a)) (hX : RegM ι X) : RegM ι (a • X) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact Regular.mul ha (hX i j)

end

/-- **The edge block with `Z = κ I + R`.** -/
theorem edgeBlock_pole {K : Type*} [Field K] (Bk Bj R T : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (κ : K) :
    edgeBlock Bk Bj (κ • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) + R) T =
      κ • (Bj - Bk) + edgeBlock Bk Bj R T := by
  unfold edgeBlock
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul]
  module

theorem coeff_act_X_pow_last (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (n : Fin (w + 1))
    :
    PowerSeries.coeff (n : ℕ) (act B ((PowerSeries.X : LambdaField⟦X⟧) ^ w)) = B n (Fin.last w) :=
      by
  have h := congrFun (coeffVec_act B ((PowerSeries.X : LambdaField⟦X⟧) ^ w)) n
  have e : coeffVec w ((PowerSeries.X : LambdaField⟦X⟧) ^ w) = Pi.single (Fin.last w) 1 := by
    funext j
    simp [coeffVec, PowerSeries.coeff_X_pow, Pi.single_apply, Fin.ext_iff, Fin.last]
  rw [e, coeffVec_apply] at h
  rw [h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **`M_{B e_w} = B_{0,w} I + R` with `R` regular** when the entries of the last column of `B`
below
the first row are regular. -/
theorem mulMat_act_pole {ι : LambdaField →+* LaurentSeries KK}
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB : ∀ i : Fin (w + 1), i ≠ 0 → Regular (ι (B i (Fin.last w)))) :
    RegM ι (mulMat w (act B ((PowerSeries.X : LambdaField⟦X⟧) ^ w)) -
      (B 0 (Fin.last w)) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)) := by
  intro a b
  rw [Matrix.sub_apply, mulMat_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hba : (b : ℕ) ≤ a
  · have hc := coeff_act_X_pow_last B ⟨(a : ℕ) - b, by omega⟩
    simp only at hc
    by_cases hab : a = b
    · subst hab
      have h0 : (⟨(a : ℕ) - a, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp)
      rw [h0] at hc
      simp only [le_refl, ite_true, hc, smul_eq_mul, mul_one, sub_self, map_zero]
      exact Regular.zero
    · have hne : (⟨(a : ℕ) - b, by omega⟩ : Fin (w + 1)) ≠ 0 := fun h =>
        hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      simp only [hba, ite_true, hc, hab, ite_false, smul_zero, sub_zero]
      exact hB _ hne
  · have hab : a ≠ b := fun h => hba (by rw [h])
    simp only [hba, ite_false, hab, smul_zero, sub_zero, map_zero]
    exact Regular.zero

section
variable {ι : LambdaField →+* LaurentSeries KK}

theorem regM_edgeBlock {Bk Bj Z T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hk : RegM ι Bk) (hj : RegM ι Bj) (hZ : RegM ι Z) (hT : RegM ι T) :
    RegM ι (edgeBlock Bk Bj Z T) := by
  unfold edgeBlock
  exact ((hk.mul hT).mul (regM_one.sub hj)).add (hZ.mul hj) |>.sub (hk.mul hZ)

theorem regM_mulMat_X_pow : RegM ι (mulMat w ((PowerSeries.X : LambdaField⟦X⟧) ^ w)) := by
  intro a b
  rw [mulMat_apply]
  split_ifs
  · rw [PowerSeries.coeff_X_pow]; split_ifs
    · rw [map_one]; exact Regular.one
    · rw [map_zero]; exact Regular.zero
  · rw [map_zero]; exact Regular.zero

/-- **The values at the pole of `B_j` and `B_k` agree** (`lem:neighbors`, third case).  The mate's
spanning read has a pole in the corner of `B_s`; all other matrices are regular; the source heads at
`j`
and `k` agree in both reads; the paired edge blocks of mate and source for the input `z^w` agree. -/
theorem pole_value_eq
    (Bk Bj Bs Bk' Bj' Bs' Fk Fj Fs Fk' Fj' Fs' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hsum : edgeBlockU Bk Bj Bs ((PowerSeries.X : LambdaField⟦X⟧) ^ w) +
        edgeBlockU Bk' Bj' Bs' ((PowerSeries.X : LambdaField⟦X⟧) ^ w) =
      edgeBlockU Fk Fj Fs ((PowerSeries.X : LambdaField⟦X⟧) ^ w) +
        edgeBlockU Fk' Fj' Fs' ((PowerSeries.X : LambdaField⟦X⟧) ^ w))
    (hBk : RegM ι Bk) (hBj : RegM ι Bj) (hBk' : RegM ι Bk') (hBj' : RegM ι Bj')
    (hFk : RegM ι Fk) (hFk' : RegM ι Fk')
    (hBs : ∀ i : Fin (w + 1), i ≠ 0 → Regular (ι (Bs i (Fin.last w))))
    (hBs' : ∀ i : Fin (w + 1), Regular (ι (Bs' i (Fin.last w))))
    (hFs : ∀ i : Fin (w + 1), i ≠ 0 → Regular (ι (Fs i (Fin.last w))))
    (hFs' : ∀ i : Fin (w + 1), i ≠ 0 → Regular (ι (Fs' i (Fin.last w))))
    (hpole : ¬ Regular (ι (Bs 0 (Fin.last w))))
    (hF : Fk = Fj) (hF' : Fk' = Fj') :
    ∀ a b, ev0 (ι (Bj a b)) = ev0 (ι (Bk a b)) := by
  set u : LambdaField⟦X⟧ := (PowerSeries.X : LambdaField⟦X⟧) ^ w with hu
  set T := mulMat w u with hT
  have hTr : RegM ι T := regM_mulMat_X_pow
  -- decompositions Z = κ I + R
  have dec : ∀ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      mulMat w (act B u) = (B 0 (Fin.last w)) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        +
        (mulMat w (act B u) - (B 0 (Fin.last w)) • 1) := fun B => by abel
  have eB := edgeBlock_pole Bk Bj (mulMat w (act Bs u) - (Bs 0 (Fin.last w)) • 1) T (Bs 0 (Fin.last
    w))
  have eF := edgeBlock_pole Fk Fj (mulMat w (act Fs u) - (Fs 0 (Fin.last w)) • 1) T (Fs 0 (Fin.last
    w))
  have eF' := edgeBlock_pole Fk' Fj' (mulMat w (act Fs' u) - (Fs' 0 (Fin.last w)) • 1) T
    (Fs' 0 (Fin.last w))
  rw [← dec] at eB eF eF'
  have rB := mulMat_act_pole (ι := ι) Bs hBs
  have rF := mulMat_act_pole (ι := ι) Fs hFs
  have rF' := mulMat_act_pole (ι := ι) Fs' hFs'
  -- the other mate read is fully regular
  have hZ' : RegM ι (edgeBlockU Bk' Bj' Bs' u) := by
    unfold edgeBlockU
    refine regM_edgeBlock hBk' hBj' ?_ hTr
    have rB' := mulMat_act_pole (ι := ι) Bs' (fun i _ => hBs' i)
    rw [dec Bs']
    exact (RegM.smul (hBs' 0) regM_one).add rB'
  have hEF : RegM ι (edgeBlock Fk Fj (mulMat w (act Fs u)) T) := by
    rw [eF, ← hF, sub_self, smul_zero, zero_add]; exact regM_edgeBlock hFk hFk rF hTr
  have hEF' : RegM ι (edgeBlock Fk' Fj' (mulMat w (act Fs' u)) T) := by
    rw [eF', ← hF', sub_self, smul_zero, zero_add]; exact regM_edgeBlock hFk' hFk' rF' hTr
  have hQ : RegM ι ((Bs 0 (Fin.last w)) • (Bj - Bk)) := by
    have e1 : (Bs 0 (Fin.last w)) • (Bj - Bk) =
        edgeBlock Fk Fj (mulMat w (act Fs u)) T + edgeBlock Fk' Fj' (mulMat w (act Fs' u)) T -
          edgeBlock Bk Bj (mulMat w (act Bs u) - (Bs 0 (Fin.last w)) • 1) T -
          edgeBlockU Bk' Bj' Bs' u := by
      have hs := hsum
      unfold edgeBlockU at hs ⊢
      have : edgeBlock Bk Bj (mulMat w (act Bs u)) T =
          (Bs 0 (Fin.last w)) • (Bj - Bk) + edgeBlock Bk Bj (mulMat w (act Bs u) -
            (Bs 0 (Fin.last w)) • 1) T := by rw [← eB]
      rw [this] at hs
      have h2 : (Bs 0 (Fin.last w)) • (Bj - Bk) =
          (edgeBlock Fk Fj (mulMat w (act Fs u)) T + edgeBlock Fk' Fj' (mulMat w (act Fs' u)) T) -
            edgeBlock Bk Bj (mulMat w (act Bs u) - (Bs 0 (Fin.last w)) • 1) T -
            edgeBlock Bk' Bj' (mulMat w (act Bs' u)) T := by
        rw [← hs]; abel
      exact h2
    rw [e1]
    exact (((hEF.add hEF').sub (regM_edgeBlock hBk hBj rB hTr)).sub hZ')
  intro a b
  have hx : Regular (ι (Bj a b - Bk a b)) := by rw [map_sub]; exact Regular.sub (hBj a b) (hBk a b)
  have hp : Regular (ι (Bs 0 (Fin.last w)) * ι (Bj a b - Bk a b)) := by
    rw [← map_mul]
    have := hQ a b
    simpa [Matrix.smul_apply, Matrix.sub_apply] using this
  have h0 := ev0_eq_zero_of_pole hpole hx hp
  rw [map_sub, ev0_sub] at h0
  exact sub_eq_zero.mp h0

end

end SkewRestorationClock.Operators
