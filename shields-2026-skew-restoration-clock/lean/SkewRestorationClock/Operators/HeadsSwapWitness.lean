/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.HeadsSwapBoards

/-!
# A witness for `hswap_of_rows` at the `N = 9` chart

The blocks of the `N = 9` chart (`p = 2`, `M = 4`, `w = 1`; source columns `0,1,2,3,4,5,6,8`, rows
`1,2,3,4,5,7,8,9`, and its mate with columns `0,1,2,4,5,6,7,8`, rows `1,3,4,5,6,7,8,9`) computed
modulo
`101` at one choice of the heat series satisfy every hypothesis of `hswap_of_rows`, and the
conclusion
holds.  This exhibits the hypothesis list as satisfiable with nonzero blocks, over the field `ZMod
101`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

namespace SwapWitness

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

abbrev F := ZMod 101

/-- The heat series: `1 + 83 z`. -/
noncomputable def Wser : F⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 1 else if n = 1 then 83 else
    0

end SwapWitness

open SwapWitness in
section

local notation "W₀" => SwapWitness.Wser

theorem gram_wit : gram 1 SwapWitness.Wser = !![83, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, SwapWitness.Wser, PowerSeries.coeff_mk]

theorem E0_wit : E0 1 SwapWitness.Wser = !![83, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E0, rhoRow, e0, Matrix.vecMulVec_apply, SwapWitness.Wser, PowerSeries.coeff_mk]

theorem adj_wit (X : Matrix (Fin 2) (Fin 2) SwapWitness.F) :
    adj (gram 1 SwapWitness.Wser) X = !![0, 1; 1, -83] * X.transpose * !![83, 1; 1, 0] := by
  have hinv : (!![83, 1; 1, 0] : Matrix (Fin 2) (Fin 2) SwapWitness.F)⁻¹ = !![0, 1; 1, -83] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold adj
  rw [gram_wit, hinv]

end

namespace SwapWitness

/-- The mate head at `s₀ = 1`. -/
def Bs : Matrix (Fin 2) (Fin 2) F := !![0, 73; 0, 1]
/-- The four initial blocks. -/
def P0 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, 1]
def Fp1 : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 1]
def Fm1 : Matrix (Fin 2) (Fin 2) F := !![0, 73; 0, 1]
def FpM1 : Matrix (Fin 2) (Fin 2) F := !![0, 73; 0, 1]

def Fp : ℕ → Matrix (Fin 2) (Fin 2) F := fun j => if j = 1 then Fp1 else FpM1
def Fm : ℕ → Matrix (Fin 2) (Fin 2) F := fun _ => Fm1

theorem hW : constantCoeff Wser ≠ 0 := by
  simp [Wser]

theorem hBs : ∀ i : Fin 2, i ≠ 0 → ∀ j, Bs i j = P0 i j := by
  intro i hi j
  fin_cases i <;> fin_cases j <;> simp [Bs, P0] at hi ⊢

theorem hF : ∀ i : Fin 2, i ≠ 0 → ∀ j, Fp 1 i j = P0 i j := by
  intro i hi j
  fin_cases i <;> fin_cases j <;> simp [Fp, Fp1, P0] at hi ⊢

theorem hF' : ∀ i : Fin 2, i ≠ 0 → ∀ j, Fm 1 i j = P0 i j := by
  intro i hi j
  fin_cases i <;> fin_cases j <;> simp [Fm, Fm1, P0] at hi ⊢

end SwapWitness

namespace SwapWitness

theorem hBs' : ∀ i : Fin 2, i ≠ 0 → ∀ j, adj (gram 1 Wser) Bs i j = P0 i j := by
  intro i hi j
  rw [adj_wit]
  fin_cases i <;> fin_cases j <;>
    simp [Bs, P0, Matrix.mul_apply, Fin.sum_univ_two] at hi ⊢ <;> decide

theorem hP : ∃ c : F, Fp (4 - 1) = Fp 1 + c • E0 1 Wser := by
  refine ⟨73, ?_⟩
  rw [E0_wit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fp, Fp1, FpM1]
  decide

theorem hstar : Fp (4 - 1) = adj (gram 1 Wser) (Fm 1) := by
  rw [adj_wit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fp, FpM1, Fm, Fm1, Matrix.mul_apply, Fin.sum_univ_two] <;> decide

/-- **`hswap_of_rows` at the `N = 9` chart (blocks modulo `101`).** -/
theorem hswap_witness :
    ∃ c' : F, Bs - (73 : F) • E0 1 Wser = Fp 1 + c' • E0 1 Wser :=
  hswap_of_rows (w := 1) (M := 4) hW 73 Bs P0 P0 P0 P0 Fp Fm hBs hBs' hF hF' rfl rfl hP hstar

end SwapWitness

end SkewRestorationClock.Operators
