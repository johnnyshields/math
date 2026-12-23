/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Compound/Slot.lean (hop-history model for the chronological departure colors)
import Mathlib
import SkewParityWord.Compound

/-!
# The one-particle operators on the slot space

Formalizes `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the
determinant» (`sec:equivalence`): the operators `e`, `f` and the shears `1 + τ e`, `1 + τ f` on
the stream pair, the bracket relations `[e,f] = z diag(1,-1)` and
`[[e,f], z^j E₂₁] = -2 z^{j+1} E₂₁`, and the commutation of every shear with multiplication by
`z`.

## Modeling choices

Slot `2j` carries `V_j` and slot `2j + 1` carries `U_j`.  Then, as matrices on the `2N+2` slots,

* `slotE` is `e : V_j ↦ U_j` (slot `2j ↦ 2j+1`), killing `U_j`;
* `slotFj j` is `z^j E₂₁ : U_i ↦ V_{i+j}` (slot `2i+1 ↦ 2(i+j)`), zero when `i + j > N`;
  `slotF = slotFj 1` is `f : U_i ↦ V_{i+1}`, with `f U_N = 0`;
* `slotH` is `[e,f] = z diag(1,-1)`: `U_i ↦ U_{i+1}` and `V_i ↦ -V_{i+1}`;
* `slotZ` is multiplication by `z`: slot `s ↦ s + 2`.

A matrix commuting with `slotZ` is determined by its columns at `0` and `1`; its even columns
are the shifts of column `0`, which is the pair `(u, v) = g (0, 1)` of the paper.

Sorry-free.
-/

namespace SkewParityWord

variable (N : ℕ) (R : Type*) [CommRing R]

/-- `e : V_j ↦ U_j`, the hop of an even slot. -/
def slotE : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 + 1 ∧ b.1 % 2 = 0 then 1 else 0

/-- `z^j E₂₁ : U_i ↦ V_{i+j}`, slot `2i + 1 ↦ 2(i + j)`. -/
def slotFj (j : ℕ) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 + 1 = b.1 + 2 * j ∧ b.1 % 2 = 1 then 1 else 0

/-- `f : U_i ↦ V_{i+1}`, the hop of an odd slot. -/
def slotF : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 + 1 ∧ b.1 % 2 = 1 then 1 else 0

/-- `[e, f] = z diag(1,-1)`: `U_i ↦ U_{i+1}`, `V_i ↦ -V_{i+1}`. -/
def slotH : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 + 2 then (if b.1 % 2 = 1 then 1 else -1) else 0

/-- Multiplication by `z`: slot `s ↦ s + 2`. -/
def slotZ : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 + 2 then 1 else 0

/-- The operator of a letter: `O ↦ e`, `E ↦ f`. -/
def slotOf : Letter → Matrix (Fin (nSlots N)) (Fin (nSlots N)) R
  | Letter.O => slotE N R
  | Letter.E => slotF N R

variable {N R}

/-- Closes the entrywise goals: either an identity in the ring, or a contradiction among the
index conditions.

**No consumer here:** a tactic macro, invoked only inside tactic blocks of this module, which leave
no reference to it in the elaborated terms. -/
local macro "slot_close" : tactic =>
  `(tactic| first | rfl | (simp; done) | ring1 |
    (exfalso; (try simp only [true_and] at *); (try simp only [nSlots] at *); omega) |
    (simp only [false_and] at *; done) | (exfalso; tauto))

/-! ### Collapsing sums over the slots -/

/-- A sum over `Fin n` whose summand vanishes away from `c` collapses to the term at `c`. -/
theorem sum_fin_single {n : ℕ} (c : ℕ) (f : Fin n → R) (hf : ∀ m : Fin n, m.1 ≠ c → f m = 0) :
    ∑ m, f m = if h : c < n then f ⟨c, h⟩ else 0 := by
  by_cases h : c < n
  · rw [dite_eq_left h]
    exact Finset.sum_eq_single_of_mem (⟨c, h⟩ : Fin n) (Finset.mem_univ _) fun m _ hm ↦
      hf m fun e ↦ hm (Fin.ext e)
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun m _ ↦ hf m fun e ↦ h (e ▸ m.isLt)

/-- Right multiplication by `z` shifts the column index by `2`. -/
theorem mul_slotZ_apply (A : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (a b : Fin (nSlots N)) :
    (A * slotZ N R) a b = if h : b.1 + 2 < nSlots N then A a ⟨b.1 + 2, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  rw [sum_fin_single (b.1 + 2)]
  · by_cases h : b.1 + 2 < nSlots N
    · simp [slotZ, h]
    · simp [h]
  · intro m hm
    simp only [slotZ, Matrix.of_apply]
    rw [ite_eq_right (by omega), mul_zero]

/-- Left multiplication by `z` shifts the row index by `2`. -/
theorem slotZ_mul_apply (A : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) (a b : Fin (nSlots N)) :
    (slotZ N R * A) a b = if h : 2 ≤ a.1 then A ⟨a.1 - 2, by have := a.isLt; omega⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 2 ≤ a.1
  · rw [sum_fin_single (a.1 - 2)]
    · rw [dite_eq_left h]
      have : a.1 - 2 < nSlots N := by have := a.isLt; omega
      simp [slotZ, this]
      omega
    · intro m hm
      simp only [slotZ, Matrix.of_apply]
      rw [ite_eq_right (by omega), zero_mul]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [slotZ, Matrix.of_apply]
    rw [ite_eq_right (by omega), zero_mul]

/-- Commutation with `z` in entries. -/
theorem commute_slotZ_iff (A : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) :
    A * slotZ N R = slotZ N R * A ↔ ∀ a b : Fin (nSlots N),
      (if h : b.1 + 2 < nSlots N then A a ⟨b.1 + 2, h⟩ else 0) =
        if h : 2 ≤ a.1 then A ⟨a.1 - 2, by have := a.isLt; omega⟩ b else 0 := by
  constructor
  · intro h a b
    have := congrFun (congrFun h a) b
    rwa [mul_slotZ_apply, slotZ_mul_apply] at this
  · intro h
    ext a b
    rw [mul_slotZ_apply, slotZ_mul_apply]
    exact h a b

/-- `f = z E₂₁`. -/
theorem slotF_eq_slotFj : slotF N R = slotFj N R 1 := by
  ext a b
  simp only [slotF, slotFj, Matrix.of_apply]
  congr 1
  apply propext
  omega

/-- `e` commutes with `z`. -/
theorem slotE_mul_slotZ : slotE N R * slotZ N R = slotZ N R * slotE N R := by
  rw [commute_slotZ_iff]
  intro a b
  have := a.isLt
  have := b.isLt
  simp only [slotE, Matrix.of_apply]
  split_ifs <;> slot_close

/-- `z^j E₂₁` commutes with `z`. -/
theorem slotFj_mul_slotZ (j : ℕ) : slotFj N R j * slotZ N R = slotZ N R * slotFj N R j := by
  rw [commute_slotZ_iff]
  intro a b
  have := a.isLt
  have := b.isLt
  simp only [slotFj, Matrix.of_apply]
  split_ifs <;> slot_close

/-- `e² = 0` on the stream pair. -/
theorem slotE_mul_slotE : slotE N R * slotE N R = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans (by simp)
  simp only [slotE, Matrix.of_apply]
  split_ifs <;> slot_close

/-- `(z^j E₂₁)(z^k E₂₁) = 0`. -/
theorem slotFj_mul_slotFj (j k : ℕ) : slotFj N R j * slotFj N R k = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans (by simp)
  simp only [slotFj, Matrix.of_apply]
  split_ifs <;> slot_close

/-- `[e, f] = z diag(1,-1)`. -/
theorem slotE_slotF_bracket : slotE N R * slotF N R - slotF N R * slotE N R = slotH N R := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_single (b.1 + 1),
    sum_fin_single (b.1 + 1)]
  · by_cases h : b.1 + 1 < nSlots N
    · simp only [h, dite_eq_left, slotE, slotF, slotH, Matrix.of_apply]
      split_ifs <;> slot_close
    · simp only [h, dite_eq_right, not_false_eq_true, slotH, Matrix.of_apply]
      simp only [nSlots] at *
      split_ifs <;> first | (simp; done) | (exfalso; omega)
  · intro m hm
    simp only [slotE, Matrix.of_apply]
    rw [ite_eq_right (by omega), mul_zero]
  · intro m hm
    simp only [slotF, Matrix.of_apply]
    rw [ite_eq_right (by omega), mul_zero]

/-- `[[e,f], z^j E₂₁] = -2 z^{j+1} E₂₁` for `j ≥ 1`. -/
theorem slotH_slotFj_bracket {j : ℕ} (hj : 1 ≤ j) :
    slotH N R * slotFj N R j - slotFj N R j * slotH N R = (-2 : R) • slotFj N R (j + 1) := by
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_single (b.1 + 2 * j - 1),
    sum_fin_single (b.1 + 2)]
  · by_cases h1 : b.1 + 2 * j - 1 < nSlots N <;> by_cases h2 : b.1 + 2 < nSlots N <;>
      simp only [h1, h2, dite_eq_left, dite_eq_right, not_false_eq_true, slotH, slotFj,
        Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul] <;>
      split_ifs <;> slot_close
  · intro m hm
    simp only [slotH, slotFj, Matrix.of_apply]
    split_ifs <;> slot_close
  · intro m hm
    simp only [slotH, slotFj, Matrix.of_apply]
    split_ifs <;> slot_close

/-- `f` commutes with `z`. -/
theorem slotF_mul_slotZ : slotF N R * slotZ N R = slotZ N R * slotF N R := by
  rw [slotF_eq_slotFj]
  exact slotFj_mul_slotZ 1

/-- The operator of a letter commutes with `z`. -/
theorem slotOf_mul_slotZ (c : Letter) : slotOf N R c * slotZ N R = slotZ N R * slotOf N R c := by
  cases c
  · exact slotE_mul_slotZ
  · exact slotF_mul_slotZ

/-- The operator of a letter squares to zero, so the shear is `exp`.

**No consumer here:** the paper's step `e² = f² = 0` of the shear argument, recorded for the
statement and not used by a later declaration. -/
theorem slotOf_mul_slotOf (c : Letter) : slotOf N R c * slotOf N R c = 0 := by
  cases c
  · exact slotE_mul_slotE
  · rw [show slotOf N R Letter.E = slotFj N R 1 from slotF_eq_slotFj]
    exact slotFj_mul_slotFj 1 1

/-- Entries of `slotOf` are natural-number casts, so it is natural in `R`. -/
theorem slotOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (c : Letter) :
    (slotOf N R c).map φ = slotOf N R' c := by
  cases c
  · ext a b
    simp only [slotOf, slotE, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  · ext a b
    simp only [slotOf, slotF, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp

/-! ### Matrices commuting with `z` are Toeplitz in the even columns -/

/-- Induction behind `entry_even_col_of_commute`. -/
theorem entry_even_col_aux (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hM : M * slotZ N R = slotZ N R * M) (i : ℕ) (hi : i ≤ N) (s : Fin (nSlots N)) :
      M s ⟨2 * i, by simp only [nSlots]; omega⟩ =
        if h : 2 * i ≤ s.1 then
          M ⟨s.1 - 2 * i, by have := s.isLt; omega⟩ ⟨0, by simp only [nSlots]; omega⟩ else 0 := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    have key := (commute_slotZ_iff M).1 hM s ⟨2 * i, by simp only [nSlots]; omega⟩
    have h2 : 2 * i + 2 < nSlots N := by simp only [nSlots]; omega
    simp only [dite_eq_left h2] at key
    have e : M s ⟨2 * (i + 1), by simp only [nSlots]; omega⟩ = M s ⟨2 * i + 2, h2⟩ := rfl
    rw [e, key]
    by_cases hs : 2 ≤ s.1
    · rw [dite_eq_left hs, ih (by omega)]
      by_cases h3 : 2 * i ≤ s.1 - 2
      · rw [dite_eq_left h3, dite_eq_left (by omega)]
        have : s.1 - 2 - 2 * i = s.1 - 2 * (i + 1) := by omega
        simp only [this]
      · rw [dite_eq_right h3, dite_eq_right (by omega)]
    · rw [dite_eq_right hs, dite_eq_right (by omega)]

/-- A matrix commuting with multiplication by `z` has even column `2i` equal to the `2i`-shift
of column `0`: this is `g z^i (0,1) = z^i g (0,1)`. -/
theorem entry_even_col_of_commute (M : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hM : M * slotZ N R = slotZ N R * M) (s : Fin (nSlots N)) (i : Fin (N + 1)) :
    M s ⟨2 * i, by have := i.isLt; simp only [nSlots]; omega⟩ =
      if h : 2 * i.1 ≤ s.1 then
        M ⟨s.1 - 2 * i, by have := s.isLt; omega⟩ ⟨0, by simp only [nSlots]; omega⟩ else 0 :=
  entry_even_col_aux M hM i.1 (by have := i.isLt; omega) s

/-! ### Products of shears -/

/-- The shear `1 + a·A_c` of a letter `c`. -/
def shear (c : Letter) (a : R) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  1 + a • slotOf N R c

/-- The product of shears along a chronological list of `(letter, parameter)`: the first
entry acts first. -/
def shearProd : List (Letter × R) → Matrix (Fin (nSlots N)) (Fin (nSlots N)) R
  | [] => 1
  | x :: l => shearProd l * shear x.1 x.2

/-- The last entry of the list acts last. -/
theorem shearProd_append_singleton (l : List (Letter × R)) (x : Letter × R) :
    shearProd (l ++ [x]) = shear x.1 x.2 * shearProd (N := N) l := by
  induction l with
  | nil => simp [shearProd]
  | cons y l ih => simp only [List.cons_append, shearProd, ih, Matrix.mul_assoc]

/-- Naturality of a shear along a ring homomorphism. -/
theorem shear_map {R' : Type*} [CommRing R'] (φ : R →+* R') (c : Letter) (a : R) :
    (shear (N := N) c a).map φ = shear c (φ a) := by
  ext s t
  have h := congrFun (congrFun (slotOf_map (N := N) φ c) s) t
  simp only [Matrix.map_apply] at h
  simp only [shear, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_add, map_mul, h]
  split_ifs <;> simp

/-- Naturality of a shear product. -/
theorem shearProd_map {R' : Type*} [CommRing R'] (φ : R →+* R') (l : List (Letter × R)) :
    (shearProd (N := N) l).map φ = shearProd (N := N) (l.map fun x ↦ (x.1, φ x.2)) := by
  induction l with
  | nil => simp [shearProd]
  | cons x l ih =>
    simp only [shearProd, List.map_cons, Matrix.map_mul, ih, shear_map]

/-- A shear commutes with `z`. -/
theorem shear_mul_slotZ (c : Letter) (a : R) :
    shear (N := N) c a * slotZ N R = slotZ N R * shear c a := by
  simp only [shear, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, slotOf_mul_slotZ]

/-- A product of shears commutes with `z`. -/
theorem shearProd_mul_slotZ (l : List (Letter × R)) :
    shearProd (N := N) l * slotZ N R = slotZ N R * shearProd l := by
  induction l with
  | nil => simp [shearProd]
  | cons x l ih =>
    rw [shearProd, Matrix.mul_assoc, shear_mul_slotZ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- The sum of the `O`-parameters of a list. -/
def sigmaO (l : List (Letter × R)) : R := ((l.filter fun x ↦ x.1 = Letter.O).map Prod.snd).sum

/-- Recursion for `sigmaO`. -/
theorem sigmaO_cons (x : Letter × R) (l : List (Letter × R)) :
    sigmaO (x :: l) = (if x.1 = Letter.O then x.2 else 0) + sigmaO l := by
  unfold sigmaO
  by_cases h : x.1 = Letter.O <;> simp [h]

/-- Row `0` of a shear is `e₀ᵀ`. -/
theorem shear_row_zero (c : Letter) (a : R) (b : Fin (nSlots N)) :
    shear (N := N) c a ⟨0, by simp only [nSlots]; omega⟩ b = if b.1 = 0 then 1 else 0 := by
  cases c <;>
  · simp only [shear, slotOf, slotE, slotF, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> slot_close

/-- Row `1` of a shear. -/
theorem shear_row_one (c : Letter) (a : R) (b : Fin (nSlots N)) :
    shear (N := N) c a ⟨1, by simp only [nSlots]; omega⟩ b =
      (if b.1 = 1 then 1 else 0) + (if c = Letter.O ∧ b.1 = 0 then a else 0) := by
  cases c <;>
  · simp only [shear, slotOf, slotE, slotF, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Fin.ext_iff]
    split_ifs <;> slot_close

/-- Rows `0` and `1` of a product of shears. -/
theorem shearProd_rows (l : List (Letter × R)) (b : Fin (nSlots N)) :
    shearProd (N := N) l ⟨0, by simp only [nSlots]; omega⟩ b = (if b.1 = 0 then 1 else 0) ∧
      shearProd (N := N) l ⟨1, by simp only [nSlots]; omega⟩ b =
        (if b.1 = 1 then 1 else 0) + (if b.1 = 0 then sigmaO l else 0) := by
  induction l generalizing b with
  | nil =>
    simp only [shearProd, Matrix.one_apply, Fin.ext_iff, sigmaO, List.filter_nil, List.map_nil,
      List.sum_nil]
    constructor <;> split_ifs <;> slot_close
  | cons x l ih =>
    simp only [shearProd, Matrix.mul_apply]
    constructor
    · rw [sum_fin_single 0]
      · rw [dite_eq_left (by simp only [nSlots]; omega), (ih _).1, shear_row_zero]
        simp
      · intro m hm
        rw [(ih m).1, ite_eq_right hm, zero_mul]
    · have hsplit : ∀ m : Fin (nSlots N),
          shearProd (N := N) l ⟨1, by simp only [nSlots]; omega⟩ m * shear x.1 x.2 m b =
            (if m.1 = 1 then shear x.1 x.2 m b else 0) +
              (if m.1 = 0 then sigmaO l * shear x.1 x.2 m b else 0) := by
        intro m
        rw [(ih m).2]
        split_ifs <;> slot_close
      rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib,
        sum_fin_single 1 (fun m ↦ if m.1 = 1 then shear x.1 x.2 m b else 0),
        sum_fin_single 0 (fun m ↦ if m.1 = 0 then sigmaO l * shear x.1 x.2 m b else 0)]
      · rw [dite_eq_left (by simp only [nSlots]; omega),
          dite_eq_left (by simp only [nSlots]; omega)]
        simp only [ite_true]
        rw [show (⟨1, by simp only [nSlots]; omega⟩ : Fin (nSlots N)) =
            ⟨1, by simp only [nSlots]; omega⟩ from rfl, shear_row_one, shear_row_zero,
          sigmaO_cons]
        split_ifs <;> slot_close
      · intro m hm
        rw [ite_eq_right hm]
      · intro m hm
        rw [ite_eq_right hm]

/-- The first column of a product of shears followed by the extra `e`-shear `1 + e`: the
entry at slot `0` is `1` and the entry at slot `1` is `1 + Σ` of the `O`-parameters. -/
theorem shearProd_mul_col_zero (l : List (Letter × R)) :
    (shearProd (N := N) l * (1 + slotE N R)) ⟨0, by simp only [nSlots]; omega⟩
        ⟨0, by simp only [nSlots]; omega⟩ = 1 ∧
      (shearProd (N := N) l * (1 + slotE N R)) ⟨1, by simp only [nSlots]; omega⟩
        ⟨0, by simp only [nSlots]; omega⟩ =
        1 + ((l.filter fun x ↦ x.1 = Letter.O).map Prod.snd).sum := by
  have h1 : (1 + slotE N R : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R) =
      shear Letter.O 1 := by simp [shear, slotOf]
  have h2 : shearProd (N := N) l * shear Letter.O 1 = shearProd ((Letter.O, (1 : R)) :: l) := rfl
  rw [h1, h2]
  have := shearProd_rows (N := N) ((Letter.O, (1 : R)) :: l) ⟨0, by simp only [nSlots]; omega⟩
  rw [sigmaO_cons] at this
  refine ⟨by simpa using this.1, ?_⟩
  simpa [sigmaO] using this.2

/-! ### The matrix `g_h = (1 + Σ h_j z^j E₂₁)(1 + e)` -/

/-- `N_h = Σ_{j=1}^N h_j z^j E₂₁`. -/
def slotNh (h : ℕ → R) : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R :=
  ∑ j ∈ Finset.Icc 1 N, h j • slotFj N R j

/-- `N_h² = 0`. -/
theorem slotNh_mul_slotNh (h : ℕ → R) : slotNh (N := N) h * slotNh h = 0 := by
  unfold slotNh
  rw [Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, slotFj_mul_slotFj, smul_zero, smul_zero]

/-- `N_h` commutes with `z`. -/
theorem slotNh_mul_slotZ (h : ℕ → R) : slotNh (N := N) h * slotZ N R = slotZ N R * slotNh h := by
  unfold slotNh
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, slotFj_mul_slotZ]

/-- The column of `N_h` at slot `1`. -/
theorem slotNh_apply_one (h : ℕ → R) (s : Fin (nSlots N)) :
    slotNh (N := N) h s ⟨1, by simp only [nSlots]; omega⟩ =
      if s.1 % 2 = 0 ∧ 2 ≤ s.1 then h (s.1 / 2) else 0 := by
  have hs := s.isLt
  unfold slotNh
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, slotFj, Matrix.of_apply, smul_eq_mul]
  by_cases hc : s.1 % 2 = 0 ∧ 2 ≤ s.1
  · rw [ite_eq_left hc, Finset.sum_eq_single (s.1 / 2)]
    · split_ifs with hh
      · simp
      · exfalso
        simp only [nSlots] at hs
        exact hh ⟨by omega, trivial⟩
    · intro j _ hj
      split_ifs with hh
      · exfalso
        simp only [and_true] at hh
        omega
      · simp
    · intro hn
      exfalso
      apply hn
      simp only [Finset.mem_Icc, nSlots] at hs ⊢
      omega
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with hh
    · exfalso
      simp only [Finset.mem_Icc, and_true] at hj hh
      omega
    · simp

/-- The first column of `(1 + N_h)(1 + e)`: the pair `(u, v) = (1, 1 + Σ h_j z^j)`. -/
theorem gh_col_zero (h : ℕ → R) (s : Fin (nSlots N)) :
    ((1 + slotNh (N := N) h) * (1 + slotE N R)) s ⟨0, by simp only [nSlots]; omega⟩ =
      if s.1 = 0 ∨ s.1 = 1 then 1 else if s.1 % 2 = 0 then h (s.1 / 2) else 0 := by
  have hs := s.isLt
  have hN : ∀ j : Fin (nSlots N), slotNh (N := N) h j ⟨0, by simp only [nSlots]; omega⟩ = 0 := by
    intro j
    unfold slotNh
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [slotFj]
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    hN, Matrix.mul_apply, sum_fin_single 1]
  · rw [dite_eq_left (by simp only [nSlots]; omega), slotNh_apply_one]
    simp only [Matrix.one_apply, slotE, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> slot_close
  · intro m hm
    simp only [slotE, Matrix.of_apply]
    rw [ite_eq_right (by omega), mul_zero]

end SkewParityWord
