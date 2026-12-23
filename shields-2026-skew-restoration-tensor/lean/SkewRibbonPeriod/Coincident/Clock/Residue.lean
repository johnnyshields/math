-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Residue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Residue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Residue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.TopUnit
import SkewRibbonPeriod.Coincident.Entry.ResidueContact

/-!
# The clock trace of the marked block as graph sums over `HF`

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Taking the whole coefficient `φ^{-r} y_u^r`
consequently gives, respectively, `∑ J_u^{rg-u}(B_i, B_{i+B}) = 0`, ...".

At the physical specialization the clock trace of the bordered band matrix is an instance of
`stair_clock_shifted` and `stair_hall_shifted` over `HF` at the class prime `eps`: the three
graph sums of the residue currents of the band blocks, on the generator `ν⁻¹ · hSeries hr`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts HahnSeries Polynomial Matrix SkewGluing PoleOrder

variable {κ u g L τ : ℕ} {hr : ℤ → ℝ} {Jv Kv : ℕ → Fin (κ + 1) → ℕ} {φ : Lambda}

/-- The generator of the residue contact data: `ν⁻¹ · hSeries hr`. -/
noncomputable def hsc (hr : ℤ → ℝ) : ℤ → HF := fun d => nu⁻¹ * hSeries hr d

/-- The left residue coframe of band `a`. -/
noncomputable def bandL (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : ℤ → HF :=
  resL (F := HF) (eps hr u Jv Kv) (hgen hr u) (JvZ Jv a) (KvZ Kv a) 0 (Fin.last κ)

/-- The right residue coframe of band `a`. -/
noncomputable def bandR (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : ℤ → HF :=
  resR (F := HF) (eps hr u Jv Kv) (hgen hr u) (JvZ Jv a) (KvZ Kv a) 0 (Fin.last κ)

/-- The rows of band `a`. -/
def bandRows (Jv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : Finset ℤ := allRows (Jv a)

/-- The columns of band `a`. -/
def bandCols (Kv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) : Finset ℤ := allCols (Kv a)

theorem image_JvZ (Jv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) :
    univ.image (JvZ Jv a) = bandRows Jv a := rfl

theorem image_KvZ (Kv : ℕ → Fin (κ + 1) → ℕ) (a : ℕ) :
    univ.image (KvZ Kv a) = bandCols Kv a := rfl

/-- The shifted current of the edge `b → b + B`, on the residue coframes. -/
noncomputable def edgeCurrent (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) (B b : ℕ)
    (θ : HF) : HF :=
  balanced (hsc hr) (bandRows Jv (b + B)) (bandCols Kv b) u 0 (bandL hr u Jv Kv (b + B))
      (bandR hr u Jv Kv b) +
    θ * (pairing (hsc hr) (bandRows Jv (b + B)) (bandCols Kv b) (bandL hr u Jv Kv (b + B))
        (bandR hr u Jv Kv b) -
      pairing (hsc hr) (bandRows Jv b) (bandCols Kv b) (bandL hr u Jv Kv b) (bandR hr u Jv Kv b))

/-- The Hall current of the edge `b → b + B`. -/
noncomputable def edgeHall (hr : ℤ → ℝ) (u : ℕ) (Jv Kv : ℕ → Fin (κ + 1) → ℕ) (B b : ℕ) : HF :=
  pairing (hsc hr) (bandRows Jv (b + B)) (bandCols Kv b) (bandL hr u Jv Kv (b + B))
      (bandR hr u Jv Kv b) -
    pairing (hsc hr) (bandRows Jv b) (bandCols Kv b) (bandL hr u Jv Kv b) (bandR hr u Jv Kv b)

theorem hn_eq_hgen (S : BandSetup hr g u L τ κ Jv Kv φ) {J K : ℕ} (hJ : J ≤ u) (hK : K ≤ u)
    (hKJ : K ≤ J) :
    hn g u (loS hr u) xS (J - K) = hgen hr u ((J : ℤ) - K) := by
  have := topE_eq_hgen S.hneg S.hug S.hu hJ hK
  rw [← this]
  have hJg : J % g = J := Nat.mod_eq_of_lt (by have := S.hug; omega)
  have hKg : K % g = K := Nat.mod_eq_of_lt (by have := S.hug; omega)
  unfold topE
  rw [if_neg (by rw [hJg, hKg]; omega)]

theorem isRegAt_hn (S : BandSetup hr g u L τ κ Jv Kv φ) (m : ℕ) :
    IsRegAt (F := HF) (eps hr u Jv Kv) (hn g u (loS hr u) xS m) := by
  unfold hn
  split_ifs
  · exact isRegAt_one
  · unfold loS
    split_ifs
    · exact isRegAt_X S
    · exact isRegAt_algebraMap _
  · unfold xS
    split_ifs
    · exact isRegAt_one
    · exact isRegAt_zero
  · exact isRegAt_zero

theorem isRegAt_ratSmul (S : BandSetup hr g u L τ κ Jv Kv φ) (q : ℚ) {x : RF}
    (hx : IsRegAt (F := HF) (eps hr u Jv Kv) x) :
    IsRegAt (F := HF) (eps hr u Jv Kv) (q • x) := by
  rw [Algebra.smul_def]
  have : algebraMap ℚ RF q = algebraMap HF RF (algebraMap ℚ HF q) := by simp
  rw [this]
  exact (isRegAt_algebraMap _).mul hx


section Edges

variable (S : BandSetup hr g u L τ κ Jv Kv φ)
include S

theorem shiftE_zero_low {B a b : ℕ} (hab : a < b + B) {J K : ℕ} (hJ : J ≤ u) (lam : Option ℚ) :
    shiftE B g u (loS hr u) xS lam (a * g + J) (b * g + K) = 0 := by
  unfold shiftE
  rw [if_pos (Or.inr _)]
  have hg := S.hug
  have h1 : (a + 1) * g ≤ (b + B) * g := Nat.mul_le_mul_right g hab
  rw [Nat.add_mul, Nat.add_mul, one_mul] at h1
  generalize a * g = X at *
  generalize b * g = Y at *
  generalize B * g = Z at *
  omega

theorem shiftE_edge {B a b : ℕ} (hab : a = b + B) {J K : ℕ} (hJ : J ≤ u) (hK : K ≤ u)
    (lam : Option ℚ) :
    shiftE B g u (loS hr u) xS lam (a * g + J) (b * g + K) =
      (match lam with
        | some l => (((J : ℤ) - K : ℤ) : RF) - algebraMap ℚ RF l
        | none => 1) * hgen hr u ((J : ℤ) - K) := by
  have hg := S.hug
  have hJg : (a * g + J) % g = J := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
  have hKg : (b * g + K) % g = K := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : J < K
  · unfold shiftE
    rw [if_pos (Or.inl (by rw [hJg, hKg]; exact hlt)), hgen_neg S.hneg (by omega), mul_zero]
  have hKJ : K ≤ J := by omega
  have hsub : a * g + J - (b * g + K) - B * g = J - K := by
    subst hab
    rw [Nat.add_mul]
    generalize b * g = X
    generalize B * g = Y
    omega
  have hle : b * g + K + B * g ≤ a * g + J := by
    subst hab
    rw [Nat.add_mul]
    generalize b * g = X
    generalize B * g = Y
    omega
  unfold shiftE
  rw [if_neg (by rw [hJg, hKg]; omega), hsub, hn_eq_hgen S hJ hK hKJ]
  rcases lam with _ | l
  · simp
  · simp only
    rw [Algebra.smul_def]
    congr 1
    have : algebraMap ℚ RF ((a * g + J : ℕ) - (b * g + K : ℕ) - ((B * g : ℕ) : ℚ) - l) = _ := rfl
    have e : (((a * g + J : ℕ) : ℚ) - ((b * g + K : ℕ) : ℚ) - ((B * g : ℕ) : ℚ) - l) =
        ((J : ℚ) - K - l) := by
      subst hab
      push_cast
      ring
    rw [e]
    push_cast
    simp


theorem hJ_inj (a : ℕ) : Function.Injective (JvZ Jv a) := fun x y h =>
  (S.ok a).J_anti.injective (by simp only [JvZ] at h; exact_mod_cast h)

theorem hK_inj (a : ℕ) : Function.Injective (KvZ Kv a) := fun x y h =>
  (S.ok a).K_anti.injective (by simp only [KvZ] at h; exact_mod_cast h)

theorem hJ_le (a : ℕ) (j : Fin (κ + 1)) : JvZ Jv a j ≤ (u : ℤ) := by
  have := (S.ok a).J_le j
  simp only [JvZ]; exact_mod_cast this

omit S in
theorem hK_nn (a : ℕ) (k : Fin (κ + 1)) : 0 ≤ KvZ Kv a k := by simp [KvZ]

theorem hJ_zero (a : ℕ) : JvZ Jv a 0 = (u : ℤ) := by simp [JvZ, (S.ok a).J_zero]

theorem hK_last (a : ℕ) : KvZ Kv a (Fin.last κ) = 0 := by simp [KvZ, (S.ok a).K_last]

theorem hdet_phys : ∀ a ≤ L, (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det = eps hr u Jv Kv :=
  fun a _ => blockMat_det_eps S a

/-- The end entry of the inverse of the staircase at the physical specialization is nonzero. -/
theorem stair_hden :
    (stairEndRow L (capRowV hr u τ L Kv) *
      (stairMat L (fun a => blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a))
        (fun a b => rankOne 0 (Fin.last κ) (adjX (algebraMap HF RF 1) (a - b))))⁻¹ *
        stairEndCol L (capColV hr u τ Jv)) () () ≠ 0 := by
  have hε := eps_trans S
  have hMu : ∀ a ≤ L, IsUnit (blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a)).det :=
    fun a ha => blockMat_det_ne hε (hdet_phys S a ha)
  have hI := simpleRankOne_bands (F := HF) (K := RF) (ε := eps hr u Jv Kv)
    (h := hgen hr u) (Jv := fun a => JvZ Jv a) (Kv := fun a => KvZ Kv a)
    (j0 := 0) (k0 := Fin.last κ) (L := L) (ρ := portCof hr u Jv Kv) hε (hdet_phys S)
    (fun a _ i j => isRegAt_blockMat S a i j) (fun a _ => port_res_eps S a) (portC_ne S)
  exact hden_ne (F := HF) (K := RF) (ε := eps hr u Jv Kv) hε S.hL hMu
    (fun a _ ha => hI a ha.le) (portC_ne S) one_ne_zero (capR_res_ne S) (capL_res_ne S)


theorem hh'_phys (d : ℤ) (hd : d ≠ (u : ℤ)) :
    hsc hr d = resAt (F := HF) (eps hr u Jv Kv) (hgen hr u d) := by
  have hε := eps_trans S
  rw [hgen_apply_ne hd, resAt_algebraMap hε]
  rfl

/-- The sum of the shifted currents over the edges is the clock trace of the marked block.  The
two clock traces, with `lam = some l`, and the Hall trace, `lam = none`. -/
theorem edge_sum_of_trace {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (hRL : R + B = L)
    (lam : Option ℚ)
    (htr : ∑ p, ∑ q, shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv p)
        (colBetaV g τ Kv L q) * (chartMatV g u L τ Jv Kv (loS hr u) xS)⁻¹ q p = 0) :
    match lam with
    | some l => ∑ b ∈ range (R + 1), edgeCurrent hr u Jv Kv B b ((l : HF) - ((u : ℤ) : HF)) = 0
    | none => ∑ b ∈ range (R + 1), edgeHall hr u Jv Kv B b = 0 := by
  have hε := eps_trans S
  -- the marked matrices
  set E : Matrix (Fin (L + 1) × Fin (κ + 1)) (Fin (L + 1) × Fin (κ + 1)) RF :=
    Matrix.of fun p q => shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv (Sum.inl p))
      (colBetaV g τ Kv L (Sum.inl q)) with hE
  set ec : Matrix (Fin (L + 1) × Fin (κ + 1)) Unit RF :=
    Matrix.of fun p _ => shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv (Sum.inl p))
      (colBetaV g τ Kv L (Sum.inr ())) with hec
  set er : Matrix Unit (Fin (L + 1) × Fin (κ + 1)) RF :=
    Matrix.of fun _ q => shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv (Sum.inr ()))
      (colBetaV g τ Kv L (Sum.inl q)) with her
  set e00 : RF := shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv (Sum.inr ()))
      (colBetaV g τ Kv L (Sum.inr ())) with he00
  have hfb : fromBlocks E ec er (Matrix.of fun _ _ => e00) =
      Matrix.of fun p q => shiftE B g u (loS hr u) xS lam (rowBetaV g L τ Jv p)
        (colBetaV g τ Kv L q) := by
    ext p q
    rcases p with p | p <;> rcases q with q | q <;> rfl
  have htr' : ∑ p, ∑ q, fromBlocks E ec er (Matrix.of fun _ _ => e00) p q *
      (stairBorder L (fun a => blockMat (hgen hr u) (JvZ Jv a) (KvZ Kv a))
        (adjX (algebraMap HF RF 1)) 0 (Fin.last κ) (capColV hr u τ Jv)
        (capRowV hr u τ L Kv))⁻¹ q p = 0 := by
    rw [hfb, ← chartMatV_physical S]
    simpa using htr
  have hEz : ∀ p q, (p.1 : ℕ) < q.1 + B → E p q = 0 := fun p q h => by
    simp only [hE, Matrix.of_apply, rowBetaV, colBetaV]
    exact shiftE_zero_low S h (by have := (S.ok p.1).J_le p.2; exact this) lam
  have hEr : ∀ p q, IsRegAt (F := HF) (eps hr u Jv Kv) (E p q) := fun p q => by
    simp only [hE, Matrix.of_apply]
    unfold shiftE
    split_ifs
    · exact isRegAt_zero
    · rcases lam with _ | l
      · simpa using isRegAt_hn S _
      · exact isRegAt_ratSmul S _ (isRegAt_hn S _)
  have hecz : ∀ p, (p.1 : ℕ) < B → ec p () = 0 := fun p h => by
    simp only [hec, Matrix.of_apply, rowBetaV, colBetaV]
    unfold shiftE
    rw [if_pos (Or.inr _)]
    have hg := S.hug
    have h1 : ((p.1 : ℕ) + 1) * g ≤ B * g := Nat.mul_le_mul_right g h
    have := (S.ok p.1).J_le p.2
    have := S.tau_pos
    rw [Nat.add_mul, one_mul] at h1
    generalize (p.1 : ℕ) * g = X at *
    generalize B * g = Z at *
    omega
  have herz : ∀ q, R < (q.1 : ℕ) → er () q = 0 := fun q h => by
    simp only [her, Matrix.of_apply, rowBetaV, colBetaV]
    unfold shiftE
    rw [if_pos (Or.inr _)]
    have hg := S.hug
    have h1 : (R + 1 + B) * g ≤ (q.1 + B) * g := Nat.mul_le_mul_right g (by omega)
    have := S.tau_lt
    have e : R + 1 + B = L + 1 := by omega
    rw [e, Nat.add_mul, Nat.add_mul, one_mul] at h1
    generalize (q.1 : ℕ) * g = X at *
    generalize B * g = Z at *
    generalize L * g = W at *
    omega
  have hecr : ∀ p, IsRegAt (F := HF) (eps hr u Jv Kv) (ec p ()) := fun p => by
    simp only [hec, Matrix.of_apply]
    unfold shiftE
    split_ifs
    · exact isRegAt_zero
    · rcases lam with _ | l
      · simpa using isRegAt_hn S _
      · exact isRegAt_ratSmul S _ (isRegAt_hn S _)
  have herr : ∀ q, IsRegAt (F := HF) (eps hr u Jv Kv) (er () q) := fun q => by
    simp only [her, Matrix.of_apply]
    unfold shiftE
    split_ifs
    · exact isRegAt_zero
    · rcases lam with _ | l
      · simpa using isRegAt_hn S _
      · exact isRegAt_ratSmul S _ (isRegAt_hn S _)
  have he00r : IsRegAt (F := HF) (eps hr u Jv Kv) e00 := by
    simp only [he00]
    unfold shiftE
    split_ifs
    · exact isRegAt_zero
    · rcases lam with _ | l
      · simpa using isRegAt_hn S _
      · exact isRegAt_ratSmul S _ (isRegAt_hn S _)
  have hcreg : ∀ q, IsRegAt (F := HF) (eps hr u Jv Kv) (capColV hr u τ Jv q) := fun q =>
    isRegAt_hgen S _
  have hrreg : ∀ p, IsRegAt (F := HF) (eps hr u Jv Kv) (capRowV hr u τ L Kv p) := fun p =>
    isRegAt_hgen S _
  have hKle : ∀ b j, Kv b j ≤ u := fun b j => by
    have := (S.ok b).K_lt j; have := (S.ok b).J_le j; omega
  have hJle : ∀ a i, Jv a i ≤ u := fun a i => (S.ok a).J_le i
  rcases lam with _ | l
  · -- Hall
    have := stair_hall_shifted (F := HF) (K := RF) (hε := hε) (n := Fin (κ + 1))
      (h := hgen hr u) (Jv := JvZ Jv) (Kv := KvZ Kv) (j0 := 0) (k0 := Fin.last κ) (L := L)
      (B := B) (R := R) (y := 1) (ρ := portCof hr u Jv Kv) (u := (u : ℤ)) hB hR hRL
      (hJ_inj S) (hK_inj S) (fun a j => hJ_le S a j) (fun a k => hK_nn a k) (hJ_zero S)
      (hK_last S) (fun d => isRegAt_hgen S d) (hdet_phys S)
      (fun a _ => port_res_eps S a) (portC_ne S) one_ne_zero E hEz hEr
      (fun a b i j hab => by
        simp only [hE, Matrix.of_apply, rowBetaV, colBetaV]
        rw [shiftE_edge S hab (hJle a i) (hKle b j)]
        simp [JvZ, KvZ])
      hcreg hrreg (capR_res_ne S) (capL_res_ne S) ec er e00 hecz herz hecr herr he00r
      (stair_hden S) htr' (h' := hsc hr) (fun d hd => hh'_phys S d hd)
    exact this
  · have := stair_clock_shifted (F := HF) (K := RF) (hε := hε) (n := Fin (κ + 1))
      (h := hgen hr u) (Jv := JvZ Jv) (Kv := KvZ Kv) (j0 := 0) (k0 := Fin.last κ) (L := L)
      (B := B) (R := R) (y := 1) (ρ := portCof hr u Jv Kv) (u := (u : ℤ)) hB hR hRL
      (hJ_inj S) (hK_inj S) (fun a j => hJ_le S a j) (fun a k => hK_nn a k) (hJ_zero S)
      (hK_last S) (fun d => isRegAt_hgen S d) (hdet_phys S)
      (fun a _ => port_res_eps S a) (portC_ne S) one_ne_zero (l : HF) E hEz hEr
      (fun a b i j hab => by
        simp only [hE, Matrix.of_apply, rowBetaV, colBetaV]
        rw [shiftE_edge S hab (hJle a i) (hKle b j)]
        simp [JvZ, KvZ])
      hcreg hrreg (capR_res_ne S) (capL_res_ne S) ec er e00 hecz herz hecr herr he00r
      (stair_hden S) htr' (h' := hsc hr) (fun d hd => hh'_phys S d hd)
    exact this

end Edges

end SkewRibbonPeriod
