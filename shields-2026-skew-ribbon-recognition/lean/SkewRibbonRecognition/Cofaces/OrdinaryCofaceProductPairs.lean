/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryMarkProduct
import SkewRibbonRecognition.Cofaces.MarkedCofaceProducts
import SkewRibbonRecognition.Cofaces.OrdinaryGRelationMarked

/-!
# The paired ordinary coface products

Formalizes the full paired products of `ph:coface-data`, including the cancellation of
the two actual marked blocks.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- The mark has exactly this low proper corner. The profile rank of that corner includes units. -/
structure OrdinaryMarkBlock {n : ℕ} (P : Profile n) (v : ℕ) (A : Lambda) where
  cut : ℕ
  cut_le : cut ≤ n
  sign : ℕ
  rows : ∀ i : Fin n, properRows P i ≤ v ↔ cut ≤ i.val
  cols : ∀ i : Fin n, properCols P i ≤ v ↔ cut ≤ i.val
  minor : A = MvPolynomial.C ((-1 : ℚ) ^ sign) * cellSchur (lowerCells P cut)

/-- The strictly private retained interval, with the positions of unit blocks unchanged. -/
def ordinaryPrivateCells {n : ℕ} (P : Profile n) (b c : ℕ) : Diagram :=
  (Finset.univ.filter fun i : Fin n => b ≤ i.val ∧ i.val < c).biUnion fun i =>
    (Finset.Ico (properCols P i + ((i.val : ℤ) - b)) (properRows P i + ((i.val : ℤ) - b))).image
      fun j => ((i.val : ℤ) - b, j)

private theorem strictAnti_natAdd {c d : ℕ} {f : Fin (c + d) → ℤ} (hf : StrictAnti f) :
    StrictAnti (fun i : Fin d => f (Fin.natAdd c i)) := by
  intro i j h
  apply hf
  have hh := Fin.lt_def.mp h
  exact Fin.lt_def.mpr (by simp; omega)

private theorem lowerCells_skew {n : ℕ} (P : Profile n) {b : ℕ} (hb : b ≤ n) :
    IsSkew (lowerCells P b) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = b + d := ⟨n - b, by omega⟩
  rw [lowerCells_eq]
  cases d with
  | zero =>
    have e : betaCellsG (fun i : Fin 0 => properRows P (Fin.natAdd b i))
        (fun i : Fin 0 => properCols P (Fin.natAdd b i)) = ∅ := by simp [betaCellsG]
    rw [e]
    intro x hx
    simp at hx
  | succ d =>
    exact isSkew_betaCells (strictAnti_natAdd (properRows_strictAnti P))
      (strictAnti_natAdd (properCols_strictAnti P)) fun i => (properCols_pos P _).le

private theorem ordinaryPrivateCells_eq {b d m : ℕ} (P : Profile (b + (d + m))) :
    ordinaryPrivateCells P b (b + d) =
      betaCellsG (fun i : Fin d => properRows P (Fin.natAdd b (Fin.castAdd m i)))
        (fun i : Fin d => properCols P (Fin.natAdd b (Fin.castAdd m i))) := by
  ext ⟨x, y⟩
  simp only [ordinaryPrivateCells, betaCellsG, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨i, ⟨hbi, hid⟩, y, ⟨hy₁, hy₂⟩, rfl, rfl⟩
    let j : Fin d := ⟨i.val - b, by omega⟩
    have hj : Fin.natAdd b (Fin.castAdd m j) = i := Fin.ext (by simp [j]; omega)
    have hj' : (j.val : ℤ) = i.val - b := Nat.cast_sub hbi
    refine ⟨j, y, ⟨?_, ?_⟩, hj', rfl⟩
    · change properCols P (Fin.natAdd b (Fin.castAdd m j)) + (j.val : ℤ) ≤ y
      rwa [hj, hj']
    · change y < properRows P (Fin.natAdd b (Fin.castAdd m j)) + (j.val : ℤ)
      rwa [hj, hj']
  · rintro ⟨i, y, ⟨hy₁, hy₂⟩, rfl, rfl⟩
    have hbi : b ≤ (Fin.natAdd b (Fin.castAdd m i)).val := by simp
    have hid : (Fin.natAdd b (Fin.castAdd m i)).val < b + d := by simp
    have e : ((Fin.natAdd b (Fin.castAdd m i)).val : ℤ) - b = i.val := by simp
    refine ⟨Fin.natAdd b (Fin.castAdd m i), ⟨hbi, hid⟩, y, ⟨?_, ?_⟩, e, rfl⟩
    · rw [e]; exact hy₁
    · rw [e]; exact hy₂

private theorem ordinary_factor_at_mark {n v : ℕ} {P : Profile n} {A : Lambda}
    (M : OrdinaryMarkBlock P v A) {b : ℕ} (hb : b ≤ M.cut) :
    cellSchur (lowerCells P b) = cellSchur (ordinaryPrivateCells P b M.cut) *
      cellSchur (lowerCells P M.cut) := by
  obtain ⟨c, hc, hcn, hrs, hcs, hminor⟩ := M
  have hbc : b ≤ c := hb
  have hcut : IsCut (properRows P) (properCols P) c := by
    intro i j hj hi
    have hx := (hrs i).mpr hi
    have hy := (hcs j).not.mpr (by omega)
    omega
  obtain ⟨d, rfl⟩ : ∃ d, c = b + d := ⟨c - b, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = b + (d + m) := ⟨n - b - d, by omega⟩
  rw [ordinaryPrivateCells_eq]
  exact ordinary_retained_den_factor P hcut

private theorem negOne_pow_sign (k : ℕ) : ((-1 : ℚ) ^ k) = 1 ∨ ((-1 : ℚ) ^ k) = -1 := by
  induction k with
  | zero => exact Or.inl (pow_zero _)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> simp [h]

private theorem ordinary_paired_products {n n' v : ℕ} {P : Profile n} {P' : Profile n'}
    {m₁ m₂ : Lambda} (M : OrdinaryMarkBlock P v m₁) (M' : OrdinaryMarkBlock P' v m₂)
    {b b' e : ℕ} (hb : b ≤ M.cut) (hb' : b' ≤ M'.cut) {q : ℚ}
    (h : cellSchur (lowerCells P b) * m₂ =
      MvPolynomial.C ((-1 : ℚ) ^ e * q) * (m₁ * cellSchur (lowerCells P' b'))) :
    (q = 1 ∨ q = -1) ∧
      cellSchur (ordinaryPrivateCells P b M.cut) = cellSchur (ordinaryPrivateCells P' b' M'.cut) := by
  rw [M.minor, M'.minor] at h
  have h₁ : MvPolynomial.C ((-1 : ℚ) ^ M'.sign) * MvPolynomial.C ((-1 : ℚ) ^ M'.sign) = (1 : Lambda) := by
    rw [← map_mul, ← mul_pow]
    simp
  let e' := e + M.sign + M'.sign
  have heq : cellSchur (lowerCells P b) * cellSchur (lowerCells P' M'.cut) =
      MvPolynomial.C ((-1 : ℚ) ^ e' * q) *
        (cellSchur (lowerCells P M.cut) * cellSchur (lowerCells P' b')) := by
    have hm := congrArg (fun z => MvPolynomial.C ((-1 : ℚ) ^ M'.sign) * z) h
    have hq : (MvPolynomial.C ((-1 : ℚ) ^ e' * q) : Lambda) =
        MvPolynomial.C ((-1 : ℚ) ^ M'.sign) * MvPolynomial.C ((-1 : ℚ) ^ e * q) *
          MvPolynomial.C ((-1 : ℚ) ^ M.sign) := by
      rw [← map_mul, ← map_mul]
      congr 1
      simp only [e', pow_add]
      ring
    rw [hq]
    calc
      _ = MvPolynomial.C ((-1 : ℚ) ^ M'.sign) *
          (cellSchur (lowerCells P b) * (MvPolynomial.C ((-1 : ℚ) ^ M'.sign) *
            cellSchur (lowerCells P' M'.cut))) := by
              rw [← one_mul (cellSchur (lowerCells P b) * cellSchur (lowerCells P' M'.cut)), ← h₁]
              ring
      _ = _ := hm.trans (by ring)
  obtain ⟨hprod, hsign⟩ := ordinary_cancel_marked_products
    (lowerCells_skew P (hb.trans M.cut_le)) (lowerCells_skew P' (hb'.trans M'.cut_le))
    (lowerCells_skew P M.cut_le) (lowerCells_skew P' M'.cut_le)
    (ordinary_factor_at_mark M hb) (ordinary_factor_at_mark M' hb') heq
  refine ⟨?_, hprod⟩
  rcases negOne_pow_sign e' with hs | hs
  · left; simpa only [hs, one_mul] using hsign
  · right; rw [hs] at hsign; linarith

/-- The actual `G` children have equal connected Schur functions, and both complete proper
products cancel their own marked blocks. The row count records retained units. -/
theorem ordinary_G_products {n n' v : ℕ} {P : Profile n} {P' : Profile n'}
    {m₁ m₂ : Lambda} (M : OrdinaryMarkBlock P v m₁) (M' : OrdinaryMarkBlock P' v m₂)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h₁ : m₁ ∈ lowLetters v) (h₂ : m₂ ∈ lowLetters v)
    (j : Fin n) (j' : Fin n') (hj : (v : ℤ) < properCols P j) (hj' : (v : ℤ) < properCols P' j')
    {q : ℚ} (h : cofaceG P' j' = (q : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
        cofaceG P j) :
    ∃ b b', b ≤ j.val ∧ b' ≤ j'.val ∧ IsCut (properRows P) (properCols P) b ∧
      IsCut (properRows P') (properCols P') b' ∧ n - b = n' - b' ∧
      (q = 1 ∨ q = -1) ∧
      cellSchur (ordinaryPrivateCells P b M.cut) = cellSchur (ordinaryPrivateCells P' b' M'.cut) ∧
      ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m'),
        IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧
        S.cells.card < P.cells.card ∧ S'.cells.card < P'.cells.card ∧ cellSchur S.cells = cellSchur S'.cells := by
  obtain ⟨b, b', hb, hb', hc, hc', hr, m, m', S, S', hS, hS', hA, hA', hSch, hprod⟩ :=
    cofaceG_marked_products P P' j j' hj hj' hm₁ hm₂ h₁ h₂ h
  have hv := (M.cols j).not.mp (not_le.mpr hj)
  have hv' := (M'.cols j').not.mp (not_le.mpr hj')
  obtain ⟨hs, hprod'⟩ := ordinary_paired_products M M' (by omega) (by omega) hprod
  exact ⟨b, b', hb, hb', hc, hc', hr, hs, hprod', m, m', S, S', hS, hS', hA, hA', hSch⟩

/-- The corresponding `P` products use the complete insertion cut, also in a gap. -/
theorem ordinary_P_products {n n' v : ℕ} {P : Profile n} {P' : Profile n'}
    {m₁ m₂ : Lambda} (M : OrdinaryMarkBlock P v m₁) (M' : OrdinaryMarkBlock P' v m₂)
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h₁ : m₁ ∈ lowLetters v) (h₂ : m₂ ∈ lowLetters v)
    {a a' : ℤ} (ha : (v : ℤ) < a) (ha' : (v : ℤ) < a')
    (hn : ∀ i, P.xi i ≠ a) (hn' : ∀ i, P'.xi i ≠ a') (hN : a < P.xi 0) (hN' : a' < P'.xi 0)
    {q : ℚ} (h : cofaceP P' a' = (q : FractionRing Lambda) *
      (algebraMap Lambda (FractionRing Lambda) m₁ / algebraMap Lambda (FractionRing Lambda) m₂) *
        cofaceP P a) :
    ∃ b b', IsCut (properRows P) (properCols P) b ∧ IsCut (properRows P') (properCols P') b' ∧
      (∀ j : Fin n, j.val < b → a < properCols P j) ∧
      (∀ j : Fin n', j.val < b' → a' < properCols P' j) ∧ n - b = n' - b' ∧
      (q = 1 ∨ q = -1) ∧
      cellSchur (ordinaryPrivateCells P b M.cut) = cellSchur (ordinaryPrivateCells P' b' M'.cut) ∧
      ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m'),
        IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧
        S.cells.card < P.cells.card ∧ S'.cells.card < P'.cells.card ∧ cellSchur S.cells = cellSchur S'.cells := by
  obtain ⟨b, b', hbn, hb'n, hc, hc', hj, hj', hr, m, m', S, S', hS, hS', hA, hA', hSch, hprod⟩ :=
    cofaceP_marked_products P P' ha ha' hn hn' hN hN' hm₁ hm₂ h₁ h₂ h
  have hb : b ≤ M.cut := by
    by_contra! he
    by_cases hk : M.cut < n
    · have e := (M.cols ⟨M.cut, hk⟩).mpr le_rfl
      have e' := hj ⟨M.cut, hk⟩ he
      omega
    · omega
  have hb' : b' ≤ M'.cut := by
    by_contra! he
    by_cases hk : M'.cut < n'
    · have e := (M'.cols ⟨M'.cut, hk⟩).mpr le_rfl
      have e' := hj' ⟨M'.cut, hk⟩ he
      omega
    · omega
  obtain ⟨hs, hprod'⟩ := ordinary_paired_products M M' hb hb' hprod
  exact ⟨b, b', hc, hc', hj, hj', hr, hs, hprod', m, m', S, S', hS, hS', hA, hA', hSch⟩

end SkewRibbonRecognition
