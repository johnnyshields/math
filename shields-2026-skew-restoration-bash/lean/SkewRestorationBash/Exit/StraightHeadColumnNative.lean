/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadColumn
import SkewRestorationBash.Exit.StraightHeadColumnWords
import SkewRestorationBash.Exit.StraightHeadRowNative

/-!
# Straight-column marks: the source's head windows
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField CohRing)

theorem card_col_rows (w : ℕ) :
    (Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val)).card = w := by
  have h := Fin.card_filter_val_lt (n := w + 1) (m := 1)
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (w + 1))))
    (fun a : Fin (w + 1) => a.val < 1)
  have e : (Finset.univ.filter (fun a : Fin (w + 1) => ¬ a.val < 1)) =
      (Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [e] at this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h' : (Finset.univ.filter (fun a : Fin (w + 1) => a.val < 1)).card = 1 := by
    have := h
    simpa using this
  omega

theorem card_col_cols (w : ℕ) (hw : 1 ≤ w) :
    (Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)).card = w := by
  have h := Fin.card_filter_val_lt (n := w + 1) (m := w)
  have e : (Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)) =
      (Finset.univ.filter (fun a : Fin (w + 1) => a.val < w)) := by
    ext a; simp; omega
  rw [e]
  simpa using h

theorem setDetK_colFlags (w : ℕ) (hw : 1 ≤ w)
    (h1 : (Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val)).card = w)
    (h2 : (Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)).card = w) :
    setDetK (Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val))
      (Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)) w h1 h2 =
      physEval (colDet w) := by
  rw [setDetK_eq_physEval_polyBoard]
  congr 1
  unfold colDet
  have e1 : ∀ a : Fin w, (((Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val)).orderEmbOfFin h1 a :
      Fin (w + 1)) : ℕ) = a.val + 1 := by
    intro a
    have := Finset.orderEmbOfFin_unique h1 (f := fun a : Fin w => (⟨a.val + 1, by omega⟩ : Fin (w + 1)))
      (fun x => by simp) (fun x y hxy => by simpa using hxy)
    have := congrFun this a
    rw [← this]
  have e2 : ∀ a : Fin w, (((Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)).orderEmbOfFin h2 a :
      Fin (w + 1)) : ℕ) = a.val := by
    intro a
    have := Finset.orderEmbOfFin_unique h2 (f := fun a : Fin w => (⟨a.val, by omega⟩ : Fin (w + 1)))
      (fun x => by simp; omega) (fun x y hxy => by simpa using hxy)
    have := congrFun this a
    rw [← this]
  have : (fun a : Fin w => (((Finset.univ.filter (fun a : Fin (w + 1) => 1 ≤ a.val)).orderEmbOfFin h1 a :
      Fin (w + 1)) : ℕ)) = fun a => a.val + 1 := funext e1
  have this2 : (fun a : Fin w => (((Finset.univ.filter (fun a : Fin (w + 1) => a.val ≤ w - 1)).orderEmbOfFin h2 a :
      Fin (w + 1)) : ℕ)) = fun a => a.val := funext e2
  rw [this, this2]

theorem setDetK_univ (N : ℕ) (h : (Finset.univ : Finset (Fin N)).card = N) :
    setDetK (Finset.univ : Finset (Fin N)) Finset.univ N h h = 1 := by
  unfold setDetK
  have e : ∀ a : Fin N, ((Finset.univ : Finset (Fin N)).orderEmbOfFin h a : Fin N) = a := by
    intro a
    have := Finset.orderEmbOfFin_unique h (f := fun a : Fin N => a) (fun x => by simp)
      (fun x y hxy => hxy)
    exact (congrFun this a).symm
  have : (fun a : Fin N => ((Finset.univ : Finset (Fin N)).orderEmbOfFin h a : Fin N)) = fun a => a :=
    funext e
  rw [this]
  have hm : (physicalRawMatrix N).submatrix (fun a : Fin N => a) (fun a : Fin N => a) =
      physicalRawMatrix N := rfl
  rw [hm]
  unfold physicalRawMatrix
  rw [Shields.det_toeplitzLower]
  simp [physicalLetters]

open scoped Classical in
theorem col_source_window {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    (hne : η.W.Nonempty) (hb : η.case = .b) (hwpos : 1 ≤ η.width)
    (hWx : ∀ x : ℤ, 0 ≤ x → x ≤ (η.width : ℤ) → Xw η.W x = (if 1 ≤ x then 1 else 0))
    (hWy : ∀ x : ℤ, 0 ≤ x → x ≤ (η.width : ℤ) → Yw η.W x = (if x ≤ (η.width : ℤ) - 1 then 1 else 0))
    {C : Diagram} (hC : IsConnectedSkew C) {n M : ℕ} (hMC : M = span C)
    (hN : n + 1 = M * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M)
    (hbal : ∀ i, (j * η.period.toNat ≤
          (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1)) ↔
      (j * η.period.toNat ≤ (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1))) :
    ((coarseX C j = 1 ∧ coarseY C j = 1) →
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = physEval (colDet η.width) ∧
        properWindowRank (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = η.width) ∧
    ((coarseX C j = 0 ∧ coarseY C j = 0) →
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = 1 ∧
        properWindowRank (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = η.width + 1) := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hLN : η.IsLegalNonempty := ⟨hη, hne⟩
  have hwidZ : η.widthZ = η.width := rfl
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hpp : 0 < η.period.toNat := by omega
  have hapos : 0 < j * η.period.toNat := Nat.mul_pos (by omega) hpp
  have hbd : j * η.period.toNat + (η.width + 1) ≤ n + 1 := by
    have : (j + 1) * η.period.toNat ≤ M * η.period.toNat := Nat.mul_le_mul_right _ hjM
    have h2 : (j + 1) * η.period.toNat = j * η.period.toNat + η.period.toNat := by ring
    omega
  obtain ⟨k, hR, hC', hrk, hdet⟩ := properWindow_words_flags hF hTF hapos hbd hbal
  have hwords : ∀ i : Fin (η.width + 1),
      Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) =
        (if i.val = 0 then 1 - Yw C j else 1) ∧
      Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) =
        (if i.val = η.width then 1 - Xw C j else 1) := by
    intro i
    have hi := i.isLt
    have := col_band_words hLN hb hq hC hwidZ hwpos hWx hWy (j := (j : ℤ)) (x := (i.val : ℤ))
      (by positivity) (by exact_mod_cast hMC ▸ hjM.le) (by positivity) (by omega)
    push_cast
    rw [hpZ]
    simpa using this
  constructor
  · rintro ⟨hx1, hy1⟩
    have hX1 : Xw C j = 1 := by
      have b := Xw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Xw C (j : ℤ)).toNat = 1 := hx1
      omega
    have hY1 : Yw C j = 1 := by
      have b := Yw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Yw C (j : ℤ)).toNat = 1 := hy1
      omega
    have eR : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) =
        Finset.univ.filter (fun a : Fin (η.width + 1) => 1 ≤ a.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hwords i).1]
      by_cases h : i.val = 0
      · simp [h, hY1]
      · simp [h]; omega
    have eC : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) =
        Finset.univ.filter (fun a : Fin (η.width + 1) => a.val ≤ η.width - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hwords i).2]
      have hi := i.isLt
      by_cases h : i.val = η.width
      · simp [h, hX1]; omega
      · simp [h]; omega
    have hc1 := card_col_rows η.width
    have hc2 := card_col_cols η.width hwpos
    have hk : k = η.width := by
      have h := hR
      rw [eR] at h
      omega
    subst hk
    refine ⟨?_, hrk⟩
    rw [hdet, setDetK_of_eq eR eC hR hC' hc1 hc2]
    exact setDetK_colFlags η.width hwpos hc1 hc2
  · rintro ⟨hx0, hy0⟩
    have hX0 : Xw C j = 0 := by
      have b := Xw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Xw C (j : ℤ)).toNat = 0 := hx0
      omega
    have hY0 : Yw C j = 0 := by
      have b := Yw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Yw C (j : ℤ)).toNat = 0 := hy0
      omega
    have eR : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [(hwords i).1]
      by_cases h : i.val = 0 <;> simp [h, hY0]
    have eC : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [(hwords i).2]
      by_cases h : i.val = η.width <;> simp [h, hX0]
    have hk : k = η.width + 1 := by
      have h := hR
      rw [eR] at h
      simp only [Finset.card_univ, Fintype.card_fin] at h
      omega
    subst hk
    refine ⟨?_, hrk⟩
    rw [hdet]
    exact (setDetK_of_eq eR eC hR hC' (by simp) (by simp)).trans (setDetK_univ _ (by simp))

end SkewRestorationBash
