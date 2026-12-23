/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRiccatiTd
import SkewRestorationBash.Exit.CellsSameIndexZero

/-!
# The remaining identity of the paired Riccati equation

When the earlier pairs at the grids `s` and `t` are native, the three-band equation reduces to the
right-operator equation `X (T \bar D_t + \bar M_s) = 0`.  Inserting `X \bar M_s = -X T \bar D_t` in
the paired Riccati equation gives
`(\bar D_m T - \bar M_s) X + 2 X T X + X T (\bar D_m - \bar D_t) = 0`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- With the earlier pairs native, the three-band equation is the right-operator equation. -/
theorem three_band_right_operator {R : Type*} [CommRing R] {d : ℕ}
    (h2 : ∀ M : Matrix (Fin d) (Fin d) R, 2 • M = 0 → M = 0)
    (T Dbm Dbt Ab Xm : Matrix (Fin d) (Fin d) R)
    (h : (Dbm + 2 • Xm) * T * Dbt + (Dbm + 2 • Xm) * Ab - Ab * Dbt =
      Dbm * T * Dbt + Dbm * Ab - Ab * Dbt) :
    Xm * (T * Dbt + Ab) = 0 := by
  have h' : (Dbm + 2 • Xm) * T * (Dbt + 2 • (0 : Matrix (Fin d) (Fin d) R)) +
      (Dbm + 2 • Xm) * Ab - Ab * (Dbt + 2 • (0 : Matrix (Fin d) (Fin d) R)) =
      Dbm * T * Dbt + Dbm * Ab - Ab * Dbt := by simpa using h
  have := three_band_edge h2 T Dbm Dbt Ab Xm 0 h'
  unfold pairedRiccati at this
  simpa using this

/-- **The remaining identity** (`a18local:paired-remainder`): the paired Riccati equation and the
right-operator equation give the equation with the connection term removed. -/
theorem paired_remainder_algebra {A : Type*} [Ring A] (T Db Dt M X : A)
    (hR : Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) + (X * M - M * X) = 0)
    (hRight : X * (T * Dt + M) = 0) :
    (Db * T - M) * X + (2 : ℕ) • (X * T * X) + X * T * (Db - Dt) = 0 := by
  have e : (Db * T - M) * X + (2 : ℕ) • (X * T * X) + X * T * (Db - Dt) =
      (Db * T * X + X * T * Db + (2 : ℕ) • (X * T * X) + (X * M - M * X)) -
        X * (T * Dt + M) := by
    simp only [two_nsmul]
    noncomm_ring
  rw [e, hR, hRight, sub_zero]

/-- **The remaining identity of `a18local:paired-riccati`** for the head windows, for every column
`a` and every native reference grid `s`.  With the earlier pairs at `s` and `t` native, `X = L_m -
\bar L_m` satisfies `(\bar D_m T_a - \bar M_s) X + 2 X T_a X + X T_a (\bar D_m - \bar D_t) = 0`. -/
theorem cells_paired_remainder {F H : Diagram} {n p w s t : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hsp : 0 < s * p)
    (hs0 : 0 * p + 0 + (w + 1) ≤ n + 1)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hHs : headWin hHT p w s = headWin hFT p w s)
    (hHrs : headWin hHrT p w s = headWin hFrT p w s)
    (hHt : headWin hHT p w t = headWin hFT p w t)
    (hHrt : headWin hHrT p w t = headWin hFrT p w t)
    (c : CohField)
    (hnat : connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a) =
      connMat (fun j => (headWin hFT p w 0 - headWin hFrT p w 0) j a) +
        c • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w (s + t) - headWin hFT p w (s + t)
    let Dbm := headWin hFT p w (s + t) - headWin hFrT p w (s + t)
    let Dbt := headWin hFT p w t - headWin hFrT p w t
    let Ms := connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a)
    (Dbm * T - Ms) * X + (2 : ℕ) • (X * T * X) + X * T * (Dbm - Dbt) = 0 := by
  intro T X Dbm Dbt Ms
  have hsub1 : ({(s + t) * p, (s + t) * p + 0 + w + 1} : Finset ℕ) ⊆
      {s * p, t * p, (s + t) * p, (s + t) * p + w + 1} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    omega
  have hsub2 : ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ) ⊆
      {s * p, t * p, (s + t) * p, (s + t) * p + w + 1} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    omega
  have hRic := cells_same_index_ref (g := s + t) (s := s) hn hF hH hwhole hFT hFrT hHT hHrT a hs0 hm
    (fun c hc => cH c (hsub1 hc)) (fun c hc => cHr c (hsub1 hc))
    (fun c hc => cF c (hsub1 hc)) (fun c hc => cFr c (hsub1 hc))
    hL0 hR0 c hnat
  have hTB := cells_three_band hF hH hwhole hFT hFrT hHT hHrT a hsp hs ht hm
    (fun c hc => cH c (hsub2 hc)) (fun c hc => cHr c (hsub2 hc))
    (fun c hc => cF c (hsub2 hc)) (fun c hc => cFr c (hsub2 hc))
  unfold ThreeBandEquation at hTB
  dsimp only at hTB
  have hpair : headWin hHT p w (s + t) + headWin hHrT p w (s + t) =
      headWin hFT p w (s + t) + headWin hFrT p w (s + t) :=
    cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hm
  have hDm : headWin hHT p w (s + t) - headWin hHrT p w (s + t) = Dbm + 2 • X := by
    have hR : headWin hHrT p w (s + t) =
        headWin hFT p w (s + t) + headWin hFrT p w (s + t) - headWin hHT p w (s + t) :=
      eq_sub_of_add_eq' hpair
    simp only [Dbm, X]
    rw [hR, two_nsmul]
    abel
  have hDs : headWin hHT p w s - headWin hHrT p w s = headWin hFT p w s - headWin hFrT p w s := by
    rw [hHs, hHrs]
  have hDt : headWin hHT p w t - headWin hHrT p w t = Dbt := by
    simp only [Dbt]; rw [hHt, hHrt]
  rw [hDm, hDs, hDt] at hTB
  have hRight := three_band_right_operator matrix_two_torsion_free T Dbm Dbt Ms X hTB
  exact paired_remainder_algebra T Dbm Dbt Ms X hRic hRight

/-- **The remaining identity of `a18local:paired-riccati`** with the native contact identity at the
reference grid `s` instead of an assumed scalar relation.  With the earlier pairs at `s` and `t`
native, `X = L_m -
\bar L_m` satisfies `(\bar D_m T_a - \bar M_s) X + 2 X T_a X + X T_a (\bar D_m - \bar D_t) = 0`. -/
theorem cells_paired_remainder_native {F H : Diagram} {n p w s t : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hsp : 0 < s * p)
    (hs0 : 0 * p + 0 + (w + 1) ≤ n + 1)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({s * p, t * p, (s + t) * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hHs : headWin hHT p w s = headWin hFT p w s)
    (hHrs : headWin hHrT p w s = headWin hFrT p w s)
    (hHt : headWin hHT p w t = headWin hFT p w t)
    (hHrt : headWin hHrT p w t = headWin hFrT p w t)
    (hnc : NativeContactAt hFT hFrT p w s) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let X := headWin hHT p w (s + t) - headWin hFT p w (s + t)
    let Dbm := headWin hFT p w (s + t) - headWin hFrT p w (s + t)
    let Dbt := headWin hFT p w t - headWin hFrT p w t
    let Ms := connMat (fun j => (headWin hFT p w s - headWin hFrT p w s) j a)
    (Dbm * T - Ms) * X + (2 : ℕ) • (X * T * X) + X * T * (Dbm - Dbt) = 0 := by
  obtain ⟨c, hnat⟩ := native_contact_scalar hFT hFrT hnc a
  exact cells_paired_remainder hn hF hH hwhole hFT hFrT hHT hHrT a hsp hs0 hs ht hm cH cHr cF cFr
    hL0 hR0 hHs hHrs hHt hHrt c hnat

end SkewRestorationBash
