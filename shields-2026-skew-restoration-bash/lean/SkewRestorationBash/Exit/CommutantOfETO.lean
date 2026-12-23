/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedETO
import SkewRestorationBash.Exit.ToeplitzCommutant

/-!
# The interior edge equation is a commutation

For lower Toeplitz multiplication, the finite convolution gives `T_q u = M_u e_q` and
`M_{D e_q} u = M_u D e_q`.  So `(D T_q - M_{D e_q}) u = (D M_u - M_u D) e_q`, and the interior edge
equation `(D T_q - M_{D e_q}) E_- = 0` for every `q ≤ w` is the commutation `[D, M_u] = 0` for every
column `u` of `E_-` (`rs:interior-cap-separation`): "For each complete column \(u\) of \(E_-\), finite
lower convolution yields \(T_q u=M_u e_q\) and \(M_{De_q}u=M_uDe_q\). Thus
\eqref{eq:interior-cap-separation-ETO} is the exact commutation \([D,M_u]=0\) with \(u_0=0\)."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The column `j` of a square matrix, extended by zero. -/
def colFn {K : Type*} [Zero K] {w : ℕ} (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j : Fin (w + 1)) :
    ℕ → K :=
  fun n => if h : n < w + 1 then A ⟨n, h⟩ j else 0

theorem colFn_apply {K : Type*} [Zero K] {w : ℕ} (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (j m : Fin (w + 1)) : colFn A j m.val = A m j := by
  simp [colFn, m.isLt]

/-- A sum over the lower triangle of `Fin (w + 1)` is a sum over a range. -/
theorem sum_fin_le {K : Type*} [AddCommMonoid K] {w : ℕ} (i : Fin (w + 1)) (f : ℕ → K) :
    ∑ m : Fin (w + 1), (if m.val ≤ i.val then f m.val else 0) =
      ∑ m ∈ Finset.range (i.val + 1), f m := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ i.val then f m else 0) (w + 1)]
  rw [← Finset.sum_range_add_sum_Ico _ (show i.val + 1 ≤ w + 1 by have := i.isLt; omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (i.val + 1) (w + 1)) (fun m hm => by
    have := (Finset.mem_Ico.mp hm).1
    simp [show ¬ m ≤ i.val by omega]), add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m ≤ i.val := by have := Finset.mem_range.mp hm; omega
  simp [this]

/-- **The entries of the edge operator are commutators of Toeplitz columns.**  By the finite
convolution `T_q u = M_u e_q` and `M_{D e_q} u = M_u D e_q`, the `(i, j)` entry of
`(D T_q - M_{D e_q}) E` is the `(i, q)` entry of `D M_u - M_u D` for the column `u = E e_j`. -/
theorem eto_entry {K : Type*} [Field K] {w : ℕ}
    (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (q i j : Fin (w + 1)) :
    ((D * ordinaryStrideShift K (w + 1) q.val - lowerToeplitz w (colFn D q)) * E) i j =
      (D * lowerToeplitz w (colFn E j) - lowerToeplitz w (colFn E j) * D) i q := by
  classical
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.sub_apply]
  have hTE : ∀ k : Fin (w + 1), (ordinaryStrideShift K (w + 1) q.val * E) k j =
      lowerToeplitz w (colFn E j) k q := by
    intro k
    rw [Matrix.mul_apply]
    simp only [ordinaryStrideShift, Matrix.of_apply, lowerToeplitz]
    by_cases hqk : q.val ≤ k.val
    · have hm : k.val - q.val < w + 1 := by have := k.isLt; omega
      rw [if_pos hqk, Finset.sum_eq_single (⟨k.val - q.val, hm⟩ : Fin (w + 1))]
      · rw [if_pos (show k.val = (k.val - q.val) + q.val by omega), one_mul]
        simp [colFn, hm]
      · intro m _ hm'
        have : ¬ k.val = m.val + q.val := by
          intro e; apply hm'; exact Fin.ext (by simp; omega)
        simp [this]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg hqk]
      refine Finset.sum_eq_zero fun m _ => ?_
      have : ¬ k.val = m.val + q.val := by omega
      rw [if_neg this, zero_mul]
  have hDT : (D * (ordinaryStrideShift K (w + 1) q.val * E)) i j =
      (D * lowerToeplitz w (colFn E j)) i q := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hTE k]
  have hME : (lowerToeplitz w (colFn D q) * E) i j = (lowerToeplitz w (colFn E j) * D) i q := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [lowerToeplitz, Matrix.of_apply]
    have hl : ∀ m : Fin (w + 1), (if m.val ≤ i.val then colFn D q (i.val - m.val) else 0) * E m j =
        (if m.val ≤ i.val then colFn D q (i.val - m.val) * colFn E j m.val else 0) := by
      intro m
      rw [colFn_apply E j m]
      split_ifs <;> simp
    have hr : ∀ m : Fin (w + 1), (if m.val ≤ i.val then colFn E j (i.val - m.val) else 0) * D m q =
        (if m.val ≤ i.val then colFn E j (i.val - m.val) * colFn D q m.val else 0) := by
      intro m
      rw [colFn_apply D q m]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun m _ => hl m, Finset.sum_congr rfl fun m _ => hr m,
      sum_fin_le i (fun m => colFn D q (i.val - m) * colFn E j m),
      sum_fin_le i (fun m => colFn E j (i.val - m) * colFn D q m)]
    rw [← Finset.sum_range_reflect (fun m => colFn E j (i.val - m) * colFn D q m) (i.val + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmi : m < i.val + 1 := Finset.mem_range.mp hm
    have e2 : i.val - (i.val - m) = m := by omega
    simp only [Nat.add_sub_cancel]
    rw [e2]
    ring
  rw [hDT, hME]

/-- **The interior edge equation is the commutation with the Toeplitz matrix of each column.** -/
theorem commutant_of_eto {K : Type*} [Field K] {w : ℕ}
    (D E : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (heto : ∀ q : Fin (w + 1),
      (D * ordinaryStrideShift K (w + 1) q.val - lowerToeplitz w (colFn D q)) * E = 0)
    (j : Fin (w + 1)) :
    D * lowerToeplitz w (colFn E j) = lowerToeplitz w (colFn E j) * D := by
  ext i q
  have h := congrFun (congrFun (heto q) i) j
  rw [eto_entry D E q i j] at h
  exact sub_eq_zero.mp (by simpa using h)

/-- The two lower Toeplitz constructions agree. -/
theorem lowerToeplitz_eq {K : Type*} [CommRing K] (w : ℕ) (u : ℕ → K) :
    lowerToeplitz w u = Shields.toeplitzLower u (w + 1) := by
  ext i j
  simp [lowerToeplitz]

/-- The connection of a window is the Toeplitz matrix of a column of the window. -/
theorem connection_eq_colFn {N : ℕ} (D : NoTailRead N) {p w q : ℕ} (hq : q ≤ w)
    (ha : p + (w + 1) ≤ N + 1) :
    Shields.toeplitzLower (noTailConnection D p q) (w + 1) =
      lowerToeplitz w (colFn (noTailWindow D p (w + 1)) ⟨q, by omega⟩) := by
  rw [lowerToeplitz_eq]
  ext i j
  simp only [Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    have hr : i.val - j.val < w + 1 := by have := i.isLt; omega
    have hue : p + q < N + 1 := by omega
    have hip : p + (i.val - j.val) < N + 1 := by omega
    unfold noTailConnection
    rw [dif_pos hue]
    rw [show columnCoefficients (D.Q *ᵥ Pi.single (⟨p + q, hue⟩ : Fin (N + 1)) 1)
          (p + (i.val - j.val)) =
        (D.Q *ᵥ Pi.single (⟨p + q, hue⟩ : Fin (N + 1)) 1) ⟨p + (i.val - j.val), hip⟩ from
        dite_eq_left hip, Matrix.mulVec_single_one]
    simp only [colFn, hr, ↓reduceDIte]
    rw [noTailWindow, dif_pos ha]
    rfl
  · simp [hji]

theorem lowerToeplitz_sub {K : Type*} [Ring K] (w : ℕ) (u v : ℕ → K) :
    lowerToeplitz w (u - v) = lowerToeplitz w u - lowerToeplitz w v := by
  ext i j
  simp only [lowerToeplitz, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem colFn_sub {K : Type*} [Ring K] {w : ℕ} (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (j : Fin (w + 1)) : colFn (A - B) j = colFn A j - colFn B j := by
  funext n
  simp only [colFn, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- **The first-row-removed cap difference vanishes.**  At an all-east entrance with `M ≥ 3` and
literally stationary interior boards, if `D = Z_f - Z_t` has the two pivots of the short commutant
test (`D_{0,d} ≠ 0` at the top of its row `0`, and `D_{c,w} ≠ 0` in its last column, `c + d = w`,
`c ≤ d`), then `E_- = Z_f - I_f` without its first row is zero: "Thus the actual commutation forces
every \(u=0\): each \(A_\sigma\) is precisely a first-output-row operator"
(`rs:interior-cap-separation`). -/
theorem all_east_interior_E_zero {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 3 ≤ span χ.D)
    (hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2)
    {c d : ℕ} (hcd : c ≤ d) (hc : c + d = χ.ω.width)
    (hD0d : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨d, by omega⟩ ≠ 0)
    (hD0hi : ∀ b : Fin (χ.ω.width + 1), d < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0)
    (hDcw : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ⟨c, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0) :
    dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h3p : 3 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM3
  have ha : p + (w + 1) ≤ N + 1 := by omega
  let h := oneTailOriginalRead H hH hNH
  let Zf := oneTailBand (h false) p w 1
  let Zt := oneTailBand (h true) p w 1
  let If := oneTailBand (h false) p w 0
  have heto : ∀ q : Fin (w + 1),
      ((Zf - Zt) * ordinaryStrideShift CohField (w + 1) q.val -
        lowerToeplitz w (colFn (Zf - Zt) q)) * dropFirstRow (Zf - If) = 0 := by
    intro q
    have := all_east_interior_eto hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3
      (q := q.val) (by omega) hZ
    rw [connection_eq_colFn (h false) (by omega) ha, connection_eq_colFn (h true) (by omega) ha,
      ← lowerToeplitz_sub, ← colFn_sub] at this
    have w1' : ∀ D : NoTailRead N, noTailWindow D p (w + 1) = oneTailBand D p w 1 := by
      intro D; simp [oneTailBand]
    rw [w1' (h false), w1' (h true)] at this
    exact this
  have hcol : ∀ j : Fin (w + 1), colFn (dropFirstRow (Zf - If)) j = 0 := by
    intro j
    have hcomm := commutant_of_eto (Zf - Zt) (dropFirstRow (Zf - If)) heto j
    have hu0 : colFn (dropFirstRow (Zf - If)) j 0 = 0 := by
      have h0 : dropFirstRow (Zf - If) 0 j = 0 := by simp [dropFirstRow]
      exact (colFn_apply (dropFirstRow (Zf - If)) j 0).trans h0
    have := toeplitz_commutant_zero hcd hc (Zf - Zt) hD0d hD0hi hDcw
      (colFn (dropFirstRow (Zf - If)) j) hu0 hcomm
    funext n
    by_cases hn : n ≤ w
    · exact this n hn
    · simp [colFn, show ¬ n < w + 1 by omega]
  ext i j
  have := congrFun (hcol j) i.val
  rw [colFn_apply] at this
  simpa using this

end SkewRestorationBash
