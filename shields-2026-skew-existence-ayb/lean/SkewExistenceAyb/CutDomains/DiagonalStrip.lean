/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Diagonal

/-!
# The diagonal of an end strip, cuts included

`subsec:full-domains`, "the fixed end entries agree".

* `proper_inverse_prefix`: the proper inverses of two words with equal letters up to a common cut
  agree up to the cut.
* `cM_diag_cut`: the diagonal entry at a cut `x` is `-∑ p, [1/U](x - p) L(p, x)`.
* `diag_of_units`: two words with equal potentials below `b` from both ends, the first with every
  item opening below `b` of width below `b`, have the same diagonal entry at every `x < b`.
* `sub_strip_diag`: the two fixed diagonal entries of any two domains agree, at every `h < b`.
-/

namespace SkewExistenceAyb.CutDomains

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Boxes
open PowerSeries (coeff)

variable {F G D D' A : Diagram} {N a l b c x y x₀ : ℕ} {B : ZMod b → HField}

/-- A sum over `[0, N]` of a function supported on `[0, x₀]`. -/
private theorem sum_fin_prefix (lt : x₀ < N) (f : ℕ → HField) (g : Fin (N + 1) → HField)
    (e : ∀ z : Fin (N + 1), z.val ≤ x₀ → g z = f z.val)
    (zero : ∀ z : Fin (N + 1), x₀ < z.val → g z = 0) :
    ∑ z, g z = ∑ z ∈ range (x₀ + 1), f z := by
  have h : ∀ z : Fin (N + 1), g z = if z.val ≤ x₀ then f z.val else 0 := fun z => by
    split_ifs with q
    · exact e z q
    · exact zero z (by omega)
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun z => if z ≤ x₀ then f z else 0),
    ← sum_subset (range_mono (show x₀ + 1 ≤ N + 1 by omega))]
  · refine sum_congr rfl fun z hz => ?_
    rw [mem_range] at hz
    rw [ite_eq_left (by omega)]
  · intro z _ hz
    rw [mem_range] at hz
    rw [ite_eq_right (by omega)]

/-- The entries of the Toeplitz matrix of `hS`. -/
private noncomputable def tau (z y : ℕ) : HField := if y ≤ z then coeff (z - y) hS else 0

/-- The block up to a cut of the proper inverse is a two-sided inverse of the proper square. -/
private theorem block_inverse (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A x₀) :
    (∀ y y', y ≤ x₀ → y' ≤ x₀ → y ≠ 0 → y' ≠ 0 → wordY A y = 1 → wordY A y' = 1 →
      ∑ z ∈ range (x₀ + 1), ent (lM hA hN) y z * tau z y' = if y = y' then 1 else 0) ∧
    (∀ x x', x ≤ x₀ → x' ≤ x₀ → wordX A x = 1 → wordX A x' = 1 →
      ∑ z ∈ range (x₀ + 1), tau x z * ent (lM hA hN) z x' = if x = x' then 1 else 0) := by
  have lt : x₀ < N := hN ▸ cut.1
  have h := isProperInv_lM hA hN
  have mY : ∀ y, y ≤ x₀ → wordY A y = 1 → y ∈ boundaryY A := fun y yx e => by
    rw [boundaryY, mem_filter, mem_range]
    exact ⟨by omega, e⟩
  have mX : ∀ x, x ≤ x₀ → wordX A x = 1 → x ∈ boundaryX A := fun x xx e => by
    rw [boundaryX, mem_filter, mem_range]
    exact ⟨by omega, e⟩
  constructor
  · intro y y' yx y'x y0 y'0 ey ey'
    have q := h.left ⟨y, by omega⟩ ⟨y', by omega⟩ (mY y yx ey) y0 (mY y' y'x ey') y'0
    rw [Matrix.mul_apply, Matrix.one_apply] at q
    rw [sum_fin_prefix lt (fun z => ent (lM hA hN) y z * tau z y')] at q
    · simpa only [Fin.mk.injEq] using q
    · intro z _
      rw [ent_of_lt _ (by omega) z.isLt]
      refine congrArg _ ?_
      simp only [toep, Matrix.of_apply, tau, Fin.le_def]
    · intro z zx
      rw [lM_eq_zero_of_cut hA hN cut yx zx, zero_mul]
  · intro x x' xx x'x ex ex'
    have q := h.right ⟨x, by omega⟩ ⟨x', by omega⟩ (mX x xx ex) (show x ≠ N by omega)
      (mX x' x'x ex') (show x' ≠ N by omega)
    rw [Matrix.mul_apply, Matrix.one_apply] at q
    rw [sum_fin_prefix lt (fun z => tau x z * ent (lM hA hN) z x')] at q
    · simpa only [Fin.mk.injEq] using q
    · intro z _
      rw [ent_of_lt _ z.isLt (by omega)]
      refine congrArg (· * _) ?_
      simp only [toep, Matrix.of_apply, tau, Fin.le_def]
    · intro z zx
      have : toep N hS ⟨x, by omega⟩ z = 0 := by
        simp only [toep, Matrix.of_apply]
        exact ite_eq_right fun q => by
          have : z.val ≤ x := q
          omega
      rw [this, zero_mul]

/-- The support of the block of the proper inverse. -/
private theorem block_support (hA : IsConnectedSkew A) (hN : span A = N) (lt : x₀ < N)
    (yx : y ≤ x₀) (xx : x ≤ x₀) (ne : ent (lM hA hN) y x ≠ 0) :
    (y ≠ 0 ∧ wordY A y = 1) ∧ wordX A x = 1 := by
  rw [ent_of_lt _ (by omega) (by omega)] at ne
  have s := (isProperInv_lM hA hN).support _ _ ne
  obtain ⟨⟨sy, y0⟩, sx, -⟩ := s
  rw [boundaryY, mem_filter] at sy
  rw [boundaryX, mem_filter] at sx
  exact ⟨⟨y0, sy.2⟩, sx.2⟩

/-- **The proper inverses of two words with equal letters up to a common cut agree up to it.** -/
theorem proper_inverse_prefix (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    (hAN : span A = N) (hDl : span D = l) (cutA : IsCut A x₀) (cutD : IsCut D x₀)
    (words : ∀ k ≤ x₀, wordX D k = wordX A k ∧ wordY D k = wordY A k) (yx : y ≤ x₀)
    (xx : x ≤ x₀) : ent (lM hA hAN) y x = ent (lM hD hDl) y x := by
  have ltA : x₀ < N := hAN ▸ cutA.1
  have ltD : x₀ < l := hDl ▸ cutD.1
  have SA : ∀ y x, y ≤ x₀ → x ≤ x₀ → ent (lM hA hAN) y x ≠ 0 →
      (y ≠ 0 ∧ wordY A y = 1) ∧ wordX A x = 1 := fun y x p q => block_support hA hAN ltA p q
  have SD : ∀ y x, y ≤ x₀ → x ≤ x₀ → ent (lM hD hDl) y x ≠ 0 →
      (y ≠ 0 ∧ wordY A y = 1) ∧ wordX A x = 1 := fun y x p q ne => by
    have s := block_support hD hDl ltD p q ne
    rwa [(words y p).2, (words x q).1] at s
  by_cases sup : (y ≠ 0 ∧ wordY A y = 1) ∧ wordX A x = 1
  swap
  · rw [not_not.1 (mt (SA y x yx xx) sup), not_not.1 (mt (SD y x yx xx) sup)]
  obtain ⟨⟨y0, ey⟩, ex⟩ := sup
  have IA := block_inverse hA hAN cutA
  have ID := block_inverse hD hDl cutD
  -- the triple product, bracketed both ways
  have left : ∑ w ∈ range (x₀ + 1), ∑ z ∈ range (x₀ + 1),
      ent (lM hA hAN) y w * tau w z * ent (lM hD hDl) z x = ent (lM hA hAN) y x := by
    have one : ∀ w ∈ range (x₀ + 1), ∑ z ∈ range (x₀ + 1),
        ent (lM hA hAN) y w * tau w z * ent (lM hD hDl) z x
          = if w = x then ent (lM hA hAN) y w else 0 := by
      intro w hw
      rw [mem_range] at hw
      by_cases z : ent (lM hA hAN) y w = 0
      · simp [z]
      have ew := (SA y w yx (by omega) z).2
      have q := ID.2 w x (by omega) xx ((words w (by omega)).1.trans ew)
        ((words x xx).1.trans ex)
      simp only [mul_assoc, ← mul_sum]
      rw [q]
      split_ifs <;> simp
    rw [sum_congr rfl one, sum_ite_eq' (range (x₀ + 1)) x, ite_eq_left (mem_range.2 (by omega))]
  have right : ∑ w ∈ range (x₀ + 1), ∑ z ∈ range (x₀ + 1),
      ent (lM hA hAN) y w * tau w z * ent (lM hD hDl) z x = ent (lM hD hDl) y x := by
    rw [sum_comm]
    have one : ∀ z ∈ range (x₀ + 1), ∑ w ∈ range (x₀ + 1),
        ent (lM hA hAN) y w * tau w z * ent (lM hD hDl) z x
          = if y = z then ent (lM hD hDl) z x else 0 := by
      intro z hz
      rw [mem_range] at hz
      by_cases zz : ent (lM hD hDl) z x = 0
      · simp [zz]
      have ez := (SD z x (by omega) xx zz).1
      have q := IA.1 y z yx (by omega) y0 ez.1 ey ez.2
      rw [← sum_mul, q]
      split_ifs <;> simp
    rw [sum_congr rfl one, sum_ite_eq (range (x₀ + 1)) y, ite_eq_left (mem_range.2 (by omega))]
  exact left.symm.trans right

/-- **The diagonal entry at a cut** involves the potential and the proper inverse up to the cut
only. -/
theorem cM_diag_cut (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A x₀) :
    SkewExistenceAyb.ent (cM hA hN) x₀ (N - x₀)
      = -∑ p ∈ range (x₀ + 1), coeff (x₀ - p) (uS hA)⁻¹ * ent (lM hA hN) p x₀ := by
  have lt : x₀ < N := hN ▸ cut.1
  rw [ent_of_lt _ (by omega) (by omega), cM_eq hA hN, Matrix.neg_apply, Matrix.submatrix_apply,
    id_eq, neg_inj, Matrix.mul_apply]
  have hrev : (⟨N - x₀, by omega⟩ : Fin (N + 1)).rev = ⟨x₀, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hrev, sum_eq_single_of_mem (⟨x₀, by omega⟩ : Fin (N + 1)) (mem_univ _)]
  swap
  · intro q _ ne
    rcases lt_or_gt_of_ne (fun e => ne (Fin.ext e) : q.val ≠ x₀) with s | s
    · have : toep N (uS (isConnectedSkew_rotate hA))⁻¹ q ⟨x₀, by omega⟩ = 0 := by
        simp only [toep, Matrix.of_apply]
        exact ite_eq_right fun h => by
          have : x₀ ≤ q.val := h
          omega
      rw [this, mul_zero]
    rw [Matrix.mul_apply, sum_eq_zero, zero_mul]
    intro p _
    by_cases hp : p.val ≤ x₀
    · rw [lM_eq_zero_of_cut hA hN cut hp s, mul_zero]
    · have : toep N (uS hA)⁻¹ ⟨x₀, by omega⟩ p = 0 := by
        simp only [toep, Matrix.of_apply]
        exact ite_eq_right fun h => hp h
      rw [this, zero_mul]
  have one : toep N (uS (isConnectedSkew_rotate hA))⁻¹ (⟨x₀, by omega⟩ : Fin (N + 1))
      ⟨x₀, by omega⟩ = 1 := by
    have u1 : PowerSeries.constantCoeff (uS (isConnectedSkew_rotate hA)) = 1 := by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    simp only [toep, Matrix.of_apply, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, u1, inv_one]
  rw [one, mul_one, Matrix.mul_apply]
  refine sum_fin_prefix lt (fun p => coeff (x₀ - p) (uS hA)⁻¹ * ent (lM hA hN) p x₀) _ ?_ ?_
  · intro p px
    rw [ent_of_lt _ p.isLt (by omega)]
    refine congrArg (· * _) ?_
    have q : p ≤ (⟨x₀, by omega⟩ : Fin (N + 1)) := px
    simp only [toep, Matrix.of_apply, q, ite_true]
  · intro p px
    have : toep N (uS hA)⁻¹ ⟨x₀, by omega⟩ p = 0 := by
      simp only [toep, Matrix.of_apply]
      exact ite_eq_right fun h => by
        have : p.val ≤ x₀ := h
        omega
    rw [this, zero_mul]

/-- **The diagonal of the strip**, cuts included. -/
theorem diag_of_units (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) (hAN : span A = N)
    (hDl : span D = l) (lN : l ≤ N) (bl : b < l)
    (u : ∀ t < b, uA hD t = uA hA t)
    (urot : ∀ t < b, uA (isConnectedSkew_rotate hD) t = uA (isConnectedSkew_rotate hA) t)
    (al : ∀ s w, IsPositiveItem (wordX A) (wordY A) s (s + w) → s + w < N → s < b → w < b)
    (xb : x < b) :
    SkewExistenceAyb.ent (cM hD hDl) x (l - x) = SkewExistenceAyb.ent (cM hA hAN) x (N - x) := by
  by_cases off : heightB A x ≠ 1
  · exact strip_of_units hA hD hAN hDl lN bl u urot al le_rfl xb xb.le (Or.inr off)
  rw [not_not] at off
  obtain ⟨L, bL, Ll, -, words⟩ := exists_common_prefix hA hD hAN hDl lN bl.le u
  have heights : ∀ k < L, heightB D k = heightB A k := fun k hk =>
    Cut.heightB_words (n := L - 1) (fun i hi => words i (by omega)) k (by omega)
  have cutA : IsCut A x := ⟨by omega, off⟩
  have cutD : IsCut D x := ⟨by omega, by rw [heights x (by omega)]; exact off⟩
  rw [cM_diag_cut hD hDl cutD, cM_diag_cut hA hAN cutA, neg_inj]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  have inv : coeff (x - p) (uS hD)⁻¹ = coeff (x - p) (uS hA)⁻¹ := by
    have agr : Agree (b - 1) (uS hD) (uS hA) := fun i hi => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, u i (by omega)]
    have one : ∀ {C : Diagram} (hC : IsConnectedSkew C),
        PowerSeries.constantCoeff (uS hC) ≠ 0 := fun hC => by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
    exact agr.inv (one hD) (one hA) (x - p) (by omega)
  rw [inv, proper_inverse_prefix hA hD hAN hDl cutA cutD (fun k hk => words k (by omega))
    (by omega) le_rfl]

variable {h : Coequal F G N} {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
  {k : Coequal D D' l} {kr : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent k.xM i j = 0}

/-- **The fixed diagonal entries of a domain are those of the word**, at every `x < b`. -/
theorem sub_word_diag (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b)
    (least : ∀ p, Periodic B p → p = 0) (S : Sub h hreach b c B k kr a) (xb : x < b) :
    (k.board 0 kr).ent x x = (h.board 0 hreach).ent x x ∧
      (k.board 0 kr).ent ((l : ℤ) - x) ((l : ℤ) - x)
        = (h.board 0 hreach).ent ((N : ℤ) - x) ((N : ℤ) - x) := by
  have two := S.two
  have fit := S.fit
  have al : ∀ (X : Diagram) (hX : IsConnectedSkew X) (Y : Diagram) (g : Coequal X Y N)
      (gr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent g.xM i j = 0) (B' : ZMod b → HField),
      LowerFacts (g.board 0 gr) b c B' → (∀ p, Periodic B' p → p = 0) →
      ∀ s w, IsPositiveItem (wordX X) (wordY X) s (s + w) → s + w < N → s < b → w < b := by
    intro X _ Y g gr B' L' least' s w pos sw sb
    by_contra n
    obtain ⟨E, hE⟩ := exists_itemWord g.left pos (by rw [g.span_left]; exact sw)
    obtain ⟨d, -⟩ := wide_alignment L' cb least' hE pos (by omega)
    have := pos.one_le
    have := Nat.le_of_dvd (by omega) d
    omega
  have twice : ∀ (X : Diagram) (hX : IsConnectedSkew X) (t : ℕ),
      uA (isConnectedSkew_rotate (isConnectedSkew_rotate hX)) t = uA hX t := fun X hX t => by
    have q := congrArg (coeff t) (uS_congr_diagram
      (isConnectedSkew_rotate (isConnectedSkew_rotate hX)) hX (SkewGluing.rotate_rotate (D := X)))
    rwa [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at q
  have rot : ∀ x < b, SkewExistenceAyb.ent (cM k.rot.left k.rot.span_left) x (l - x)
      = SkewExistenceAyb.ent (cM h.rot.left h.rot.span_left) x (N - x) := fun x xb =>
    diag_of_units h.rot.left k.rot.left h.rot.span_left k.rot.span_left (by omega) (by omega)
      (fun t ht => (S.units.right t ht).symm)
      (fun t ht => (twice _ k.left t).trans
        ((S.units.left t ht).symm.trans (twice _ h.left t).symm))
      (al _ h.rot.left _ h.rot (reach_rot hreach) _ L.turned
        fun p hp => least p fun z => neg_injective (hp z)) xb
  have low : ∀ x < b, SkewExistenceAyb.ent (cM k.left k.span_left) x (l - x)
      = SkewExistenceAyb.ent (cM h.left h.span_left) x (N - x) := fun x xb =>
    diag_of_units h.left k.left h.span_left k.span_left (by omega) (by omega)
      (fun t ht => (S.units.left t ht).symm) (fun t ht => (S.units.right t ht).symm)
      (al _ h.left _ h hreach B L least) xb
  constructor
  · rw [board_nat (by omega), board_nat (by omega)]
    exact low x xb
  · rw [show (l : ℤ) - x = ((l - x : ℕ) : ℤ) by omega,
      show (N : ℤ) - x = ((N - x : ℕ) : ℤ) by omega, board_nat (by omega), board_nat (by omega),
      show l - (l - x) = x by omega, show N - (N - x) = x by omega,
      ← cM_rotate_ent k.left k.span_left k.rot.left k.rot.span_left,
      ← cM_rotate_ent h.left h.span_left h.rot.left h.rot.span_left]
    exact rot x xb

end SkewExistenceAyb.CutDomains
