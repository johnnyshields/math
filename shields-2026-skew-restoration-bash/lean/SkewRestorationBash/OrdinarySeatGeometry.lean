/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LeastCrossing
import SkewGluing.Decoder.Heights
import SkewRibbonPeriod.Reduction.HeightChain
import SkewAreaInduction.SingleAnchorRestoration
import SkewRestorationBash.SelfRotation
import SkewRestorationBash.OrdinaryUnitSeat

/-!
# Actual cuts and driver windows for detached private seats

In `rs:private-square-cuts` and `rs:cap-log-gradients`, a seat outside the actual
positive components has two literal cuts on the proper flags. For the reverse
transport to the two source reads the reference is the complete mate, not an
isolated window or a coequal replacement. At an occupied driver window the
original multiplier restricts by its true cap coefficients.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing (Diagram IsConnectedSkew cellSchur cellProfile rotate span)
open SkewAreaInduction (profileBetaDiagram)
open SkewCoframeRigidity.Coframe (CohField CohRing rowPos colPos cohLetters)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_apply_letter)

/-- A physical coordinate covered by a placed positive component of the actual
translation-normalized proper forest; both endpoints are included. -/
def ordinaryPositiveSeat (D : Diagram) (x : ℕ) : Prop :=
  ∃ a b, a ≤ x ∧ x ≤ b ∧ PlacedPositiveComponent (profileBetaDiagram (cellProfile D).2) a b

/-- A seat outside every actual positive proper component has both physical square cuts.
The canonical decomposition retains genuine zero-area diagonal records. -/
theorem ordinary_seat_cuts_of_not_positive (D : Diagram) (x : ℕ)
    (h : ¬ ordinaryPositiveSeat D x) :
    HasPhysicalSquareCutBefore D x ∧ HasPhysicalSquareCutBefore D (x + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hB : B.Connected := SkewAreaInduction.profileBetaDiagram_connected _
  have hn : SkewCoframeRigidity.IsNorm B := (cellProfile D).2.zeta_last
  have hp (i : Fin (cellProfile D).1) : colPos B i ≤ rowPos B i := by
    have he := hB.2 i.castSucc (by simp)
    change B.col i.castSucc ≤ B.row i.succ at he
    have hr := SkewCoframeRigidity.Coframe.rowPos_sub_colPos B i i
    omega
  have hc (L : ℕ) (hL : L = x ∨ L = x + 1) : HasSquareCutBefore (rowPos B) (colPos B) L := by
    intro i
    refine ⟨fun hi => (hp i).trans_lt hi, ?_⟩
    intro hi
    by_contra! hj
    rcases proper_flag_in_canonical_block hB hn i with ⟨he, _⟩ | ⟨a, b, hb, ha, hEnd⟩
    · omega
    · exact h ⟨a, b, by omega, by omega, hb⟩
  exact ⟨hc x (Or.inl rfl), hc (x + 1) (Or.inr rfl)⟩

/-- A positive block that is stationary in the opposite reading cannot occupy a
varying scalar seat. This uses the same-index comparison at the actual coordinate. -/
theorem ordinary_opposite_not_positive_of_variation {M : ℕ} {K : Type*} [AddCommGroup K]
    (positive : Fin M → Prop) (x y : Fin M → K) (source : K)
    (hSame : ∀ i, x i + y i = source) (hVar : ∃ i j, x i ≠ x j)
    (hStationary : (∃ i, positive i) → ∀ i j, y i = y j) : ∀ i, ¬ positive i := by
  intro i hi
  obtain ⟨a, b, hne⟩ := hVar
  apply hne
  have h := (hSame a).trans (hSame b).symm
  rw [hStationary ⟨i, hi⟩ a b] at h
  exact add_right_cancel h

/-- Reverse transport of both genuine seat cuts using the intact original product.
The actual connected mate and its full turn are the two references. -/
theorem ordinary_reverse_detached_seat_cuts {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    {x : ℕ} (hx : x < span H)
    (hm : ¬ ordinaryPositiveSeat H x) (hp : ¬ ordinaryPositiveSeat (rotate H) x) :
    (HasPhysicalSquareCutBefore H x ∧ HasPhysicalSquareCutBefore H (x + 1)) ∧
    (HasPhysicalSquareCutBefore (rotate H) x ∧ HasPhysicalSquareCutBefore (rotate H) (x + 1)) ∧
    (HasPhysicalSquareCutBefore F x ∧ HasPhysicalSquareCutBefore F (x + 1)) ∧
    (HasPhysicalSquareCutBefore (rotate F) x ∧ HasPhysicalSquareCutBefore (rotate F) (x + 1)) := by
  obtain ⟨hm₀, hm₁⟩ := ordinary_seat_cuts_of_not_positive H x hm
  obtain ⟨hp₀, hp₁⟩ := ordinary_seat_cuts_of_not_positive (rotate H) x hp
  obtain ⟨hf₀, hg₀⟩ := paired_physical_square_cut_of_whole hH hF hWhole.symm hx.le hm₀ hp₀
  obtain ⟨hf₁, hg₁⟩ := paired_physical_square_cut_of_whole hH hF hWhole.symm
    (Nat.succ_le_of_lt hx) hm₁ hp₁
  exact ⟨⟨hm₀, hm₁⟩, ⟨hp₀, hp₁⟩, ⟨hf₀, hf₁⟩, ⟨hg₀, hg₁⟩⟩

/-- A genuine physical singleton cut pair makes the one occupancy word common to
the two retained lists. Neither direction identifies a vacant seat with an endpoint. -/
theorem ordinary_detached_flag_bit (D : Diagram) (x : ℕ)
    (h : ¬ ordinaryPositiveSeat D x) :
    let B := profileBetaDiagram (cellProfile D).2
    (x ∈ SkewCoframeRigidity.Coframe.rowSet B ↔ x ∈ SkewCoframeRigidity.Coframe.colSet B) := by
  obtain ⟨h₀, h₁⟩ := ordinary_seat_cuts_of_not_positive D x h
  let B := profileBetaDiagram (cellProfile D).2
  change HasSquareCutBefore (rowPos B) (colPos B) x at h₀
  change HasSquareCutBefore (rowPos B) (colPos B) (x + 1) at h₁
  change x ∈ SkewCoframeRigidity.Coframe.rowSet B ↔
    x ∈ SkewCoframeRigidity.Coframe.colSet B
  constructor
  · intro hr
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    have hlow := (row_col_from_cut_iff h₀ i).1 (by omega)
    have hhigh := (h₁ i).1 (by omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩
  · intro hr
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    have hlow := (row_col_from_cut_iff h₀ i).2 (by omega)
    have hhigh := (h₁ i).2 (by omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩


/-- An original varying seat outside the forward positive components is detached
in the opposite reading whenever its stationary positive components would give
a constant normalized diagonal there. Reverse transport then supplies all four
pairs of seat cuts at every genuine coordinate. -/
theorem ordinary_detached_path_cuts {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    {M : ℕ} (seat : Fin M → ℕ) (hBound : ∀ i, seat i < span H)
    (x y : Fin M → CohField) (source : CohField) (hSame : ∀ i, x i + y i = source)
    (hVar : ∃ i j, x i ≠ x j) (hForward : ∀ i, ¬ ordinaryPositiveSeat H (seat i))
    (hStationary : (∃ i, ordinaryPositiveSeat (rotate H) (seat i)) → ∀ i j, y i = y j) :
    ∀ i, (HasPhysicalSquareCutBefore H (seat i) ∧ HasPhysicalSquareCutBefore H (seat i + 1)) ∧
      (HasPhysicalSquareCutBefore (rotate H) (seat i) ∧
        HasPhysicalSquareCutBefore (rotate H) (seat i + 1)) ∧
      (HasPhysicalSquareCutBefore F (seat i) ∧ HasPhysicalSquareCutBefore F (seat i + 1)) ∧
      (HasPhysicalSquareCutBefore (rotate F) (seat i) ∧
        HasPhysicalSquareCutBefore (rotate F) (seat i + 1)) := by
  have hp := ordinary_opposite_not_positive_of_variation
    (fun i => ordinaryPositiveSeat (rotate H) (seat i)) x y source hSame hVar hStationary
  intro i
  exact ordinary_reverse_detached_seat_cuts hF hH hWhole (hBound i) (hForward i) (hp i)

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction in
/-- The genuine cuts of the positive marked/private grid. The two kinds of
square cut are before a positive grid and just after a marked band. -/
def OrdinaryRibbonGridCuts (D : Diagram) (M p w : ℕ) : Prop :=
  (∀ j, 0 < j → j ≤ M → HasPhysicalSquareCutBefore D (j * p)) ∧
    (∀ j, j < M → HasPhysicalSquareCutBefore D (j * p + w + 1))

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction in
/-- Both source grid cuts are obtained from the actual singleton pin heights
of the full marked compiler. Reflection exchanges the two sampled pins. -/
theorem ordinary_ribbon_source_grid_cuts {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) :
    let F := ω.compose D
    let p := ω.period.toNat
    span F = span D * p + ω.width ∧
      OrdinaryRibbonGridCuts F (span D) p ω.width ∧
      OrdinaryRibbonGridCuts (rotate F) (span D) p ω.width := by
  let F := ω.compose D
  let p := ω.period.toNat
  let w := ω.width
  let M := span D
  change span F = M * p + w ∧ OrdinaryRibbonGridCuts F M p w ∧
    OrdinaryRibbonGridCuts (rotate F) M p w
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hpZ : (p : ℤ) = ω.period := hω.period_toNat_cast
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℤ) < (p : ℤ) by rw [hpZ]; omega)
  have hwn : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  have hNZ : (span F : ℤ) = (M : ℤ) * (p : ℤ) + (w : ℤ) := by
    rw [hpZ]
    exact MarkedInner.span_compose hD hω
  have hN : span F = M * p + w := by exact_mod_cast hNZ
  have hpin (j : ℕ) (hj : j < M) :
      hwd F ((j : ℤ) * (p : ℤ) + (w : ℤ)) = 1 ∧
      hwd F ((j : ℤ) * (p : ℤ) + (p : ℤ) - 1) = 1 := by
    have hs := (SkewRibbonPeriod.hasPHeights_ribbon hD hI).2.2.2.2 j (by simpa using hj)
    have hOne := SkewRibbonPeriod.IsSingletonAt.height_eq hs.1
    have hOuter : hwd D (j : ℤ) = 1 := by
      rw [hwd_eq_height hD (k := (j : ℤ)) (by positivity) (by exact_mod_cast hj)]
      simpa using hOne
    rw [hpZ]
    exact ⟨(hω.hwd_compose_private hp hD (by positivity) (by exact_mod_cast hj)).1.trans hOuter,
      (hω.hwd_compose_private hp hD (by positivity) (by exact_mod_cast hj)).2.trans hOuter⟩
  have hreflect (c : ℤ) (h0 : 0 ≤ c) (hN' : c < (span F : ℤ)) :
      hwd (rotate F) c = hwd F ((span F : ℤ) - 1 - c) := by
    rw [hwd_eq_height (isConnectedSkew_rotate hF) (k := c) h0
      (by simpa only [span_rotate] using hN'), SkewRibbonPeriod.height_rotate_at hF,
      hwd_eq_height hF (k := (span F : ℤ) - 1 - c) (by omega) (by omega)]
  refine ⟨hN, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j hj hjM
    have hL : j * p ≤ span F := by
      rw [hN]
      exact (Nat.mul_le_mul_right _ hjM).trans (Nat.le_add_right _ _)
    apply nativeCut_of_hwd_pred hF (Nat.mul_pos hj hp0) hL
    have hj' : j - 1 < M := by omega
    have he : ((j * p : ℕ) : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) * p + p - 1 := by
      rw [Nat.cast_mul, Nat.cast_sub hj]
      ring
    rw [he]
    exact (hpin (j - 1) hj').2
  · intro j hj
    have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hle
    apply nativeCut_of_hwd_pred hF (by omega) (by rw [hN]; omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_sub_cancel_right] using (hpin j hj).1
  · intro j hj hjM
    have hL : j * p ≤ span F := by
      rw [hN]
      exact (Nat.mul_le_mul_right _ hjM).trans (Nat.le_add_right _ _)
    have hL0 : (0 : ℤ) < (j * p : ℕ) := by exact_mod_cast Nat.mul_pos hj hp0
    have hLz : ((j * p : ℕ) : ℤ) ≤ span F := by exact_mod_cast hL
    apply nativeCut_of_hwd_pred (isConnectedSkew_rotate hF) (Nat.mul_pos hj hp0)
      (by simpa only [span_rotate] using hL)
    rw [hreflect _ (by omega) (by omega)]
    have he : (span F : ℤ) - 1 - (((j * p : ℕ) : ℤ) - 1) =
        ((M - j : ℕ) : ℤ) * p + w := by
      rw [hNZ, Nat.cast_mul, Nat.cast_sub hjM]
      ring
    rw [he]
    exact (hpin (M - j) (by omega)).1
  · intro j hj
    have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hle
    have hL : j * p + w + 1 ≤ span F := by rw [hN]; omega
    have hLz : ((j * p + w + 1 : ℕ) : ℤ) ≤ span F := by exact_mod_cast hL
    have hL0 : (0 : ℤ) < (j * p + w + 1 : ℕ) := by positivity
    apply nativeCut_of_hwd_pred (isConnectedSkew_rotate hF) (by omega)
      (by simpa only [span_rotate] using hL)
    rw [hreflect _ (by omega) (by omega)]
    have he : (span F : ℤ) - 1 - (((j * p + w + 1 : ℕ) : ℤ) - 1) =
        ((M - j - 1 : ℕ) : ℤ) * p + p - 1 := by
      rw [hNZ, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_sub (show 1 ≤ M - j by omega), Nat.cast_sub hj.le]
      ring
    rw [he]
    exact (hpin (M - j - 1) (by omega)).2

/-- Forward transport of the paid marked/private grid to the specified
connected mate, using the same original whole in each cut. -/
theorem ordinary_ribbon_mate_grid_cuts {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    {M p w : ℕ} (hspan : span F = M * p + w) (hp : w < p)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w) :
    OrdinaryRibbonGridCuts H M p w ∧ OrdinaryRibbonGridCuts (rotate H) M p w := by
  have hbefore (j : ℕ) (hj : 0 < j) (hjM : j ≤ M) :
      HasPhysicalSquareCutBefore H (j * p) ∧ HasPhysicalSquareCutBefore (rotate H) (j * p) := by
    have hL : j * p ≤ span F := by
      rw [hspan]
      exact (Nat.mul_le_mul_right _ hjM).trans (Nat.le_add_right _ _)
    exact paired_physical_square_cut_of_whole hF hH hWhole hL (cF.1 j hj hjM) (cFr.1 j hj hjM)
  have hafter (j : ℕ) (hj : j < M) :
      HasPhysicalSquareCutBefore H (j * p + w + 1) ∧
        HasPhysicalSquareCutBefore (rotate H) (j * p + w + 1) := by
    have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hle
    have hL : j * p + w + 1 ≤ span F := by rw [hspan]; omega
    exact paired_physical_square_cut_of_whole hF hH hWhole hL (cF.2 j hj) (cFr.2 j hj)
  exact ⟨⟨fun j hj hjM => (hbefore j hj hjM).1, fun j hj => (hafter j hj).1⟩,
    ⟨fun j hj hjM => (hbefore j hj hjM).2, fun j hj => (hafter j hj).2⟩⟩

section NormalizedWindows

variable {N : ℕ} {K : Type*} [CommRing K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

private theorem ordinary_window_sum {a d : ℕ} (h : a + d ≤ N) (f : Fin N → K)
    (h0 : ∀ i, i.val < a ∨ a + d ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ j : Fin d, f (strideWindow h j) := by
  have hinj : Function.Injective (strideWindow h) := by
    intro i j he
    apply Fin.ext
    have hx := congrArg Fin.val he
    change a + i.val = a + j.val at hx
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).image (strideWindow h), f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h0 i ?_
      by_contra hn
      have hx : i.val - a < d := by omega
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val - a, hx⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
    _ = _ := Finset.sum_image hinj.injOn

/-- A diagonal window of a product uses only its own window, by the genuine
left cut of the right factor and right cut of the left factor. -/
theorem ordinary_window_product (A B : Mat) {a d : ℕ} (h : a + d ≤ N)
    (hr : ordinarySeatCut A (a + d)) (hl : ordinarySeatCut B a) :
    (A * B).submatrix (strideWindow h) (strideWindow h) =
      A.submatrix (strideWindow h) (strideWindow h) *
        B.submatrix (strideWindow h) (strideWindow h) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  apply ordinary_window_sum h
  intro k hk
  rcases hk with hk | hk
  · have hj : a ≤ (strideWindow h j).val := by change a ≤ a + j.val; omega
    rw [hl k _ hk hj, mul_zero]
  · have hi : (strideWindow h i).val < a + d := by
      change a + i.val < a + d
      exact Nat.add_lt_add_left i.isLt _
    rw [hr _ k hi hk, zero_mul]

private theorem geometry_toeplitz_cut (g : ℕ → K) (s : ℕ) :
    ordinarySeatCut (Shields.toeplitzLower g N) s := by
  intro i j hi hj
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

private theorem geometry_cut_mul (A B : Mat) (s : ℕ)
    (hA : ordinarySeatCut A s) (hB : ordinarySeatCut B s) : ordinarySeatCut (A * B) s := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < s
  · rw [hB k j hk hj, mul_zero]
  · rw [hA i k hi (Nat.le_of_not_gt hk), zero_mul]

private theorem ordinary_toeplitz_window (g : ℕ → K) {a d : ℕ} (h : a + d ≤ N) :
    (Shields.toeplitzLower g N).submatrix (strideWindow h) (strideWindow h) =
      Shields.toeplitzLower g d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then g ((a + i.val) - (a + j.val)) else 0) = _
  have hle : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hsub : (a + i.val) - (a + j.val) = i.val - j.val := by omega
  simp only [hle, hsub]

/-- The complete actual window carries the same global creation coefficients,
not a new normalizer solved on the marked head. -/
theorem ordinary_normalized_window (P : Mat) {a d : ℕ} (h : a + d ≤ N)
    (g : ℕ → K) (hg : g 0 = 1) (hl : ordinarySeatCut P a) (hr : ordinarySeatCut P (a + d)) :
    (normalizedInverse (toeplitzGaugeUnit N hg) P).submatrix (strideWindow h) (strideWindow h) =
      normalizedInverse (toeplitzGaugeUnit d hg)
        (P.submatrix (strideWindow h) (strideWindow h)) := by
  let L := Shields.toeplitzLower (Shields.recipCoeff g) N
  let G := Shields.toeplitzLower g N
  change (L * P * G).submatrix (strideWindow h) (strideWindow h) = _
  rw [ordinary_window_product (L * P) G h
    (geometry_cut_mul L P _ (geometry_toeplitz_cut _ _) hr) (geometry_toeplitz_cut _ _),
    ordinary_window_product L P h (geometry_toeplitz_cut _ _) hl]
  change ((Shields.toeplitzLower (Shields.recipCoeff g) N).submatrix _ _) *
    P.submatrix (strideWindow h) (strideWindow h) *
    (Shields.toeplitzLower g N).submatrix _ _ = _
  rw [ordinary_toeplitz_window, ordinary_toeplitz_window]
  rfl

/-- A literally stationary positive interval, in one direction with the same
own multiplier, has a stationary normalized diagonal at every seat in it. -/
theorem ordinary_stationary_positive_window {a b d : ℕ} (ha : a + d ≤ N) (hb : b + d ≤ N)
    (P : Mat) (g : ℕ → K) (hg : g 0 = 1)
    (hla : ordinarySeatCut P a) (hra : ordinarySeatCut P (a + d))
    (hlb : ordinarySeatCut P b) (hrb : ordinarySeatCut P (b + d))
    (hRaw : P.submatrix (strideWindow ha) (strideWindow ha) =
      P.submatrix (strideWindow hb) (strideWindow hb)) (x : Fin d) :
    normalizedInverse (toeplitzGaugeUnit N hg) P (strideWindow ha x) (strideWindow ha x) =
      normalizedInverse (toeplitzGaugeUnit N hg) P (strideWindow hb x) (strideWindow hb x) := by
  have he := (ordinary_normalized_window P ha g hg hla hra).trans
    ((congrArg (normalizedInverse (toeplitzGaugeUnit d hg)) hRaw).trans
      (ordinary_normalized_window P hb g hg hlb hrb).symm)
  exact congrArg (fun A : Matrix (Fin d) (Fin d) K => A x x) he

end NormalizedWindows

section ActualInverse

variable {N r : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) CohField

/-- The ambient raw inverse inherits the literal square cut of its actual
matched flags. The claim does not set the lower crossing to zero. -/
theorem ordinary_raw_cut_of_square_flags (rows cols : Fin r ↪ Fin N)
    (B : Matrix (Fin r) (Fin r) CohField)
    (hInv : B * (physicalRawMatrix N).submatrix rows cols = 1)
    (L : ℕ) (hCut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L) :
    ordinarySeatCut (embeddedNegativeInverse rows cols B) L := by
  let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
  let A := cutRawMatrix raw (fun i => (rows i).val) (fun i => (cols i).val)
  have hA : A = (physicalRawMatrix N).submatrix rows cols := by
    apply Matrix.ext
    intro i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hBA : B * A = 1 := by rw [hA]; exact hInv
  have hB : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hBA)
  have hsplit := full_inverse_reindexed_at_cut raw
    (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h)
      (fun i => (rows i).val) (fun i => (cols i).val) L hCut hu
  have hEntry (i j : Fin r) (hi : (cols i).val < L) (hj : L ≤ (rows j).val) : B i j = 0 := by
    let i₀ : BeforeCut (fun k => (rows k).val) L := ⟨i, (hCut i).mpr hi⟩
    let j₀ : FromCut (fun k => (rows k).val) L := ⟨j, not_lt.mpr hj⟩
    have hz := congrFun (congrFun hsplit (Sum.inl i₀)) (Sum.inr j₀)
    change A⁻¹ i j = 0 at hz
    rwa [hB] at hz
  intro x y hx hy
  change (-(((1 : Mat).submatrix cols id).transpose * B * (1 : Mat).submatrix rows id)) x y = 0
  rw [Matrix.neg_apply, neg_eq_zero, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : x = cols i
  · suffices hs : (B * (1 : Mat).submatrix rows id) i y = 0 by rw [hs, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : rows j = y
    · rw [hEntry i j (by rwa [← hi]) (by rwa [hj]), zero_mul]
    · change B i j * (1 : Mat) (rows j) y = 0
      rw [Matrix.one_apply_ne hj, mul_zero]
  · change (1 : Mat) x (cols i) * (B * (1 : Mat).submatrix rows id) i y = 0
    rw [Matrix.one_apply_ne hi, zero_mul]

/-- Literal physical cuts also hold in the unchanged whole's own gauge. -/
theorem ordinary_normalized_cut_of_square_flags (rows cols : Fin r ↪ Fin N)
    (B : Matrix (Fin r) (Fin r) CohField)
    (hInv : B * (physicalRawMatrix N).submatrix rows cols = 1)
    (L : ℕ) (hCut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
    (g : ℕ → CohField) (hg : g 0 = 1) :
    ordinarySeatCut (normalizedInverse (toeplitzGaugeUnit N hg)
      (embeddedNegativeInverse rows cols B)) L :=
  ordinary_seat_cut_normalize _ L g hg (ordinary_raw_cut_of_square_flags rows cols B hInv L hCut)

/-- The physical normalized inverse of an unchanged diagram has the cut
proved on its translation-normalized proper flags. -/
theorem ordinary_cell_profile_q_cut {N : ℕ} (D : Diagram)
    (hN : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (L : ℕ)
    (hcut : HasPhysicalSquareCutBefore D L) :
    let S := (cellProfile D).2
    let r := wholeProperRows S hN
    let c := wholeProperCols S hN
    let A := wholeProperInverse S
    let P := embeddedNegativeInverse r c A
    let g := creationColumn P (physicalRawMatrix (N + 1)) (Pi.single 0 1)
    ordinarySeatCut (normalizedInverse
      (toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
        (embedded_creation_coefficient_zero r c A (whole_proper_cols_ne_zero S hN))) P) L := by
  let S := (cellProfile D).2
  let W := profileBetaDiagram S
  let r := wholeProperRows S hN
  let c := wholeProperCols S hN
  have hposR (i : Fin (cellProfile D).1) : (r i).val = rowPos W i := by
    have he := SkewCoframeRigidity.Coframe.rowPos_cast W i
    change (rowPos W i : ℤ) = wholeProperRowFlags S i - S.zeta (Fin.last _) at he
    rw [S.zeta_last, sub_zero] at he
    exact_mod_cast (whole_proper_row_int S hN i).trans he.symm
  have hposC (i : Fin (cellProfile D).1) : (c i).val = colPos W i := by
    have he := SkewCoframeRigidity.Coframe.colPos_cast W i
    change (colPos W i : ℤ) = wholeProperColFlags S i - S.zeta (Fin.last _) at he
    rw [S.zeta_last, sub_zero] at he
    exact_mod_cast (whole_proper_col_int S hN i).trans he.symm
  have hh : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := by
    intro i
    change (r i).val < L ↔ (c i).val < L
    rw [hposR i, hposC i]
    exact hcut i
  dsimp only
  exact ordinary_normalized_cut_of_square_flags r c _ (whole_proper_inverse_laws S hN).2
    L hh _ _

/-- The negative monic connected corners possible at the greatest crossing
span have a nonzero paired sum if either is present. This remains true when
the two affine monics have exactly the same root. -/
theorem ordinary_greatest_corner_ne_zero {v : ℕ} {a b : CohField}
    (ha : IsMonicCutResponse v a) (hb : IsMonicCutResponse v b) (hSome : a ≠ 0 ∨ b ≠ 0) :
    a + b ≠ 0 := by
  intro he
  rcases ha with ha | ⟨x, hx, hx0, ha⟩
  · rw [ha, zero_add] at he
    exact hSome.elim (fun h => h ha) (fun h => h he)
  rcases hb with hb | ⟨y, hy, hy0, hb⟩
  · rw [hb, add_zero] at he
    exact hSome.elim (fun h => h he) (fun h => h hb)
  rw [ha, hb] at he
  have hsum : (cohLetters v + x) + (cohLetters v + y) = 0 := by
    have hh := congrArg (fun z => z * ((cohLetters v + x) * (cohLetters v + y))) he
    field_simp [hx0, hy0] at hh
    linear_combination -hh
  have hh := congrArg (letterDeriv v) hsum
  simp only [map_add, map_zero, letterDeriv_apply_letter, hx, hy, ite_eq_left rfl, add_zero] at hh
  norm_num at hh

/-- The extreme northeast coordinate at maximal crossing span is unchanged
by either lower triangular Toeplitz multiplier. The hypothesis names only
the larger entries that could feed this coordinate. -/
theorem ordinary_max_crossing_slot {x y : Fin N} (P : Mat) (g : ℕ → CohField) (hg : g 0 = 1)
    (hMax : ∀ i j : Fin N, i ≤ x → y ≤ j → (i < x ∨ y < j) → P i j = 0) :
    normalizedInverse (toeplitzGaugeUnit N hg) P x y = P x y := by
  let L := Shields.toeplitzLower (Shields.recipCoeff g) N
  let G := Shields.toeplitzLower g N
  change (L * P * G) x y = _
  have hLP (j : Fin N) (hj : y ≤ j) : (L * P) x j = P x j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [L]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [hMax i j hlt.le hj (Or.inl hlt), mul_zero]
      · have hn : ¬ i.val ≤ x.val := not_le_of_gt (Fin.lt_def.mp hgt)
        simp [L, hn]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [G, hg, hLP y le_rfl]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hn : ¬ y.val ≤ j.val := not_le_of_gt (Fin.lt_def.mp hlt)
      simp [G, hn]
    · rw [hLP j hgt.le, hMax x j le_rfl hgt.le (Or.inr hgt), zero_mul]
  · simp

/-- The actual greatest-corner cancellation step of `rs:private-square-cuts`.
At the selected slot the two reference rectangles vanish. If the crossing
forest puts a negative monic at one side and either a negative monic or zero
at the other, the normalized whole comparison is contradictory. -/
theorem ordinary_greatest_crossing_contradiction {x y : Fin N} {v : ℕ}
    (Pm Pp Qm Qp : Mat) (gm gp : ℕ → CohField) (hgm : gm 0 = 1) (hgp : gp 0 = 1)
    (hm : ∀ i j : Fin N, i ≤ x → y ≤ j → (i < x ∨ y < j) → Pm i j = 0)
    (hp : ∀ i j : Fin N, i ≤ x → y ≤ j → (i < x ∨ y < j) → Pp i j = 0)
    (hWhole : normalizedInverse (toeplitzGaugeUnit N hgm) Pm +
      normalizedInverse (toeplitzGaugeUnit N hgp) Pp = Qm + Qp)
    (hzM : Qm x y = 0) (hzP : Qp x y = 0)
    (hM : IsMonicCutResponse v (Pm x y)) (hP : IsMonicCutResponse v (Pp x y))
    (hSome : Pm x y ≠ 0 ∨ Pp x y ≠ 0) : False := by
  have he := congrArg (fun Q : Mat => Q x y) hWhole
  simp only [Matrix.add_apply, ordinary_max_crossing_slot Pm gm hgm hm,
    ordinary_max_crossing_slot Pp gp hgp hp, hzM, hzP, add_zero] at he
  exact ordinary_greatest_corner_ne_zero hM hP hSome he

end ActualInverse

section MatchedWindow

variable {N : ℕ} {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin N) (Fin N) K
local notation "Sel" => fun e => Matrix.submatrix (1 : Mat) e id
local notation "Inc" => fun e => Matrix.submatrix (1 : Mat) id e

private theorem geometry_select {I J : Type*} (e : I → Fin N) (A : Matrix (Fin N) J K) :
    Sel e * A = A.submatrix e id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl (Fin N)) A

private theorem geometry_include {I J : Type*} (A : Matrix J (Fin N) K) (e : I → Fin N) :
    A * Inc e = A.submatrix id e := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl (Fin N)) e A

private theorem geometry_raw_on_flags {I C : Type*} (r : I → Fin N) (c : C → Fin N)
    (A : Mat) : Sel r * A * Inc c = A.submatrix r c := by
  simp only [geometry_select, geometry_include, Matrix.submatrix_submatrix, Function.comp_id,
    Function.id_comp]

private theorem geometry_embedded_sandwich {I C : Type*} [Fintype I] [Fintype C]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (B : Matrix C I K) :
    embeddedNegativeInverse r c B = -(Inc c * B * Sel r) := by
  change -((Sel c).transpose * B * Sel r) = _
  rw [Matrix.transpose_submatrix, Matrix.transpose_one]

private theorem geometry_embedded_output_zero {I C : Type*} [Fintype I] [Fintype C]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (B : Matrix C I K)
    (i j : Fin N) (hi : i ∉ Set.range c) : embeddedNegativeInverse r c B i j = 0 := by
  rw [geometry_embedded_sandwich, Matrix.mul_assoc, Matrix.neg_apply, neg_eq_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : (Inc c : Matrix (Fin N) C K) i k = 0 :=
    Matrix.one_apply_ne (fun he => hi ⟨k, he.symm⟩)
  change (Inc c : Matrix (Fin N) C K) i k * (B * Sel r) k j = 0
  rw [h, zero_mul]

private theorem geometry_raw_embedded_row {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (B : Matrix C I K) (H : Mat)
    (hB : H.submatrix r c * B = 1) (i : I) (j : Fin N) :
    (H * embeddedNegativeInverse r c B) (r i) j = -(1 : Mat) (r i) j := by
  have h : Sel r * (H * embeddedNegativeInverse r c B) = -Sel r := by
    rw [geometry_embedded_sandwich, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((Sel r * H * Inc c) * B) * Sel r := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [geometry_raw_on_flags, hB, Matrix.one_mul]
  rw [geometry_select] at h
  exact congrArg (fun X : Matrix I (Fin N) K => X i j) h

private theorem geometry_output_projection {C : Type*} [Fintype C] (c : C ↪ Fin N)
    (A : Mat) (hs : ∀ i ∉ Set.range c, ∀ j, A i j = 0) : Inc c * (Sel c * A) = A := by
  apply Matrix.ext
  intro i j
  rw [geometry_select, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨k, rfl⟩ := hi
    rw [Finset.sum_eq_single k]
    · change (1 : Mat) (c k) (c k) * A (c k) j = A (c k) j
      rw [Matrix.one_apply_eq, one_mul]
    · intro l _ hl
      have hkl : c k ≠ c l := fun he => hl (c.injective he).symm
      simp [hkl]
    · simp
  · rw [hs i hi j]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : (Inc c : Matrix (Fin N) C K) i k = 0 :=
      Matrix.one_apply_ne (fun he => hi ⟨k, he.symm⟩)
    change (Inc c : Matrix (Fin N) C K) i k * A (c k) j = 0
    rw [hz, zero_mul]

private theorem geometry_embedded_unique {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (H P : Mat) (A : Matrix C I K)
    (hA : A * H.submatrix r c = 1)
    (hSupport : ∀ i ∉ Set.range c, ∀ j, P i j = 0)
    (hSolve : ∀ i j, (H * P) (r i) j = -(1 : Mat) (r i) j) :
    P = embeddedNegativeInverse r c A := by
  have hproj := geometry_output_projection c P hSupport
  have hS : Sel r * (H * P) = -Sel r := by
    rw [geometry_select]
    apply Matrix.ext
    intro i j
    exact hSolve i j
  have he : H.submatrix r c * (Sel c * P) = -Sel r := calc
    _ = Sel r * (H * (Inc c * (Sel c * P))) := by
      rw [← geometry_raw_on_flags]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hproj, hS]
  have hh : Sel c * P = -(A * Sel r) := calc
    _ = A * (H.submatrix r c * (Sel c * P)) := by
      rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    _ = _ := by rw [he, Matrix.mul_neg]
  calc
    _ = Inc c * (Sel c * P) := hproj.symm
    _ = _ := by rw [hh, Matrix.mul_neg, geometry_embedded_sandwich, Matrix.mul_assoc]

/-- With the actual translated flag lists on a genuinely cut window, the
compressed whole inverse is the embedded inverse of that very local board. -/
theorem ordinary_window_embedded_inverse {a d : ℕ} (h : a + d ≤ N)
    {I C I' C' : Type*} [Fintype I] [Fintype C] [Fintype I'] [Fintype C'] [DecidableEq I]
    [DecidableEq C'] (r : I ↪ Fin N) (c : C ↪ Fin N) (B : Matrix C I K)
    (r' : I' ↪ Fin d) (c' : C' ↪ Fin d) (A : Matrix C' I' K) (H : Mat)
    (hB : H.submatrix r c * B = 1)
    (hA : A * (H.submatrix (strideWindow h) (strideWindow h)).submatrix r' c' = 1)
    (hCutP : ordinarySeatCut (embeddedNegativeInverse r c B) a)
    (hCutH : ordinarySeatCut H (a + d))
    (hr : ∀ i, strideWindow h i ∈ Set.range r ↔ i ∈ Set.range r')
    (hc : ∀ i, strideWindow h i ∈ Set.range c ↔ i ∈ Set.range c') :
    (embeddedNegativeInverse r c B).submatrix (strideWindow h) (strideWindow h) =
      embeddedNegativeInverse r' c' A := by
  let P := embeddedNegativeInverse r c B
  let win := strideWindow h
  apply geometry_embedded_unique r' c' (H.submatrix win win) (P.submatrix win win) A hA
  · intro i hi j
    exact geometry_embedded_output_zero r c B (win i) (win j) (fun he => hi ((hc i).mp he))
  · intro i j
    obtain ⟨k, hk⟩ := (hr (r' i)).mpr (Set.mem_range_self i)
    have he := congrArg (fun Q : Matrix (Fin d) (Fin d) K => Q (r' i) j)
      (ordinary_window_product H P h hCutH hCutP)
    rw [← he]
    change (H * P) (strideWindow h (r' i)) (strideWindow h j) = _
    rw [← hk, geometry_raw_embedded_row r c B H hB]
    have hinj : Function.Injective win := by
      intro x y he'
      apply Fin.ext
      have hk' := congrArg Fin.val he'
      change a + x.val = a + y.val at hk'
      omega
    rw [hk]
    apply congrArg Neg.neg
    change (1 : Matrix (Fin N) (Fin N) K) (win (r' i)) (win j) =
      (1 : Matrix (Fin d) (Fin d) K) (r' i) j
    by_cases hij : r' i = j
    · rw [hij, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have hneq : win (r' i) ≠ win j := fun eq => hij (hinj eq)
      rw [Matrix.one_apply_ne hneq, Matrix.one_apply_ne hij]

end MatchedWindow

section DriverAssembly

open MvPolynomial

/-- The integral positive letters in the unchanged physical coframe field. -/
noncomputable def ordinaryPhysicalBiasEval : MvPolynomial ℕ+ ℤ →+* CohField :=
  (algebraMap CohRing CohField).comp
    ((MvPolynomial.rename (fun i : ℕ+ => (i : ℕ)) : MvPolynomial ℕ+ ℚ →ₐ[ℚ] CohRing).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom ℚ)))

theorem ordinary_physical_bias_eval_injective : Function.Injective ordinaryPhysicalBiasEval :=
  (IsFractionRing.injective CohRing CohField).comp
    ((MvPolynomial.rename_injective (fun i : ℕ+ => (i : ℕ)) Subtype.val_injective).comp
      (MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))))

private theorem ordinary_physical_bias_raw_atom {w : ℕ} (i : Fin (w + 1)) :
    ordinaryPhysicalBiasEval (biasFixUnit w (X i)) = physicalLetters i.val := by
  rw [biasFixUnit, MvPolynomial.eval₂Hom_X']
  by_cases h : 0 < i.val
  · rw [dite_eq_left h, physicalLetters, ite_eq_right (Nat.ne_of_gt h)]
    let k : ℕ+ := ⟨i.val, h⟩
    have he : MvPolynomial.rename (fun j : ℕ+ => (j : ℕ))
        (MvPolynomial.map (Int.castRingHom ℚ) (X k : MvPolynomial ℕ+ ℤ)) =
        (X (k : ℕ) : CohRing) := by
      rw [MvPolynomial.map_X, MvPolynomial.rename_X]
    exact congrArg (algebraMap CohRing CohField) he
  · have hz : i.val = 0 := by omega
    rw [dite_eq_right h, map_one, physicalLetters, ite_eq_left hz]

/-- Translation to a driver window uses the same tied raw variables and the
same fixed unit, not a second polynomial alphabet. -/
theorem ordinary_physical_raw_window {N a w : ℕ} (h : a + (w + 1) ≤ N) :
    (physicalRawMatrix N).submatrix (strideWindow h) (strideWindow h) =
      (biasIntegralRaw w).map ordinaryPhysicalBiasEval := by
  rw [physicalRawMatrix, ordinary_toeplitz_window]
  apply Matrix.ext
  intro i j
  by_cases hji : j.val ≤ i.val
  · let k : Fin (w + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Shields.toeplitzLower_apply, ite_eq_left hji, Matrix.map_apply, biasIntegralRaw,
      biasCoframeMatrix, Shields.toeplitzLower_apply, ite_eq_left hji, columnCoefficients,
      dite_eq_left k.isLt]
    exact (ordinary_physical_bias_raw_atom k).symm
  · simp [hji, biasIntegralRaw, biasCoframeMatrix]

/-- The original creation column on the first cut window is the creation
column of that complete retained square. The initial unit is unchanged. -/
theorem ordinary_first_window_creation {N w : ℕ}
    {K : Type*} [CommRing K] (P H : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (h : 0 + (w + 1) ≤ N + 1) (hc : ordinarySeatCut P (w + 1)) :
    creationColumn P H (Pi.single 0 1) ∘ strideWindow h =
      creationColumn (P.submatrix (strideWindow h) (strideWindow h))
        (H.submatrix (strideWindow h) (strideWindow h)) (Pi.single 0 1) := by
  have hzero : strideWindow h (0 : Fin (w + 1)) = (0 : Fin (N + 1)) := Fin.ext rfl
  have hl : ordinarySeatCut H 0 := fun _ _ hn _ => (Nat.not_lt_zero _ hn).elim
  have hc' : ordinarySeatCut P (0 + (w + 1)) := by simpa only [zero_add] using hc
  have hp := ordinary_window_product P H h hc' hl
  funext i
  have he := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) K => A i 0) hp
  change (P * H) (strideWindow h i) (strideWindow h 0) =
    (P.submatrix (strideWindow h) (strideWindow h) *
      H.submatrix (strideWindow h) (strideWindow h)) i 0 at he
  rw [hzero] at he
  let e : Fin (N + 1) → K := Pi.single 0 1
  let el : Fin (w + 1) → K := Pi.single 0 1
  change e (strideWindow h i) + (P *ᵥ (H *ᵥ e)) (strideWindow h i) =
    el i + ((P.submatrix (strideWindow h) (strideWindow h)) *ᵥ
      ((H.submatrix (strideWindow h) (strideWindow h)) *ᵥ el)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change e (strideWindow h i) + ((P * H) *ᵥ Pi.single 0 1) (strideWindow h i) =
    el i + ((P.submatrix (strideWindow h) (strideWindow h) *
      H.submatrix (strideWindow h) (strideWindow h)) *ᵥ Pi.single 0 1) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.col, Matrix.transpose_apply, he]
  by_cases hi : i = 0
  · subst i
    simp [e, el, hzero]
  · have hz : strideWindow h i ≠ 0 := fun h' => hi (Fin.ext (by
        have hval := congrArg Fin.val h'
        change 0 + i.val = (0 : Fin (N + 1)).val at hval
        simpa only [zero_add, Fin.val_zero] using hval))
    simp [e, el, hi, hz]

private theorem ordinary_board_eval_inv {w n : ℕ} (D : BiasBoard w n) :
    IsUnit (D.integralMatrix.map ordinaryPhysicalBiasEval).det := by
  have he : (D.integralMatrix.map ordinaryPhysicalBiasEval).det =
      ordinaryPhysicalBiasEval D.integralMatrix.det := (ordinaryPhysicalBiasEval.map_det _).symm
  rw [he, isUnit_iff_ne_zero]
  intro hn
  have hz : D.integralMatrix.det = 0 :=
    ordinary_physical_bias_eval_injective (hn.trans ordinaryPhysicalBiasEval.map_zero.symm)
  exact D.integralMatrix_det_mod_two (by rw [hz, map_zero])

/-- An actual positive block with a literally repeated complete row/column
profile supplies a stationary normalized diagonal on every repeated band.
The raw inverse equality is derived from the translated retained lists. -/
theorem ordinary_repeated_positive_block_diagonal
    {N w n r M : ℕ} (rows cols : Fin r ↪ Fin N) (B : Matrix (Fin r) (Fin r) CohField)
    (hAB : (physicalRawMatrix N).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix N).submatrix rows cols = 1)
    (g : ℕ → CohField) (hg : g 0 = 1) (start : Fin M → ℕ)
    (hW : ∀ j, start j + (w + 1) ≤ N) (D : BiasBoard w n)
    (hl : ∀ j, HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (start j))
    (hr : ∀ j, HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val)
      (start j + (w + 1)))
    (hrows : ∀ j i, strideWindow (hW j) i ∈ Set.range rows ↔ i ∈ Set.range D.rows)
    (hcols : ∀ j i, strideWindow (hW j) i ∈ Set.range cols ↔ i ∈ Set.range D.cols)
    (seat : Fin (w + 1)) (i j : Fin M) :
    let Q := normalizedInverse (toeplitzGaugeUnit N hg) (embeddedNegativeInverse rows cols B)
    Q (strideWindow (hW i) seat) (strideWindow (hW i) seat) =
      Q (strideWindow (hW j) seat) (strideWindow (hW j) seat) := by
  let H := physicalRawMatrix N
  let P := embeddedNegativeInverse rows cols B
  let r' : Fin n ↪ Fin (w + 1) := ⟨D.rows, D.rows_strict.injective⟩
  let c' : Fin n ↪ Fin (w + 1) := ⟨D.cols, D.cols_strict.injective⟩
  let A := (D.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹
  have lcut (k : Fin M) : ordinarySeatCut P (start k) :=
    ordinary_raw_cut_of_square_flags rows cols B hBA _ (hl k)
  have rcut (k : Fin M) : ordinarySeatCut P (start k + (w + 1)) :=
    ordinary_raw_cut_of_square_flags rows cols B hBA _ (hr k)
  have hlocal (k : Fin M) :
      P.submatrix (strideWindow (hW k)) (strideWindow (hW k)) =
        embeddedNegativeInverse r' c' A := by
    have he : (H.submatrix (strideWindow (hW k)) (strideWindow (hW k))).submatrix r' c' =
        D.integralMatrix.map ordinaryPhysicalBiasEval := by
      rw [ordinary_physical_raw_window (hW k)]
      rfl
    have hInv : A * (H.submatrix (strideWindow (hW k)) (strideWindow (hW k))).submatrix r' c' =
        1 := by
      rw [he]
      exact Matrix.nonsing_inv_mul _ (ordinary_board_eval_inv D)
    exact ordinary_window_embedded_inverse (hW k) rows cols B r' c' A H hAB hInv (lcut k)
      (geometry_toeplitz_cut physicalLetters _) (hrows k) (hcols k)
  exact ordinary_stationary_positive_window (hW i) (hW j) P g hg
    (lcut i) (rcut i) (lcut j) (rcut j) ((hlocal i).trans (hlocal j).symm) seat

/-- Match the actual driver block to the actual local marked inverse using
only genuine cut flags and the translated retained cap/head flags. Its gauge
is the restriction of the true global cap solve. -/
theorem ordinary_driver_window_of_whole_flags {N w m n r : ℕ}
    (rows cols : Fin r ↪ Fin (N + 1)) (B : Matrix (Fin r) (Fin r) CohField)
    (hcols : ∀ i, cols i ≠ 0) (ell : ℕ)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (hc : 0 + (w + 1) ≤ N + 1) (hh : ell + (w + 1) ≤ N + 1)
    (cutC : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (w + 1))
    (cutL : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) ell)
    (cutR : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (ell + (w + 1)))
    (L : BiasLocalRead w m n)
    (cr : ∀ i, strideWindow hc i ∈ Set.range rows ↔ i ∈ Set.range L.cap.rows)
    (cc : ∀ i, strideWindow hc i ∈ Set.range cols ↔ i ∈ Set.range L.cap.cols)
    (hr : ∀ i, strideWindow hh i ∈ Set.range rows ↔ i ∈ Set.range L.head.rows)
    (hcol : ∀ i, strideWindow hh i ∈ Set.range cols ↔ i ∈ Set.range L.head.cols) :
    let P := embeddedNegativeInverse rows cols B
    let g := creationColumn P (physicalRawMatrix (N + 1)) (Pi.single 0 1)
    let Q := normalizedInverse
      (toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
        (embedded_creation_coefficient_zero rows cols B hcols)) P
    Q.submatrix (strideWindow hh) (strideWindow hh) = L.normalizedHead ordinaryPhysicalBiasEval := by
  let H := physicalRawMatrix (N + 1)
  let P := embeddedNegativeInverse rows cols B
  let g := creationColumn P H (Pi.single 0 1)
  let coeff := columnCoefficients g
  have hcoef : coeff 0 = 1 := embedded_creation_coefficient_zero rows cols B hcols
  change (normalizedInverse (toeplitzGaugeUnit (N + 1) hcoef) P).submatrix
    (strideWindow hh) (strideWindow hh) = _
  have hPC := ordinary_raw_cut_of_square_flags rows cols B hBA _ cutC
  have hPL := ordinary_raw_cut_of_square_flags rows cols B hBA _ cutL
  have hPR := ordinary_raw_cut_of_square_flags rows cols B hBA _ cutR
  have hHL (s : ℕ) : ordinarySeatCut H s := geometry_toeplitz_cut physicalLetters s
  have local_raw {a : ℕ} (h : a + (w + 1) ≤ N + 1) :
      H.submatrix (strideWindow h) (strideWindow h) =
        (biasIntegralRaw w).map ordinaryPhysicalBiasEval := ordinary_physical_raw_window h
  have pinverse {k a : ℕ} (D : BiasBoard w k) (h : a + (w + 1) ≤ N + 1)
      (hCut : ordinarySeatCut P a) (hR : ∀ i, strideWindow h i ∈ Set.range rows ↔
        i ∈ Set.range D.rows) (hC : ∀ i, strideWindow h i ∈ Set.range cols ↔
        i ∈ Set.range D.cols) :
      P.submatrix (strideWindow h) (strideWindow h) = D.embeddedInverse ordinaryPhysicalBiasEval := by
    let r' : Fin k ↪ Fin (w + 1) := ⟨D.rows, D.rows_strict.injective⟩
    let c' : Fin k ↪ Fin (w + 1) := ⟨D.cols, D.cols_strict.injective⟩
    have he : (H.submatrix (strideWindow h) (strideWindow h)).submatrix r' c' =
        D.integralMatrix.map ordinaryPhysicalBiasEval := by
      rw [local_raw h]
      rfl
    have hinv : (D.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹ *
        (H.submatrix (strideWindow h) (strideWindow h)).submatrix r' c' = 1 := by
      rw [he]
      exact Matrix.nonsing_inv_mul _ (ordinary_board_eval_inv D)
    exact ordinary_window_embedded_inverse h rows cols B r' c' _ H hAB hinv
      hCut (hHL _) hR hC
  have hpC := pinverse L.cap hc (fun _ _ h => (Nat.not_lt_zero _ h).elim) cr cc
  have hpH := pinverse L.head hh hPL hr hcol
  have hg : g ∘ strideWindow hc = L.cap.capCreation ordinaryPhysicalBiasEval := by
    change creationColumn P H (Pi.single 0 1) ∘ strideWindow hc = _
    rw [ordinary_first_window_creation P H hc hPC, hpC, local_raw hc]
    rfl
  let localCoeff := columnCoefficients (L.cap.capCreation ordinaryPhysicalBiasEval)
  have hcEq (i : Fin (w + 1)) : coeff i.val = localCoeff i.val := by
    have hi : i.val < N + 1 := by have := i.isLt; omega
    simp only [coeff, localCoeff, columnCoefficients, dite_eq_left hi, dite_eq_left i.isLt]
    have hEq : strideWindow hc i = (⟨i.val, hi⟩ : Fin (N + 1)) :=
      Fin.ext (Nat.zero_add _)
    simpa only [Function.comp_apply, hEq] using congrFun hg i
  have hcoef' : localCoeff 0 = 1 := (hcEq 0).symm.trans hcoef
  have hG : toeplitzGaugeUnit (w + 1) hcoef = toeplitzGaugeUnit (w + 1) hcoef' := by
    apply Units.ext
    change Shields.toeplitzLower coeff (w + 1) = Shields.toeplitzLower localCoeff (w + 1)
    apply Matrix.ext
    intro i j
    simp only [Shields.toeplitzLower_apply,
      hcEq ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩]
  rw [ordinary_normalized_window P hh coeff hcoef hPL hPR, hpH, hG]
  rfl

end DriverAssembly

end SkewRestorationBash
