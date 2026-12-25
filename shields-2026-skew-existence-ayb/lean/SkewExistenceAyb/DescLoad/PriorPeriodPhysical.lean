/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorTransfer
import SkewExistenceAyb.ForceInputs.Witness
import Batteries.Tactic.OpenPrivate

/-!
# The prior transfer at placed pairs

In `subsec:charge-derivative` the lost addresses `h = -l`, `e < l < n + i`, carry the offsets
`i - l` and `l - n - e`. Reflection exchanges the two. When both are negative,
`eq:incoming-functional` on the two facing diagrams kills the visible sum. The address `l = i` is
not on a tested class, and `l = n + e` is restored by a mean. What remains are addresses
`e < l < i` with an offset off the `z`-grid.

**Differs from the paper's route.** `eq:incoming-functional` is taken from `incoming_functional`,
which asks the windows after the two placements to carry equal boundary sets (`Placed`). The paper
compares the two ends through an inclusion of masks instead.
-/

namespace SkewExistenceAyb.DescLoad

open private twoBumps_connected span_twoBumps from SkewExistenceAyb.ForceInputs.Witness

open Finset SkewGluing SkewExistenceAyb.Slab SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.ClosingColumn SkewExistenceAyb.LastColumn SkewExistenceAyb.Forces

section Lists

variable {K : Type*} [Field K] [CharZero K] {b : ℕ} [NeZero b] {Q : ℕ → ZMod b → K} {w : ℕ → K}
  {d c e i z D n : ℕ} {J : Finset ℕ} {A R : ℕ → ℕ}

omit [CharZero K] [NeZero b] in
/-- The visible part of `eq:post-split` takes equal values at the lost addresses `-l`, `-l'` with
`l + l' = n + i + e`: skew reflection exchanges the offsets `i - l` and `l - n - e`. -/
theorem visiblePart_reflect (lists : SlabLists b d c e Q) (site : PostSite w c n J A R)
    (top : c + n + i < b) {l l' : ℕ} (el : e < l) (li : l < n + i) (sum : l + l' = n + i + e) :
    visiblePart Q w J A R (c + n) n i (-(l : ZMod b))
      = visiblePart Q w J A R (c + n) n i (-(l' : ZMod b)) := by
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have row := site.row j hj
  have np := site.n_pos
  set g := R j + n + i with hg
  have gb : g < b := by omega
  have refl : ∀ m m' : ℕ, m + m' = n + i + e → m < g →
      Q g (-(m' : ZMod b) + (A j : ZMod b)) = -Q g (-(m : ZMod b)) := by
    intro m m' hm mg
    have s := lists.skew g (-(m : ZMod b)) (by omega) gb (by
      rintro ⟨h0, h1⟩
      have : (g : ZMod b) = (m : ZMod b) := by
        rw [Int.cast_add, Int.cast_natCast, ← h1] at h0
        linear_combination h0
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt gb,
        Nat.mod_eq_of_lt (mg.trans gb)] at this
      omega)
    rw [← s]
    congr 1
    have hc : (A j : ZMod b) + (R j : ZMod b) = (c : ZMod b) := by rw [← Nat.cast_add, row]
    have hs : (m : ZMod b) + (m' : ZMod b) = (n : ZMod b) + i + e := by
      rw [← Nat.cast_add, hm, Nat.cast_add, Nat.cast_add]
    rw [hg]
    push_cast
    linear_combination hc - hs
  unfold delta
  rw [refl l' l (by omega) (by omega), refl l l' sum (by omega)]
  ring

omit [CharZero K] [NeZero b] in
/-- The visible losses of `subsec:charge-derivative` follow from two ranges: `i < l < n + e`, where
both offsets are negative, and `e < l < i`. The addresses `n + e < l` reflect into the second, and
`l = i` is met by no tested class. -/
theorem visible_loss_of_ranges (lists : SlabLists b d c e Q) (site : PostSite w c n J A R)
    (top : c + n + i < b)
    (inner : ∀ l, e < l → i < l → l < n + e → l < n + i →
      visiblePart Q w J A R (c + n) n i (-(l : ZMod b)) = 0)
    (low : ∀ l, e < l → l < i → l ≠ n + e →
      (i : ZMod b) - l ∉ Slab.H b z ∨ (l : ZMod b) - n - e ∉ Slab.H b z →
      visiblePart Q w J A R (c + n) n i (-(l : ZMod b)) = 0)
    (l : ℕ) (el : e < l) (li : l < n + i) (edge : l ≠ n + e)
    (tested : (i : ZMod b) - l ∉ Slab.H b z) :
    visiblePart Q w J A R (c + n) n i (-(l : ZMod b)) = 0 := by
  have li' : l ≠ i := by
    rintro rfl
    exact tested (by rw [sub_self]; exact zero_mem _)
  rcases lt_or_gt_of_ne li' with below | above
  · exact low l el below edge (Or.inl tested)
  rcases lt_or_gt_of_ne edge with near | far
  · exact inner l el above near li
  have sum : l + (n + i + e - l) = n + i + e := by omega
  rw [visiblePart_reflect lists site top el li sum]
  refine low _ (by omega) (by omega) (by omega) (Or.inr fun off => tested ?_)
  have cast : (l : ZMod b) + (n + i + e - l : ℕ) = (n : ZMod b) + i + e := by
    rw [← Nat.cast_add, sum, Nat.cast_add, Nat.cast_add]
  convert off using 1
  linear_combination -cast

end Lists

/-! ### Placed pairs of diagrams -/

/-- The data of `eq:incoming-functional` for one diagram: two placements `s₁`, `s₂` preceded by
equal blocks of `q + 1` positions, cut off on both sides, and followed by equal windows of length
`m`, of total excess one and weak, which carry the left unit. -/
structure Placed {X : Diagram} {N : ℕ} (hX : IsConnectedSkew X) (s₁ s₂ q m : ℕ) : Prop where
  room₁ : q + 1 < s₁
  room₂ : q + 1 < s₂
  cut₁₀ : IsCut X (s₁ - q - 2)
  cut₁₁ : IsCut X (s₁ - 1)
  cut₂₀ : IsCut X (s₂ - q - 2)
  cut₂₁ : IsCut X (s₂ - 1)
  blockS : gapS X (s₁ - q - 1) q = gapS X (s₂ - q - 1) q
  blockP : gapP X (s₁ - q - 1) q = gapP X (s₂ - q - 1) q
  windowS : gapS X s₁ m = gapS X s₂ m
  windowP : gapP X s₁ m = gapP X s₂ m
  total : (gapS X s₁ m).card = (gapP X s₁ m).card + 1
  weak : ∀ k, ((gapP X s₁ m).filter (· ≤ k)).card ≤ ((gapS X s₁ m).filter (· ≤ k)).card
  unit : SkewExistenceAyb.vec m (uS hX) ∈ homog (gapS X s₁ m) (gapP X s₁ m)
  end₁ : s₁ + m < N
  end₂ : s₂ + m < N

/-- `eq:incoming-functional` at a placed pair. -/
theorem Placed.entry_eq {X : Diagram} {N s₁ s₂ q m k p : ℕ} {hX : IsConnectedSkew X}
    (P : Placed (N := N) hX s₁ s₂ q m) (hN : span X = N) (k0 : 0 < k) (km : k ≤ m)
    (p0 : 0 < p) (pq : p ≤ q + 1) :
    kernelEntry hX hN (s₁ + k) (s₁ - p) = kernelEntry hX hN (s₂ + k) (s₂ - p) := by
  obtain ⟨t₁, rfl⟩ : ∃ t, s₁ = t + q + 1 := ⟨s₁ - q - 1, by have := P.room₁; omega⟩
  obtain ⟨t₂, rfl⟩ : ∃ t, s₂ = t + q + 1 := ⟨s₂ - q - 1, by have := P.room₂; omega⟩
  have r₁ := P.room₁
  have r₂ := P.room₂
  have e₁ : t₁ + q + 1 - q - 1 = t₁ := by omega
  have e₂ : t₂ + q + 1 - q - 1 = t₂ := by omega
  have c₁ : t₁ + q + 1 - q - 2 = t₁ - 1 := by omega
  have c₂ : t₂ + q + 1 - q - 2 = t₂ - 1 := by omega
  exact incoming_functional hX hN (t₁ := t₁) (t₂ := t₂) (n := q) (m := m) (by omega) (by omega)
    (c₁ ▸ P.cut₁₀) (by simpa using P.cut₁₁) (c₂ ▸ P.cut₂₀) (by simpa using P.cut₂₁)
    (by simpa only [e₁, e₂] using P.blockS) (by simpa only [e₁, e₂] using P.blockP)
    P.windowS P.windowP P.total P.weak P.unit P.end₁ P.end₂ p0 pq ⟨k, by omega⟩
    (fun h => k0.ne' (congrArg Fin.val h))

variable {F G : Diagram} {N b : ℕ} [NeZero b] {Q : ℕ → ZMod b → HField} {w : ℕ → HField}
  {d c e i z D n a q m : ℕ} {J : Finset ℕ} {A R : ℕ → ℕ}

/-- The lists read the facing difference of the individual kernels at the two entries which each
visible row uses. -/
def ReadsFacing (hF : IsConnectedSkew F) (hFN : span F = N) (hG : IsConnectedSkew G)
    (hGN : span G = N) (Q : ℕ → ZMod b → HField) (w : ℕ → HField) (J : Finset ℕ) (A R : ℕ → ℕ)
    (e n i : ℕ) : Prop :=
  ∀ j ∈ J, w (A j) ≠ 0 → ∀ p k, 0 < p → p < n → 0 < k → p + e + k = R j + n + i →
    Q (R j + n + i) ((A j : ZMod b) - (p + e : ℕ))
        = kernelEntry hF hFN (A j + k) (A j - p) - kernelEntry hG hGN (A j + k) (A j - p) ∧
      Q (R j + n + i) (-((p + e : ℕ) : ZMod b))
        = kernelEntry hF hFN (b + k) (b - p) - kernelEntry hG hGN (b + k) (b - p)

omit [NeZero b] in
/-- With both offsets negative, `eq:incoming-functional` on the two facing diagrams kills every
visible increment term by term. -/
theorem visible_inner_of_placed {hF : IsConnectedSkew F} {hFN : span F = N}
    {hG : IsConnectedSkew G} {hGN : span G = N}
    (reads : ReadsFacing hF hFN hG hGN Q w J A R e n i)
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hF (A j) b q m)
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hG (A j) b q m)
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m)
    {l : ℕ} (el : e < l) (il : i < l) (le : l < n + e) (li : l < n + i) (T : ℕ) :
    visiblePart Q w J A R T n i (-(l : ZMod b)) = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases wj : w (A j) = 0
  · simp [wj]
  have win := window j hj
  obtain ⟨p, rfl⟩ : ∃ p, l = p + e := ⟨l - e, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, p + e + k = R j + n + i := ⟨R j + n + i - (p + e), by omega⟩
  have r := reads j hj wj p k (by omega) (by omega) (by omega) hk
  unfold delta
  rw [neg_add_eq_sub, r.1, r.2,
    (placedF j hj wj).entry_eq hFN (k := k) (by omega) (by omega) (by omega) (by omega),
    (placedG j hj wj).entry_eq hGN (k := k) (by omega) (by omega) (by omega) (by omega),
    sub_self, mul_zero]

/-- **The prior transfer of `subsec:charge-derivative` at placed pairs.** The column
equations and the quiet row give the lost arc, `eq:incoming-functional` pays the addresses with two
negative offsets, and reflection gives the step on every class but the simultaneous one. The only
visible losses still assumed are at `e < l < i` with an offset off the `z`-grid. -/
theorem prior_period_of_placed {hF : IsConnectedSkew F} {hFN : span F = N}
    {hG : IsConnectedSkew G} {hGN : span G = N}
    (lists : SlabLists b d c e Q) (site : PostSite w c n J A R)
    (reads : ReadsFacing hF hFN hG hGN Q w J A R e n i)
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hF (A j) b q m)
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hG (A j) b q m)
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m)
    (hec : e ≤ c) (hex : e < a) (ca : c = a + c % D)
    (below : c % D + n + i < D) (top : c + n + i < b) (fit : e + (c % D + n + i) < b)
    (dirs : ColumnDirections b c e D a Q w)
    (ends : closingSum Q w (c + n + i) (-(e : ZMod b)) = 0)
    (quiet : closingSum Q w (c + n + i) ((c - e : ℕ) : ZMod b) = 0)
    (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b) (zT : z ∣ c + n)
    (shift : (z : ZMod b) - (c + n : ℕ) ∈ Slab.H b D) (dz : d ∣ z) (ipos : 0 < i)
    (zero : ∀ j, 0 < j → j < i → w (c + n + j) = 0)
    (last : w (c + n + i) = 0 ∨ d ∣ i) (period : Preserves c e D Q (D : ZMod b))
    (visible : ∀ l ∈ J, w (A l) ≠ 0 → (A l : ZMod b) ∈ Slab.H b D)
    (low : ∀ l, e < l → l < i → l ≠ n + e →
      (i : ZMod b) - l ∉ Slab.H b z ∨ (l : ZMod b) - n - e ∉ Slab.H b z →
      visiblePart Q w J A R (c + n) n i (-(l : ZMod b)) = 0)
    {x : ZMod b}
    (off : ¬((z : ℤ) ∣ (c : ℤ) - e + i ∧
      x - (((c : ℤ) - e : ℤ) : ZMod b) ∈ Slab.H b z)) :
    Q i (x + z) = Q i x := by
  have zb : z ∣ b := zD.trans Db
  have iD : i < D := by omega
  have short : n + i ≤ e + 1 + D := by omega
  refine prior_period lists ipos (by omega) zb (fun y privateOut => ?_) off
  refine prior_period_off_grid lists zD Db Db' zT shift dz iD site.nonzero zero last
    period visible privateOut short (fun s hs bad =>
      post_failure_in_arc lists site hec hex ca below top fit dirs ends quiet zb zT privateOut
        s hs bad) ?_
  exact visible_loss_of_ranges lists site top (fun l el il le li =>
    visible_inner_of_placed reads placedF placedG block window el il le li _) low

/-! ### A witness for the placements -/

/-- At grades `i ≤ e + 1` no lost address has a positive offset, so no visible loss is assumed. -/
theorem prior_period_of_placed_low {hF : IsConnectedSkew F} {hFN : span F = N}
    {hG : IsConnectedSkew G} {hGN : span G = N}
    (lists : SlabLists b d c e Q) (site : PostSite w c n J A R)
    (reads : ReadsFacing hF hFN hG hGN Q w J A R e n i)
    (placedF : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hF (A j) b q m)
    (placedG : ∀ j ∈ J, w (A j) ≠ 0 → Placed (N := N) hG (A j) b q m)
    (block : n ≤ q + 2) (window : ∀ j ∈ J, R j + n ≤ m)
    (hec : e ≤ c) (hex : e < a) (ca : c = a + c % D)
    (below : c % D + n + i < D) (top : c + n + i < b) (fit : e + (c % D + n + i) < b)
    (dirs : ColumnDirections b c e D a Q w)
    (ends : closingSum Q w (c + n + i) (-(e : ZMod b)) = 0)
    (quiet : closingSum Q w (c + n + i) ((c - e : ℕ) : ZMod b) = 0)
    (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b) (zT : z ∣ c + n)
    (shift : (z : ZMod b) - (c + n : ℕ) ∈ Slab.H b D) (dz : d ∣ z) (ipos : 0 < i)
    (zero : ∀ j, 0 < j → j < i → w (c + n + j) = 0)
    (last : w (c + n + i) = 0 ∨ d ∣ i) (period : Preserves c e D Q (D : ZMod b))
    (visible : ∀ l ∈ J, w (A l) ≠ 0 → (A l : ZMod b) ∈ Slab.H b D)
    (grade : i ≤ e + 1)
    {x : ZMod b}
    (off : ¬((z : ℤ) ∣ (c : ℤ) - e + i ∧
      x - (((c : ℤ) - e : ℤ) : ZMod b) ∈ Slab.H b z)) :
    Q i (x + z) = Q i x :=
  prior_period_of_placed lists site reads placedF placedG block window hec hex ca below top fit
    dirs ends quiet zD Db Db' zT shift dz ipos zero last period visible
    (fun l el li => by omega) off

section Witness

open SkewRestorationClock.Words

/-- On `twoBumps` the placements `3` and `7`, with blocks of one position and windows of length one,
are placed. -/
example : Placed (N := 10) (X := twoBumps) (by exact twoBumps_connected) 3 7 0 1 := by
  have cut : ∀ c, c = 1 ∨ c = 2 ∨ c = 5 ∨ c = 6 → IsCut twoBumps c := by
    intro c hc
    refine ⟨by rw [show span twoBumps = 10 by exact span_twoBumps]; omega, ?_⟩
    rcases hc with rfl | rfl | rfl | rfl <;>
    · unfold twoBumps heightB wordHeight
      decide
  have sp : span twoBumps = 10 := by exact span_twoBumps
  have Y : ∀ k, k ≤ 10 → (k ∈ boundaryY twoBumps
      ↔ k = 0 ∨ k = 3 ∨ k = 7) := by
    intro k hk
    unfold boundaryY
    rw [mem_filter, mem_range, sp]
    interval_cases k <;> (unfold twoBumps; decide)
  have X : ∀ k, k ≤ 10 → (k ∈ boundaryX twoBumps
      ↔ k = 5 ∨ k = 9 ∨ k = 10) := by
    intro k hk
    unfold boundaryX
    rw [mem_filter, mem_range, sp]
    interval_cases k <;> (unfold twoBumps; decide)
  have S : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapS twoBumps t 1 = {0} := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl | rfl <;> simp [gapS, Y]
  have P : ∀ t, t = 0 ∨ t = 3 ∨ t = 7 → gapP twoBumps t 1 = ∅ := by
    intro t ht
    ext k
    fin_cases k <;> rcases ht with rfl | rfl | rfl <;> simp [gapP, X]
  have block : gapS twoBumps 2 0 = gapS twoBumps 6 0 ∧ gapP twoBumps 2 0 = gapP twoBumps 6 0 := by
    constructor <;> ext k <;> fin_cases k <;> simp [gapS, gapP, X, Y]
  have s3 := S 3 (by omega)
  have p3 := P 3 (by omega)
  exact ⟨by omega, by omega, cut 1 (by omega), cut 2 (by omega), cut 5 (by omega),
    cut 6 (by omega), block.1, block.2, by rw [s3, S 7 (by omega)], by rw [p3, P 7 (by omega)],
    by rw [s3, p3]; rfl, fun k => by rw [p3]; simp,
    initial_mem_homog _ (by rw [sp]; omega) (by rw [s3, S 0 (by omega)])
      (by rw [p3, P 0 (by omega)]), by omega, by omega⟩

end Witness

end SkewExistenceAyb.DescLoad
