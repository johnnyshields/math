/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.RowData
import SkewExistenceAyb.Slab.Chart
import SkewExistenceAyb.Slab.CornerItem

/-!
# Three pieces of the proof of `lem:short-slab`

* `hole_force`: `eq:hole-force`, the two sets of equations satisfied by a column of the individual
  kernel.
* `solve_unique`: on a weak square those equations determine the column.
* `subtractedRows_of_full`: in the subtracted identity the terms with `u > k` vanish, their
  entries having reach above `c`.
* `chart_of_head_cuts`: cuts after every head and equal kernels on consecutive blocks give the
  periodicity past the first head, hence a chart once the first head repeats.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

variable {N M n s s' b c d e φ D D' m U : ℕ} {A B F : Diagram}
  {hA : IsConnectedSkew A} {hN : span A = N} {hB : IsConnectedSkew B} {hM : span B = M}

/-- **`eq:hole-force`.**  Write `z` for the column `j` of `[C_A]` and `g` for that of
`M_{1/U_{A*}}`.  Then `(U_A z) i = 0` at every `i` which is not a proper input, and
`(V_A z) i = -g i` at every proper output `i`, where `V_A = H U_A`. -/
theorem hole_force (hA : IsConnectedSkew A) (hN : span A = N) (i j : Fin (N + 1)) :
    let z := fun p : Fin (N + 1) => ent (cM hA hN) p (N - j)
    (¬(i.val ∈ boundaryY A ∧ i.val ≠ 0) → (toep N (uS hA) *ᵥ z) i = 0) ∧
    (i.val ∈ boundaryX A → i.val ≠ N →
      (toep N (hS * uS hA) *ᵥ z) i = -toep N (uS (isConnectedSkew_rotate hA))⁻¹ i j) := by
  intro z
  set L := lM hA hN with hL
  set G := toep N (uS (isConnectedSkew_rotate hA))⁻¹ with hG
  have hinv := isProperInv_lM hA hN
  have hz : z = fun p => -(toep N (uS hA)⁻¹ * L * G) p j := by
    funext p
    have hj := j.isLt
    have hrev : (⟨N - j.val, by omega⟩ : Fin (N + 1)).rev = j :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    change ent (cM hA hN) p.val (N - j.val) = _
    rw [ent_of_lt _ p.isLt (by omega), cM_eq hA hN, Matrix.neg_apply, submatrix_apply, id_eq,
      hrev]
  have mul_col : ∀ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) HField,
      (Q *ᵥ z) i = -(Q * (toep N (uS hA)⁻¹ * L * G)) i j := by
    intro Q
    rw [hz, mulVec, dotProduct, mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by rw [mul_neg]
  have cancel : toep N (uS hA) * (toep N (uS hA)⁻¹ * L * G) = L * G := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, toep_mul, uS_mul_inv, toep_one, Matrix.one_mul]
  refine ⟨fun hi => ?_, fun hi hiN => ?_⟩
  · rw [mul_col, cancel, mul_apply, sum_eq_zero, neg_zero]
    intro p _
    rw [hL, hinv.row_eq_zero hi p, zero_mul]
  · have e : toep N (hS * uS hA) * (toep N (uS hA)⁻¹ * L * G) = toep N hS * L * G := by
      rw [← toep_mul, Matrix.mul_assoc, cancel, Matrix.mul_assoc]
    rw [mul_col, e, mul_apply, sum_eq_single i]
    · rw [hL, hinv.right i i hi hiN hi hiN, one_apply_eq, one_mul]
    · intro p _ hp
      by_cases hpx : p.val ∈ boundaryX A ∧ p.val ≠ N
      · rw [hL, hinv.right i p hi hiN hpx.1 hpx.2, one_apply_ne (Ne.symm hp), zero_mul]
      · have : (toep N hS * L) i p = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun q _ => by rw [hL, hinv.col_eq_zero hpx q, mul_zero]
        rw [this, zero_mul]
    · exact fun h => absurd (mem_univ i) h

/-- **A weak square determines its solutions**: a column supported on the inputs is fixed by its
values at the outputs. -/
theorem solve_unique {K : Type*} [Field K] {m : ℕ} {T L : Matrix (Fin m) (Fin m) K}
    {S P : Finset (Fin m)} (h : IsPaddedInverse T S P L) {z z' : Fin m → K}
    (hz : ∀ x, x ∉ S → z x = 0) (hz' : ∀ x, x ∉ S → z' x = 0)
    (eq : ∀ p ∈ P, (T *ᵥ z) p = (T *ᵥ z') p) : z = z' := by
  have key : ∀ z : Fin m → K, (∀ x, x ∉ S → z x = 0) → L *ᵥ (T *ᵥ z) = z := by
    intro z hz
    rw [mulVec_mulVec]
    funext x
    rw [mulVec, dotProduct]
    by_cases hx : x ∈ S
    · rw [sum_eq_single x]
      · rw [h.left x hx x hx, ite_eq_left rfl, one_mul]
      · intro y _ hy
        by_cases hyS : y ∈ S
        · rw [h.left x hx y hyS, ite_eq_right (Ne.symm hy), zero_mul]
        · rw [hz y hyS, mul_zero]
      · exact fun c => absurd (mem_univ x) c
    · rw [hz x hx]
      refine sum_eq_zero fun y _ => ?_
      rw [mul_apply, sum_eq_zero, zero_mul]
      intro p _
      rw [show L x p = 0 from by_contra fun c => hx (h.support x p c).1, zero_mul]
  have e : L *ᵥ (T *ᵥ z) = L *ᵥ (T *ᵥ z') := by
    funext x
    change ∑ p, L x p * (T *ᵥ z) p = ∑ p, L x p * (T *ᵥ z') p
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ P
    · rw [eq p hp]
    · have : L x p = 0 := by_contra fun c => hp (h.support x p c).2
      rw [this, zero_mul, zero_mul]
  rwa [key z hz, key z' hz'] at e

/-! ### The terms with `u > k` -/

/-- A value which is zero or a window difference of reach above `c`. -/
def HighValue (w : Window hA hN s n) (w' : Window hB hM s' n) (c : ℕ) (v : HField) : Prop :=
  v = 0 ∨ ∃ I J : Fin n, v = (wK w - wK w') I J ∧ I.val + c < J.val

lemma HighValue.eq_zero {w : Window hA hN s n} {w' : Window hB hM s' n} {v : HField}
    (h : HighValue w w' c v) (vis : CornersOnly w w' c d φ) : v = 0 := by
  rcases h with h | ⟨I, J, rfl, hIJ⟩
  · exact h
  by_contra hne
  have := (vis I J (by rw [Fin.le_def]; omega) hne).1
  omega

/-- **The terms with `u > k` vanish.**  It suffices to give the subtracted identity with all its
terms up to any `U ≥ b`, those with `u > k` having reach above `c`. -/
theorem subtractedRows_of_full [NeZero b] {Q : ℕ → ZMod b → HField} {w : Window hA hN s n}
    {w' : Window hB hM s' n} (vis : CornersOnly w w' c d φ) (hDb : D ≤ b)
    (H : ∀ i : Corner n c d φ ⊕ Corner n c d φ, D ∣ famCol b i → ∀ k, 0 < k → k < D →
      ∃ (μ U : ℕ) (z : ℕ → HField) (m : ℕ → ZMod b → HField), b ≤ U ∧ k < U ∧
        ((c % D : ℕ) : ℤ) - e ≤ μ ∧
        (∀ u ≤ k, z u = famResp w w' i (k - u)) ∧
        (∀ u, k < u → HighValue w w' c (z u)) ∧
        (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 → ∃ I J : Fin n, m u s = (wK w - wK w') I J ∧
          J.val + (k - u) = I.val + c ∧
          Placed φ c D (((s + (k : ZMod b)).val : ℕ) : ZMod D) i I J) ∧
        (∀ u, k < u → ∀ s : ZMod b, HighValue w w' c (m u s)) ∧
        (∀ s : ZMod b, s + (k : ZMod b) ∉ SkewExistenceAyb.Slab.H b D →
          (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
          0 = ∑ u ∈ range U,
            (z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
              + m u s * (Q u ((famCol b i : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s)))) :
    SubtractedRows e D' Q w w' d c φ D := by
  intro i hi k hk0 hkD
  obtain ⟨μ, U, z, m, hbU, hkU, hμ, hz, hzhi, hm, hmhi, heq⟩ := H i hi k hk0 hkD
  refine ⟨μ, fun u => if u ≤ k then z u else 0, m, hμ, fun u hu => ?_, fun u _ hu h => ?_, hm,
    fun s h1 h2 => ?_⟩
  · simp only [ite_eq_left hu]
    exact hz u hu
  · exact absurd (ite_eq_right (not_le.2 hu)) h
  have z0 : ∀ u, k < u → z u = 0 := fun u hu => (hzhi u hu).eq_zero vis
  have m0 : ∀ u, k < u → m u s = 0 := fun u hu => (hmhi u hu s).eq_zero vis
  have second : ∑ u ∈ range U,
      m u s * (Q u ((famCol b i : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s)
      = ∑ u ∈ range (k + 1),
        m u s * (Q u ((famCol b i : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s) := by
    refine (sum_subset (range_mono hkU) fun u _ hu => ?_).symm
    rw [mem_range] at hu
    rw [m0 u (by omega), zero_mul]
  have first : ∑ u ∈ range U, z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
      = firstSum Q (fun u => if u ≤ k then z u else 0)
        (fun u => (famCol b i : ZMod b) + k - u) s := by
    unfold firstSum
    have h1 : ∑ u ∈ range U, z u * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s)
        = ∑ u ∈ range U, (if u ≤ k then z u else 0)
          * (Q u (s + ((famCol b i : ZMod b) + k - u)) - Q u s) := by
      refine sum_congr rfl fun u _ => ?_
      split_ifs with h
      · rfl
      · rw [z0 u (by omega)]
    rw [h1]
    refine (sum_subset (range_mono hbU) fun u _ hu => ?_).symm
    rw [mem_range] at hu
    split_ifs with h
    · have : z u = 0 ∨ u < b := by
        by_cases c' : k < u
        · exact Or.inl (z0 u c')
        · exact Or.inr (by omega)
      rcases this with h' | h'
      · rw [h', zero_mul]
      · exact absurd h' hu
    · rw [zero_mul]
  have h := heq s h1 h2
  rw [sum_add_distrib, first, second] at h
  exact h

/-! ### Blocks between the head cuts -/

/-- **A chart from the head cuts.**  Span `m b + c`, cuts after every head and after `b - 1`,
equal kernels on consecutive blocks `(j b + c, (j + 1) b + c]`, and the first head repeating at
distance `b`. -/
theorem chart_of_head_cuts (hF : IsConnectedSkew F) (hb : 2 ≤ b) (hm : 2 ≤ m) (hc : c < b)
    (hN : span F = m * b + c) (cuts : ∀ j < m, IsCut F (j * b + c))
    (cut1 : heightB F (b - 1) = 1)
    (blocks : ∀ j, j + 2 ≤ m → ∀ (w : Window hF rfl (j * b + c) b)
      (w' : Window hF rfl (j * b + c + b) b), wK w = wK w')
    (head : ∀ ℓ i, 1 ≤ i → i ≤ c → word (wordX F) (wordY F) ℓ (i + b)
      = word (wordX F) (wordY F) ℓ i) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  have last : (m - 1) * b + c = span F - b := by
    rw [hN, Nat.sub_one_mul]
    have := Nat.le_mul_of_pos_left b (show 0 < m by omega)
    omega
  have cut2 : heightB F (span F - b) = 1 := last ▸ (cuts (m - 1) (by omega)).2
  refine chart_of_interiorPeriodic hF hb hm hc hN (fun ℓ i h1 h2 => ?_) cut1 cut2
  rcases le_or_gt i c with hic | hic
  · exact head ℓ i h1 hic
  set j := (i - c - 1) / b with hj
  have hdm := Nat.div_add_mod' (i - c - 1) b
  rw [← hj] at hdm
  have hmod := Nat.mod_lt (i - c - 1) (show 0 < b by omega)
  have hjm : j + 2 ≤ m := by
    by_contra h
    have h1 : (m - 1) * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
    have h2 := Nat.le_mul_of_pos_left b (show 0 < m by omega)
    have h3 : (m - 1) * b = m * b - b := Nat.sub_one_mul m b
    omega
  have s1 : (j + 1) * b + c = j * b + c + b := by rw [Nat.succ_mul]; omega
  have s2 : (j + 2) * b + c = j * b + c + b + b := by rw [Nat.add_mul]; omega
  have le2 : (j + 2) * b ≤ m * b := Nat.mul_le_mul_right b hjm
  have cutL := sep_of_isCut hF rfl (cuts j (by omega))
  have cutM := sep_of_isCut hF rfl (s1 ▸ cuts (j + 1) (by omega))
  have cutR : Sep hF rfl (j * b + c + b + b) := by
    rcases lt_or_eq_of_le hjm with h | h
    · exact sep_of_isCut hF rfl (s2 ▸ cuts (j + 2) h)
    · have : j * b + c + b + b = span F := by rw [hN, ← s2, h]
      rw [this]
      exact sep_end hF rfl
  have w : Window hF rfl (j * b + c) b := ⟨by omega, cutL, cutM⟩
  have w' : Window hF rfl (j * b + c + b) b := ⟨by omega, cutM, cutR⟩
  exact word_periodic_of_window w w' (blocks j hjm w w') (by omega) (by omega) h2 ℓ

private def rowFive : Diagram := Components.ribbonDiagram 5 ∅

private lemma rowFive_connected : IsConnectedSkew rowFive := by
  have adj : ∀ i : Fin 4,
      CellAdj (Components.ribbonPos (n := 5) ∅ i.castSucc) (Components.ribbonPos ∅ i.succ) ∧
      CellAdj (Components.ribbonPos (n := 5) ∅ i.succ) (Components.ribbonPos ∅ i.castSucc) := by
    unfold CellAdj; decide
  have hs : IsSkew rowFive := by unfold rowFive; decide
  set f := fun i => Components.ribbonPos (n := 5) ∅ i with hf
  have hD : rowFive = univ.image f := rfl
  refine ⟨hs, ⟨⟨f 0, hD ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ rowFive ∧ b ∈ rowFive ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ rowFive := fun i => hD ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin 5,
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hD] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

/-- The hypotheses of `chart_of_head_cuts` hold on the row of five cells at `b = 2`, `c = 1`. -/
theorem chart_of_head_cuts_nonvacuous :
    ∃ (F : Diagram) (hF : IsConnectedSkew F), span F = 2 * 2 + 1 ∧
      (∀ j < 2, IsCut F (j * 2 + 1)) ∧ heightB F (2 - 1) = 1 ∧
      (∀ j, j + 2 ≤ 2 → ∀ (w : Window hF rfl (j * 2 + 1) 2)
        (w' : Window hF rfl (j * 2 + 1 + 2) 2), wK w = wK w') ∧
      ∀ ℓ i, 1 ≤ i → i ≤ 1 → word (wordX F) (wordY F) ℓ (i + 2)
        = word (wordX F) (wordY F) ℓ i := by
  have hs : span rowFive = 5 := by unfold rowFive; decide
  have hY : boundaryY rowFive = {0} := by unfold rowFive; decide
  have zero : ∀ {s : ℕ} (w : Window rowFive_connected rfl s 2), wK w = 0 := by
    intro s w
    have h := isProperInv_lM rowFive_connected (N := span rowFive) rfl
    have : wL w = 0 := by
      ext x y
      refine h.row_eq_zero (fun hx => ?_) _
      rw [hY, mem_singleton] at hx
      exact hx.2 hx.1
    rw [wK_eq, this, mul_zero, zero_mul, neg_zero]
  refine ⟨rowFive, rowFive_connected, hs, fun j hj => ?_, ?_,
    fun j _ w w' => by rw [zero w, zero w'], fun ℓ i h1 h2 => ?_⟩
  · interval_cases j <;>
    · refine ⟨by rw [hs]; omega, ?_⟩
      unfold rowFive heightB wordHeight
      decide
  · unfold rowFive heightB wordHeight
    decide
  · obtain rfl : i = 1 := by omega
    unfold rowFive
    cases ℓ <;> decide

end SkewExistenceAyb.Slab
