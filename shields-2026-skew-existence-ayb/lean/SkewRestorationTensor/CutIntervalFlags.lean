/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CutIntervalFlags.lean (cited tensor)
import SkewRestorationTensor.CutTransfer
import SkewRestorationTensor.EndWindowDetection
import SkewRestorationTensor.RestorationExit
import SkewRestorationTensor.RibbonTrace

/-!
# The flag test on an internal cut interval

The upper triangle of a cut interval detects its two actual boundary masks, including the first
local row. This is the local flag test used in `sec:paths`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

private def bandIndex {a l n : ℕ} (h : a + l ≤ n) (j : Fin l) : Fin n :=
  ⟨a + j.val, by have := j.isLt; omega⟩

private def bandCrop (K : Type*) [Field K] {a l n : ℕ} (h : a + l ≤ n) :
    (Fin n → K) →ₗ[K] (Fin l → K) where
  toFun x j := x (bandIndex h j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def bandPad (K : Type*) [Field K] (a l n : ℕ) : (Fin l → K) →ₗ[K] (Fin n → K) where
  toFun x j := if h : a ≤ j.val ∧ j.val < a + l then x ⟨j.val - a, by omega⟩ else 0
  map_add' x y := by
    ext j
    change (if h : a ≤ j.val ∧ j.val < a + l then (x + y) ⟨j.val - a, by omega⟩ else 0) = _
    by_cases h : a ≤ j.val ∧ j.val < a + l
    · simp only [Pi.add_apply, dite_eq_left h]
    · simp only [Pi.add_apply, dite_eq_right h, add_zero]
  map_smul' c x := by
    ext j
    change (if h : a ≤ j.val ∧ j.val < a + l then (c • x) ⟨j.val - a, by omega⟩ else 0) = _
    by_cases h : a ≤ j.val ∧ j.val < a + l
    · simp only [Pi.smul_apply, RingHom.id_apply, dite_eq_left h]
    · simp only [Pi.smul_apply, RingHom.id_apply, dite_eq_right h, smul_zero]

private theorem band_index_exists {a l n : ℕ} (h : a + l ≤ n) (j : Fin n)
    (hlo : a ≤ j.val) (hhi : j.val < a + l) : ∃ k, bandIndex h k = j :=
  ⟨⟨j.val - a, by omega⟩, Fin.ext (by change a + (j.val - a) = j.val; omega)⟩

private theorem band_dependence_iff {K : Type*} [Field K] {a l n : ℕ}
    (h : a + l ≤ n) (G : Matrix (Fin n) (Fin n) K) (i : Fin l)
    (left : ∀ j k : Fin n, j.val < a → a ≤ k.val → G j k = 0)
    (right : ∀ j k : Fin n, j.val < a + l → a + l ≤ k.val → G j k = 0) :
    let B : Matrix (Fin l) (Fin l) K := fun j k => G (bandIndex h j) (bandIndex h k)
    rowSuffix (bandIndex h i) (G (bandIndex h i)) ∈ priorRows G (bandIndex h i) ↔
      rowSuffix i (B i) ∈ priorRows B i := by
  let b := bandIndex h
  let B : Matrix (Fin l) (Fin l) K := fun j k => G (b j) (b k)
  let crop := bandCrop K h
  let pad := bandPad K a l n
  have crop_row (j : Fin l) : crop (rowSuffix (b i) (G (b j))) = rowSuffix i (B j) := by
    ext k
    have hle : b i ≤ b k ↔ i ≤ k := by change a + i.val ≤ a + k.val ↔ i.val ≤ k.val; omega
    simp only [crop, bandCrop, LinearMap.coe_mk, AddHom.coe_mk, rowSuffix, hle, B, b]
  have pad_row (j : Fin l) : pad (rowSuffix i (B j)) = rowSuffix (b i) (G (b j)) := by
    ext k
    by_cases hk : a ≤ k.val ∧ k.val < a + l
    · have hle : i ≤ (⟨k.val - a, by omega⟩ : Fin l) ↔ b i ≤ k := by
        change i.val ≤ k.val - a ↔ a + i.val ≤ k.val
        omega
      have he : b ⟨k.val - a, by omega⟩ = k := Fin.ext (by change a + (k.val - a) = k.val; omega)
      simp only [pad, bandPad, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hk, rowSuffix, hle,
        B, he]
    · by_cases hle : b i ≤ k
      · have hk' : a + l ≤ k.val := by change a + i.val ≤ k.val at hle; omega
        have hj : (b j).val < a + l := by change a + j.val < a + l; omega
        simp only [pad, bandPad, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hk, rowSuffix, hle,
          ite_true, right _ _ hj hk']
      · simp only [pad, bandPad, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hk, rowSuffix, hle,
          ite_false]
  change _ ∈ priorRows G (b i) ↔ _ ∈ priorRows B i
  constructor
  · intro hm
    have hmap : priorRows G (b i) ≤ (priorRows B i).comap crop := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change crop (rowSuffix (b i) (G j)) ∈ priorRows B i
      by_cases hja : j.val < a
      · have hz : crop (rowSuffix (b i) (G j)) = 0 := by
          ext k
          have he := left j (b k) hja (by change a ≤ a + k.val; omega)
          change (if b i ≤ b k then G j (b k) else 0) = 0
          rw [he, ite_self]
        rw [hz]
        exact Submodule.zero_mem _
      · have hj' : j.val < a + l := by change j.val < a + i.val at hj; omega
        obtain ⟨k, rfl⟩ := band_index_exists h j (by omega) hj'
        rw [crop_row]
        exact Submodule.subset_span ⟨k, Fin.lt_def.mpr (by
          change a + k.val < a + i.val at hj
          omega), rfl⟩
    have hh := hmap hm
    change crop (rowSuffix (b i) (G (b i))) ∈ priorRows B i at hh
    rwa [crop_row] at hh
  · intro hm
    have hmap : priorRows B i ≤ (priorRows G (b i)).comap pad := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change pad (rowSuffix i (B j)) ∈ priorRows G (b i)
      rw [pad_row]
      exact Submodule.subset_span ⟨b j, by
        change a + j.val < a + i.val
        exact Nat.add_lt_add_left hj _, rfl⟩
    have hh := hmap hm
    change pad (rowSuffix i (B i)) ∈ priorRows G (b i) at hh
    rwa [pad_row] at hh

private theorem band_flag_eq {K : Type*} [Field K] {a b l n m : ℕ}
    (ha : a + l ≤ n) (hb : b + l ≤ m) (G : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin m) (Fin m) K) (i : Fin l)
    (leftG : ∀ j k : Fin n, j.val < a → a ≤ k.val → G j k = 0)
    (rightG : ∀ j k : Fin n, j.val < a + l → a + l ≤ k.val → G j k = 0)
    (leftH : ∀ j k : Fin m, j.val < b → b ≤ k.val → H j k = 0)
    (rightH : ∀ j k : Fin m, j.val < b + l → b + l ≤ k.val → H j k = 0)
    (rows : ∀ j k : Fin l, j ≤ k → G (bandIndex ha j) (bandIndex ha k) =
      H (bandIndex hb j) (bandIndex hb k)) :
    rowSuffix (bandIndex ha i) (G (bandIndex ha i)) ∈ priorRows G (bandIndex ha i) ↔
      rowSuffix (bandIndex hb i) (H (bandIndex hb i)) ∈ priorRows H (bandIndex hb i) := by
  refine (band_dependence_iff ha G i leftG rightG).trans
    (Iff.trans ?_ (band_dependence_iff hb H i leftH rightH).symm)
  have he (j : Fin l) (hj : j ≤ i) :
      rowSuffix i (fun k => G (bandIndex ha j) (bandIndex ha k)) =
        rowSuffix i (fun k => H (bandIndex hb j) (bandIndex hb k)) := by
    ext k
    by_cases hk : i ≤ k
    · simp only [rowSuffix, ite_eq_left hk, rows j k (hj.trans hk)]
    · simp [rowSuffix, hk]
  rw [he i le_rfl]
  suffices hs : priorRows (fun j k => G (bandIndex ha j) (bandIndex ha k)) i =
      priorRows (fun j k => H (bandIndex hb j) (bandIndex hb k)) i by rw [hs]
  unfold priorRows
  apply congrArg (Submodule.span K)
  ext v
  change (∃ j : Fin l, j < i ∧ v = rowSuffix i (fun k => G (bandIndex ha j) (bandIndex ha k))) ↔
    (∃ j : Fin l, j < i ∧ v = rowSuffix i (fun k => H (bandIndex hb j) (bandIndex hb k)))
  exact exists_congr fun j => and_congr_right fun hj => by rw [he j hj.le]

/-- Equal upper triangles on two actual internal cut intervals give the same ordered boundary
words on those intervals, even if their lower gauges differ. -/
theorem proper_cut_interval_words_eq {n m a b l : ℕ} (P : Profile n) (R : Profile m)
    (ha : 0 < a) (hb : 0 < b) (hP : a + l ≤ Prof.span P) (hR : b + l ≤ Prof.span R)
    (Pleft : heightB P.cells (a - 1) = 1) (Pright : heightB P.cells (a + l - 1) = 1)
    (Rleft : heightB R.cells (b - 1) = 1) (Rright : heightB R.cells (b + l - 1) = 1)
    (rows : ∀ j k : Fin l, j ≤ k →
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨a + j.val, by have := j.isLt; omega⟩ ⟨a + k.val, by have := k.isLt; omega⟩ =
      projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries
        ⟨b + j.val, by have := j.isLt; omega⟩ ⟨b + k.val, by have := k.isLt; omega⟩) :
    ∀ j : Fin l, wordX P.cells (a + j.val) = wordX R.cells (b + j.val) ∧
      wordY P.cells (a + j.val) = wordY R.cells (b + j.val) := by
  let G := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let H := projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries
  have hsP : a + l ≤ Prof.span P + 1 := by omega
  have hsR : b + l ≤ Prof.span R + 1 := by omega
  have pl (j k : Fin (Prof.span P + 1)) (hj : j.val < a) (hk : a ≤ k.val) : G j k = 0 :=
    proper_proj_crossing_zero P (p := a - 1) (by omega) Pleft (by omega) (by omega)
  have pr (j k : Fin (Prof.span P + 1)) (hj : j.val < a + l) (hk : a + l ≤ k.val) : G j k = 0 :=
    proper_proj_crossing_zero P (p := a + l - 1) (by omega) Pright (by omega) (by omega)
  have rl (j k : Fin (Prof.span R + 1)) (hj : j.val < b) (hk : b ≤ k.val) : H j k = 0 :=
    proper_proj_crossing_zero R (p := b - 1) (by omega) Rleft (by omega) (by omega)
  have rr (j k : Fin (Prof.span R + 1)) (hj : j.val < b + l) (hk : b + l ≤ k.val) : H j k = 0 :=
    proper_proj_crossing_zero R (p := b + l - 1) (by omega) Rright (by omega) (by omega)
  classical
  have comp {s t : ℕ} {A : Matrix (Fin s) (Fin s) LambdaField} {j k : Fin s}
      (hj : j.val < t) (hk : t ≤ k.val) (hz : A j k = 0) : (1 - A) j k = 0 := by
    have hne : j ≠ k := fun he => by rw [he] at hj; omega
    simp [hne, hz]
  have rows' (j k : Fin l) (hjk : j ≤ k) : (1 - G) (bandIndex hsP j) (bandIndex hsP k) =
      (1 - H) (bandIndex hsR j) (bandIndex hsR k) := by
    have diag (c d : ℕ) (hh : c + l ≤ d) : bandIndex hh j = bandIndex hh k ↔ j = k := by
      simp only [Fin.ext_iff, bandIndex, Nat.add_left_cancel_iff]
    have he : G (bandIndex hsP j) (bandIndex hsP k) = H (bandIndex hsR j) (bandIndex hsR k) :=
      rows j k hjk
    simp only [Matrix.sub_apply, Matrix.one_apply, diag, he]
  intro j
  obtain ⟨hpY, hpX⟩ := proper_projection_word_flags P (bandIndex hsP j)
    (Fin.ne_of_val_ne (by change a + j.val ≠ 0; omega)) (by change a + j.val < _; omega)
  obtain ⟨hrY, hrX⟩ := proper_projection_word_flags R (bandIndex hsR j)
    (Fin.ne_of_val_ne (by change b + j.val ≠ 0; omega)) (by change b + j.val < _; omega)
  have heY := hpY.symm.trans ((not_congr (band_flag_eq hsP hsR G H j pl pr rl rr rows)).trans hrY)
  have heX := hpX.symm.trans ((not_congr (band_flag_eq hsP hsR (1 - G) (1 - H) j
    (fun i k hi hk => comp hi hk (pl i k hi hk)) (fun i k hi hk => comp hi hk (pr i k hi hk))
    (fun i k hi hk => comp hi hk (rl i k hi hk)) (fun i k hi hk => comp hi hk (rr i k hi hk))
    rows')).trans hrX)
  have hp : a + j.val ≤ span P.cells := by
    rw [show span P.cells = Prof.span P by simp [Prof.span, ← P.span_cells]]
    omega
  have hr : b + j.val ≤ span R.cells := by
    rw [show span R.cells = Prof.span R by simp [Prof.span, ← R.span_cells]]
    omega
  obtain ⟨pX, pY⟩ := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hp
  obtain ⟨rX, rY⟩ := (closedWord_wordX_wordY R.isConnectedSkew_cells).binary_le hr
  change (wordX P.cells (a + j.val) = 0 ↔ wordX R.cells (b + j.val) = 0) at heX
  change (wordY P.cells (a + j.val) = 1 ↔ wordY R.cells (b + j.val) = 1) at heY
  exact ⟨by rcases pX with h | h <;> rcases rX with k | k <;> simp_all,
    by rcases pY with h | h <;> rcases rY with k | k <;> simp_all⟩

/-- For a ribbon outer with empty overlap, stationarity of the actual private upper triangles
is enough to restore the chart on the specified mate. Cut transfer and the local flag test
supply the private word equalities; the phase-zero head requires no observation. -/
theorem restore_empty_overlap_ribbon_of_private_triangles {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (stationary : let P := (cellProfile H).2
      let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ (i : ℕ), i < span χ.D → ∀ j k : Fin (p - 1), j ≤ k →
        ∀ (ha : i * p + 1 + (p - 1) ≤ Prof.span P) (hb : 1 + (p - 1) ≤ Prof.span P),
        Q ⟨i * p + 1 + j.val, by have := j.isLt; omega⟩
          ⟨i * p + 1 + k.val, by have := k.isLt; omega⟩ =
        Q ⟨1 + j.val, by have := j.isLt; omega⟩ ⟨1 + k.val, by have := k.isLt; omega⟩) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧ ψ.ω.width = 0 := by
  obtain ⟨_, hp2, hM, _, _, _, _, _⟩ := chart_numerics hp.symm hχ
  have hspan := (span_eq_of_cellSchur_eq hF hH hS).symm.trans
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  rw [hw, add_zero] at hspan
  let P := (cellProfile H).2
  have hPspan : Prof.span P = span H := diagram_profile_operator_span H hH
  obtain ⟨v, hv⟩ := hH.exists_translate_cells
  have hcells : span P.cells = span H :=
    (SkewGluing.span_translate (D := P.cells) v).symm.trans (congrArg span hv.symm)
  have hheight {k : ℕ} (hk : k ≤ span H) : heightB H k = heightB P.cells k :=
    (congrArg (heightB · k) hv).trans (heightB_translate P.isConnectedSkew_cells v (hcells ▸ hk))
  have cuts (i : ℕ) (hi : i < span χ.D) :
      heightB P.cells (i * p + 1 - 1) = 1 ∧
        heightB P.cells (i * p + 1 + (p - 1) - 1) = 1 := by
    have hbound := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hbound
    have h := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
    rw [hw, add_zero, Nat.add_mul, one_mul] at h
    constructor
    · rw [Nat.add_sub_cancel, ← hheight (by omega)]
      exact h.1.1
    · rw [show i * p + 1 + (p - 1) - 1 = i * p + p - 1 by omega, ← hheight (by omega)]
      exact h.2.1
  have hV : (diagramVariesSet H p).card ≤ 2 := by
    apply (ribbon_two_slots_of_private_repeat (by omega) hspan ?_).2
    intro l r hr hrp i hi
    have hbound := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hbound
    let j : Fin (p - 1) := ⟨r - 1, by omega⟩
    have hiP : i * p + 1 + (p - 1) ≤ Prof.span P := by omega
    have h0P : 1 + (p - 1) ≤ Prof.span P := by omega
    have h0cuts : heightB P.cells (1 - 1) = 1 ∧ heightB P.cells (1 + (p - 1) - 1) = 1 := by
      simpa only [Nat.zero_mul, zero_add] using cuts 0 (by omega)
    obtain ⟨hX, hY⟩ := proper_cut_interval_words_eq P P (by omega) (by omega) hiP h0P
      (cuts i hi).1 (cuts i hi).2 h0cuts.1 h0cuts.2
      (fun j k hjk => stationary i hi j k hjk hiP h0P) j
    have hj : 1 + j.val = r := by dsimp [j]; omega
    rw [add_assoc, hj] at hX hY
    obtain ⟨xl, yl⟩ := diagram_profile_words H hH (i * p + r)
    obtain ⟨xr, yr⟩ := diagram_profile_words H hH r
    cases l
    · exact congrArg (1 - ·) (xl.symm.trans (hX.trans xr))
    · exact yl.symm.trans (hY.trans yr)
  obtain ⟨_, ψ, hψ, hψch, hψp, hψw, _⟩ := restore_of_at_most_two_slots hχ hp hch hH hS.symm hV
  exact ⟨ψ, hψ, hψch, hψp, hψw.trans hw⟩

end SkewRestorationTensor
