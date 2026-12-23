/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Bounds.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.BoardRows
import SkewRestorationClock.Strip.Band
import SkewRestorationClock.Grid.PrivateBands

/-!
# Row and column bounds of a composite strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, second paragraph): "Every nongrid row of `P` below `mp` agrees with the corresponding
strip row and sees no input beyond its band.  The same row bound holds for `𝒦`.  A column of `𝒦` of
phase other than `w` whose reflected row lies below `mp` has no output in an earlier band."

For the composite `B = A ∘_ω E`, `P = projOp L H`, `𝒦 = kOp L U U'` with `U = unitU L`,
`U' = unitU (antiT L)`, `L` the proper padded inverse of `B`.  The row strip `R ∘_ω E` has height
one at `j p + w` and at `(j + 1) p - 1`, hence cuts of `L_R` at `j p + w + 1` and `(j + 1) p`, and
of `antiT L_R` at the reflected positions.  A row `i` of phase `r ≠ 0` ends at `bandEnd`: the head
end `⌊i/p⌋ p + w + 1` if `r ≤ w`, the band end `(⌊i/p⌋ + 1) p` otherwise.

* `rowP_plus`, `rowP_minus`: rows of `P` and of the turned projection vanish from `bandEnd` on,
  given the strip formula for the board and for its turn;
* `stripBounds_of_strip`: `Grid.StripBounds`; `𝒦 = P M_{1/W}` inherits the row bound, and the
  column bound is the row bound of the turned `𝒦`, `antiT 𝒦^+ = 𝒦^-` (`antiT_kOp`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries
  Matrix

/-- The end of the band of the row `i`: the head end if `i` lies in a head, the band end
otherwise. -/
def bandEnd (p w i : ℕ) : ℕ := if i % p ≤ w then i / p * p + w + 1 else (i / p + 1) * p

theorem lt_bandEnd {p w i : ℕ} (hp : 0 < p) (_hw : w < p) : i < bandEnd p w i := by
  unfold bandEnd
  have h1 := Nat.div_add_mod i p
  have h2 := Nat.mod_lt i hp
  split_ifs with h <;> nlinarith

theorem bandEnd_le {p w i : ℕ} (hp : 0 < p) (hw : w < p) :
    bandEnd p w i ≤ (i / p + 1) * p := by
  unfold bandEnd
  split_ifs with h
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · exact le_rfl

section RowStrip

variable {ω : MarkedInner} {p : ℕ}

theorem heightB_compose_head (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A) :
    heightB (ω.compose A) (j * p + ω.width) = heightB A j := by
  have hf' : 2 ≤ ω.period := by rw [hp]; exact_mod_cast hf
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have h1 := (hω.hwd_compose_private hf' hA (j := (j : ℤ)) (by omega) (by exact_mod_cast hj)).1
  have h3 : ((j : ℤ) * ω.period + ω.widthZ) = ((j * p + ω.width : ℕ) : ℤ) := by
    rw [hp]; push_cast; rfl
  rw [h3] at h1
  have hle : j * p + ω.width ≤ span (ω.compose A) := by
    have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
    have hw : ω.width < p := by
      have := hω.2.2.1.2
      have : (ω.width : ℤ) < p := by rw [← hp]; exact this
      exact_mod_cast this
    rw [Nat.add_mul] at this
    omega
  rw [hwd_eq_heightB hC hle, hwd_eq_heightB hA (by omega : j ≤ span A)] at h1
  exact h1

variable {R : Diagram}

/-- Cuts of the proper padded inverse of the row strip at the head ends. -/
theorem isCut_row_head (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {j : ℕ} (hj : j < N) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose R)).2) (j * p + ω.width + 1) := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  have hjp : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hj
  rw [Nat.add_mul] at hjp
  have hspan : Prof.span (cellProfile (ω.compose R)).2 = span (ω.compose R) := span_cellProfile hC'
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hh : heightB (cellProfile (ω.compose R)).2.cells (j * p + ω.width + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel, heightB_cellProfile hC' (by omega),
      heightB_compose_head hω hp hf hR (by omega), heightB_row hR hspR hRrow hj]
  exact isCut_properPadded_generic _ (by omega) (by omega) hh

/-- Cuts of the proper padded inverse of the row strip at the band ends. -/
theorem isCut_row_priv (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {j : ℕ} (hj : j < N) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose R)).2) ((j + 1) * p) := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  have hjp : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hj
  have hspan : Prof.span (cellProfile (ω.compose R)).2 = span (ω.compose R) := span_cellProfile hC'
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hh : heightB (cellProfile (ω.compose R)).2.cells ((j + 1) * p - 1) = 1 := by
    rw [heightB_cellProfile hC' (by omega), heightB_compose_private hω hp hf hR (by omega),
      heightB_row hR hspR hRrow hj]
  exact isCut_properPadded_generic _ (Nat.mul_pos (Nat.succ_pos j) (by omega)) (by omega) hh

end RowStrip

theorem ext_zero_of_cutAt' {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {d r : ℕ}
    (hc : CutAt P d) (hr : r < d) {k : ℕ} (hk : d ≤ k) : Operators.ext P r k = 0 := by
  unfold Operators.ext
  split_ifs with h
  · exact hc ⟨r, h.1⟩ ⟨k, h.2⟩ hr hk
  · rfl

theorem ext_antiT {m : ℕ} {R : Type*} [Field R] (X : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Operators.ext (antiT X) a b = Operators.ext X (m - b) (m - a) := by
  have e1 : Operators.ext (antiT X) a b = antiT X ⟨a, by omega⟩ ⟨b, by omega⟩ :=
    Operators.ext_fin _ ⟨a, by omega⟩ ⟨b, by omega⟩
  rw [e1, antiT_apply]
  have e2 : Operators.ext X (m - b) (m - a) = X ⟨m - b, by omega⟩ ⟨m - a, by omega⟩ :=
    Operators.ext_fin _ ⟨m - b, by omega⟩ ⟨m - a, by omega⟩
  rw [e2]
  congr 1 <;> ext <;> simp [Fin.val_rev]


section Composite

variable {ω : MarkedInner} {p : ℕ}

/-- The proper padded inverse of the closed words of a diagram. -/
noncomputable abbrev bdL (B : Diagram) :
    Matrix (Fin (Prof.span (cellProfile B).2 + 1)) (Fin (Prof.span (cellProfile B).2 + 1))
      LambdaField := Prof.properPaddedInverse (cellProfile B).2

theorem bdL_facts (B : Diagram) :
    IsPaddedInverse (mulMat (Prof.span (cellProfile B).2) jtSeries) (bdL B)
      (Finset.univ.image (Prof.properCol (cellProfile B).2))
      (Finset.univ.image (Prof.properRow (cellProfile B).2)) ∧
    (0 : Fin (Prof.span (cellProfile B).2 + 1)) ∉
      Finset.univ.image (Prof.properCol (cellProfile B).2) ∧
    Fin.last (Prof.span (cellProfile B).2) ∉
      Finset.univ.image (Prof.properRow (cellProfile B).2) :=
  ⟨Prof.isPaddedInverse_properPaddedInverse _, Prof.properPadded_zero_notMem _,
    Prof.properPadded_last_notMem _⟩

theorem span_bd {B : Diagram} (hB : IsConnectedSkew B) :
    Prof.span (cellProfile B).2 = span B := span_cellProfile hB

/-- The cuts of the row strip `R ∘_ω E` at `bandEnd`, for the board. -/
theorem isCut_row_bandEnd (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i : ℕ} (hi : i / p < N) :
    IsCut (bdL (ω.compose R)) (bandEnd p ω.width i) := by
  unfold bandEnd
  split_ifs with h
  · rw [Nat.add_assoc]; exact isCut_row_head hω hp hf hR hspR hRrow hi
  · exact isCut_row_priv hω hp hf hR hspR hRrow hi

/-- The cuts of the turned row strip at `bandEnd`. -/
theorem isCut_row_bandEnd_turn (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i : ℕ} (hi : i / p < N) :
    IsCut (antiT (bdL (ω.compose R))) (bandEnd p ω.width i) := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  rw [hspR] at hsR
  have hm2 : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hC', hsR]
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hp0 : 0 < p := by omega
  have hlt := lt_bandEnd (i := i) hp0 hw
  have hle := bandEnd_le (i := i) hp0 hw
  have hjp := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
  obtain ⟨t, ht⟩ : ∃ t, N = i / p + 1 + t := ⟨N - (i / p + 1), by omega⟩
  have hdle : bandEnd p ω.width i ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hm2]; rw [ht]; simp only [Nat.add_mul, Nat.one_mul] at hle ⊢; omega
  refine isCut_antiT_of _ hdle ?_
  unfold bandEnd at hdle ⊢
  split_ifs with h
  · have e : Prof.span (cellProfile (ω.compose R)).2 + 1 - (i / p * p + ω.width + 1) =
        (t + 1) * p := by
      rw [hm2, ht]; simp only [Nat.add_mul, Nat.one_mul]; omega
    rw [e]
    exact isCut_row_priv hω hp hf hR hspR hRrow (j := t)
      (by rw [ht]; exact Nat.lt_add_of_pos_left (Nat.succ_pos _))
  · have e : Prof.span (cellProfile (ω.compose R)).2 + 1 - (i / p + 1) * p =
        t * p + ω.width + 1 := by
      rw [hm2, ht]; simp only [Nat.add_mul, Nat.one_mul]; omega
    rw [e]
    exact isCut_row_head hω hp hf hR hspR hRrow (j := t)
      (by rw [ht]; exact Nat.lt_add_of_pos_left (Nat.succ_pos _))


theorem div_lt_of_lt_mul' {i M p : ℕ} (hp : 0 < p) (h : i < M * p) : i / p < M :=
  (Nat.div_lt_iff_lt_mul hp).mpr h

/-- **Rows of `P`, reading `+`.**  See the module header. -/
theorem rowP_plus (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)) :
    ∀ i, i < M * p → ¬ p ∣ i → ∀ k, bandEnd p ω.width i ≤ k →
      Operators.ext (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
        jtSeries) i k = 0 := by
  intro i hi hnp k hk
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  obtain ⟨hLA, h0A, hlA⟩ := bdL_facts (ω.compose A)
  obtain ⟨hLR, h0R, hlR⟩ := bdL_facts (ω.compose R)
  have hMp := Nat.mul_le_mul_right p hMN
  have hm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2 := by
    rw [span_bd hC, span_bd hC', hsA, hsR]; omega
  have hdiv : i / p < N := lt_of_lt_of_le (div_lt_of_lt_mul' hp0 hi) hMN
  have hlt := lt_bandEnd (i := i) hp0 hw
  have hcutR := cutAt_projOp_of_isCut (bdL (ω.compose R)) jtSeries
    (isCut_row_bandEnd hω hp hf hR hspR hRrow hdiv)
  exact ext_proj_row_zero h0A h0R hLA hLR hlA hlR hm hp0 hl0 (fun n hn => hstrip n hn) hi
    (by rw [span_bd hC, hsA]; omega) hnp (by omega)
    (fun k hk => ext_zero_of_cutAt' _ hcutR hlt hk) k hk

/-- **Rows of the turned projection, reading `-`.**  `hstrip` is the strip formula of the turned
board. -/
theorem rowP_minus (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l)) :
    ∀ i, i < M * p → ¬ p ∣ i → ∀ k, bandEnd p ω.width i ≤ k →
      Operators.ext (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (antiT (bdL (ω.compose A))) jtSeries) i k = 0 := by
  intro i hi hnp k hk
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  obtain ⟨hLA, h0A, hlA⟩ := bdL_facts (ω.compose A)
  obtain ⟨hLR, h0R, hlR⟩ := bdL_facts (ω.compose R)
  obtain ⟨hLA', h0A', hlA'⟩ := board_antiT hLA h0A hlA
  obtain ⟨hLR', h0R', hlR'⟩ := board_antiT hLR h0R hlR
  have hMp := Nat.mul_le_mul_right p hMN
  have hm : Prof.span (cellProfile (ω.compose A)).2 ≤ Prof.span (cellProfile (ω.compose R)).2 := by
    rw [span_bd hC, span_bd hC', hsA, hsR]; omega
  have hdiv : i / p < N := lt_of_lt_of_le (div_lt_of_lt_mul' hp0 hi) hMN
  have hlt := lt_bandEnd (i := i) hp0 hw
  have hcutR := cutAt_projOp_of_isCut (antiT (bdL (ω.compose R))) jtSeries
    (isCut_row_bandEnd_turn hω hp hf hR hspR hRrow hdiv)
  exact ext_proj_row_zero h0A' h0R' hLA' hLR' hlA' hlR' hm hp0 hl0 (fun n hn => hstrip n hn) hi
    (by rw [span_bd hC, hsA]; omega) hnp (by omega)
    (fun k hk => ext_zero_of_cutAt' _ hcutR hlt hk) k hk


theorem bandEnd_of {p w : ℕ} (hp : 0 < p) (a x : ℕ) (hx : x < p) :
    bandEnd p w (a * p + x) = if x ≤ w then a * p + w + 1 else (a + 1) * p := by
  unfold bandEnd
  have h1 : (a * p + x) / p = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  have h2 : (a * p + x) % p = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  rw [h1, h2]

/-- Reflecting a column outside the phase `w` gives a row whose band ends before the reflected
earlier columns. -/
theorem bandEnd_reflect_qr {p w M k q r : ℕ} (hp : 0 < p) (hr : r < p) (hw : w < p)
    (hl : M * p + w - (q * p + r) < M * p) (hrw : r ≠ w) (hlm : q * p + r ≤ M * p + w)
    (hkl : k < q * p) :
    ¬ p ∣ (M * p + w - (q * p + r)) ∧
      bandEnd p w (M * p + w - (q * p + r)) ≤ M * p + w - k := by
  rcases Nat.lt_or_gt_of_ne hrw with hrw | hrw
  · -- r < w
    have hqM : q ≤ M := by
      by_contra hno
      obtain ⟨c, hc⟩ : ∃ c, q = M + 1 + c := ⟨q - M - 1, by omega⟩
      subst hc
      simp only [Nat.add_mul, Nat.one_mul] at hlm
      omega
    obtain ⟨a, rfl⟩ : ∃ a, M = q + a := ⟨M - q, by omega⟩
    simp only [Nat.add_mul] at *
    have e : q * p + a * p + w - (q * p + r) = a * p + (w - r) := by omega
    rw [e]
    refine ⟨fun h => ?_, ?_⟩
    · have := (Nat.dvd_add_right (dvd_mul_left p a)).1 h
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · rw [bandEnd_of hp a (w - r) (by omega), if_pos (by omega)]
      omega
  · -- r > w
    have hqM : q < M := by
      by_contra hno
      obtain ⟨c, hc⟩ : ∃ c, q = M + c := ⟨q - M, by omega⟩
      subst hc
      simp only [Nat.add_mul] at hlm
      omega
    obtain ⟨a, rfl⟩ : ∃ a, M = q + 1 + a := ⟨M - q - 1, by omega⟩
    simp only [Nat.add_mul, Nat.one_mul] at *
    have e : q * p + p + a * p + w - (q * p + r) = a * p + (p + w - r) := by omega
    rw [e]
    refine ⟨fun h => ?_, ?_⟩
    · have := (Nat.dvd_add_right (dvd_mul_left p a)).1 h
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [bandEnd_of hp a (p + w - r) (by omega), if_neg (by omega)]
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem bandEnd_reflect {p w M k l : ℕ} (hp : 0 < p) (hw : w < p)
    (hl : M * p + w - l < M * p) (hlw : l % p ≠ w) (hlm : l ≤ M * p + w)
    (hkl : k < l / p * p) :
    ¬ p ∣ (M * p + w - l) ∧ bandEnd p w (M * p + w - l) ≤ M * p + w - k := by
  have hq := Nat.div_add_mod l p
  have hr := Nat.mod_lt l hp
  have hl' : l = l / p * p + l % p := by rw [mul_comm]; exact hq.symm
  generalize l / p = q at *
  generalize l % p = r at *
  subst hl'
  exact bandEnd_reflect_qr hp hr hw hl hlw hlm hkl

/-- The exterior multiplier `𝒦` of the reading `+` of the board of `B`. -/
noncomputable def kPlus (B : Diagram) :
    Matrix (Fin (Prof.span (cellProfile B).2 + 1)) (Fin (Prof.span (cellProfile B).2 + 1))
      LambdaField :=
  kOp (bdL B) (unitU _ (bdL B) jtSeries) (unitU _ (antiT (bdL B)) jtSeries)

/-- The exterior multiplier of the reading `-`: the turn of `kPlus`. -/
noncomputable def kMinus (B : Diagram) :
    Matrix (Fin (Prof.span (cellProfile B).2 + 1)) (Fin (Prof.span (cellProfile B).2 + 1))
      LambdaField :=
  kOp (antiT (bdL B)) (unitU _ (antiT (bdL B)) jtSeries) (unitU _ (bdL B) jtSeries)

theorem antiT_kPlus (B : Diagram) : antiT (kPlus B) = kMinus B := antiT_kOp _ _ _

/-- A matrix with a vanishing row tail times a Toeplitz matrix keeps the vanishing tail. -/
theorem ext_mul_mulMat_zero {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g : LambdaField⟦X⟧) {i d : ℕ} (hP : ∀ k, d ≤ k → Operators.ext P i k = 0) {l : ℕ}
    (hl : d ≤ l) : Operators.ext (P * mulMat m g) i l = 0 := by
  by_cases h : i < m + 1 ∧ l < m + 1
  · have e : Operators.ext (P * mulMat m g) i l = (P * mulMat m g) ⟨i, h.1⟩ ⟨l, h.2⟩ :=
      Operators.ext_fin _ ⟨i, h.1⟩ ⟨l, h.2⟩
    rw [e, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjl : (j : ℕ) < l
    · rw [mulMat_apply, if_neg (by simp only; omega), mul_zero]
    · have := hP j (by omega)
      have e2 : Operators.ext P i (j : ℕ) = P ⟨i, h.1⟩ j := by
        unfold Operators.ext; simp [h.1, j.2]
      rw [e2] at this
      rw [this, zero_mul]
  · unfold Operators.ext
    rw [dif_neg h]

theorem kPlus_eq (B : Diagram) :
    kPlus B = projOp _ (bdL B) jtSeries *
      mulMat _ (wOf jtSeries (unitU _ (bdL B) jtSeries) (unitU _ (antiT (bdL B)) jtSeries))⁻¹ := by
  obtain ⟨hLB, h0, hlast⟩ := bdL_facts B
  obtain ⟨hL', h0', -⟩ := board_antiT hLB h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU _ (bdL B) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLB.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU _ (antiT (bdL B)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  exact (projOpOf_mul_inv_wOf (bdL B) hH hU hU').symm

theorem kMinus_eq (B : Diagram) :
    kMinus B = projOp _ (antiT (bdL B)) jtSeries *
      mulMat _ (wOf jtSeries (unitU _ (antiT (bdL B)) jtSeries) (unitU _ (bdL B) jtSeries))⁻¹ := by
  obtain ⟨hLB, h0, hlast⟩ := bdL_facts B
  obtain ⟨hL', h0', -⟩ := board_antiT hLB h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU _ (bdL B) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLB.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU _ (antiT (bdL B)) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  exact (projOpOf_mul_inv_wOf (antiT (bdL B)) hH hU' hU).symm

variable {A R : Diagram} {M N : ℕ} {l l' : LambdaField⟦X⟧}

/-- **`stripBounds_of_strip`.**  The row and column restrictions of `lem:strip` for the composite
`B = A ∘_ω E`: `P = projOp L`, `𝒦 = kOp L U U'`, `m = M p + w`.  The strip formula of the board
(`strip_formula`) and that of the turned board (`hstrip'`) are the inputs. -/
theorem stripBounds_of_strip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l')) :
    StripBounds (projOp _ (bdL (ω.compose A)) jtSeries) (kPlus (ω.compose A)) p ω.width M := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  rw [hspA] at hsA
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hm : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_bd hC, hsA]
  have rP := rowP_plus hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip
  have rM := rowP_minus hω hp hf hA hR hspA hspR hMN hRrow hl0' hstrip'
  refine ⟨?_, ?_, ?_⟩
  · intro k l hk hkp hl
    exact rP k hk hkp l (le_trans (bandEnd_le hp0 hw) hl)
  · intro k l hk hkp hl
    rw [kPlus_eq]
    exact ext_mul_mulMat_zero _ _ (fun l' hl' => rP k hk hkp l' hl')
      (le_trans (bandEnd_le hp0 hw) hl)
  · intro k l hl hlw hkl
    by_cases hlm : l ≤ Prof.span (cellProfile (ω.compose A)).2
    · by_cases hkm : k ≤ Prof.span (cellProfile (ω.compose A)).2
      · have e := ext_antiT (kPlus (ω.compose A)) (a := Prof.span (cellProfile (ω.compose A)).2 - l)
          (b := Prof.span (cellProfile (ω.compose A)).2 - k) (by omega) (by omega)
        rw [antiT_kPlus] at e
        have e' : Prof.span (cellProfile (ω.compose A)).2 -
            (Prof.span (cellProfile (ω.compose A)).2 - k) = k := by omega
        have e'' : Prof.span (cellProfile (ω.compose A)).2 -
            (Prof.span (cellProfile (ω.compose A)).2 - l) = l := by omega
        rw [e', e''] at e
        rw [← e, kMinus_eq]
        have hr := bandEnd_reflect hp0 hw (M := M) (k := k) (l := l) (by omega) hlw
          (by omega) hkl
        rw [← hm] at hr
        refine ext_mul_mulMat_zero _ _ (fun l' hl' => rM _ (by omega) hr.1 l' hl') hr.2
      · exact absurd hkl (by have := Nat.div_mul_le_self l p; omega)
    · exact Operators.ext_of_ge_right _ (by omega) k

end Composite

end SkewRestorationClock.Strip
