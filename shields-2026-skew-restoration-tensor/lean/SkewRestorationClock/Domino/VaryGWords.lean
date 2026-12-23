/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGWords.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryGHead
import SkewRestorationClock.Domino.VaryCountWords

/-!
# Words of a strip whose off-grid rows have period `q`: the initial block bounds every block

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`): "Thus no component crosses the end of the first \(g\) sites in the initial proper
period ...  This is a cut, so with the actual \(11\) restored at the origin the first \(g\) sites
have \(g+1\) occupied bits. ...  Thus the initial \(g\) sites bound both actual labels from above
by repetition."

For a profile `P` of span at least `2p` with the cut `H_B(p - 1) = 1`, `q ∣ p`, `q < p`, and a
strip `S` of `P` whose individual operator `indOp S S₁ S₂` has `RowPeriodic q`:

* `words_up_offgrid`: for `i < 2p`, `Y(i) = 1 → Y(i % q) = 1` and `X(i % q) = 1 → X(i) = 1`, at
  every residue;
* `height_cut_offgrid`: `H_B(q - 1) = 1`;
* `block_support_count`: the first `q` sites carry `q + 1` occupied bits,
  `∑_{r < q} (Y(r) + (1 - X(r))) = q + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **Every block is below the initial block.**  For `i < 2p`: `Y(i) = 1 → Y(i % q) = 1` and
`X(i % q) = 1 → X(i) = 1`. -/
theorem words_up_offgrid {n : ℕ} (P : Profile n) {p q : ℕ} (hq : 0 < q) (hqp : q ∣ p)
    (hm : 2 * p ≤ Prof.span P) (hcut : heightB P.cells (p - 1) = 1)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hper : RowPeriodic q (indOp S S₁ S₂)) (i : ℕ) (hi : i < 2 * p) :
    (wordY P.cells i = 1 → wordY P.cells (i % q) = 1) ∧
      (wordX P.cells (i % q) = 1 → wordX P.cells i = 1) := by
  have hp : 0 < p := by omega
  obtain ⟨D1, D2⟩ := strip_dict P hp hm hcut hSU hL (S₁ := S₁) (S₂ := S₂)
  have hqp' : q ≤ p := Nat.le_of_dvd hp hqp
  have hρq : i % q < q := Nat.mod_lt _ hq
  have hρp : i % q < p := by omega
  by_cases hρ0 : i % q = 0
  · refine ⟨fun _ => by rw [hρ0, wordY_zero], fun h => ?_⟩
    rw [hρ0, wordX_zero] at h
    norm_num at h
  · have hρ1 : 1 ≤ i % q := by omega
    by_cases hlt : i < p
    · have hi0 : i ≠ 0 := by intro h0; rw [h0] at hρ0; simp at hρ0
      have hfl := head_flags_offgrid hq hqp hper (i % q) i hρ1 hρq hρp hlt rfl
      refine ⟨fun hy => ?_, fun hx => ?_⟩
      · have h1 := ((D2 ⟨i, hlt⟩).1 hi0).mp hy
        exact ((D2 ⟨i % q, hρp⟩).1 hρ0).mpr (fun hr => h1 (hfl.2.1 hr))
      · have h1 := (D2 ⟨i % q, hρp⟩).2.mp hx
        exact (D2 ⟨i, hlt⟩).2.mpr (fun hc => h1 (hfl.2.2.2 hc))
    · have hge : p ≤ i := not_lt.mp hlt
      obtain ⟨m, hm'⟩ := hqp
      have hi' : i - p < p := by omega
      have hmod : (i - p) % q = i % q := by
        have : i = q * m + (i - p) := by omega
        conv_rhs => rw [this, Nat.mul_add_mod]
      have hfl := head_flags_offgrid hq ⟨m, hm'⟩ hper (i % q) (i - p) hρ1 hρq hρp hi' hmod
      have ei : p + (i - p) = i := by omega
      refine ⟨fun hy => ?_, fun hx => ?_⟩
      · have hy' : wordY P.cells (p + ((⟨i - p, hi'⟩ : Fin p) : ℕ)) = 1 := by
          simp only; rw [ei]; exact hy
        have h1 := (D1 ⟨i - p, hi'⟩).1.mp hy'
        exact ((D2 ⟨i % q, hρp⟩).1 hρ0).mpr (fun hr => h1 (hfl.1 hr))
      · have h1 := (D2 ⟨i % q, hρp⟩).2.mp hx
        have := (D1 ⟨i - p, hi'⟩).2.mpr (fun hc => h1 (hfl.2.2.1 hc))
        simp only at this
        rw [ei] at this
        exact this

/-- **The initial block of a strip with off-grid rows of period `q` has a cut after `q - 1`.** -/
theorem height_cut_offgrid {n : ℕ} (P : Profile n) {p q : ℕ} (hq : 0 < q) (hqp : q ∣ p)
    (hqlt : q < p) (hm : 2 * p ≤ Prof.span P)
    (hcut : heightB P.cells (p - 1) = 1) {S S₁ S₂ : AnyStrip LambdaField p jtSeries}
    (hSU : S.U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC P p) (neutralI P p))
    (hper : RowPeriodic q (indOp S S₁ S₂)) :
    heightB P.cells (q - 1) = 1 := by
  classical
  have hp : 0 < p := by omega
  obtain ⟨D1, D2⟩ := strip_dict P hp hm hcut hSU hL (S₁ := S₁) (S₂ := S₂)
  have hap1 : q - 1 + 1 < p := by omega
  have hzero := (head_struct_offgrid hq hqp hper 0 (by omega)).2
  set Z := zeroRow0 (constM (indOp S S₁ S₂)) with hZdef
  have hcutZ : ∀ x y : Fin p, (x : ℕ) ≤ q - 1 → q - 1 < (y : ℕ) → Z x y = 0 := by
    intro x y hx hy
    by_cases hx0 : (x : ℕ) = 0
    · simp [hZdef, zeroRow0, hx0]
    · have h1 := hzero x y (by omega) hx (by simpa using hy) y.2
      have e : q * 0 + (x : ℕ) = x := by simp
      rw [e, ent_fin] at h1
      simp only [hZdef, zeroRow0, Matrix.of_apply, if_neg hx0]
      exact h1
  have hc := count_flags_eq Z hap1 hcutZ
  have hZ0 : ∀ y, Z ⟨0, hp⟩ y = 0 := fun y => by simp [hZdef, zeroRow0]
  have eA : ((range (q - 1 + 1)).filter fun k => ∃ hk : k < p, ¬ RowInPrev Z ⟨k, hk⟩) =
      (range (q - 1 + 1)).filter (fun k => wordY P.cells k = 1 ∧ k ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp, hr⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hr (rowInPrev_zero_of hp hZ0)
      exact ⟨hk, ((D2 ⟨k, hkp⟩).1 hk0).mpr hr, hk0⟩
    · rintro ⟨hk, hy, hk0⟩
      have hkp : k < p := by omega
      exact ⟨hk, hkp, ((D2 ⟨k, hkp⟩).1 hk0).mp hy⟩
  have eB : ((range (q - 1 + 1)).filter fun k => ∃ hk : k < p, ¬ ColInNext Z ⟨k, hk⟩) =
      (range (q - 1 + 1)).filter (fun k => wordX P.cells k = 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hkp, hr⟩
      exact ⟨hk, (D2 ⟨k, hkp⟩).2.mpr hr⟩
    · rintro ⟨hk, hx⟩
      have hkp : k < p := by omega
      exact ⟨hk, hkp, (D2 ⟨k, hkp⟩).2.mp hx⟩
  rw [eA, eB] at hc
  have hspan : q - 1 < Prof.span P := by omega
  exact (cut_iff_heightB P hspan).mp (by
    rw [card_rows_le P hspan, card_cols_le P hspan]
    exact hc.symm)

/-- **The first `q` sites carry `q + 1` occupied bits.** -/
theorem block_support_count {B : Diagram} {q : ℕ} (hq : 0 < q) (h : heightB B (q - 1) = 1) :
    ∑ r ∈ range q, (wordY B r + (1 - wordX B r)) = (q : ℤ) + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  have := head_support_count h
  simp only [Nat.add_sub_cancel] at this ⊢
  rw [this]
  push_cast
  ring

end SkewRestorationClock.Domino
