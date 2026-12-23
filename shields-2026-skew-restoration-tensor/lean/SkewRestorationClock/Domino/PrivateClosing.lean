/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateClosing.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateRises
import SkewRestorationClock.Domino.PrivateOrbit
import SkewRestorationClock.Domino.PrivateCost

/-!
# `prop:private-period`: the branch `d ≥ 3m`

Formalizes, in `shields-2026-skew-restoration-clock.tex`, the end of the proof of
`prop:private-period` for `d ≥ 3m`: "In `eq:private-scan` take `t = -v_*` and `v_* ≤ y ≤ d - 2`
private. Terms `n > b_*` cross zero or exceed the upper bound since `d - 1 - v_* ≥ m`. For
`0 < n ≤ b_*` each contributing list has reach `n - v_*`, preserved by `n` by the preceding
calculation and by `r` since `m ∣ r`. The constant term gives `p_{-v_*}(y + r) = p_{-v_*}(y)`. The
omitted positions `0, ..., v_* - 1, d - 1` have distinct residues modulo `m`. Each `r`-orbit
modulo `d` misses at most one increment, which its cyclic sum restores. Thus `r` preserves the
entire family through `v_*`, contradicting `e(v_*) = d`."

`no_second_rise_three`: a second rise `0 < r < d` is impossible, given the preservation by the
indices `n` of the nonzero coefficients `G_n` (`GPres`, the output of `lem:two-input` through the
logarithmic derivative of `G`).

Sorry-free; the rise data and `GPres` are hypotheses.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **No second rise for `d ≥ 3m`.**  `vs = v_*`, `T = v_* - 1`, `m = e(T)`, `e(v_*) = d`,
`v_* + 1 < m`, `m ∣ d`, `3m ≤ d`; `GPres`: a nonzero `G_n`, `0 < n ≤ d - 2`, preserves every level
`v ≤ T` with `n + v ≤ v_*`. -/
theorem no_second_rise_three (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r) (hr0 : 0 < r)
    (hrd : r < d)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (hGpf : ∀ n, n ≤ d - 2 → ¬ g ∣ n → coeff n (f * S.û⁻¹) = 0)
    (hG0 : coeff 0 (f * S.û⁻¹) ≠ 0) {T vs m : ℕ} (hT : T + 1 = vs) (hvm : vs + 1 < m)
    (hmd : m ∣ d) (h3 : 3 * m ≤ d)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = m)
    (hV : eLev g (cycProj S.L jtSeries S.û) (vs : ℤ) = d)
    (GPres : ∀ n : ℕ, 0 < n → n ≤ d - 2 → coeff n (f * S.û⁻¹) ≠ 0 → ∀ v : ℤ, v ≤ T →
      (n : ℤ) + v ≤ vs → LevelPer g (cycProj S.L jtSeries S.û) v n) : False := by
  set P := cycProj S.L jtSeries S.û with hP
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_dvd_iff] at hgd; omega
    · exact h
  have hTd : (T : ℤ) ≤ (d : ℤ) - 2 := by omega
  have hTm : T + m + 1 ≤ d := by omega
  have hne : ∃ c, IsJoint g P (T : ℤ) c := ⟨d, hd, hgd, privJoint_mono hTd hJ⟩
  have hmem := eLev_mem hne
  rw [hM] at hmem
  obtain ⟨hm0, hgm, hJm⟩ := hmem
  have hmr : m ∣ r := rise_dvd hp S hd hgd hdp hrp hgr hr0 hJ f hXA hHB hGpf hG0 hTd hM hTm
  have hJr := rise_joint hp S hd hgd hdp hrp hgr hJ f hXA hHB hGpf hG0 hgm hm0 hJm hTm
  -- the known increments of the level `v_*`
  have hknown : ∀ j : ℕ, j + vs + 2 ≤ d → ¬ g ∣ j + vs → sLevel P (vs : ℤ) (j + r) = sLevel P (vs : ℤ) j := by
    intro j hj hjg
    set y := j + vs with hy
    have hyd : y + 2 ≤ d := hj
    have hpriv_y : ¬ g ∣ y := hjg
    have hreach : ∀ n : ℕ, d - 1 ≤ n →
        sLevel P (((y : ℤ) - j) - n) (j + r + n) = 0 := by
      intro n hn
      refine priv_reach_zero hgm hm0 hJm (v := _) ?_ ?_ _ ?_
      · rw [hy]; push_cast; omega
      · rw [hy]; push_cast; omega
      · intro h
        apply hpriv_y
        have e : ((j + r + n : ℕ) : ℤ) + (((y : ℤ) - j) - n) = (y : ℤ) + r := by
          rw [hy]; push_cast; ring
        rw [e] at h
        have h2 : (g : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.2 hgr
        have := (dvd_add_left h2).1 h
        exact Int.natCast_dvd_natCast.1 this
    have hsc := scan_levels_gen hp S hd hgd hdp hrp hgr hJ f hXA hHB hGpf j hpriv_y hyd hreach
    rw [Finset.sum_eq_single 0] at hsc
    · simp only [mul_zero, Nat.cast_zero, sub_zero, add_zero] at hsc
      have hlev : ((y : ℤ) - j) = vs := by rw [hy]; push_cast; ring
      rw [hlev] at hsc
      have := (mul_eq_zero.1 hsc).resolve_left hG0
      exact (sub_eq_zero.1 this).symm
    · intro κ hκ hκ0
      have hκ' := Finset.mem_range.1 hκ
      have hnd : g * κ ≤ d - 2 := by
        have := (Nat.le_div_iff_mul_le hg0).1 (Nat.lt_succ_iff.1 hκ')
        linarith
      have hn0 : 0 < g * κ := Nat.mul_pos hg0 (Nat.pos_of_ne_zero hκ0)
      by_cases hG : coeff (g * κ) (f * S.û⁻¹) = 0
      · rw [hG, zero_mul]
      have hlp := GPres (g * κ) hn0 hnd hG ((vs : ℤ) - ((g * κ : ℕ) : ℤ)) (by omega) (by omega)
      have hlev : ((y : ℤ) - j) = vs := by rw [hy]; push_cast; ring
      rw [hlev]
      have hp1 : ¬ (g : ℤ) ∣ (((j : ℕ) : ℤ) + ((vs : ℤ) - ((g * κ : ℕ) : ℤ))) := by
        intro h
        apply hpriv_y
        have e : ((j : ℤ) + ((vs : ℤ) - ((g * κ : ℕ) : ℤ))) = (y : ℤ) - g * κ := by
          rw [hy]; push_cast; ring
        rw [e] at h
        have h2 : (g : ℤ) ∣ (g * κ : ℤ) := ⟨κ, rfl⟩
        have := dvd_add h h2
        simp only [sub_add_cancel] at this
        exact Int.natCast_dvd_natCast.1 this
      have hp2 : ¬ (g : ℤ) ∣ ((((j + g * κ : ℕ)) : ℤ) + ((vs : ℤ) - ((g * κ : ℕ) : ℤ))) := by
        intro h
        apply hpriv_y
        have e : (((j + g * κ : ℕ) : ℤ) + ((vs : ℤ) - ((g * κ : ℕ) : ℤ))) = (y : ℤ) := by
          rw [hy]; push_cast; ring
        rw [e] at h
        exact Int.natCast_dvd_natCast.1 h
      have h1 := hlp j hp1
      have h2 := hJr ((vs : ℤ) - ((g * κ : ℕ) : ℤ)) (j + g * κ) (by omega) hp2
      rw [show j + r + g * κ = (j + g * κ) + r by ring, h2, h1]
      ring
    · intro hK'
      exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) hK'
  -- the orbit argument
  have hJvs : PrivJoint g d P (vs : ℤ) := privJoint_mono (by omega) hJ
  have hext := orbit_extend (fun j => sLevel P (vs : ℤ) j) hgd hgr hmd hmr (show vs < m by omega)
    hd (fun j hj => hJvs (vs : ℤ) j le_rfl (by
      intro h
      apply hj
      have : ((j : ℤ) + vs) = ((j + vs : ℕ) : ℤ) := by push_cast; ring
      rw [this] at h
      exact Int.natCast_dvd_natCast.1 h))
    (fun j hj hjg => hknown j hj hjg)
  have hJrv : PrivJoint g r P (vs : ℤ) := by
    intro v i hv hpriv
    rcases lt_or_eq_of_le hv with hlt | heq
    · exact hJr v i (by omega) hpriv
    · rw [heq]
      refine hext i ?_
      intro h
      apply hpriv
      rw [heq]
      have : ((i : ℤ) + vs) = ((i + vs : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact Int.natCast_dvd_natCast.2 h
  have hnev : ∃ c, IsJoint g P (vs : ℤ) c := ⟨d, hd, hgd, privJoint_mono (by omega) hJ⟩
  have hdvd := eLev_dvd hnev (show IsJoint g P (vs : ℤ) r from ⟨hr0, hgr, hJrv⟩)
  rw [hV] at hdvd
  exact absurd (Nat.le_of_dvd hr0 hdvd) (by omega)

end SkewRestorationClock.Domino
