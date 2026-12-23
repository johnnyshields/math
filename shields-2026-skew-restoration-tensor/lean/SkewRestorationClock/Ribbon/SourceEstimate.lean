/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/SourceEstimate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PrivateSets

/-!
# The splits of the source: `lem:private-count`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`).  For a board `e` on `Fin (m + 1)`,
`m = J + p + w` with `p = w + 1 + L + 1` (`J = (M - 1) p`), with the cuts at the heads, the repetition
of the first private window on the last one, the reflected neutral head at `p` of each reading an
allowed alternative of the initial head of the other (`Alt`), and a color of span `σ ≤ w`: every split
`i + j = r + n + 1` of the increasing start lists `x`, `x'` of the two readings (`e` and `turnPair e`)
has `x_i + x'_j ≥ C_* = p + w - σ` (`source_split_bound`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- A cut of the board at `D` is a cut of the turned board at `m + 1 - D`. -/
theorem turn_cut (e : C ≃ I) {D k : ℕ} (hD : D + k = m + 1)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < D → ((e c : Fin (m + 1)) : ℕ) < D)
    (c : I.map Fin.revPerm.toEmbedding) (hc : ((c : Fin (m + 1)) : ℕ) < k) :
    ((turnPair e c : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val < k := by
  have h0 := cross_zero_of (e := e) hcut
  have h1 := cross_turn e k
  rw [show m + 1 - k = D by omega, h0] at h1
  exact cut_of_cross_zero (turnPair e) h1 c hc

open Classical in
/-- **`lem:private-count`: every split of the source has degree `≥ C_*`.** -/
theorem source_split_bound {w L J σ : ℕ} (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (hm : m = J + (w + 1 + L + 1) + w)
    (hc1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 → ((e c : Fin (m + 1)) : ℕ) < w + 1)
    (hcP : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1)
    (hcQ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < w + 1 + L + 1 + (w + 1))
    (hcJ : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J → ((e c : Fin (m + 1)) : ℕ) < J)
    (hcD : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1))
    (hcE : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < J + (w + 1 + L + 1) →
      ((e c : Fin (m + 1)) : ℕ) < J + (w + 1 + L + 1))
    (hrep : ∀ y, y < L + 1 → (w + 1 + y ∈ startsColor e s₀ ↔ J + (w + 1) + y ∈ startsColor e s₀))
    {qf qf' : ℕ} {x x' : ℕ → ℕ} (hx : Enum (startsColor e s₀) qf x)
    (hx' : Enum (startsColor (turnPair e) s₀) qf' x') (hx0 : x 0 = 0) (hx0' : x' 0 = 0)
    {a₁ a₂ : ℕ}
    (alt₁ : Alt (boardFlags (headBoard (turnPair e) (turnPair_weak e hweak) (by omega : 0 + (w + 1) ≤ m + 1)
        (fun c hc => by omega) (turn_cut e (by omega : (J + (w + 1 + L + 1)) + (0 + (w + 1)) = m + 1) hcE)))
      (boardFlags (turnPair (headBoard e hweak (by omega : w + 1 + L + 1 + (w + 1) ≤ m + 1) hcP hcQ))) a₁)
    (h0I₁ : (0 : Fin (w + 1)) ∉ winSel 0 w (by omega : 0 + (w + 1) ≤ m + 1) (I.map Fin.revPerm.toEmbedding))
    (alt₂ : Alt (boardFlags (headBoard e hweak (by omega : 0 + (w + 1) ≤ m + 1) (fun c hc => by have := hc1 c (by omega); omega) (fun c hc => by have := hc1 c (by omega); omega)))
      (boardFlags (turnPair (headBoard (turnPair e) (turnPair_weak e hweak)
        (by omega : w + 1 + L + 1 + (w + 1) ≤ m + 1)
        (turn_cut e (by omega : (J + (w + 1)) + (w + 1 + L + 1) = m + 1) hcD)
        (turn_cut e (by omega : J + (w + 1 + L + 1 + (w + 1)) = m + 1) hcJ))) ) a₂)
    (h0I₂ : (0 : Fin (w + 1)) ∉ winSel 0 w (by omega : 0 + (w + 1) ≤ m + 1) C) :
    ∃ rp rn n : ℕ, rp = ((startsColor e s₀).filter fun t => t < w + 1).card ∧
      rn = ((startsColor (turnPair e) s₀).filter fun t => t < w + 1).card ∧
      n = ((startsColor e s₀).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      n = ((startsColor (turnPair e) s₀).filter fun t => w + 1 ≤ t ∧ t < w + 1 + L + 1).card ∧
      ∀ i j, i + j = rp + rn + n + 1 → i ≤ qf → j ≤ qf' →
        w + 1 + L + 1 + w - σ ≤ x i + x' j := by
  have hwp : w + 1 + L + 1 + (w + 1) ≤ m + 1 := by omega
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have heT := turnPair_mono e he
  have hwT := turnPair_weak e hweak
  have hcP' := turn_cut e (by omega : (J + (w + 1)) + (w + 1 + L + 1) = m + 1) hcD
  have hcQ' := turn_cut e (by omega : J + (w + 1 + L + 1 + (w + 1)) = m + 1) hcJ
  have hb2gT := turn_cut e (by omega : (J + (w + 1 + L + 1)) + (0 + (w + 1)) = m + 1) hcE
  obtain ⟨z, hz⟩ := Enum.exists (startsColor (turnPair (headBoard e hweak hwp hcP hcQ)) s₀)
  obtain ⟨z', hz'⟩ := Enum.exists (startsColor (turnPair (headBoard (turnPair e) hwT hwp hcP' hcQ')) s₀)
  obtain ⟨hxh, hxbig⟩ := beyond_hx_all he hweak hs₀ hCS hwp hcP hcQ hx hz
  obtain ⟨hxs, h0s⟩ := beyond_suffix e (turnPair e) he hweak heT hwT hs₀ hCS hwp hw0 hcP hcQ hb2gT
    alt₁ h0I₁ hx' hz
  obtain ⟨hyh, hybig⟩ := beyond_hx_all heT hwT hs₀ hCS hwp hcP' hcQ' hx' hz'
  obtain ⟨hys, h0s'⟩ := beyond_suffix (turnPair e) e heT hwT he hweak hs₀ hCS hwp hw0 hcP' hcQ'
    (fun c hc => hc1 c (by omega) |> fun h => by omega) alt₂ h0I₂ hx hz'
  obtain ⟨hf, hb⟩ := private_window_reflect he hweak hs₀ hCS hm hcP hcD hrep
  obtain ⟨rp, rn, n, hrp, hrn, hn, hn', hrefl⟩ :=
    reflect_shape hx hx' (by omega : w + 1 ≤ w + 1 + L + 1) hf hb
  have hN₁ : ((startsColor e s₀).filter fun t => t < w + 1 + L + 1).card = rp + n := by
    rw [card_below_add (startsColor e s₀) (by omega : w + 1 ≤ w + 1 + L + 1), ← hrp, ← hn]
  have hN₁' : ((startsColor (turnPair e) s₀).filter fun t => t < w + 1 + L + 1).card = rn + n := by
    rw [card_below_add (startsColor (turnPair e) s₀) (by omega : w + 1 ≤ w + 1 + L + 1), ← hrn, ← hn']
  rw [hN₁] at hxh hxbig
  rw [hN₁'] at hyh hybig
  rw [← hrn] at hxs h0s
  rw [← hrp] at hys h0s'
  refine ⟨rp, rn, n, hrp, hrn, hn, hn', fun i j hij hi hj => ?_⟩
  exact private_count_estimate (x := x) (x' := x') (z := z) (z' := z') (v := fun α => x (rp + α))
    (hv := fun α _ _ => rfl) (hv' := fun β h1 h2 => hrefl β h1 h2)
    (fun i j h1 h2 h3 => by
      rcases h2.lt_or_eq with h4 | h4
      · exact (hz.1 i j h1 h4 h3).le
      · rw [h4])
    (fun jj h1 h2 => by have := hxh jj h1 h2; omega) hxbig hxs hx0' h0s
    (fun i j h1 h2 h3 => by
      rcases h2.lt_or_eq with h4 | h4
      · exact (hz'.1 i j h1 h4 h3).le
      · rw [h4])
    (fun jj h1 h2 => by have := hyh jj h1 h2; omega) hybig hys hx0 h0s' i j hij hi hj

end SkewRestorationClock.Ribbon
