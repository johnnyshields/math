/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadPerH
import SkewRestorationBash.Exit.StraightHeadColumnWords

/-!
# Native free heads give the head words and the seam words

A free head of the mate is native when its words on the whole head band `[kp, kp + w]` are the words
of the mark's own composite band at a coarse outer bit.  Off the holes of the mark, every such band
reads the overlap `W`, and the dictionary between `W` and the inner `E` turns this into the head
words at `r > 0` and the seam word at `r = 0`, in each of the four attachment cases.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

/-- The words of the mate on the head band of grid `k` are those of the mark's composite band at
some grid `i` of some connected outer. -/
def CellsNativeHeadAt (H : Diagram) (ω : MarkedInner) (k : ℕ) : Prop :=
  ∃ A : Diagram, IsConnectedSkew A ∧ ∃ i : ℤ, 0 ≤ i ∧ i ≤ (span A : ℤ) ∧
    ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw H ((k : ℤ) * ω.period + x) = Xw (ω.compose A) (i * ω.period + x) ∧
      Yw H ((k : ℤ) * ω.period + x) = Yw (ω.compose A) (i * ω.period + x)

theorem native_head_seam_words {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period) {H : Diagram} {k : ℕ}
    (hnat : CellsNativeHeadAt H ω k) :
    CellsHeadWordsAt H ω s t k ∧
      ((0 ∉ holesB ω.case s t → Xw H ((k : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((k : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  obtain ⟨A, hA, i, hi0, hi1, hw⟩ := hnat
  have hwz : 0 ≤ ω.widthZ := by
    change 0 ≤ (ω.width : ℤ)
    positivity
  constructor
  · intro r hr0 hrw
    obtain ⟨e1, e2⟩ := hw r hr0.le hrw
    obtain ⟨n1, n2⟩ := terminal_native_word_nonport hLN hph hf hA hi0 hi1 hr0.le hrw
    have d := (terminal_dual_mark_words' hLN hph hr0.le hrw).2
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [e1, n1 hx]
      rcases hc : ω.case <;> simp_all [holesB]
    · rw [e2, n2 hx]
      rcases hc : ω.case <;> simp_all [holesA]
  · obtain ⟨e1, e2⟩ := hw 0 le_rfl hwz
    obtain ⟨n1, n2⟩ := terminal_native_word_nonport hLN hph hf hA hi0 hi1 le_rfl hwz
    have d := (terminal_dual_mark_words' hLN hph le_rfl hwz).1
    have x0 := Xw_zero ω.W
    have y0 := Yw_zero ω.W
    simp only [add_zero] at e1 e2 n1 n2 d
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [e1, n1 hx]
      have := d.1
      rcases hc : ω.case <;> simp_all [holesB]
    · rw [e2, n2 hx]
      have := d.2
      rcases hc : ω.case <;> simp_all [holesA]

/-- The pure-cell exit for one mate, from the nativity of its free heads alone: the central words
and, at every free grid, the head band as a native composite band. -/
theorem cells_exit_of_native_heads {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) {ω : MarkedInner} (hdata : CellsMarkData H χ ω)
    (hcen : CellsCentralWords H χ ω) {s t : ℤ} (hph : ω.HasPhases s t)
    (hnat : 0 < ω.widthZ → ∀ k : ℕ, 1 ≤ k → k < span χ.D → ¬ CellsStartsAt H ω (k - 1) →
      ¬ CellsStartsAt H ω k → CellsNativeHeadAt H ω k) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hωl, hper, hwid, -⟩ := id hdata
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have key : 0 < ω.widthZ → ω.IsLegalNonempty ∧ ω.IsPhases s t := by
    intro hw
    rcases hph with ⟨hW0, -, -⟩ | ⟨hW, hp⟩
    · exfalso
      have hz := (show ω.IsLegalEmpty from ⟨hωl, hW0⟩).width_zero
      omega
    · exact ⟨⟨hωl, hW⟩, hp⟩
  refine cells_exit_of_free_words hJ hset hdata hcen hph
    (fun hw k hk1 hkM h1 h2 => ?_) (fun hw k hk1 hkM h1 h2 => ?_)
  · obtain ⟨hLN, hp⟩ := key hw
    exact (native_head_seam_words hLN hp hq' (hnat hw k hk1 hkM h1 h2)).1
  · obtain ⟨hLN, hp⟩ := key hw
    exact (native_head_seam_words hLN hp hq' (hnat hw k hk1 hkM h1 h2)).2

end SkewRestorationBash
