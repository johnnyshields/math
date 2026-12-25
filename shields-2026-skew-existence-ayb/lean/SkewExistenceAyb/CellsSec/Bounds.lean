/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Words

/-!
# Ordered bounds and the chart they give

The closing step shared by `lem:center-reading` and `prop:successive-periods`: a connected word
whose support labels lie between a lower and an upper mask of period `b`, the two masks differing
in at most two labeled positions, has a proper chart at `b` (`lem:two-positions`).

The last paragraph of the proof of `lem:center-reading` is `obeys_of_windows`: bounds known on
the first and last complete `f` positions of an auxiliary word hold at every position of any word
marked at `f` with the same two windows.
-/

namespace SkewExistenceAyb.CellsSec

open SkewGluing SkewRestorationClock.Words

/-- The support labels of `F` lie between the masks `lo` and `up`, read at the phase modulo
`b`. -/
def Obeys (b : ℕ) (lo up : Label → ℕ → ℤ) (F : Diagram) : Prop :=
  ∀ ℓ, ∀ i ≤ span F, lo ℓ (i % b) ≤ support (wordX F) (wordY F) ℓ i ∧
    support (wordX F) (wordY F) ℓ i ≤ up ℓ (i % b)

/-- The two masks differ in at most two labeled positions. -/
def TwoFree (b : ℕ) (lo up : Label → ℕ → ℤ) : Prop :=
  ∃ S : Finset (Label × ℕ), S.card ≤ 2 ∧ ∀ ℓ r, r < b → (ℓ, r) ∉ S → lo ℓ r = up ℓ r

/-- The largest position at most `N` with phase `r` modulo `f` (for `r ≤ N`). -/
def lastPos (N f r : ℕ) : ℕ := f * ((N - r) / f) + r

lemma lastPos_mod {N f r : ℕ} (hr : r < f) : lastPos N f r % f = r := by
  rw [lastPos, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma lastPos_le {N f r : ℕ} (h : r ≤ N) : lastPos N f r ≤ N := by
  have := Nat.mul_div_le (N - r) f
  unfold lastPos
  omega

/-- The support labels of a connected diagram are binary on `[0, span F]`. -/
lemma support_binary {F : Diagram} (hF : IsConnectedSkew F) (ℓ : Label) {i : ℕ}
    (hi : i ≤ span F) :
    support (wordX F) (wordY F) ℓ i = 0 ∨ support (wordX F) (wordY F) ℓ i = 1 := by
  have h := closedWord_wordX_wordY hF
  have hb : (wordX F i = 0 ∨ wordX F i = 1) ∧ (wordY F i = 0 ∨ wordY F i = 1) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact ⟨Or.inl h.cap_zero.2, Or.inr h.cap_zero.1⟩
    rcases hi.lt_or_eq with h1 | h1
    · exact h.binary i h0 h1
    · subst h1
      exact ⟨Or.inr h.cap_span.2, Or.inl h.cap_span.1⟩
  cases ℓ
  · rcases hb.1 with hx | hx <;> simp [support, hx]
  · exact hb.2

/-- **Ordered bounds give the mark.**  If the support labels of `F` lie between two masks of
period `b` which differ in at most two labeled positions, then `F` has a proper chart at `b`. -/
theorem exists_chart_of_obeys {F : Diagram} (hF : IsConnectedSkew F) {b : ℕ} (hb : 2 ≤ b)
    (hbN : b ≤ span F / 2) {lo up : Label → ℕ → ℤ} (hfree : TwoFree b lo up)
    (h : Obeys b lo up F) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b := by
  obtain ⟨S, hS, heq⟩ := hfree
  have hcard : (diagramVariesSet F b).card ≤ 2 := by
    refine (Finset.card_le_card fun v hv => ?_).trans hS
    obtain ⟨hr, hvar⟩ := mem_variesSet.mp hv
    by_contra hvS
    refine not_varies_iff.mpr (fun i j hi hj hir hjr => ?_) hvar
    have key : ∀ k ≤ span F, k % b = v.2 →
        support (wordX F) (wordY F) v.1 k = lo v.1 v.2 := by
      intro k hk hkr
      have h1 := h v.1 k hk
      rw [hkr, ← heq v.1 v.2 hr hvS] at h1
      exact le_antisymm h1.2 h1.1
    have e := (key i hi hir).trans (key j hj hjr).symm
    rcases v with ⟨ℓ, r⟩
    cases ℓ
    · simp only [support] at e
      simp only [word]
      omega
    · exact e
  have hM : 2 ≤ span F / b := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hN : span F = span F / b * b + span F % b := by
    rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  obtain ⟨-, χ, h1, h2, h3, -⟩ :=
    two_positions hF hb hM (Nat.mod_lt _ (by omega)) hN hcard
  exact ⟨χ, h1, h2, h3⟩

/-- **Transfer from the two end windows** (`lem:center-reading`, end of proof).  `F` is marked at
`f` (at most two labeled positions vary modulo `f`) and `b ∣ f`.  If `Aux` obeys the masks of
period `b` and has the same support labels as `F` on the first and on the last complete `f`
positions, then `F` obeys the masks everywhere. -/
theorem obeys_of_windows {F Aux : Diagram} (hF : IsConnectedSkew F) {b f M w : ℕ}
    (hf : 2 ≤ f) (hbf : b ∣ f) (hM : 2 ≤ M) (hw : w < f) (hN : span F = M * f + w)
    (hV : (diagramVariesSet F f).card ≤ 2) (hAux : f ≤ span Aux + 1)
    {lo up : Label → ℕ → ℤ} (hA : Obeys b lo up Aux)
    (hfirst : ∀ ℓ, ∀ r < f,
      support (wordX F) (wordY F) ℓ r = support (wordX Aux) (wordY Aux) ℓ r)
    (hlast : ∀ ℓ, ∀ r < f, support (wordX F) (wordY F) ℓ (lastPos (span F) f r)
      = support (wordX Aux) (wordY Aux) ℓ (lastPos (span Aux) f r)) :
    Obeys b lo up F := by
  intro ℓ i hi
  have hfpos : 0 < f := by omega
  set r := i % f with hr
  have hrf : r < f := Nat.mod_lt _ hfpos
  have hfN : f ≤ span F := by
    have : f ≤ M * f := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hrN : r ≤ span F := by omega
  have hrA : r ≤ span Aux := by omega
  have hbmod : ∀ k, k % f = r → k % b = i % b := fun k hk => by
    rw [← Nat.mod_mod_of_dvd k hbf, hk, hr, Nat.mod_mod_of_dvd i hbf]
  -- the bounds at the first and at the last window
  have hfi : lo ℓ (i % b) ≤ support (wordX F) (wordY F) ℓ r ∧
      support (wordX F) (wordY F) ℓ r ≤ up ℓ (i % b) := by
    rw [hfirst ℓ r hrf, ← hbmod r (Nat.mod_eq_of_lt hrf)]
    exact hA ℓ r hrA
  have hla : lo ℓ (i % b) ≤ support (wordX F) (wordY F) ℓ (lastPos (span F) f r) ∧
      support (wordX F) (wordY F) ℓ (lastPos (span F) f r) ≤ up ℓ (i % b) := by
    rw [hlast ℓ r hrf, ← hbmod _ (lastPos_mod (N := span Aux) hrf)]
    exact hA ℓ _ (lastPos_le hrA)
  by_cases hvar : Varies (span F) f (wordX F) (wordY F) ℓ r
  · obtain ⟨⟨-, hports, -⟩, -⟩ := two_positions hF hf hM hw hN hV
    have hv : (ℓ, r) ∈ diagramVariesSet F f := mem_variesSet.mpr ⟨hrf, hvar⟩
    obtain ⟨hrw, h1, h0⟩ := hports _ hv
    dsimp only at hrw h1 h0
    have hlp : lastPos (span F) f r = M * f + r := by
      have : (span F - r) / f = M := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · rw [add_mul, one_mul]; omega
      rw [lastPos, this, mul_comm]
    rw [h1] at hfi
    rw [hlp, h0] at hla
    rcases support_binary hF ℓ hi with e | e <;> rw [e] <;> omega
  · have e : support (wordX F) (wordY F) ℓ i = support (wordX F) (wordY F) ℓ r := by
      by_contra hne
      refine hvar ⟨i, Finset.mem_range.mpr (by omega), r, Finset.mem_range.mpr (by omega), rfl,
        Nat.mod_eq_of_lt hrf, fun hw' => hne ?_⟩
      cases ℓ
      · simp only [word] at hw'
        simp only [support, hw']
      · exact hw'
    rw [e]
    exact hfi

/-- **`lem:center-reading`, from the bounds on the auxiliary.**  `L` is a connected word of span
`J f + w` (`J ≥ 2`) marked at `f`, and `b ∣ f`.  If some word obeys masks of period `b` differing
in at most two labeled positions and has the first and last `f` positions of `L`, then `L` has a
proper chart at `b`.

The production of such an auxiliary word, the body of the proof in the paper, is the hypothesis
`hAux`. -/
theorem center_reading_of_auxiliary {L : Diagram} (hL : IsConnectedSkew L) {b f J w : ℕ}
    (hb : 2 ≤ b) (hbf : b ∣ f) (hf : 0 < f) (hJ : 2 ≤ J) (hw : w < f)
    (hN : span L = J * f + w) (hV : (diagramVariesSet L f).card ≤ 2)
    (hAux : ∃ (Aux : Diagram) (lo up : Label → ℕ → ℤ), f ≤ span Aux + 1 ∧ TwoFree b lo up ∧
      Obeys b lo up Aux ∧
      (∀ ℓ, ∀ r < f,
        support (wordX L) (wordY L) ℓ r = support (wordX Aux) (wordY Aux) ℓ r) ∧
      ∀ ℓ, ∀ r < f, support (wordX L) (wordY L) ℓ (lastPos (span L) f r)
        = support (wordX Aux) (wordY Aux) ℓ (lastPos (span Aux) f r)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf L ∧ χ.period = b := by
  obtain ⟨Aux, lo, up, hfA, hfree, hA, hfirst, hlast⟩ := hAux
  have hbf' : b ≤ f := Nat.le_of_dvd hf hbf
  have hbN : b ≤ span L / 2 := by
    have : 2 * f ≤ J * f := Nat.mul_le_mul_right _ hJ
    omega
  exact exists_chart_of_obeys hL hb hbN hfree
    (obeys_of_windows hL (hb.trans hbf') hbf hJ hw hN hV hfA hA hfirst hlast)

end SkewExistenceAyb.CellsSec
