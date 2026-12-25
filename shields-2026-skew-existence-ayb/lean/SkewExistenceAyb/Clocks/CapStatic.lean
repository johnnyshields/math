/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CapWords

/-!
# The static part of the log quotient in `lem:cap-period`

`eq:static-log` at the outputs on the pitch, and what it leaves of `eq:coarse-leading`.  The
comparison of `A = ω ∘ S` with `ω ∘ S'^*` is a series in `z^f` carrying the first difference of
the outers, so if the outers `S` and `S'^*` agree through `m`, the log row `m f` of `A` against
the turn of `B` is that of `ω ∘ S'^*` against the turn of `B`: two words with the same outer and
the inners `ω`, `ω^*`.  Only the vanishing of the derivative of this neutral row at the leading
input is then needed.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.ClosingColumn
open PowerSeries (coeff)

variable {A B : Diagram}

/-- **`eq:static-log` at the outputs on the pitch.**  If the outers agree through `m`, then
`ω ∘ S'^*` has the inputs of `A` through `m f`. -/
theorem inputs_agree_of_outers (hA : IsConnectedSkew A) {χ χ' : Chart} {f m : ℕ}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (co : cellSchur χ.D = cellSchur χ'.D)
    (chA : χ.IsChartOf A) (hf : χ.period = f) (hC : IsConnectedSkew (χ.ω.compose (rotate χ'.D)))
    (small : m * f < span A)
    (agree : ∀ j ≤ m, uA (isConnectedSkew_rotate hχ'.1) j = uA hχ.1 j) :
    ∀ k ≤ m * f, uA hC k = uA hA k := by
  intro k hk
  set T := rotate χ'.D with hTd
  have hT : IsConnectedSkew T := isConnectedSkew_rotate hχ'.1
  have coT : cellSchur χ.D = cellSchur T := co.trans (cellSchur_rotate χ'.D).symm
  obtain ⟨-, -, f2, -⟩ := chart_numbers hχ chA hf
  have f0 : f ≠ 0 := by omega
  obtain ⟨s, hs⟩ := chA
  have coC : cellSchur A = cellSchur (χ.ω.compose T) := by
    rw [hs, cellSchur_translate]
    exact cellSchur_compose_eq hχ.2.2.2 hχ.1 hT coT
  by_cases tr : IsTranslate χ.D T
  · -- literal outers give literal composites
    obtain ⟨v, hv⟩ := tr
    have hAC : IsTranslate A (χ.ω.compose T) := by
      refine ⟨χ.ω.outerShift v + -s, ?_⟩
      rw [hs, hv, MarkedInner.compose_translate_outer v hχ.1.2.1 χ.ω, Chart.parent,
        SkewGluing.translate_translate]
      congr 1
      abel
    have sp : span A = span (χ.ω.compose T) := (coequal_invariants hA hC coC).1
    exact congrFun (uA_congr hA hC sp fun _ h => words_of_isTranslate hA hAC h).symm k
  set ψ : Chart := ⟨T, χ.ω⟩ with hψd
  have hψ : ψ.IsProperLegal := by
    refine ⟨hT, ?_, hχ.2.2.1, hχ.2.2.2⟩
    change 2 ≤ (rotate χ'.D).card
    rw [SkewGluing.Chart.card_rotate]
    exact hχ'.2.1
  have chC : ψ.IsChartOf (χ.ω.compose T) := ⟨0, by
    change χ.ω.compose T = SkewGluing.translate 0 (χ.ω.compose T)
    simp [SkewGluing.translate]⟩
  obtain ⟨-, S, S0, rel, lag⟩ := portQuotient_of_charts Cited.pitch Cited.faithfulComposition
    hA hC hχ hψ rfl ⟨s, hs⟩ chC coC hf f0
  obtain ⟨τ, -, -, τne, τag⟩ := exists_lag hχ.1 hT coT tr
  have mτ : m < τ := by
    by_contra h
    exact τne (agree τ (by omega))
  have zS := (lag τ (fun j hj => (τag j hj).symm) τne.symm).1
  rw [rel k (by omega), coeff_expand_mul_sum f0, sum_eq_single 0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, S0, one_mul, zero_mul, Nat.sub_zero,
      PowerSeries.coeff_mk]
  · intro j hj j0
    rw [mem_range] at hj
    have : k / f ≤ m := (Nat.div_le_div_right hk).trans (by rw [Nat.mul_div_cancel _ (by omega)])
    rw [zS j (by omega) (by omega), zero_mul]
  · exact fun h => absurd (mem_range.2 (Nat.succ_pos _)) h

/-- The data of `lem:cap-period` on the words, with the motion of the pitch and the neutral row
as the remaining inputs. -/
structure CapNeutral (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (N d e : ℕ)
    (b : ZMod d → HField) : Prop where
  /-- `thm:first-mark` at all smaller spans. -/
  smaller : FirstMarkBelow N
  /-- The inputs of the two words agree through `d - 1`. -/
  agree : ∀ i < d, uA hA i = uA hB i
  /-- The span holds two periods. -/
  long : 2 * d ≤ span A
  /-- The repeated cycle is not zero. -/
  nonzero : b ≠ 0
  /-- On the proper positions the derivative of the log row `i` at input `i + e` is the cycle. -/
  lead : ∀ i, 0 < i → i + e < span A →
    dh (i + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) i) = b (i : ZMod d)
  /-- The strip and period-motion identities of the companion paper on the log rows. -/
  motion : ∀ (χ χ' : Chart) (f : ℕ), χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω →
    χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → ∀ i, 0 < i → ¬ f ∣ i →
    i + e + f < span χ.D * f →
    dh (i + f + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) (i + f))
      = dh (i + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) i)
  /-- The neutral row: between the composites of one outer with the inner and with its turn, the
  log row at an output `m f` below `d` has no derivative at the input `m f + e`. -/
  neutral : ∀ (χ χ' : Chart) (f : ℕ), χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω →
    χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → f ∣ d → f ≠ d → ∀ m, 0 < m → m * f < d →
    ∀ hC : IsConnectedSkew (χ.ω.compose (rotate χ'.D)),
      dh (m * f + e).toPNat' (logRow hC (isConnectedSkew_rotate hB) (m * f)) = 0

/-- The inputs of `cap_period`, with `eq:coarse-leading` derived from `eq:static-log` and the
neutral row. -/
theorem CapNeutral.inputs {hA : IsConnectedSkew A} {hB : IsConnectedSkew B} {N d e : ℕ}
    {r₀ : ℤ} {b : ZMod d → HField} (D : CapNeutral hA hB N d e b)
    (co : cellSchur A = cellSchur B) (cyc : CapCycle d e r₀ b) : CapInputs hA hB N d e r₀ b := by
  have d0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) cyc.e_lt
  have : NeZero d := ⟨d0.ne'⟩
  have long := D.long
  have elt := cyc.e_lt
  refine
    { maximal := fun h => Cited.maximal h
      smaller := D.smaller
      pitch := Cited.pitch
      faithful := Cited.faithfulComposition
      agree := D.agree
      opposed := ?_
      moves := fun χ χ' f hχ hχ' hω chA chB hf i i0 fi fit => ?_
      coarse := fun χ χ' f hχ hχ' hω chA chB hf fd fne _ _ m m0 mf hm => ?_ }
  · obtain ⟨i, i0, id, hi⟩ := exists_ne_zero_pos cyc.odd D.nonzero
    by_contra hcon
    push Not at hcon
    refine hi ?_
    rw [← D.lead i i0 (by omega), logRow_eq_zero hA (isConnectedSkew_rotate hB)
      (fun j hj => hcon j (by omega)), dh_zero]
  · have Jf : span χ.D * f ≤ span A := by
      obtain ⟨sA, -⟩ := chart_numbers hχ chA hf
      have : ((span χ.D * f : ℕ) : ℤ) ≤ (span A : ℤ) := by
        push_cast at sA ⊢
        omega
      exact_mod_cast this
    have m := D.motion χ χ' f hχ hχ' hω chA chB hf i i0 fi fit
    rw [D.lead (i + f) (by omega) (by omega), D.lead i i0 (by omega), Nat.cast_add] at m
    exact m
  · by_contra hcon
    push Not at hcon
    refine hm ?_
    have coD : cellSchur χ.D = cellSchur χ'.D :=
      cellSchur_outer_eq Cited.faithfulComposition hχ hχ' hω chA chB co
    have hC : IsConnectedSkew (χ.ω.compose (rotate χ'.D)) :=
      hχ.2.2.2.isConnectedSkew_compose (isConnectedSkew_rotate hχ'.1)
    have small : m * f < span A := by omega
    have ag := inputs_agree_of_outers hA hχ hχ' coD chA hf hC small hcon
    have zero := logRow_eq_zero hA hC (i := m * f) fun j hj => ag j hj
    have split : logRow hA (isConnectedSkew_rotate hB) (m * f)
        = logRow hC (isConnectedSkew_rotate hB) (m * f) := by
      unfold logRow at zero ⊢
      linear_combination zero
    rw [← D.lead (m * f) (Nat.mul_pos m0 (by
        obtain ⟨-, -, f2, -⟩ := chart_numbers hχ chA hf
        omega)) (by omega), split]
    exact D.neutral χ χ' f hχ hχ' hω chA chB hf fd fne m m0 mf hC

/-- **`lem:cap-period` on the words**, with the motion of the pitch and the neutral row as the
remaining inputs beyond the induction hypothesis. -/
theorem cap_period_neutral (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N d e : ℕ} {r₀ : ℤ} {b : ZMod d → HField}
    (hN : span A < N) (cyc : CapCycle d e r₀ b) (D : CapNeutral hA hB N d e b) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A B ∧
      LagLt hA (isConnectedSkew_rotate hB) f :=
  cap_period hA hB co hN cyc (D.inputs co cyc)

end SkewExistenceAyb
