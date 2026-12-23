/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Decode.lean (coherent two-slot recognition dependency)
import SkewGluing.Decoder
import SkewRestorationClock.Words.EmptyInner
import SkewRestorationClock.Words.NativeWords

/-!
# Reading the outer from the closed words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`: "Now the fixed bits agree with the constructed legal inner,
so the recovery theorem applies"; `eq:samples`).

This module bridges the closed words of `Words.Basic` to those of the recovery theorem
`SkewGluing.MarkedInner.decoder` (`Xw`, `Yw`, `hwd`, `natPos`) and proves the whole of
`prop:two-slots` at empty overlap: `exists_chart_empty`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M : ℕ}

theorem Xw_eq_wordX {P : Diagram} (hP : IsConnectedSkew P) {k : ℕ} (hk : k ≤ span P) :
    Xw P (k : ℤ) = wordX P k := by
  have hsp := span_pos hP
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.cast_zero, Xw_zero, wordX_zero]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [Xw_of_mem (by exact_mod_cast hk0) (by exact_mod_cast hlt), wordX_internal hk0 hlt]
    rfl
  · rw [Xw_span (by omega), wordX_span hP]

theorem Yw_eq_wordY {P : Diagram} (hP : IsConnectedSkew P) {k : ℕ} (hk : k ≤ span P) :
    Yw P (k : ℤ) = wordY P k := by
  have hsp := span_pos hP
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.cast_zero, Yw_zero, wordY_zero]
  rcases hk.lt_or_eq with hlt | rfl
  · rw [Yw_of_mem (by exact_mod_cast hk0) (by exact_mod_cast hlt), wordY_internal hk0 hlt]
    rfl
  · rw [Yw_span (by omega), wordY_span hP]

/-- The height `h_P(k)` of the recovery theorem is `H_P(k)`, for `0 ≤ k ≤ span P`. -/
theorem hwd_eq_heightB {P : Diagram} (hP : IsConnectedSkew P) {k : ℕ} (hk : k ≤ span P) :
    hwd P (k : ℤ) = heightB P k := by
  rcases hk.lt_or_eq with hlt | rfl
  · rw [hwd_eq_height hP (by positivity) (by exact_mod_cast hlt), heightB_eq_height hP hlt]
  · rw [hwd_span hP, heightB_span hP]

/-- The native position of the recovery theorem is `nativePos`, for `k ≥ 1`. -/
theorem natPos_eq_nativePos (hM : 1 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    natPos (p : ℤ) (M : ℤ) (k : ℤ) = (nativePos p M k : ℤ) := by
  have hk' : ¬ ((k : ℤ) ≤ 0) := by omega
  simp only [natPos, hk', ↓reduceIte, nativePos, show k ≠ 0 by omega]
  have e1 : (((k - 1) / p : ℕ) : ℤ) = ((k : ℤ) - 1) / (p : ℤ) := by
    rw [Int.natCast_div]; push_cast [Nat.cast_sub hk]; rfl
  have e2 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by push_cast [Nat.cast_sub hM]; ring
  have e3 : p * min ((k - 1) / p) (M - 1) ≤ k := by
    calc p * min ((k - 1) / p) (M - 1) ≤ p * ((k - 1) / p) :=
          Nat.mul_le_mul_left p (min_le_left _ _)
      _ ≤ k - 1 := Nat.mul_div_le (k - 1) p
      _ ≤ k := Nat.sub_le k 1
  rw [Nat.cast_sub e3]
  rw [Nat.cast_mul, Nat.cast_min, e1, e2]

/-- **`prop:two-slots` at empty overlap.**  Let `B` be connected of span `N = M p`, `p, M ≥ 2`, with
at most two varying labeled residues modulo `p`.  Then `B` has a proper legal chart of pitch `p`
with the empty mark, outer of span `M`, inner of span `p`, both factors with strictly fewer cells
than `B`, and `H_A(j) = H_B(j p) = H_B((j + 1) p - 1) > 0` for `0 ≤ j < M` (`eq:samples`). -/
theorem exists_chart_empty {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hN : span B = M * p) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.W = ∅ ∧
      span χ.D = M ∧ span χ.ω.E = p ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card ∧
      ∀ j, j < M → heightB χ.D j = heightB B (j * p) ∧
        heightB B (j * p) = heightB B ((j + 1) * p - 1) ∧ 0 < heightB χ.D j := by
  obtain ⟨ω, hleg, hemp, hper, hspanE, hcardE, hwords⟩ := exists_emptyInner hB hp hM hN hV
  have hcw := closedWord_wordX_wordY hB
  obtain ⟨cs, s, t, hset, -, -, h0, -, -⟩ := slot_phases (w := 0) hcw hp hM (by omega)
    (by omega) hV
  obtain ⟨hcs, hs0, ht0⟩ := h0 rfl
  subst hcs hs0 ht0
  have hset' : variesSet (span B) p (wordX B) (wordY B) = portSlots .a 0 0 := hset
  obtain ⟨hW, hv, hcase⟩ := hemp
  have hE : IsConnectedSkew ω.E := hleg.1.1
  have hperZ : ω.period = (p : ℤ) := by exact_mod_cast hper
  have hwidZ : ω.widthZ = 0 := by simp [MarkedInner.widthZ, MarkedInner.width, hW, span, contents]
  have hph : ω.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hnv : ∀ (ℓ : Label) (n : ℕ), n % p ≠ 0 →
      ¬ Varies (span B) p (wordX B) (wordY B) ℓ (n % p) := by
    intro ℓ n hne hv
    have := (mem_variesSet (a := (ℓ, n % p))).mpr ⟨Nat.mod_lt _ (by omega), hv⟩
    rw [hset'] at this
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨-, h⟩ | ⟨-, h⟩ <;> exact hne h
  have hnat : ∀ n : ℕ, n ≤ span B → (n : ℤ) % (p : ℤ) ≠ 0 →
      wordX B n = wordX ω.E (nativePos p M n) ∧ wordY B n = wordY ω.E (nativePos p M n) ∧
        nativePos p M n ≤ span ω.E := by
    intro n hn hne
    have hne' : n % p ≠ 0 := fun h0 => hne (by rw [← Int.natCast_mod, h0]; rfl)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (by simp) hne'
      · exact h
    obtain ⟨-, n2, -⟩ := nativePos_facts (w := 0) (N := span B) (p := p) (M := M)
      (by omega) (by omega) (by omega) (by omega) hn1 hn
    have e1 := word_eq_inner_nativePos (X := wordX B) (Y := wordY B) (w := 0) (N := span B) hp
      hM (by omega) hN (ℓ := .X) hn (hnv .X n hne')
    have e2 := word_eq_inner_nativePos (X := wordX B) (Y := wordY B) (w := 0) (N := span B) hp
      hM (by omega) hN (ℓ := .Y) hn (hnv .Y n hne')
    simp only [word] at e1 e2
    refine ⟨?_, ?_, by omega⟩
    · rw [e1, (hwords (nativePos p M n) (by omega)).1]
    · rw [e2, (hwords (nativePos p M n) (by omega)).2]
  obtain ⟨A, hA, hspA, ⟨u, hu⟩, -, hsamp, hsizes, -⟩ :=
    MarkedInner.decoder hleg (by omega) hph hB (m := M) (by omega)
      (by rw [hperZ, hwidZ, hN]; push_cast; ring)
      (by
        intro k hk0 hkN
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        have hn : n ≤ span B := by exact_mod_cast hkN
        simp only [hcase, hperZ, holesB, holesA, Finset.mem_singleton]
        have hn1 : (n : ℤ) % (p : ℤ) ≠ 0 → 1 ≤ n := fun h => by
          rcases Nat.eq_zero_or_pos n with rfl | h'
          · exact absurd (by simp) h
          · exact h'
        refine ⟨fun hne => ?_, fun hne => ?_⟩
        · obtain ⟨e, -, h3⟩ := hnat n hn hne
          rw [natPos_eq_nativePos (by omega) (hn1 hne), Xw_eq_wordX hB hn,
            Xw_eq_wordX hE h3]
          exact e
        · obtain ⟨-, e, h3⟩ := hnat n hn hne
          rw [natPos_eq_nativePos (by omega) (hn1 hne), Yw_eq_wordY hB hn,
            Yw_eq_wordY hE h3]
          exact e)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hsizes hM
  refine ⟨⟨A, ω⟩, ⟨hA, hc1, hc2, hleg⟩, ⟨u, hu⟩, hperZ, hW, hspA, hspanE, hc3, hc4, ?_⟩
  intro j hj
  have hs := hsamp j (by positivity) (by exact_mod_cast hj)
  rw [hperZ, hwidZ] at hs
  have hjp : 1 ≤ (j + 1) * p := by nlinarith
  have e1 : (j : ℤ) * p + 0 = ((j * p : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((j : ℤ) + 1) * p - 1 = (((j + 1) * p - 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hjp]; ring
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hj1 : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
  have hjM : j * p ≤ span B := by nlinarith
  rw [e1, e2, hwd_eq_heightB hB hjM, hwd_eq_heightB hB (by omega),
    hwd_eq_heightB hA (by omega)] at hs
  exact hs

end SkewRestorationClock.Words
