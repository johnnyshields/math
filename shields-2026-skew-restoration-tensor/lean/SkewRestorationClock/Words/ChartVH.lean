/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/ChartVH.lean (coherent two-slot recognition dependency)
import SkewGluing.MixedFold.Root
import SkewGluing.OrdinaryDrift.Words
import SkewRestorationClock.Words.NativeWords
import SkewRestorationClock.Words.Slots

/-!
# The chart at two `Y` slots

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `prop:two-slots`, type VH: two `Y` slots at phases `t < s`).

The word data `MixFoldFold` of the gluing development at `(g, M, v, α, β) = (p, M, w, t, s)`
hold for a connected `B` whose varying labeled residues are `(Y, t)`, `(Y, s)`
(`mixFoldFold_of_vh`), hence `B` has a proper legal case-(d) chart of pitch `p` and width `w`
(`exists_chart_vh`).

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing SkewGluing.OrdinaryDrift

variable {p M w s t : ℕ}

theorem wordA_eq_wordY {B : Diagram} {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span B) :
    wordA B (k : ℤ) = wordY B k := (wordY_internal h1 h2).symm

theorem wordB_eq_wordX {B : Diagram} {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span B) :
    wordB B (k : ℤ) = wordX B k := (wordX_internal h1 h2).symm

theorem mixFold_ht_eq {B : Diagram} {n : ℕ} (hn : n < span B) :
    mixFold_ht (wordA B) (wordB B) n = wordHeight (wordX B) (wordY B) n := by
  rw [wordHeight_eq_heightWord (wordY_zero B) (wordX_zero B)]
  unfold mixFold_ht
  exact heightWord_congr fun x hx1 hx2 =>
    ⟨wordA_eq_wordY hx1 (by omega), wordB_eq_wordX hx1 (by omega)⟩

/-- **The word data of two `Y` slots.**  For a connected `B` of span `M p + w`, `p, M ≥ 2`,
`0 < w < p`, whose varying labeled residues are `(Y, t)` and `(Y, s)` with `t < s ≤ w`, the data
`MixFoldFold` of the gluing development hold. -/
theorem mixFoldFold_of_vh {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw0 : 0 < w) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2)
    (hset : diagramVariesSet B p = portSlots .d s t) (hsw : s ≤ w) (hts : t < s) :
    MixFoldFold (wordA B) (wordB B) (span B) p M w (t : ℤ) (s : ℤ) := by
  have h := closedWord_wordX_wordY hB
  obtain ⟨-, hdesc, hHw, hHMp, hHp, hHNp, -⟩ := two_slots_count h hp hM hw hN hV
  have hset' : variesSet (span B) p (wordX B) (wordY B) = portSlots .d s t := hset
  have hmemT : ((Label.Y, t) : Label × ℕ) ∈ variesSet (span B) p (wordX B) (wordY B) := by
    rw [hset']; simp [portSlots]
  have hmemS : ((Label.Y, s) : Label × ℕ) ∈ variesSet (span B) p (wordX B) (wordY B) := by
    rw [hset']; simp [portSlots]
  obtain ⟨-, hYt, hYt'⟩ : t ≤ w ∧ wordY B t = 1 ∧ wordY B (M * p + t) = 0 := by
    obtain ⟨a, b, c⟩ := hdesc _ hmemT
    simp only [support] at b c
    exact ⟨a, b, c⟩
  obtain ⟨-, hYs, hYs'⟩ : s ≤ w ∧ wordY B s = 1 ∧ wordY B (M * p + s) = 0 := by
    obtain ⟨a, b, c⟩ := hdesc _ hmemS
    simp only [support] at b c
    exact ⟨a, b, c⟩
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hMp2 : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hnv : ∀ (ℓ : Label) (r : ℕ), r < p → ¬ (ℓ = .Y ∧ (r = t ∨ r = s)) →
      ∀ x ≤ span B, x % p = r → word (wordX B) (wordY B) ℓ x = word (wordX B) (wordY B) ℓ r := by
    intro ℓ r hr hnot x hx hxr
    refine not_varies_iff.mp (fun hv => ?_) x r hx (by omega) hxr (Nat.mod_eq_of_lt hr)
    have := (mem_variesSet (a := (ℓ, r))).mpr ⟨hr, hv⟩
    rw [hset'] at this
    simp only [portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot ⟨h1, Or.inl h2⟩
    · exact hnot ⟨h1, Or.inr h2⟩
  have hnvY : ∀ r < p, r ≠ t → r ≠ s → ∀ x ≤ span B, x % p = r → wordY B x = wordY B r :=
    fun r hr h1 h2 x hx hxr => hnv .Y r hr (fun ⟨_, h⟩ => h.elim h1 h2) x hx hxr
  have hnvX : ∀ r < p, ∀ x ≤ span B, x % p = r → wordX B x = wordX B r :=
    fun r hr x hx hxr => hnv .X r hr (fun ⟨h, _⟩ => by cases h) x hx hxr
  have hspan := hN
  have hcast : ∀ n : ℕ, ((n : ℕ) : ℤ) % (p : ℤ) = ((n % p : ℕ) : ℤ) := fun n =>
    (Int.natCast_mod n p).symm
  have hYa : ∀ k : ℕ, 1 ≤ k → k < span B → wordA B (k : ℤ) = wordY B k := fun k h1 h2 =>
    wordA_eq_wordY h1 h2
  have hXb : ∀ k : ℕ, 1 ≤ k → k < span B → wordB B (k : ℤ) = wordX B k := fun k h1 h2 =>
    wordB_eq_wordX h1 h2
  have hmodN : (M * p + w) % p = w := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  have hH : ∀ n, n < span B → mixFold_ht (wordA B) (wordB B) n = wordHeight (wordX B) (wordY B) n :=
    fun n hn => mixFold_ht_eq hn
  have hcapX := h.cap_zero
  have hcapN := h.cap_span
  refine
    { hN := hN, hv0 := hw0, hvg := hw, hM := hM, hα := by positivity,
      hαβ := by exact_mod_cast hts, hβv := by exact_mod_cast hsw, perB := ?_, perA := ?_,
      capα := ?_, capβ := ?_, termα := ?_, termβ := ?_, Bv := ?_, Bg := ?_, Hv := ?_,
      Hg := ?_, HNg := ?_, block := ?_, Amg := ?_, Av := ?_ }
  · intro x hx _
    simp only [Finset.mem_Icc] at hx
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + p ≤ span B - 1 := by omega
    rw [show ((n : ℤ) + (p : ℤ)) = ((n + p : ℕ) : ℤ) by push_cast; ring,
      hXb n hn1 (by omega), hXb (n + p) (by omega) (by omega)]
    have e1 := hnvX (n % p) (Nat.mod_lt _ (by omega)) n (by omega) rfl
    have e2 := hnvX (n % p) (Nat.mod_lt _ (by omega)) (n + p) (by omega)
      (by rw [Nat.add_mod_right])
    rw [e1, e2]
  · intro x hx1 hx2 h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + p + 1 ≤ span B := by omega
    rw [hcast] at h1 h2
    have h1' : n % p ≠ t := fun e => h1 (by rw [e])
    have h2' : n % p ≠ s := fun e => h2 (by rw [e])
    rw [show ((n : ℤ) + (p : ℤ)) = ((n + p : ℕ) : ℤ) by push_cast; ring,
      hYa n hn1 (by omega), hYa (n + p) (by omega) (by omega)]
    have e1 := hnvY (n % p) (Nat.mod_lt _ (by omega)) h1' h2' n (by omega) rfl
    have e2 := hnvY (n % p) (Nat.mod_lt _ (by omega)) h1' h2' (n + p) (by omega)
      (by rw [Nat.add_mod_right])
    rw [e1, e2]
  · intro ht1
    rw [hYa t (by omega) (by omega)]; exact hYt
  · rw [hYa s (by omega) (by omega)]; exact hYs
  · have : ((M : ℤ) * p + (t : ℤ)) = ((M * p + t : ℕ) : ℤ) := by push_cast; ring
    rw [this, hYa _ (by nlinarith) (by omega)]; exact hYt'
  · intro hsv
    have : ((M : ℤ) * p + (s : ℤ)) = ((M * p + s : ℕ) : ℤ) := by push_cast; ring
    rw [this, hYa _ (by nlinarith) (by omega)]; exact hYs'
  · rw [hXb w hw0 (by omega)]
    have := hnvX w hw (span B) (by omega) (by rw [hspan, hmodN])
    rw [← this]; exact hcapN.2
  · rw [hXb p (by omega) (by omega)]
    have := hnvX 0 (by omega) p (by omega) (Nat.mod_self p)
    rw [this]; exact hcapX.2
  · rw [hH w (by omega)]; exact hHw
  · rw [hH (p - 1) (by omega)]; exact hHp
  · rw [hH (span B - p) (by omega)]; exact hHNp
  · -- the block relation
    have hpt : wordA B ((p : ℤ) + (t : ℤ)) = wordY B (p + t) := by
      rw [show ((p : ℤ) + (t : ℤ)) = ((p + t : ℕ) : ℤ) by push_cast; ring]
      exact hYa _ (by omega) (by omega)
    have hps : wordA B ((p : ℤ) + (s : ℤ)) = wordY B (p + s) := by
      rw [show ((p : ℤ) + (s : ℤ)) = ((p + s : ℕ) : ℤ) by push_cast; ring]
      exact hYa _ (by omega) (by omega)
    have hterm : ∀ u ≤ w, (wordY B (p + u) - wordX B (p + u)) =
        (wordY B u - wordX B u) + (if u = t then wordY B (p + t) - 1 else 0) +
          (if u = s then wordY B (p + s) - 1 else 0) := by
      intro u hu
      have hup : u < p := by omega
      have hmod : (p + u) % p = u := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hup]
      have hX : wordX B (p + u) = wordX B u := hnvX u hup (p + u) (by omega) hmod
      have hY : wordY B (p + u) = wordY B u + (if u = t then wordY B (p + t) - 1 else 0) +
          (if u = s then wordY B (p + s) - 1 else 0) := by
        by_cases hut : u = t
        · subst hut
          have : u ≠ s := by omega
          simp [this, hYt]
        · by_cases hus : u = s
          · subst hus
            simp [hut, hYs]
          · simp [hut, hus, hnvY u hup hut hus (p + u) (by omega) hmod]
      rw [hY, hX]; ring
    have e1 := sum_window (wordX B) (wordY B) (p - 1) (w + 1)
    rw [show p - 1 + (w + 1) = p + w by omega, hHp] at e1
    have e2 : ∑ u ∈ Finset.range (w + 1), (wordY B (p - 1 + 1 + u) - wordX B (p - 1 + 1 + u)) =
        ∑ u ∈ Finset.range (w + 1), ((wordY B u - wordX B u) +
          (if u = t then wordY B (p + t) - 1 else 0) +
            (if u = s then wordY B (p + s) - 1 else 0)) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [show p - 1 + 1 + u = p + u by omega]
      exact hterm u (by have := Finset.mem_range.mp hu; omega)
    rw [e2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at e1
    have e3 : ∑ u ∈ Finset.range (w + 1), (wordY B u - wordX B u) =
        wordHeight (wordX B) (wordY B) w := rfl
    rw [e3] at e1
    simp only [Finset.mem_range, show t < w + 1 by omega, show s < w + 1 by omega,
      ↓reduceIte] at e1
    rw [hH (p + w) (by omega), hH w (by omega), hpt, hps]
    linarith
  · intro ht1
    have : ((M : ℤ) * p) = ((M * p : ℕ) : ℤ) := by push_cast; ring
    rw [this, hYa _ (by nlinarith) (by omega)]
    have := hnvY 0 (by omega) (by omega) (by omega) (M * p) (by omega) (Nat.mul_mod_left M p)
    rw [this]; exact hcapX.1
  · intro hsv
    rw [hYa w hw0 (by omega)]
    have := hnvY w hw (by omega) (by omega) (span B) (by omega) (by rw [hspan, hmodN])
    rw [← this]; exact hcapN.1

/-- **A proper legal chart of type VH from two `Y` slots** (`prop:two-slots`, VH). -/
theorem exists_chart_vh {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw0 : 0 < w) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2)
    (hset : diagramVariesSet B p = portSlots .d s t) (hsw : s ≤ w) (hts : t < s) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.case = .d ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = w := by
  obtain ⟨χ, hχ, hch, hper, hcase, hwid⟩ :=
    MixFoldFold.exists_chart hB (mixFoldFold_of_vh hB hp hM hw0 hw hN hV hset hsw hts)
  have hpos : 0 ≤ χ.ω.period := by
    have h2 := hχ.2.2.2.2.2.1.2
    omega
  refine ⟨χ, hχ, hch, ?_, hcase, ?_, hwid⟩
  · change χ.ω.period = p
    have := Int.toNat_of_nonneg hpos
    rw [hper] at this
    exact this.symm
  · have h1 := hχ.2.2.2.1
    rcases h1.2 with hemp | hnon
    · have : χ.ω.width = 0 := by simp [MarkedInner.width, hemp.1, span, contents]
      omega
    · exact hnon.1

end SkewRestorationClock.Words
