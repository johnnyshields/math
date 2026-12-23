-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyCycles.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyCycles.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyCycles.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied
import SkewRibbonRecognition.Completion.EmptyCycleSum
import SkewRibbonRecognition.Completion.EmptyCycleArith

/-!
# Empty cycles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section `sec:completion`
(`rt:empty-cycles`).

Let `J` be a connected diagram of span `r` whose boundary words satisfy the shift conditions of
`EmptyCyclesData J r w` at `0 < w < r`, and put `g = gcd r w`.

* `empty_cycles_self_reflecting`: if `g = 1`, then `J` is a translate of its half-turn.
* `empty_cycles_chart`: if `g ≥ 2`, then `J` is the empty composition `D ∘ K` of a proper outer `D`
  of span `r / g` with an inner `K` of span `g`, both of strictly smaller area.
* `empty_cycles_improves`: in that case every proper legal chart of any parent with the horizontal
  empty mark on `J` is improved by a proper legal chart of the same parent with period `g`.

Sorry-free.
-/

namespace SkewRibbonRecognition

namespace EmptyCycles

open SkewGluing

theorem natPos_nat {g n : ℕ} (hg : 0 < g) (hn : 0 < n) (h : n % g ≠ 0) :
    n - g * ((n - 1) / g) = n % g := by
  have h1 := Nat.div_add_mod (n - 1) g
  have h2 := Nat.mod_lt (n - 1) hg
  have h3 : n = g * ((n - 1) / g) + ((n - 1) % g + 1) := by omega
  have h4 : (n - 1) % g + 1 < g := by
    by_contra hc
    have hc' : (n - 1) % g + 1 = g := by omega
    apply h
    rw [h3, hc', Nat.mul_add_mod_self_left]
    simp
  have : n % g = (n - 1) % g + 1 := by
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h4]
  omega

theorem natPos_eq {g R n : ℕ} (hg : 0 < g) (hn : 0 < n) (hnR : n ≤ g * R) (h : n % g ≠ 0) :
    natPos (g : ℤ) (R : ℤ) (n : ℤ) = ((n % g : ℕ) : ℤ) := by
  have hdiv : (n - 1) / g < R := by
    rw [Nat.div_lt_iff_lt_mul hg]
    have : n - 1 < g * R := by omega
    rwa [mul_comm] at this
  have hz : ((n : ℤ) - 1) / (g : ℤ) = (((n - 1) / g : ℕ) : ℤ) := by
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← this]; exact_mod_cast (Int.natCast_div (n - 1) g).symm
  unfold natPos
  rw [if_neg (by omega : ¬ (n : ℤ) ≤ 0), hz, min_eq_left (by omega)]
  have := natPos_nat hg hn h
  have e : ((n - g * ((n - 1) / g) : ℕ) : ℤ) = (n : ℤ) - (g : ℤ) * (((n - 1) / g : ℕ) : ℤ) := by
    have : g * ((n - 1) / g) ≤ n := by
      have := Nat.div_mul_le_self (n - 1) g
      rw [mul_comm]; omega
    push_cast [Nat.cast_sub this]; ring
  rw [← e, this]

namespace EmptyCyclesData

variable {J : Diagram} {r w : ℕ}

/-- The inner `K` read off the first strip of `g` positions of the words of `J`. -/
noncomputable def strip (J : Diagram) (g : ℕ) : Diagram :=
  fromBits g (fun k => wordA J k) (fun k => wordB J k)

theorem isBitData_strip (h : EmptyCyclesData J r w) :
    IsBitData (Nat.gcd r w) (fun k : ℕ => wordA J k) (fun k : ℕ => wordB J k) := by
  have hgpos : 0 < Nat.gcd r w := Nat.gcd_pos_of_pos_right _ h.w_pos
  have hgle : Nat.gcd r w ≤ r := Nat.le_of_dvd (by have := h.w_pos; have := h.w_lt; omega)
    (Nat.gcd_dvd_left r w)
  have hbd := isBitData_of_isConnectedSkew h.conn
  rw [h.span_eq] at hbd
  refine ⟨hgpos, ?_, ?_, ?_⟩
  · intro k hk1 hk
    exact ⟨h.wordA_bit' (by omega) (by omega), h.wordB_bit' (by omega) (by omega)⟩
  · intro k hk
    exact hbd.2.2.1 k (by omega)
  · unfold heightWord
    have hs := h.sum_first_strip
    rw [Finset.sum_Ico_eq_sum_range] at hs
    have : ∑ m ∈ Finset.range (Nat.gcd r w - 1),
        (wordA J ((m + 1 : ℕ) : ℤ) - wordB J ((m + 1 : ℕ) : ℤ)) = 0 := by
      simpa [add_comm] using hs
    rw [this]; norm_num

theorem span_strip (h : EmptyCyclesData J r w) : span (strip J (Nat.gcd r w)) = Nat.gcd r w :=
  span_fromBits h.isBitData_strip

theorem conn_strip (h : EmptyCyclesData J r w) : IsConnectedSkew (strip J (Nat.gcd r w)) :=
  isConnectedSkew_fromBits h.isBitData_strip

theorem wordB_strip (h : EmptyCyclesData J r w) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Nat.gcd r w) :
    wordB (strip J (Nat.gcd r w)) k = wordB J k := by
  unfold wordB strip
  exact bitB_fromBits h.isBitData_strip hk1 hk

theorem wordA_strip (h : EmptyCyclesData J r w) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Nat.gcd r w) :
    wordA (strip J (Nat.gcd r w)) k = wordA J k := by
  unfold wordA strip
  exact bitA_fromBits h.isBitData_strip hk1 hk

theorem gcd_lt (h : EmptyCyclesData J r w) : Nat.gcd r w < r :=
  lt_of_le_of_lt (Nat.le_of_dvd h.w_pos (Nat.gcd_dvd_right r w)) h.w_lt

/-- **`rt:empty-cycles`, `g ≥ 2`.**  The diagram `J` is the empty composition of a connected outer
`A` of span `r / g` with the inner `K` read off the first strip, through the horizontal empty mark
of `K`.  Both factors are proper and strictly smaller than `J`. -/
theorem exists_chart (h : EmptyCyclesData J r w) (hg : 2 ≤ Nat.gcd r w) :
    ∃ (K A : Diagram) (u : ℤ × ℤ), IsConnectedSkew K ∧ IsConnectedSkew A ∧ span K = Nat.gcd r w ∧
      span A = r / Nat.gcd r w ∧ J = translate u ((emptyMarkH K).compose A) ∧
      2 ≤ A.card ∧ 2 ≤ K.card ∧ A.card < J.card ∧ K.card < J.card := by
  set g := Nat.gcd r w with hgdef
  have hgpos : 0 < g := by omega
  obtain ⟨R, hR⟩ : g ∣ r := Nat.gcd_dvd_left r w
  have hR2 : 2 ≤ R := by
    by_contra hc
    have : R ≤ 1 := by omega
    have : g * R ≤ g * 1 := Nat.mul_le_mul_left _ this
    have := h.gcd_lt
    omega
  have hRdiv : r / g = R := by rw [hR]; exact Nat.mul_div_cancel_left _ hgpos
  set K := strip J g with hK
  have hKc : IsConnectedSkew K := h.conn_strip
  have hKspan : span K = g := h.span_strip
  have hleg := emptyMarkH_isLegal hKc
  have hper : (emptyMarkH K).period = (g : ℤ) := by
    rw [OrdinaryFold.emptyMarkH_period hKc, hKspan]
  have hwid : (emptyMarkH K).widthZ = 0 := by
    simp [MarkedInner.widthZ, MarkedInner.width, emptyMarkH, span, contents]
  have hphase : (emptyMarkH K).HasPhases 0 0 := Or.inl ⟨rfl, rfl, rfl⟩
  have hspJ : (span J : ℤ) = R * g := by rw [h.span_eq, hR]; push_cast; ring
  have hmod : ∀ n : ℕ, 0 < n → n < r → n % g ≠ 0 →
      Xw J n = Xw K (natPos (g : ℤ) (R : ℤ) n) ∧ Yw J n = Yw K (natPos (g : ℤ) (R : ℤ) n) := by
    intro n hn0 hnr hng
    have hnR : n ≤ g * R := by omega
    rw [natPos_eq hgpos hn0 hnR hng]
    have hm0 : 0 < n % g := Nat.pos_of_ne_zero hng
    have hm1 : n % g < g := Nat.mod_lt _ hgpos
    have hKs : (span K : ℤ) = g := by have := hKspan; omega
    have hJs : (span J : ℤ) = r := by have := h.span_eq; omega
    have e1 := Xw_of_mem (P := K) (k := ((n % g : ℕ) : ℤ)) (by omega) (by omega)
    have e2 := Yw_of_mem (P := K) (k := ((n % g : ℕ) : ℤ)) (by omega) (by omega)
    have e3 := Xw_of_mem (P := J) (k := (n : ℤ)) (by omega) (by omega)
    have e4 := Yw_of_mem (P := J) (k := (n : ℤ)) (by omega) (by omega)
    rw [e1, e2, e3, e4]
    have hgr : g < r := h.gcd_lt
    have hkk : wordB J (n : ℕ) = wordB J ((n % g : ℕ) : ℤ) :=
      h.wordB_class hn0 hnr hm0 (by omega) (by rw [Nat.mod_mod]) hng
    have hka : wordA J (n : ℕ) = wordA J ((n % g : ℕ) : ℤ) :=
      h.wordA_class hn0 hnr hm0 (by omega) (by rw [Nat.mod_mod]) hng
    rw [hkk, hka, h.wordB_strip (by omega) hm1, h.wordA_strip (by omega) hm1]
    exact ⟨rfl, rfl⟩
  obtain ⟨A, hA, hspA, ⟨u, hu⟩, -, -, hsz, -⟩ := MarkedInner.decoder (ω := emptyMarkH K) hleg
    (by rw [hper]; exact_mod_cast hg) hphase h.conn (m := R) (by omega)
    (by rw [hspJ, hper, hwid]; ring) (by
      intro k hk0 hkN
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hnr : n ≤ r := by rw [h.span_eq] at hkN; exact_mod_cast hkN
      rw [hper]
      simp only [emptyMarkH, holesA, holesB, Finset.mem_singleton]
      have hn0 : n ≠ 0 → n % g ≠ 0 → n < r := by
        intro h1 h2
        rcases Nat.lt_or_ge n r with h3 | h3
        · exact h3
        · exfalso; apply h2; have : n = r := le_antisymm hnr h3
          rw [this, hR]; exact Nat.mul_mod_right _ _
      constructor
      · intro hn
        have hn' : n % g ≠ 0 := by
          intro h0; exact hn (by exact_mod_cast h0)
        have hnz : n ≠ 0 := fun h0 => hn' (by simp [h0])
        exact (hmod n (Nat.pos_of_ne_zero hnz) (hn0 hnz hn') hn').1
      · intro hn
        have hn' : n % g ≠ 0 := by
          intro h0; exact hn (by exact_mod_cast h0)
        have hnz : n ≠ 0 := fun h0 => hn' (by simp [h0])
        exact (hmod n (Nat.pos_of_ne_zero hnz) (hn0 hnz hn') hn').2)
  have hAc : IsConnectedSkew A := hA
  have hR2' := hsz (by omega)
  refine ⟨K, A, u, hKc, hA, hKspan, by rw [hspA, hRdiv], ?_, hR2'.1, hR2'.2.1, hR2'.2.2.1, hR2'.2.2.2⟩
  exact hu

/-- The words of `J` are reflections of one another when `gcd r w = 1`: `B_k = A_{r - k}`. -/
theorem wordB_eq_wordA_reflect (h : EmptyCyclesData J r w) (hg : Nat.gcd r w = 1) {k : ℕ}
    (hk0 : 0 < k) (hk : k < r) : wordB J k = wordA J ((r - k : ℕ) : ℤ) := by
  set I : Finset ℕ := (Finset.Ico 1 r).filter fun k => wordB J k = 1 with hI
  set C : Finset ℕ := (Finset.Ico 1 r).filter fun k => wordA J k = 1 with hC
  have hcard : I.card = C.card := by
    have hs := h.sum_words_eq
    have hA : ∑ k ∈ Finset.Ico 1 r, wordA J k = C.card := by
      rw [hC, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
      rcases h.wordA_bit' (by omega) h2 with h0 | h0 <;> simp [h0]
    have hB : ∑ k ∈ Finset.Ico 1 r, wordB J k = I.card := by
      rw [hI, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
      rcases h.wordB_bit' (by omega) h2 with h0 | h0 <;> simp [h0]
    rw [Finset.sum_sub_distrib, hA, hB] at hs
    omega
  have key := empty_cycles_coprime (r := r) (w := w) h.w_pos h.w_lt
    (by rw [Nat.coprime_iff_gcd_eq_one]; exact hg) (I := I) (C := C)
    (fun i hi => by obtain ⟨h1, -⟩ := Finset.mem_filter.1 hi
                    exact ⟨(Finset.mem_Ico.1 h1).1, (Finset.mem_Ico.1 h1).2⟩)
    (fun i hi => by obtain ⟨h1, -⟩ := Finset.mem_filter.1 hi
                    exact ⟨(Finset.mem_Ico.1 h1).1, (Finset.mem_Ico.1 h1).2⟩)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
      rcases h.rows i (by omega) h4 h2 with h0 | h0
      · exact Or.inr h0
      · left
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h0.2, Nat.mod_lt _ (by omega)⟩, h0.1⟩)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
      rcases h.cols i (by omega) h4 h2 with h0 | h0
      · exact Or.inr h0
      · left
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h0.2, Nat.mod_lt _ (by omega)⟩, h0.1⟩)
    hcard
  have hkI := key k
  have hmem : (k ∈ I ↔ wordB J k = 1) := by
    simp only [hI, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨hk0, hk⟩, h⟩⟩
  have hmem' : (r - k ∈ C ↔ wordA J ((r - k : ℕ) : ℤ) = 1) := by
    simp only [hC, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
  have hiff : wordB J k = 1 ↔ wordA J ((r - k : ℕ) : ℤ) = 1 := by
    rw [← hmem, ← hmem', hkI]
    exact ⟨fun h => h.2.2, fun h => ⟨hk0, hk, h⟩⟩
  have hb1 := h.wordB_bit' hk0 hk
  have hb2 := h.wordA_bit' (k := r - k) (by omega) (by omega)
  omega

/-- **`rt:empty-cycles`, `g = 1`.**  The diagram `J` is a translate of its half-turn. -/
theorem rotate_eq_translate (h : EmptyCyclesData J r w) (hg : Nat.gcd r w = 1) :
    ∃ t, SkewGluing.rotate J = translate t J := by
  have hrc := isConnectedSkew_rotate h.conn
  have hsp : span (SkewGluing.rotate J) = span J := span_rotate
  obtain ⟨t, ht⟩ := eq_translate_of_bits h.conn hrc hsp.symm (D₁ := J) (D₂ := SkewGluing.rotate J)
    (fun k hk1 hk => by
      have e1 : bitA J (minContent J + k) = wordA J k := rfl
      have e2 : bitA (SkewGluing.rotate J) (minContent (SkewGluing.rotate J) + k) =
          wordA (SkewGluing.rotate J) k := rfl
      rw [e1, e2, wordA_rotate h.conn]
      have hk' : k < r := by rw [h.span_eq] at hk; exact hk
      have := h.wordB_eq_wordA_reflect hg (k := r - k) (by omega) (by omega)
      rw [h.span_eq]
      have e3 : r - (r - k) = k := by omega
      rw [e3] at this
      have e4 : (r : ℤ) - (k : ℤ) = ((r - k : ℕ) : ℤ) := by omega
      rw [e4]; exact this.symm)
    (fun k hk1 hk => by
      have e1 : bitB J (minContent J + k) = wordB J k := rfl
      have e2 : bitB (SkewGluing.rotate J) (minContent (SkewGluing.rotate J) + k) =
          wordB (SkewGluing.rotate J) k := rfl
      rw [e1, e2, wordB_rotate h.conn, h.span_eq]
      have hk' : k < r := by rw [h.span_eq] at hk; exact hk
      have := h.wordB_eq_wordA_reflect hg (k := k) (by omega) hk'
      have e4 : (r : ℤ) - (k : ℤ) = ((r - k : ℕ) : ℤ) := by omega
      rw [e4]; exact this)
  exact ⟨t, ht⟩

end EmptyCyclesData

end EmptyCycles

end SkewRibbonRecognition
