-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EmptyRootOuter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EmptyRootOuter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EmptyRootOuter.lean (dependency closure of the cell admission)
import SkewGluing.OrdinaryFold.Empty

/-!
# The empty root of a word form, with its outer

Supports `shields-2026-skew-ribbon-recognition.tex`, "A finite closed-word rectangle construction"
(`app:boundary`, `ge:rectangle`), the zero-width case.

`emptyWords_exists_root_outer` is `SkewGluing.OrdinaryFold.EmptyWords.exists_root` with the extra
conclusions that the chart's mark is the empty mark (so its case is ordinary and its width is zero)
and that its outer is the diagram `fromBits M (outerWord A g 0) (outerWord B g 0)` read from the
multiples of `g`.  The construction is the same.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.OrdinaryFold OrdinaryDrift

variable {A B A0 B0 : ℕ → ℤ} {N g M : ℕ}

theorem emptyWords_exists_root_outer (h : EmptyWords A B A0 B0 N g M) {F : Diagram}
    (hF : IsConnectedSkew F)
    (hspF : span F = N) (hFA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F k = A k)
    (hFB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F k = B k) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ χ.ω.W = ∅ ∧
      ¬ χ.ω.case.IsMixed ∧ χ.ω.width = 0 ∧
      χ.D = fromBits M (outerWord A g 0) (outerWord B g 0) := by
  have hN := h.N_eq
  have hM2 := h.M_ge
  have hg2 := h.g_ge
  have hbdG := h.isBitData_inner
  set G := fromBits g A B with hGd
  have hGcs : IsConnectedSkew G := isConnectedSkew_fromBits hbdG
  have hspG : span G = g := span_fromBits hbdG
  set ω := emptyMarkH G with hω
  have hleg : ω.IsLegal := emptyMarkH_isLegal hGcs
  have hlegE : ω.IsLegalEmpty := ⟨hleg, rfl⟩
  have hper : ω.period = (g : ℤ) := by rw [hω, emptyMarkH_period hGcs, hspG]
  have hDbd := h.isBitData_outer
  set D := fromBits M (outerWord A g 0) (outerWord B g 0) with hDd
  have hDcs : IsConnectedSkew D := isConnectedSkew_fromBits hDbd
  have hm0 : minContent D = 0 := minContent_fromBits hDbd
  have hspD : span D = M := span_fromBits hDbd
  have hwid : ω.width = 0 := by
    simp [MarkedInner.width, hω, emptyMarkH, span, contents]
  have hspan : (span (ω.compose D) : ℤ) = N := by
    rw [MarkedInner.span_compose hDcs hleg, hspD, hper, hN, hwid]
    push_cast; ring
  have hcsF' : IsConnectedSkew (ω.compose D) := hleg.isConnectedSkew_compose hDcs
  have hspN : span (ω.compose D) = N := by exact_mod_cast hspan
  have hmaxD : maxContent D = (M : ℤ) - 1 := maxContent_fromBits hDbd
  have hc := hlegE.classRows hDcs
  have hmin := hlegE.minContent_compose' hDcs
  have hlo : ∀ a : ℕ, a < g → ω.lo a = bitsLo A a := by
    intro a ha
    unfold MarkedInner.lo
    change diagLo G (minContent G + a) = bitsLo A a
    rw [minContent_fromBits hbdG, zero_add]
    exact diagLo_fromBits hbdG ha
  have hhi : ∀ a : ℕ, a < g → ω.hi a = bitsLo B a := by
    intro a ha
    unfold MarkedInner.hi
    change diagHi G (minContent G + a) = bitsLo B a
    rw [minContent_fromBits hbdG, zero_add]
    exact diagHi_fromBits hbdG ha
  have key : ∀ k : ℕ, 1 ≤ k → k < N → ∃ J a : ℕ, k = J * g + a ∧ a < g ∧ J ≤ M - 1 := by
    intro k hk1 hk2
    refine ⟨k / g, k % g, (Nat.div_add_mod' k g).symm, Nat.mod_lt _ (by omega), ?_⟩
    have : k / g < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    omega
  have hAk : ∀ k : ℕ, 1 ≤ k → k < N → wordA (ω.compose D) k = A k := by
    intro k hk1 hk2
    obtain ⟨J, a, hk, hag, hJ⟩ := key k hk1 hk2
    subst hk
    have hmod : (J * g + a) % g = a := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hag]
    have hpos : ((J : ℤ) - minContent D) * ω.period + a = ((J * g + a : ℕ) : ℤ) := by
      rw [hm0, hper]; push_cast; ring
    by_cases ha0 : a = 0
    · subst ha0
      have hJ1 : 1 ≤ J := by
        rcases Nat.eq_zero_or_pos J with h0 | h0
        · subst h0; simp at hk1
        · exact h0
      have hj := (hlegE.joining hDcs (j := J) (by exact_mod_cast hJ1)
        (by rw [hspD]; exact_mod_cast (by omega : J < M))).1
      have e : ((J : ℤ)) * ω.period = ((J * g + 0 : ℕ) : ℤ) := by rw [hper]; push_cast; ring
      rw [e] at hj
      rw [hj]
      unfold wordA
      rw [hm0]
      have := bitA_fromBits hDbd hJ1 (by omega : J < M)
      rw [hm0, zero_add] at this
      simp only [zero_add] at this ⊢
      rw [this]
      rfl
    · have hv : ValidClass (minContent D) (maxContent D) ω.widthZ J a := by
        rw [hm0, hmaxD]
        left
        refine ⟨by omega, by omega⟩
      have h1 := hc.wordA_class hmin (a := a) (J := J) (by omega) (by rw [hper]; omega) hv
        (fun h0 => absurd h0 (by omega))
      rw [hpos] at h1
      rw [h1]
      unfold classBitLo
      simp only [show (a : ℤ) ≠ 0 by omega, ite_false]
      have hao := hlo (a - 1) (by omega)
      have hbo := hlo a hag
      have e1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
      rw [e1, hao, hbo]
      have e2 := bitsLo_succ A (a - 1)
      have e3 : a - 1 + 1 = a := by omega
      rw [e3] at e2
      have g1 := h.genA a (by omega) (by
        have : g ≤ M * g := Nat.le_mul_of_pos_left g (by omega)
        omega) (by rw [Nat.mod_eq_of_lt hag]; omega)
      have g2 := h.genA (J * g + a) hk1 hk2 (by rw [hmod]; omega)
      rw [hmod] at g2
      rw [Nat.mod_eq_of_lt hag] at g1
      linarith
  have hBk : ∀ k : ℕ, 1 ≤ k → k < N → wordB (ω.compose D) k = B k := by
    intro k hk1 hk2
    obtain ⟨J, a, hk, hag, hJ⟩ := key k hk1 hk2
    subst hk
    have hmod : (J * g + a) % g = a := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hag]
    have hpos : ((J : ℤ) - minContent D) * ω.period + a = ((J * g + a : ℕ) : ℤ) := by
      rw [hm0, hper]; push_cast; ring
    by_cases ha0 : a = 0
    · subst ha0
      have hJ1 : 1 ≤ J := by
        rcases Nat.eq_zero_or_pos J with h0 | h0
        · subst h0; simp at hk1
        · exact h0
      have hj := (hlegE.joining hDcs (j := J) (by exact_mod_cast hJ1)
        (by rw [hspD]; exact_mod_cast (by omega : J < M))).2
      have e : ((J : ℤ)) * ω.period = ((J * g + 0 : ℕ) : ℤ) := by rw [hper]; push_cast; ring
      rw [e] at hj
      rw [hj]
      unfold wordB
      rw [hm0]
      have := bitB_fromBits hDbd hJ1 (by omega : J < M)
      rw [hm0, zero_add] at this
      simp only [zero_add] at this ⊢
      rw [this]
      rfl
    · have hv : ValidClass (minContent D) (maxContent D) ω.widthZ J a := by
        rw [hm0, hmaxD]
        left
        refine ⟨by omega, by omega⟩
      have h1 := hc.wordB_class hmin (a := a) (J := J) (by omega) (by rw [hper]; omega) hv
        (fun h0 => absurd h0 (by omega))
      rw [hpos] at h1
      rw [h1]
      unfold classBitHi
      simp only [show (a : ℤ) ≠ 0 by omega, ite_false]
      have hao := hhi (a - 1) (by omega)
      have hbo := hhi a hag
      have e1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
      rw [e1, hao, hbo]
      have e2 := bitsLo_succ B (a - 1)
      have e3 : a - 1 + 1 = a := by omega
      rw [e3] at e2
      have g1 := h.genB a (by omega) (by
        have : g ≤ M * g := Nat.le_mul_of_pos_left g (by omega)
        omega) (by rw [Nat.mod_eq_of_lt hag]; omega)
      have g2 := h.genB (J * g + a) hk1 hk2 (by rw [hmod]; omega)
      rw [hmod] at g2
      rw [Nat.mod_eq_of_lt hag] at g1
      linarith
  obtain ⟨t, ht⟩ := eq_translate_of_bits hcsF' hF (by rw [hspN, hspF])
    (fun k hk1 hk2 => by
      have e1 := hAk k hk1 (by omega)
      have e2 := hFA k hk1 (by omega)
      unfold wordA at e1 e2
      rw [e1, e2])
    (fun k hk1 hk2 => by
      have e1 := hBk k hk1 (by omega)
      have e2 := hFB k hk1 (by omega)
      unfold wordB at e1 e2
      rw [e1, e2])
  refine ⟨⟨D, ω⟩, ⟨hDcs, ?_, ?_, hleg⟩, ⟨t, ht⟩, ?_, rfl, ?_, hwid, rfl⟩
  · change 2 ≤ D.card
    have h1 : span D ≤ D.card := Finset.card_image_le
    omega
  · change 2 ≤ G.card
    have h1 : span G ≤ G.card := Finset.card_image_le
    omega
  · have : ω.period = (g : ℤ) := hper
    exact this
  · change ¬ (emptyMarkH G).case.IsMixed
    simp [emptyMarkH, AttachCase.IsMixed]

end SkewRibbonRecognition
