/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastWordsOfCaps
import SkewRestorationBash.Exit.TwoTailAllEastPinWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWordsAssemble

/-!
# The words of the all-east mate against one extended diagram

In the all-east two-tail sector with a spanning zero board, every interior pin is zero in both
readings.  The mate then carries one word \(Z'\) at every interior pin; its first window carries
\(Z'\) in the rows and \(Z'\) plus the column \(t'\) in the columns; its last window carries \(Z'\)
plus the row \(s'\) in the rows and \(Z'\) in the columns.  Both extra positions lie strictly
inside \((0, w)\), and the diagram \(U\) with the lists of \(Z'\) plus \(s'\) and \(t'\) is
connected.

The paper (`rs:spanning-zero`): "There is a single actual connected \(Z'\) [...] such that every
actual marked interior of \(H\) is literally \(Z'\) in its common forward frame.  The two actual
true initial caps have, in their own readings \(\sigma\), exactly the full rows of \(Z'_\sigma\)
and exactly the proper columns of \(Z'_\sigma\) together with one extra actual column
\(u_\sigma\), where \(1\le u_\sigma<w\)."

Sorry-free.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet)

/-- A bit is the indicator of the proposition that it equals one. -/
theorem word_ite {a : ℤ} {P : Prop} [Decidable P] (hb : a = 0 ∨ a = 1) (h : a = 1 ↔ P) :
    a = if P then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]; exact h.mpr hP
  · rw [ite_eq_right hP]
    rcases hb with h0 | h1
    · exact h0
    · exact absurd (h.mp h1) hP

set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported cap and window data.
/-- **The word package of the all-east mate.** -/
theorem tts_allEast_word_package {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hz1 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) :
    ∃ (SX SY : Finset ℤ) (V : Diagram) (sx tx : ℕ),
      IsConnectedSkew V ∧ span V = χ.ω.width ∧ 0 < sx ∧ sx < χ.ω.width ∧ 0 < tx ∧
      tx < χ.ω.width ∧ (sx : ℤ) ∉ SX ∧ (tx : ℤ) ∉ SY ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw V (k : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
        Yw V (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0)) ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
        Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = tx) then 1 else 0)) ∧
      (∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) =
          (if ((k : ℤ) ∈ SX ∨ k = sx) then 1 else 0) ∧
        Yw H ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
        Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
        Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0)) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hMpos
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hMpos
  have hwN : χ.ω.width < N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat hM
    omega
  have hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH, hNH]
  have hTr : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH), span_rotate, hNH]
  obtain ⟨m₀, m₁, U₀, U₁, hU₀, hU₁, uF, uT, hUs₀, hUs₁, hprof, hshF, hshT, -, -, huF, huT,
      hcolF, hcolT, hF0, hFw, hT0, hTw, hleg⟩ :=
    tts_allEast_pin_legal hχ hW hHH hI hH hs hph hTT hNF hNH hd₀ hd₁ (j := 1) (by omega)
      (by omega) (hz0 1 (by omega) (by omega)) (hz1 1 (by omega) (by omega))
  have hw : (χ.ω.width : ℤ) = U₀.row 0 - U₀.col (Fin.last m₀) := hw_of_span U₀ hUs₀
  have hmapF : (OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding =
      insert uF (colSet U₀) := by
    rw [hcolF]; exact (Finset.insert_erase huF).symm
  have hmapT : (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map Fin.valEmbedding =
      insert uT (colSet U₁) := by
    rw [hcolT]; exact (Finset.insert_erase huT).symm
  have hrowsF : ∀ k : ℕ, k ∈ (OneTailActualCap.ofCut H χ.ω.width hd₀).rows.map
      Fin.valEmbedding ↔ (k : ℤ) ∈ Xpos U₀ := by
    intro k; rw [hshF.1, Xpos_mem_iff, hUs₀]
  have hrowsT : ∀ k : ℕ, k ∈ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows.map
      Fin.valEmbedding ↔ (k : ℤ) ∈ Xpos U₁ := by
    intro k; rw [hshT.1, Xpos_mem_iff, hUs₁]
  have hYI₀ : ∀ k : ℕ, (k : ℤ) ∈ Ypos U₀ ↔ k = 0 ∨ k ∈ colSet U₀ := fun k => Ypos_mem_iff U₀ k
  have hYI₁ : ∀ k : ℕ, (k : ℤ) ∈ Ypos U₁ ↔ k = 0 ∨ k ∈ colSet U₁ := fun k => Ypos_mem_iff U₁ k
  obtain ⟨hU₀', hU₁', hprof'⟩ : ∃ (a : U₀.Connected) (b : U₁.Connected),
      cellProfile (betaRealize U₁ b) = cellProfile (betaRealize U₀.rotation a.rotation) :=
    ⟨hU₀, hU₁, hprof⟩
  have hXrot : Xpos U₁ = Xpos U₀.rotation := Xpos_eq_rotate U₀ U₁ hU₀' hU₁' hUs₀ hprof'
  have hYrot : Ypos U₁ = Ypos U₀.rotation := Ypos_eq_rotate U₀ U₁ hU₀' hU₁' hUs₀ hprof'
  have hXr : ∀ c : ℕ, (c : ℤ) ∈ Xpos U₁ ↔ ((χ.ω.width : ℤ) - c) ∈ Ypos U₀ := fun c => by
    rw [hXrot, Xpos_rotation_iff U₀ hw]
  have hYr : ∀ c : ℕ, (c : ℤ) ∈ Ypos U₁ ↔ ((χ.ω.width : ℤ) - c) ∈ Xpos U₀ := fun c => by
    rw [hYrot, Ypos_rotation_iff U₀ hw]
  -- the extra positions
  have hsx : ((χ.ω.width - uT : ℕ) : ℤ) ∉ Xpos U₀ := by
    intro h
    have h1 : ((χ.ω.width : ℤ) - (uT : ℤ)) ∈ Xpos U₀ := by
      rw [Nat.cast_sub hTw.le] at h; exact h
    have h2 : (uT : ℤ) ∈ Ypos U₁ := (hYr uT).mpr h1
    have h3 := (hYI₁ uT).mp h2
    rcases h3 with h0 | h4
    · omega
    · have := Finset.mem_erase.mp (hcolT ▸ h4 :
        uT ∈ ((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols.map
          Fin.valEmbedding).erase uT)
      exact this.1 rfl
  have htx : (uF : ℤ) ∉ Ypos U₀ := by
    intro h
    rcases (hYI₀ uF).mp h with h0 | h4
    · omega
    · have := Finset.mem_erase.mp (hcolF ▸ h4 :
        uF ∈ ((OneTailActualCap.ofCut H χ.ω.width hd₀).cols.map Fin.valEmbedding).erase uF)
      exact this.1 rfl
  obtain ⟨V, hV, hVs, hVX, hVY⟩ := exists_extended_diagram U₀ hw hsx htx (by omega) (by omega)
    (fun k hk => by
      have := hleg k hk
      have e : ((χ.ω.width - uT : ℕ)) = χ.ω.width - uT := rfl
      exact this)
  -- the words of the extended diagram
  have hXV : ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw V (k : ℤ) = 1 ↔ ((k : ℤ) ∈ Xpos U₀ ∨ k = χ.ω.width - uT)) := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.cast_zero, Xw_zero]
      constructor
      · intro h; exact absurd h (by norm_num)
      · rintro (h | h)
        · have := Xpos_pos U₀ h; simp at this
        · omega
    · have hmem := SkewRibbonPeriod.mem_betaX_iff_Xw hV (k : ℤ)
      rw [hVX] at hmem
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hkw : (k : ℤ) ≤ (span V : ℤ) := by rw [hVs]; exact_mod_cast hk
      rw [Finset.mem_insert] at hmem
      constructor
      · intro h
        rcases hmem.mpr ⟨hk1, hkw, h⟩ with h' | h'
        · right
          have : ((k : ℕ) : ℤ) = ((χ.ω.width - uT : ℕ) : ℤ) := h'
          exact_mod_cast this
        · left; exact h'
      · rintro (h | h)
        · exact (hmem.mp (Or.inr h)).2.2
        · exact (hmem.mp (Or.inl (by rw [h]))).2.2
  have hYV : ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw V (k : ℤ) = 1 ↔ ((k : ℤ) ∈ Ypos U₀ ∨ k = uF)) := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      rw [Nat.cast_zero, Yw_zero]
      exact ⟨fun _ => Or.inl (zero_mem_Ypos U₀), fun _ => rfl⟩
    · by_cases hkw : k = χ.ω.width
      · subst hkw
        have h1 : Yw V (span V : ℤ) = 0 := Yw_span (by rw [hVs]; exact_mod_cast hw0)
        rw [hVs] at h1
        rw [h1]
        constructor
        · intro h; exact absurd h (by norm_num)
        · rintro (h | h)
          · have := (mem_Ypos_le U₀ h).2
            omega
          · omega
      · have hmem := SkewRibbonPeriod.mem_betaY_iff_Yw hV (k : ℤ)
        rw [hVY] at hmem
        have hk1 : (0 : ℤ) ≤ k := by positivity
        have hkw' : (k : ℤ) < (span V : ℤ) := by rw [hVs]; exact_mod_cast (by omega : k < _)
        rw [Finset.mem_insert] at hmem
        constructor
        · intro h
          rcases hmem.mpr ⟨hk1, hkw', h⟩ with h' | h'
          · right; exact_mod_cast h'
          · left; exact h'
        · rintro (h | h)
          · exact (hmem.mp (Or.inr h)).2.2
          · exact (hmem.mp (Or.inl (by rw [h]))).2.2
  have hbX : ∀ (D : Diagram), IsConnectedSkew D → ∀ k : ℕ, k ≤ span D → Xw D (k : ℤ) = 0 ∨
      Xw D (k : ℤ) = 1 := fun D hD k hk => Xw_bit hD (by positivity) (by exact_mod_cast hk)
  have hbY : ∀ (D : Diagram), IsConnectedSkew D → ∀ k : ℕ, k ≤ span D → Yw D (k : ℤ) = 0 ∨
      Yw D (k : ℤ) = 1 := fun D hD k hk => Yw_bit hD (by positivity) (by exact_mod_cast hk)
  have hHsp : span H = N + 1 := hNH
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hcapF := cap_words_iff hH hT hwN hd₀
  have hcapT := cap_words_iff hHr hTr hwN hd₁
  -- the turned reading of the last window
  have hrotw : ∀ k : ℕ, k ≤ χ.ω.width →
      Xw H ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw (rotate H) (((χ.ω.width - k : ℕ)) : ℤ) ∧
      Yw H ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw (rotate H) (((χ.ω.width - k : ℕ)) : ℤ) := by
    intro k hk
    have hv : ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) ≤ (span H : ℤ) := by
      have : span χ.D * χ.ω.period.toNat + k ≤ span H := by omega
      exact_mod_cast this
    have hT' := terminal_closed_words_rotate hH
      (x := ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ)) (by positivity) hv
    have hpos : (span H : ℤ) - ((span χ.D * χ.ω.period.toNat + k : ℕ) : ℤ) =
        ((χ.ω.width - k : ℕ) : ℤ) := by
      have e : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [hNH]; exact hN
      rw [e]
      push_cast [Nat.cast_sub hk]
      ring
    rw [hpos] at hT'
    exact ⟨hT'.2.symm, hT'.1.symm⟩
  refine ⟨Xpos U₀, Ypos U₀, V, χ.ω.width - uT, uF, hV, hVs, by omega, by omega, hF0, hFw, hsx,
    htx, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨word_ite (hbX V hV k (by rw [hVs]; exact hk)) (hXV k hk),
      word_ite (hbY V hV k (by rw [hVs]; exact hk)) (hYV k hk)⟩
  · intro k hk
    refine ⟨word_ite (hbX H hH k (by omega)) ?_, word_ite (hbY H hH k (by omega)) ?_⟩
    · rw [(hcapF k hk).1, hrowsF]
    · rw [(hcapF k hk).2, hmapF, Finset.mem_insert, hYI₀]
      tauto
  · intro k hk
    have hv : span χ.D * χ.ω.period.toNat + k ≤ span H := by omega
    obtain ⟨hr1, hr2⟩ := hrotw k hk
    have hc : χ.ω.width - k ≤ χ.ω.width := Nat.sub_le _ _
    refine ⟨word_ite (hbX H hH _ hv) ?_, word_ite (hbY H hH _ hv) ?_⟩
    · rw [hr1, (hcapT _ hc).2, hmapT, Finset.mem_insert]
      have hq : ((χ.ω.width : ℤ) - ((χ.ω.width - k : ℕ) : ℤ)) = (k : ℤ) := by
        rw [Nat.cast_sub hk]; ring
      have e1 := hYI₁ (χ.ω.width - k)
      have e2 := hYr (χ.ω.width - k)
      rw [hq] at e2
      constructor
      · rintro (h0 | h1 | h2)
        · left; exact e2.mp ((hYI₁ _).mpr (Or.inl h0))
        · right; omega
        · left; exact e2.mp ((hYI₁ _).mpr (Or.inr h2))
      · rintro (h | h)
        · rcases (hYI₁ _).mp (e2.mpr h) with h0 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl (by omega))
    · rw [hr2, (hcapT _ hc).1, hrowsT]
      have hq : ((χ.ω.width : ℤ) - ((χ.ω.width - k : ℕ) : ℤ)) = (k : ℤ) := by
        rw [Nat.cast_sub hk]; ring
      have e2 := hXr (χ.ω.width - k)
      rw [hq] at e2
      exact e2
  · intro j hj hjM k hk
    have hpw' := tts_allEast_pin_words hχ hW hHH hI hH hs hph hTT hNF hNH hd₀ hd₁ hj hjM
      (hz0 j hj hjM) (hz1 j hj hjM) k hk
    have hv : j * χ.ω.period.toNat + k ≤ span H := by
      have := Nat.mul_le_mul_right χ.ω.period.toNat hjM.le
      omega
    refine ⟨word_ite (hbX H hH _ hv) ?_, word_ite (hbY H hH _ hv) ?_⟩
    · rw [hpw'.1, hrowsF]
    · rw [hpw'.2, hrowsT]
      have hq : ((χ.ω.width : ℤ) - ((χ.ω.width - k : ℕ) : ℤ)) = (k : ℤ) := by
        rw [Nat.cast_sub hk]; ring
      have e2 := hXr (χ.ω.width - k)
      rw [hq] at e2
      exact e2

end SkewRestorationBash
