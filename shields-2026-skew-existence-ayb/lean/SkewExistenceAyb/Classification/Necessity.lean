/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.Factorization
import SkewGluing.OlsonHarris.Plan.Assemble

/-!
# `thm:connected`(i): necessity

The induction on area of `sec:consequences`, from `thm:first-mark` and the prescribed marked
fiber theorem.
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

/-- **`thm:connected`(i), necessity**: coequal connected diagrams have related presentations. -/
theorem exists_presentations_of_cellSchur_eq (hFM : FirstMarkStatement)
    (hPF : PrescribedFiberStatement) {F G : Diagram} (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (hs : cellSchur F = cellSchur G) :
    ∃ P Q : Presentation, P.IsLegal ∧ P.Related Q ∧ P.Presents F ∧ Q.Presents G := by
  induction hn : F.card using Nat.strong_induction_on generalizing F G with
  | _ n ih =>
    by_cases hlit : IsTranslate F G
    · exact ⟨⟨F, []⟩, ⟨F, []⟩, ⟨hF, by simp⟩, ⟨Or.inl rfl, .nil⟩, IsTranslate.refl F, hlit⟩
    by_cases hturn : IsTranslate (rotate F) G
    · exact ⟨⟨F, []⟩, ⟨rotate F, []⟩, ⟨hF, by simp⟩, ⟨Or.inr rfl, .nil⟩, IsTranslate.refl F,
        hturn⟩
    obtain ⟨χ, hχ⟩ := exists_isSourceMinimal (hFM F hF ⟨G, hG, hs.symm, hlit, hturn⟩)
    obtain ⟨hclass, -, hareas⟩ := hPF F χ χ.period.toNat
      ⟨hχ.1, (Int.toNat_of_nonneg hχ.1.2.2.2.period_pos.le).symm⟩ hχ
    have hGmem : G ∈ markedFiber χ.ω (cellSchur χ.D) := by
      rw [← hclass]
      exact ⟨hG, hs.symm⟩
    obtain ⟨B, hB, -, hsB, hGB⟩ := hGmem
    have hD := hχ.1.1
    have hω := hχ.1.2.2.2
    have hcard : χ.D.card < n := hn ▸ hareas.2.1
    obtain ⟨P, Q, hP, hPQ, hPD, hQB⟩ :=
      ih χ.D.card hcard hD hB hsB.symm rfl
    have hQ1 : IsConnectedSkew Q.first := by
      rcases hPQ.1 with h | h <;> rw [h]
      · exact hP.1
      · exact isConnectedSkew_rotate hP.1
    -- append the last mark to both presentations
    have hext : ∀ (R : Presentation) (C : Diagram) (η : MarkedInner),
        IsConnectedSkew R.first → (∀ ω ∈ R.marks, ω.IsLegal) → R.Presents C →
        (⟨R.first, R.marks ++ [η]⟩ : Presentation).Presents (η.compose C) := by
      intro R C η h1 h2 hRC
      change IsTranslate (product R.first (R.marks ++ [η])) (η.compose C)
      rw [product_append_singleton]
      exact IsTranslate.compose hRC (isConnectedSkew_product h1 h2).2.1 η
    have hQleg : ∀ ω ∈ Q.marks, ω.IsLegal := by
      have key : ∀ {l l' : List MarkedInner},
          List.Forall₂ (fun ω ω' => ω' = ω ∨ ω' = ω.rotate) l l' →
          (∀ ω ∈ l, ω.IsLegal) → ∀ ω ∈ l', ω.IsLegal := by
        intro l l' h
        induction h with
        | nil => simp
        | cons h _ ih' =>
          intro hl ω hω'
          rcases List.mem_cons.mp hω' with rfl | hm
          · rcases h with rfl | rfl
            · exact hl _ (by simp)
            · exact MarkedInner.isLegal_rotate (hl _ (by simp))
          · exact ih' (fun ω h => hl ω (by simp [h])) ω hm
      exact key hPQ.2 hP.2
    obtain ⟨η, hη, hGη⟩ : ∃ η : MarkedInner, (η = χ.ω ∨ η = χ.ω.rotate) ∧
        IsTranslate (η.compose B) G := by
      rcases hGB with h | h
      · exact ⟨χ.ω, Or.inl rfl, h⟩
      · exact ⟨χ.ω.rotate, Or.inr rfl, h⟩
    refine ⟨⟨P.first, P.marks ++ [χ.ω]⟩, ⟨Q.first, Q.marks ++ [η]⟩, ⟨hP.1, ?_⟩,
      ⟨hPQ.1, List.rel_append hPQ.2 (.cons hη .nil)⟩, ?_, ?_⟩
    · intro ω' h'
      rcases List.mem_append.mp h' with h' | h'
      · exact hP.2 ω' h'
      · rwa [List.mem_singleton.mp h']
    · exact IsTranslate.trans (H := F) (hext P χ.D χ.ω hP.1 hP.2 hPD) hχ.2.1
    · exact (hext Q B η hQ1 hQleg hQB).trans hGη

/-- **`thm:connected`(i)**, from `thm:first-mark` and the prescribed marked fiber theorem. -/
theorem connectedPresentation_of (hFM : FirstMarkStatement) (hPF : PrescribedFiberStatement) :
    ConnectedPresentationStatement := by
  intro F G hF hG
  constructor
  · exact exists_presentations_of_cellSchur_eq hFM hPF hF hG
  · rintro ⟨P, Q, hP, hPQ, hPF', hQG⟩
    exact cellSchur_eq_of_presentations hP hPQ hPF' hQG

end SkewExistenceAyb.Classification
