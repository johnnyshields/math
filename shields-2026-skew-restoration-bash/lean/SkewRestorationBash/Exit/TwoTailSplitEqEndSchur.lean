/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEndBeta
import SkewRestorationBash.Exit.TwoTailSplitEqOwnerData

/-!
# Placed copies at both corners force equal end Schur functions

A connected diagram is determined, up to the Schur function, by its beta lists, so two connected
diagrams with the same beta lists have the same Schur function
(`cellSchur_eq_of_beta`).  If a connected `U` is placed at the corner `(c, w)` of both source reads
(`¬ TtsEndDistinct`), the placed copy at the forward read has the beta lists of the last end
component `DR` and the one at the turned read those of the half-turn of the first end component
`DL` (`tts_end_beta`), hence `cellSchur DL = cellSchur DR`
(`tts_cellSchur_end_eq_of_not_distinct`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Two strictly decreasing sequences with the same set of values are equal. -/
theorem strictAnti_eq_of_image_eq {k : ℕ} {f g : Fin k → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  classical
  let s : Finset ℤ := Finset.univ.image (fun i => -f i)
  have hcard : s.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b hab => hf.injective (by simpa using hab)),
      Finset.card_univ, Fintype.card_fin]
  have hfs : ∀ x, -f x ∈ s := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hgs : ∀ x, -g x ∈ s := by
    intro x
    have : g x ∈ Finset.univ.image f := by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi]⟩
  have hmf : StrictMono (fun i => -f i) := fun a b hab => by have := hf hab; simp only; omega
  have hmg : StrictMono (fun i => -g i) := fun a b hab => by have := hg hab; simp only; omega
  have e1 := Finset.orderEmbOfFin_unique hcard hfs hmf
  have e2 := Finset.orderEmbOfFin_unique hcard hgs hmg
  funext i
  have h' : -f i = -g i := congrFun (e1.trans e2.symm) i
  omega

/-- **Connected diagrams with the same beta lists have the same Schur function.** -/
theorem cellSchur_eq_of_beta {U E : Diagram} (hU : IsConnectedSkew U) (hE : IsConnectedSkew E)
    (hX : SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX E)
    (hY : SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY E) : cellSchur U = cellSchur E := by
  classical
  rw [cellSchur_of_isConnectedSkew hU, cellSchur_of_isConnectedSkew hE]
  unfold SkewRibbonPeriod.betaX at hX
  unfold SkewRibbonPeriod.betaY at hY
  generalize cellProfile U = a at hX hY ⊢
  generalize cellProfile E = b at hX hY ⊢
  obtain ⟨n, P⟩ := a
  obtain ⟨m, Q⟩ := b
  have hn : n = m := by
    have h1 := congrArg Finset.card hX
    rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective,
      Finset.card_image_of_injective _ Q.xi_strictAnti.injective] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  subst hn
  have hxi : P.xi = Q.xi := strictAnti_eq_of_image_eq P.xi_strictAnti Q.xi_strictAnti hX
  have hze : P.zeta = Q.zeta := strictAnti_eq_of_image_eq P.zeta_strictAnti Q.zeta_strictAnti hY
  rw [Profile.eq_of_beta_eq hxi hze]

/-- **If a connected diagram is placed at the corner `(c, w)` of both source reads, the two end
components have the same Schur function.**  The hypotheses `hfwd`, `htur` are the conclusions of
`tts_end_beta` for the end diagrams `DL`, `DR`. -/
theorem tts_cellSchur_end_eq_of_not_distinct {χ : Chart} {N : ℕ}
    {hF : IsConnectedSkew (χ.ω.compose χ.D)} {hNF : span (χ.ω.compose χ.D) = N + 1} {c : ℕ}
    {a b : ℤ} {DL DR : Diagram} (hDL : IsConnectedSkew DL) (hDR : IsConnectedSkew DR)
    (ha0 : 0 ≤ a) (hbw : b ≤ (span χ.ω.W : ℤ))
    (hspR : (span DR : ℤ) = (span χ.ω.W : ℤ) - a)
    (hfwd : ∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = (span χ.ω.W : ℤ) - a →
      (∀ k : ℕ, k ≤ span U → Xw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Xw U k ∧
        Yw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Yw U k) →
      SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX DR ∧
        SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY DR)
    (htur : ∀ U : Diagram, IsConnectedSkew U → (span U : ℤ) = b →
      (∀ k : ℕ, k ≤ span U →
        Xw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) = Xw U k ∧
        Yw (rotate (χ.ω.compose χ.D)) ((((span χ.ω.W : ℤ) - b).toNat + k : ℕ) : ℤ) = Yw U k) →
      SkewRibbonPeriod.betaX U = SkewRibbonPeriod.betaX (rotate DL) ∧
        SkewRibbonPeriod.betaY U = SkewRibbonPeriod.betaY (rotate DL))
    (hca : a.toNat = c) (hcb : ((span χ.ω.W : ℤ) - b).toNat = c)
    (hnd : ¬ TtsEndDistinct χ hF hNF c) (hspL : (span DL : ℤ) = b) :
    cellSchur DL = cellSchur DR := by
  classical
  have hex : ∃ (U : Diagram) (hcN : c < N + 1) (hwN : χ.ω.width < N + 1),
      OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) ∧
      OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨c, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U) := by
    by_contra hcon
    exact hnd fun U hcN hwN hA hB => hcon ⟨U, hcN, hwN, hA, hB⟩
  obtain ⟨U, hcN, hwN, hpf, hpt⟩ := hex
  obtain ⟨Uf, hUf, hSf, hjf, c₀f, c₁f, hwf⟩ := hpf
  obtain ⟨Ut, hUt, hSt, hjt, c₀t, c₁t, hwt⟩ := hpt
  have hjf' : χ.ω.width = c + span Uf := hjf
  have hjt' : χ.ω.width = c + span Ut := hjt
  have hwW : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hcz : (c : ℤ) = a := by rw [← hca]; exact (Int.toNat_of_nonneg ha0)
  have hcz' : (c : ℤ) = (span χ.ω.W : ℤ) - b := by
    rw [← hcb]; exact (Int.toNat_of_nonneg (by omega))
  have hspUf : (span Uf : ℤ) = (span χ.ω.W : ℤ) - a := by omega
  have hspUt : (span Ut : ℤ) = b := by omega
  obtain ⟨hXf, hYf⟩ := hfwd Uf hUf hspUf (fun k hk => by
    have := hwf k hk
    rw [hca]; exact this)
  obtain ⟨hXt, hYt⟩ := htur Ut hUt hspUt (fun k hk => by
    have := hwt k hk
    rw [hcb]; exact this)
  have e1 : cellSchur Uf = cellSchur DR := cellSchur_eq_of_beta hUf hDR hXf hYf
  have e2 : cellSchur Ut = cellSchur (rotate DL) :=
    cellSchur_eq_of_beta hUt (isConnectedSkew_rotate hDL) hXt hYt
  rw [cellSchur_rotate] at e2
  rw [← e1, ← e2, hSf, hSt]

end SkewRestorationBash
