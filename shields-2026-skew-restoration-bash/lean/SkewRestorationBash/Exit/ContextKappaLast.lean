/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ContextKappaBlock
import SkewRestorationBash.Exit.ContextKappaPrime
import SkewRestorationBash.Exit.SingleGridPlaced

/-!
# The faithful-residue injectivity for the last occurrence in a connected context

In a connected context `K` the prefix and suffix windows of a selected block are weak caps, so
each determinant is a product of connected Schur functions.  Writing the prefix window as
`g^k u` with `g ∤ u`, and assuming that no component of the suffix window is associated to `g`
(the selected block is the last occurrence of `g`), the hypotheses of
`faithful_residue_psi` on `u`, on the suffix `κ_W`, on the interior corner `κ_Y` and on the
product `κ_U κ_W` all hold.  The interior corner is prime to `g` because it is the complementary
minor of the top subscript of `g`, so no relation between the span and the block positions is
assumed.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial
open SkewCoframeRigidity.CapRecognition (WeakCap)

/-- A weak cap determinant is nonzero: it is a product of irreducible Schur functions. -/
theorem weakCap_detA_ne_zero {r : ℕ} (c : WeakCap r) : c.detA ≠ 0 := by
  obtain ⟨comp, uu, hdet, -⟩ := weakCap_factorization r c
  rw [hdet]
  refine Multiset.prod_ne_zero ?_
  intro h0
  obtain ⟨x, -, hx0⟩ := Multiset.mem_map.mp h0
  exact (capComponent_irreducible x).ne_zero hx0

/-- **A window of a board with connected adjacent rows is a weak cap.** -/
theorem exists_cap_DD {m : ℕ} (ρ γ : ℕ → ℤ) (s t : ℕ)
    (hρ : ∀ a b, a < b → b < s + m → ρ a < ρ b) (hγ : ∀ a b, a < b → b < t + m → γ a < γ b)
    (hγ0 : ∀ k, k < m → 0 ≤ γ (k + t)) (hle : ∀ k, k < m → γ (k + t) ≤ ρ (k + s)) :
    ∃ c : WeakCap m, c.detA = DD hh ρ γ (fun k => k + s) (fun k => k + t) m := by
  let X : Fin m → ℤ := fun i => ρ ((Fin.rev i).val + s)
  let Y : Fin m → ℤ := fun i => γ ((Fin.rev i).val + t)
  have hX : StrictAnti X := fun i j hij => hρ _ _ (by
    have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hij)
    omega) (by have := (Fin.rev i).isLt; omega)
  have hY : StrictAnti Y := fun i j hij => hγ _ _ (by
    have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hij)
    omega) (by have := (Fin.rev i).isLt; omega)
  refine ⟨windowCap X Y hX hY (fun i => hγ0 _ (Fin.rev i).isLt) (fun i => hle _ (Fin.rev i).isLt),
    ?_⟩
  rw [windowCap_detA, DD_eq_betaDet]
  exact betaDet_rev (fun k : Fin m => ρ (k.val + s)) (fun k : Fin m => γ (k.val + t))

variable {u q wK : ℕ}

/-- The prefix window of a connected normalized context is a weak cap. -/
theorem exists_cap_prefix (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hKc : K.Connected) :
    ∃ c : WeakCap u, c.detA = DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u := by
  obtain ⟨c, hc⟩ := exists_cap_DD (m := u) (rowSeq K) (colSeq K) 0 1
    (fun a b hab hb => rowSeq_lt K hab (by omega)) (fun a b hab hb => colSeq_lt K hab (by omega))
    (fun k hk => HeadCoeff.colSeq_nonneg K hK _ (by omega))
    (fun k hk => by
      have := colSeq_le_rowSeq_pred K hKc (p := k + 1) (by omega) (by omega)
      simpa using this)
  exact ⟨c, hc⟩

/-- The suffix window of a connected normalized context is a weak cap. -/
theorem exists_cap_suffix (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hKc : K.Connected) :
    ∃ c : WeakCap wK, c.detA =
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK := by
  exact exists_cap_DD (m := wK) (rowSeq K) (colSeq K) (u + q + 1) (u + q + 2)
    (fun a b hab hb => rowSeq_lt K hab (by omega)) (fun a b hab hb => colSeq_lt K hab (by omega))
    (fun k hk => HeadCoeff.colSeq_nonneg K hK _ (by omega))
    (fun k hk => by
      have := colSeq_le_rowSeq_pred K hKc (p := k + (u + q + 2)) (by omega) (by omega)
      rw [show k + (u + q + 2) - 1 = k + (u + q + 1) by omega] at this
      exact this)

/-- **The prefix determinant is `g^k u` with `g ∤ u`**, for a prime `g`. -/
theorem prefix_cofactor_exists (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hKc : K.Connected) {g : Lambda} (hg : Prime g) :
    ∃ (k : ℕ) (uK : Lambda),
      DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u = g ^ k * uK ∧ ¬ g ∣ uK := by
  obtain ⟨c, hc⟩ := exists_cap_prefix K hK hKc
  obtain ⟨k, uK, h1, h2⟩ := detA_eq_pow_mul_not_dvd_of_prime c hg
  exact ⟨k, uK, hc ▸ h1, h2⟩

/-- **The suffix determinant is prime to `g` when no component of its factorization is associated
to `g`.** -/
theorem suffix_not_dvd (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hKc : K.Connected) {g : Lambda} (hg : Prime g)
    (hlast : ∀ (comp : Multiset CapComponent) (uu : ℕ),
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK =
        (comp.map fun x => x.2.schur).prod →
      wK = (comp.map fun x => x.1 + 1).sum + uu → ∀ x ∈ comp, ¬ Associated g x.2.schur) :
    ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK := by
  obtain ⟨cW, hcW⟩ := exists_cap_suffix K hK hKc
  rw [← hcW]
  obtain ⟨comp, uu, hdet, hr⟩ := weakCap_factorization wK cW
  exact (not_dvd_detA_iff_no_associated cW hg).mpr
    ⟨comp, uu, hdet, hr, hlast comp uu (hcW.symm.trans hdet) hr⟩

/-- **The faithful-residue injectivity for the last occurrence of a block in a connected
context.**  The prefix cofactor `uK` is the `g`-free part of the prefix window determinant; the
suffix determinant is prime to `g` because no component of the suffix window is associated to `g`;
the corner `κ_Y` is prime to `g` by the top-subscript degree; the product of the prefix and suffix
windows is nonzero because both are weak caps. -/
theorem faithful_residue_psi_last {F : Type*} [Field F] (K : BetaDiagram (u + q + wK + 1 + 1))
    (hK : IsNorm K)
    (hb1K : ∀ i j, i < u → u + 1 ≤ j → j < u + q + wK + 2 → rowSeq K i < colSeq K j)
    (hb2K : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + wK + 2 →
      rowSeq K i < colSeq K j)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hQc : (qBoard K hrc).Connected)
    (PQ : Profile (q + wK)) (hxQ : PQ.xi = (qBoard K hrc).row) (hzQ : PQ.zeta = (qBoard K hrc).col)
    {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1))
    (res : Faithful.Residue (F := F) g)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hgv : g.vars ⊆ rawsBelow ((d : ℕ) + 1))
    (hdQ : ((d : ℕ) : ℤ) < (qBoard K hrc).row 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (hRQ : ∀ k : ℕ, k ≤ (d : ℕ) → InVars (rawsBelow d) ((profileForwardCoframe PQ).coeff k))
    (hKc : K.Connected)
    (hlast : ∀ (comp : Multiset CapComponent) (uu : ℕ),
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK =
        (comp.map fun x => x.2.schur).prod →
      wK = (comp.map fun x => x.1 + 1).sum + uu → ∀ x ∈ comp, ¬ Associated g x.2.schur)
    (ε : F) {uK : Lambda}
    (huK : ∃ k : ℕ, DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u = g ^ k * uK ∧
      ¬ g ∣ uK)
    (hε : ε ≠ 0)
    (hP : ¬ g ∣ DD hh (rowSeq K) (colSeq K) (fun k => k)
      (fun k => if k < u + 1 then k else k + 1) (u + q + 1))
    (hLB : ∀ B : Diagram, IsConnectedSkew B → span B ≤ d → ¬ g ∣ (cellProfile B).2.schur →
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK))
        (colSeq (splice (profileBetaDiagram (cellProfile B).2) K
          (profileBetaDiagram_isNorm _) hK)) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2))
        (wK + (cellProfile B).1) ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ g ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResponse res.bar ε
      (uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK)
      K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h =
      Faithful.clearedResponse res.bar ε
      (uK * DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK)
      K.schur
      (fun B => (splice (profileBetaDiagram (cellProfile B).2) K
        (profileBetaDiagram_isNorm _) hK).schur) (fun B => (cellProfile B).2.schur) h') :
    Faithful.HeadEquiv h h' := by
  obtain ⟨cU, hcU⟩ := exists_cap_prefix K hK hKc
  obtain ⟨cW, hcW⟩ := exists_cap_suffix K hK hKc
  have hLK : DD hh (rowSeq K) (colSeq K) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq K) (colSeq K) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) wK ≠ 0 := by
    rw [← hcU, ← hcW]
    exact mul_ne_zero (weakCap_detA_ne_zero cU) (weakCap_detA_ne_zero cW)
  have hκW := suffix_not_dvd K hK hKc hg hlast
  obtain ⟨k, hk, hu⟩ := huK
  exact faithful_residue_psi K hK hb1K hb2K hrc hQc hLK PQ hxQ hzQ hg hgf res d hgd hgv hdQ hkQ
    hRQ ε (not_dvd_kappa_block K hrc hQc hg hgf) hu hκW hε hP hLB h h' hA hA' hres

end Bridge

end SkewRestorationBash
