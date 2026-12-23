/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ContextKappaLast

/-!
# The span of the selected block and the nonvanishing of the windows of a spliced context

* `DD_window_ne_zero`: every window `DD (k + s) (k + (s + 1)) m` of a connected normalized board
  is nonzero (a weak cap determinant).
* `block_span_facts`: the whole `g` of the selected block `Y` has top subscript `d = ρ_{u+q} -
  γ_{u+1}`, the span of `Y`; `g` has positive degree in `h_d`, its raws lie below `d + 1`, and `d`
  lies below the top of the board of the block `Q`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod.Response MvPolynomial

/-- **A window of a connected board is nonzero.** -/
theorem DD_window_ne_zero {N : ℕ} (D : BetaDiagram (N + 1)) (hD : IsNorm D) (hDc : D.Connected)
    (s m : ℕ) (hsm : s + m ≤ N) :
    DD hh (rowSeq D) (colSeq D) (fun k => k + s) (fun k => k + (s + 1)) m ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_cap_DD (m := m) (rowSeq D) (colSeq D) s (s + 1)
    (fun a b hab hb => rowSeq_lt D hab (by omega)) (fun a b hab hb => colSeq_lt D hab (by omega))
    (fun k hk => HeadCoeff.colSeq_nonneg D hD _ (by omega))
    (fun k hk => by
      have := colSeq_le_rowSeq_pred D hDc (p := k + s + 1) (by omega) (by omega)
      rw [show k + s + 1 - 1 = k + s by omega] at this
      rw [show k + (s + 1) = k + s + 1 by omega]
      exact this)
  rw [← hc]
  exact weakCap_detA_ne_zero c

variable {u q wK : ℕ}

/-- **The span of the selected block.**  The whole `g` of the block of `K` from `ρ_u` to
`ρ_{u+q}` against `γ_{u+1}` to `γ_{u+q+1}` has top subscript `d = ρ_{u+q} - γ_{u+1}`: `g` has
positive degree in `h_d`, its raws lie below `d + 1`, and `d` lies below the top row of the board
of `Q`. -/
theorem block_span_facts (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hrc : ∀ t, t < q + wK + 1 → colSeq K (t + u + 1) < rowSeq K (selS u q t))
    (hKc : K.Connected) (hQc : (qBoard K hrc).Connected) {g : Lambda} (hg : Prime g)
    (hgf : g = DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 1)) (q + 1)) :
    ∃ d : ℕ+, ((d : ℕ) : ℤ) = rowSeq K (u + q) - colSeq K (u + 1) ∧ 1 ≤ g.degreeOf d ∧
      g.vars ⊆ rawsBelow ((d : ℕ) + 1) ∧ ((d : ℕ) : ℤ) < (qBoard K hrc).row 0 := by
  have hρlt : ∀ a b, a < b → b < u + q + wK + 2 → rowSeq K a < rowSeq K b :=
    fun a b hab hb => rowSeq_lt K hab hb
  have hγlt : ∀ a b, a < b → b < u + q + wK + 2 → colSeq K a < colSeq K b :=
    fun a b hab hb => colSeq_lt K hab hb
  let r : Fin (q + 1) → ℤ := fun i => rowSeq K ((Fin.rev i : Fin (q + 1)).val + u)
  let c : Fin (q + 1) → ℤ := fun i => colSeq K ((Fin.rev i : Fin (q + 1)).val + (u + 1))
  have hr : StrictAnti r := fun i j hij => hρlt _ _ (by
    have := Fin.rev_lt_rev.mpr hij
    have := Fin.lt_def.mp this
    omega) (by have := (Fin.rev i : Fin (q + 1)).isLt; omega)
  have hc : StrictAnti c := fun i j hij => hγlt _ _ (by
    have := Fin.rev_lt_rev.mpr hij
    have := Fin.lt_def.mp this
    omega) (by have := (Fin.rev i : Fin (q + 1)).isLt; omega)
  have hgb : g = betaDet r c := by
    rw [hgf, DD_eq_betaDet]
    exact (betaDet_rev (fun k : Fin (q + 1) => rowSeq K (k.val + u))
      (fun k : Fin (q + 1) => colSeq K (k.val + (u + 1)))).symm
  have hκb : DD hh (rowSeq K) (colSeq K) (fun k => k + u) (fun k => k + (u + 2)) q =
      betaDet (fun i : Fin q => r i.succ) (fun i : Fin q => c i.castSucc) := by
    rw [DD_eq_betaDet, ← betaDet_rev]
    congr 1
    · funext i
      simp only [r, Fin.val_rev, Fin.val_succ]
      congr 1; omega
    · funext i
      simp only [c, Fin.val_rev, Fin.val_castSucc]
      congr 1; omega
  have hr0 : r 0 = rowSeq K (u + q) := by
    simp only [r, Fin.rev_zero, Fin.val_last]; congr 1; omega
  have hcl : c (Fin.last q) = colSeq K (u + 1) := by
    simp only [c, Fin.rev_last, Fin.val_zero]; congr 1; omega
  have hle1 : colSeq K (u + 1) ≤ rowSeq K u := by
    have := colSeq_le_rowSeq_pred K hKc (p := u + 1) (by omega) (by omega)
    simpa using this
  have hρq : rowSeq K u ≤ rowSeq K (u + q) := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact le_of_eq (congrArg (rowSeq K) (by omega : u = u + q))
    · exact (hρlt _ _ (by omega) (by omega)).le
  have hge0 : 0 ≤ r 0 - c (Fin.last q) := by rw [hr0, hcl]; omega
  -- the span is positive: a zero span would make the block's whole `h_0 = 1`
  have hspan : 0 < r 0 - c (Fin.last q) := by
    by_contra hnot
    have h0 : r 0 - c (Fin.last q) = 0 := by omega
    have hq0 : q = 0 := by
      by_contra hq0
      have := hρlt u (u + q) (by omega) (by omega)
      rw [hr0, hcl] at h0
      omega
    subst hq0
    haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    have h1 : g = 1 := by
      rw [hgb]
      unfold betaDet
      rw [Matrix.det_unique]
      have hz : ∀ a b : Fin (0 + 1), r a - c b = 0 := fun a b => by
        rw [Subsingleton.elim a 0, Subsingleton.elim b (Fin.last 0)]; exact h0
      simp only [Matrix.of_apply]
      rw [hz _ _, hh_zero]
    exact hg.not_isUnit (h1 ▸ isUnit_one)
  obtain ⟨N, hN⟩ : ∃ N : ℕ+, ((N : ℕ) : ℤ) = r 0 - c (Fin.last q) :=
    ⟨⟨(r 0 - c (Fin.last q)).toNat, by omega⟩, by
      simp only [PNat.mk_coe]; exact Int.toNat_of_nonneg hspan.le⟩
  have hne : (betaDet (fun i : Fin q => r i.succ) (fun i : Fin q => c i.castSucc)) ≠ 0 := by
    rw [← hκb]; exact kappaY_ne_zero K hrc hQc
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hN, hr0, hcl]
  · have htop := pderiv_betaDet_top r c hr hc N hN
    refine Faithful.one_le_degreeOf_of_pderiv_ne_zero _ ?_
    rw [hgb, htop]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
  · rw [hgb]
    refine Gamma.vars_det_subset _ _ (fun i j => ?_)
    refine hh_vars_rawsBelow _ _ ?_
    have h1 : r i ≤ r 0 := hr.antitone (Fin.zero_le i)
    have h2 : c (Fin.last q) ≤ c j := hc.antitone (Fin.le_last j)
    change r i - c j < (((N : ℕ) + 1 : ℕ) : ℤ)
    push_cast
    omega
  · rw [hN, hr0, hcl, qBoard_row0, row0_eq_rowSeq K]
    have := hρlt (u + q) (u + q + wK + 1) (by omega) (by omega)
    omega

/-- `g` does not divide the whole of the context `K`: `K` is connected, so its whole is
irreducible, and its top raw lies above `d`, where `g` is constant. -/
theorem not_dvd_context_schur (K : BetaDiagram (u + q + wK + 1 + 1)) (hK : IsNorm K)
    (hKc : K.Connected) {g : Lambda} (hg : Prime g) {d : ℕ+}
    (hgv : g.vars ⊆ rawsBelow ((d : ℕ) + 1)) (hd : ((d : ℕ) : ℤ) < K.row 0) :
    ¬ g ∣ K.schur := by
  obtain ⟨PK, hxK, hzK⟩ := exists_profile_of_beta K hKc hK
  obtain ⟨N, hN⟩ := exists_top_index PK
  have hK0 : PK.xi 0 = K.row 0 := by rw [hxK]
  have hs : PK.schur = K.schur := profile_schur_eq_board PK K hxK hzK
  have hNd : (d : ℕ) + 1 ≤ N := by
    have : ((d : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hK0]; omega
    omega
  have hirr : Irreducible K.schur := BetaDiagram.schur_irreducible K hKc
  have hdeg0 : g.degreeOf N = 0 :=
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => notMem_rawsBelow N ((d : ℕ) + 1) hNd (hgv hm)
  have hne : pderiv N PK.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PK N hN
    rw [h0, map_zero] at this
    exact this rfl
  exact Faithful.not_dvd_of_degreeOf hg hirr N hdeg0
    (hs ▸ Faithful.one_le_degreeOf_of_pderiv_ne_zero N hne)

end Bridge

end SkewRestorationBash
