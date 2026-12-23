-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/EndWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/EndWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/EndWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.ChainWindows

/-!
# The end windows of the parent are those of every occurrence

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of the original `E` are the complete windows of one permitted transport of the
original marked `U`": the link identities of the ordered conormal chain, cancelled through
`window_chain_flags`, identify the window caps of the whole parent `F` with those of every
occurrence `V_i` of the high prime (`noncell_end_windows`).

The windows are weak caps `c` whose lower coframe `srcR c.X c.Y` is the window polynomial
`upW`, `lowW` of the parent's proper lists, `occUp`, `occLow` of an occurrence's.  The conclusion
is that of `window_chain_flags`: equal flags.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Polynomial SkewCoframeRigidity.CapRecognition

variable {η : MarkedInner} {Z : Diagram} {n : ℕ} {P : Profile n} {J K : ℕ} {L : List (ℕ × ℕ)}

theorem exists_cap_lowW {m : ℕ} (G : Profile m) (q : ℕ) :
    ∃ (r : ℕ) (c : WeakCap r), srcR c.X c.Y = lowW G q := by
  have hI : StrictAnti (G.xi ∘ Fin.succ) := fun a b h =>
    G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hC : StrictAnti (G.zeta ∘ Fin.castSucc) := fun a b h =>
    G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  exact ⟨_, winCap (q := q) _ _ hI hC (fun i => G.zeta_le_xi_succ i) (proper_zeta_pos G), rfl⟩

theorem exists_cap_upW {m : ℕ} (G : Profile m) (q : ℕ) :
    ∃ (r : ℕ) (c : WeakCap r), srcR c.X c.Y = upW G q := by
  have hI : StrictAnti (G.xi ∘ Fin.succ) := fun a b h =>
    G.xi_strictAnti (Fin.succ_lt_succ_iff.2 h)
  have hC : StrictAnti (G.zeta ∘ Fin.castSucc) := fun a b h =>
    G.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.2 h)
  exact ⟨_, winCap (q := q) _ _ (reflI_anti hC (G.xi 0)) (reflC_anti hI (G.xi 0))
    (refl_le (fun i => G.zeta_le_xi_succ i) (G.xi 0))
    (refl_pos (fun i => G.xi_strictAnti (Fin.succ_pos i))), rfl⟩

/-- Two polynomials of degree below `q` that agree below `z^q` are equal. -/
theorem eq_of_truncEq {K : Type*} [Field K] {q : ℕ} {a b : K[X]} (h : TruncEq q a b)
    (ha : a.natDegree < q) (hb : b.natDegree < q) : a = b := by
  ext t
  by_cases ht : t < q
  · exact h t ht
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem List.getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem List.exists_getD_eq {α : Type*} (l : List α) (d : α) {x : α} (h : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩

theorem split_mid {α : Type*} (l : List α) {i : ℕ} (h : i + 1 < l.length) (d : α) :
    l = l.take i ++ l.getD i d :: l.getD (i + 1) d :: l.drop (i + 2) := by
  have h1 : i < l.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h]
  conv_lhs => rw [← List.take_append_drop i l]
  congr 1
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h]

set_option maxHeartbeats 1000000 in -- unification of the weak-cap flag statements
/-- **The end windows.**  In the ordered conormal chain `L` of the occurrences of
`Q = s_{Z ∘_η U}` in the proper matrix of the parent `P`, the upper and lower window caps of the
parent and of every occurrence agree: the window polynomials `upW P`, `lowW P` are the lower
coframes of weak caps `cFp`, `cFm`, and every weak cap with the window polynomial of an occurrence
has the same flags. -/
theorem noncell_end_windows (c : ChainCtx η Z P J K L) (hRow : RowProbeCapIndep η)
    (hne : L ≠ []) :
    ∃ (r s : ℕ) (cFp : WeakCap r) (cFm : WeakCap s),
      srcR cFp.X cFp.Y = upW P η.period.toNat ∧ srcR cFm.X cFm.Y = lowW P η.period.toNat ∧
      ∀ x ∈ L,
        (∃ (r' s' : ℕ) (cVp : WeakCap r') (cVm : WeakCap s'),
          srcR cVp.X cVp.Y = occUp P x η.period.toNat ∧
            srcR cVm.X cVm.Y = occLow P x η.period.toNat) ∧
        ∀ (r' s' : ℕ) (cVp : WeakCap r') (cVm : WeakCap s'),
          srcR cVp.X cVp.Y = occUp P x η.period.toNat →
          srcR cVm.X cVm.Y = occLow P x η.period.toNat →
          (∃ h : r = r', ∀ i : Fin r,
              cVp.X (Fin.cast h i) = cFp.X i ∧ cVp.Y (Fin.cast h i) = cFp.Y i) ∧
            ∃ h : s = s', ∀ i : Fin s,
              cVm.X (Fin.cast h i) = cFm.X i ∧ cVm.Y (Fin.cast h i) = cFm.Y i := by
  have hq0 := c.q_pos
  obtain ⟨hFl, hFu, hFld, hFud, hFl0, hFu0⟩ := parent_win c
  obtain ⟨r, cFp, hFp⟩ := exists_cap_upW P η.period.toNat
  obtain ⟨s, cFm, hFm⟩ := exists_cap_lowW P η.period.toNat
  refine ⟨r, s, cFp, cFm, hFp, hFm, fun x hx => ?_⟩
  -- the window chain
  set q := η.period.toNat with hqdef
  set T := rowCapProd η (span Z) with hT
  set d : ℕ × ℕ := (0, 0) with hd
  set e := L.length with he
  have hepos : 0 < e := List.length_pos_iff.mpr hne
  set Vp : ℕ → LamK[X] := fun i => occUp P (L.getD i d) q with hVp
  set Vm : ℕ → LamK[X] := fun i => occLow P (L.getD i d) q with hVm
  have hmem : ∀ i, i < e → L.getD i d ∈ L := fun i hi => List.getD_mem_of_lt L d hi
  have hprops := fun i (hi : i < e) => occ_props c (hmem i hi)
  have hchain := window_chain (K := LamK) (q := q) (e := e) hq0 hepos (Fp := upW P q)
    (Fm := lowW P q) (T := T) (Vp := Vp) (Vm := Vm) hFu0 hFl0
    (fun i hi => (hprops i hi).1) (fun i hi => (hprops i hi).2.1) hFud hFld
    (fun i hi => (hprops i hi).2.2.1) (fun i hi => (hprops i hi).2.2.2.1)
    (fun i hi => (hprops i hi).2.2.2.2)
    (by
      obtain ⟨y, l, hL⟩ := List.exists_cons_of_ne_nil hne
      have h0 : L.getD 0 d = y := by rw [hL]; rfl
      have := first_link c hRow hL
      simp only [hVm, h0]
      exact this)
    (fun i hi => by
      have hsplit := split_mid L hi d
      have := mid_link c hRow hsplit
      exact this)
    (by
      obtain ⟨pre, y, hL⟩ := (List.eq_nil_or_concat' L).resolve_left hne
      have h0 : L.getD (e - 1) d = y := by
        have hlen : e = pre.length + 1 := by rw [he, hL]; simp
        rw [hL, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
        simp [hlen]
      have := last_link c hRow hL
      simp only [hVp, h0]
      exact this)
  obtain ⟨hF1, hF2, hall⟩ := hchain
  obtain ⟨i, hi, hix⟩ := List.exists_getD_eq L d hx
  obtain ⟨hpi, hmi⟩ := hall i hi
  have hxup : occUp P x q = upW P q := by
    have : Vp i = Vp 0 := hpi
    simp only [hVp, hix] at this
    exact this.trans hF1.symm
  have hxlow : occLow P x q = lowW P q := by
    have : Vm i = Vm 0 := hmi
    simp only [hVm, hix] at this
    exact this.trans hF2.symm
  obtain ⟨s2, e2, hb, G, rfl, hG1, hG2, hdiv, -, -, hlow, hup⟩ := occ_profile c hx
  refine ⟨?_, fun r' s' cVp cVm hVp' hVm' => ⟨?_, ?_⟩⟩
  · obtain ⟨r', cVp, h1⟩ := exists_cap_upW G q
    obtain ⟨s', cVm, h2⟩ := exists_cap_lowW G q
    exact ⟨r', s', cVp, cVm, by rw [h1, hup], by rw [h2, hlow]⟩
  · exact srcR_injective cFp cVp (by rw [hFp, hVp', hxup])
  · exact srcR_injective cFm cVm (by rw [hFm, hVm', hxlow])

end SkewRibbonPeriod
