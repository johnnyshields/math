-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffDeriv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffDeriv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffDeriv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeffRow
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime

/-!
# The row-`k` derivative

Formalizes the coefficient computation of `shields-2026-skew-ribbon-recognition.tex` (proof of
`rt:principal-star`, "Moving pivots and their weighted budget"): the Wronskian of the bordered
row-`k` source along the letter `h_{rk+v}`.  Since `det N_k = B^{k+1} C^k` omits that letter, and
the extreme native inverse entries are the one-port values `L_W`, `R_W` (`nat_P_inv_col`,
`nat_inv_Q0_row`),
```
∂_{h_{rk+v}} G_k = (-1)^{k n₀} ε B^{k+1} C^k L_W R_W.
```

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section deriv

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

theorem rowk_insG_zero (k : ℕ) (h : ℤ → Lambda) :
    insG h r Bp Bm Cp Cm s t 0 = jtDet h (insert s Bp) (insert t Cp) := by
  simp [insG, insDet, chainUnion, nativeBlock, shiftSet_zero]

/-- **The row-`k` derivative.** -/
theorem rowk_dh_G (k : ℕ) (hk : 1 ≤ k) (n : ℕ+) (hn : (n : ℤ) = r * k + v)
    (hvs : v ∈ Bp ∨ s = v) (h0t : 0 ∈ Cp ∨ t = 0)
    (hB : jtDet hΛ Bp Cp ≠ 0) (hC' : jtDet hΛ Bm Cm ≠ 0) :
    ∃ pm qm : Fin Bp.card ⊕ Unit, markRowLab (Bp := Bp) s pm = v ∧
      markColLab d.hcp t qm = 0 ∧
      algebraMap Lambda (FractionRing Lambda) (dh n (insG hh r Bp Bm Cp Cm s t k)) =
        algebraMap Lambda (FractionRing Lambda)
            ((-1) ^ (k * (Bp.card + Bm.card)) * markSign Bp Cp s t) *
          algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ^ (k + 1) *
          algebraMap Lambda (FractionRing Lambda) (jtDet hh Bm Cm) ^ k *
          markLW d.hcp (s := s) pm * markRW d.hcp (t := t) qm := by
  classical
  set K := FractionRing Lambda
  set I := rowI r Bp Bm k with hIdef
  set J := rowI r Cp Cm k with hJdef
  have hJI : J.card = I.card := (chain_card_eq d _).symm
  obtain ⟨hn1, hn2⟩ := rowk_notmem d hs0 hs hsp ht0 ht htp k
  have hrk : (r : ℤ) ≤ n := by
    have := d.hv; have := d.hv0
    have h1 : r * 1 ≤ r * (k : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by omega)
    rw [mul_one] at h1
    omega
  have hvn : v < (n : ℤ) := by have := d.hv; omega
  -- labels
  set lr : Fin I.card ⊕ Unit → ℤ := Sum.elim (I.orderEmbOfFin rfl) (fun _ => r * k + s) with hlr
  set lc : Fin I.card ⊕ Unit → ℤ := Sum.elim (J.orderEmbOfFin hJI) (fun _ => t) with hlc
  have hlri : Function.Injective lr := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((I.orderEmbOfFin rfl).injective h)
    · have h' : I.orderEmbOfFin rfl a = r * k + s := h
      exact absurd (h' ▸ I.orderEmbOfFin_mem rfl a) hn1
    · have h' : I.orderEmbOfFin rfl b = r * k + s := h.symm
      exact absurd (h' ▸ I.orderEmbOfFin_mem rfl b) hn1
    · rfl
  have hlci : Function.Injective lc := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl ((J.orderEmbOfFin hJI).injective h)
    · have h' : J.orderEmbOfFin hJI a = t := h
      exact absurd (h' ▸ J.orderEmbOfFin_mem hJI a) hn2
    · have h' : J.orderEmbOfFin hJI b = t := h.symm
      exact absurd (h' ▸ J.orderEmbOfFin_mem hJI b) hn2
    · rfl
  have hrow : ∀ a, lr a ≤ n := by
    rintro (a | a)
    · have := chain_le_top d.hv d.hv0 d.hp d.hm k _ (I.orderEmbOfFin_mem rfl a)
      simp only [hlr, Sum.elim_inl]; omega
    · simp only [hlr, Sum.elim_inr]; omega
  have hcol : ∀ b, 0 ≤ lc b := by
    rintro (b | b)
    · exact chain_nonneg d.hv d.hv0 d.hp' d.hm' _ _ (J.orderEmbOfFin_mem hJI b)
    · exact ht0
  have hpmem : v ∈ Bp → r * (k : ℤ) + v ∈ I := by
    intro hv
    refine Finset.mem_biUnion.2 ⟨2 * k, Finset.mem_range.2 (by omega), ?_⟩
    unfold nativeBlock
    rw [if_pos (by omega)]
    refine Finset.mem_image.2 ⟨v, hv, ?_⟩
    have : 2 * k / 2 = k := by omega
    rw [this]; ring
  have hqmem : 0 ∈ Cp → (0 : ℤ) ∈ J := by
    intro h0
    refine Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    rw [nativeBlock_zero]; exact h0
  have hp : ∃ p, lr p = n := by
    by_cases hsv : s = v
    · exact ⟨Sum.inr (), by simp only [hlr, Sum.elim_inr]; omega⟩
    · have hv := hpmem (hvs.resolve_right hsv)
      have : r * (k : ℤ) + v ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      obtain ⟨a, ha⟩ := this
      exact ⟨Sum.inl a, by simp only [hlr, Sum.elim_inl]; omega⟩
  have hq : ∃ q, lc q = 0 := by
    by_cases ht' : t = 0
    · exact ⟨Sum.inr (), by simp only [hlc, Sum.elim_inr]; omega⟩
    · have h0 := hqmem (h0t.resolve_right ht')
      have : (0 : ℤ) ∈ Set.range (J.orderEmbOfFin hJI) := by
        rw [Finset.range_orderEmbOfFin]; exact h0
      obtain ⟨a, ha⟩ := this
      exact ⟨Sum.inl a, by simp only [hlc, Sum.elim_inl]; omega⟩
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  have hMD : (rowMat d s t k).map (dh n) = Matrix.single p q 1 := by
    unfold rowMat
    rw [jtBorder_eq_of]
    exact labelMat_map_dh lr lc hlri hlci n hrow hcol p q hp hq
  set Nn : Matrix (Fin I.card) (Fin I.card) Lambda :=
    Matrix.of fun i j => hh (I.orderEmbOfFin rfl i - J.orderEmbOfFin hJI j) with hNn
  set u : Matrix (Fin I.card) Unit Lambda :=
    Matrix.of fun i _ => hh (I.orderEmbOfFin rfl i - t) with hu
  set l : Matrix Unit (Fin I.card) Lambda :=
    Matrix.of fun _ j => hh (r * k + s - J.orderEmbOfFin hJI j) with hl
  set dd : Matrix Unit Unit Lambda := Matrix.of fun _ _ => hh (r * k + s - t) with hdd
  have hMat : rowMat d s t k = fromBlocks Nn u l dd := rfl
  have hNdet : Nn.det = jtDet hh I J := by rw [jtDet_eq hh (k := I.card) rfl hJI]; rfl
  have hNB : Nn.det = jtDet hh Bp Cp ^ (k + 1) * jtDet hh Bm Cm ^ k := by
    rw [hNdet]
    exact det_native hh (fun m hm => hh_of_neg hm) d.hv d.hv0 d.hp d.hm d.hp' d.hm' d.hcp d.hcm k
  have hneg' : ∀ m : ℤ, m < 0 → hΛ m = 0 := fun m hm => hΛ_of_neg hm
  have hNK : Nn.map (algebraMap Lambda K) = natN hΛ r Bp Bm Cp Cm k rfl hJI := by
    ext i j; rfl
  have huK : u.map (algebraMap Lambda K) =
      natQ0 hΛ r Bp Bm k rfl (fun _ : Unit => (0 : ℕ)) t := by
    ext i j; simp only [hu, natQ0, hΛ, Matrix.map_apply, Matrix.of_apply, Nat.cast_zero, mul_zero, zero_add]; rfl
  have hlK : l.map (algebraMap Lambda K) =
      natP hΛ r Cp Cm k hJI (fun _ : Unit => k) s := by
    ext i j; rfl
  have hdetne : (natN hΛ r Bp Bm Cp Cm k rfl hJI).det ≠ 0 :=
    nat_det_ne d hΛ hneg' k rfl hJI hB hC'
  have hunit : IsUnit ((Nn.map (algebraMap Lambda K)).det) := by
    rw [hNK]; exact isUnit_iff_ne_zero.2 hdetne
  have h1 := bordered_wronskian (K := K) (dh n) Nn u l dd hunit p q
    (by rw [← hMat]; exact hMD)
  rw [← hMat, rowk_det d hs0 hs hsp ht0 ht htp k] at h1
  have hD0 : dh n Nn.det = 0 := by
    rw [hNdet]; exact dh_native_zero d n hrk hvn k
  rw [hD0, map_zero, mul_zero, sub_zero] at h1
  have hV : ∃ pm : Fin Bp.card ⊕ Unit, markRowLab (Bp := Bp) s pm = v ∧
      borderV (Nn.map (algebraMap Lambda K)) (l.map (algebraMap Lambda K)) () p =
        markLW d.hcp (s := s) pm := by
    rcases p with pp | ⟨⟩
    · have hvB : v ∈ Bp := by
        by_contra hvB
        have hsv := hvs.resolve_left hvB
        apply hn1
        have h2 : I.orderEmbOfFin rfl pp = r * k + s := by
          have : lr (Sum.inl pp) = n := hp
          simp only [hlr, Sum.elim_inl] at this; omega
        exact h2 ▸ I.orderEmbOfFin_mem rfl pp
      obtain ⟨q', qq, hpos, hq', hemb⟩ := native_flag_right d k rfl hvB
      have hpp : pp = qq := by
        apply (I.orderEmbOfFin rfl).injective
        have : lr (Sum.inl pp) = n := hp
        simp only [hlr, Sum.elim_inl] at this
        rw [hemb]; omega
      subst hpp
      refine ⟨Sum.inl q', by simp [markRowLab, hq'], ?_⟩
      rw [markLW_native]
      have := nat_P_inv_col d hΛ hneg' k rfl hJI hB hC' (fun _ : Unit => k) (fun _ => le_rfl) s hs
        q' pp hpos ()
      rw [if_pos rfl] at this
      rw [hNK, hlK]
      simp [borderV, this]
      exact neg_neg _
    · have hsv : s = v := by
        have : lr (Sum.inr ()) = n := hp
        simp only [hlr, Sum.elim_inr] at this; omega
      refine ⟨Sum.inr (), by simp [markRowLab, hsv], ?_⟩
      rw [markLW_selected]
      simp [borderV]
  have hU : ∃ qm : Fin Bp.card ⊕ Unit, markColLab d.hcp t qm = 0 ∧
      borderU (Nn.map (algebraMap Lambda K)) (u.map (algebraMap Lambda K)) q () =
        markRW d.hcp (t := t) qm := by
    rcases q with qq | ⟨⟩
    · have h0C : (0 : ℤ) ∈ Cp := by
        by_contra h0C
        have ht' := h0t.resolve_left h0C
        apply hn2
        have h2 : J.orderEmbOfFin hJI qq = t := by
          have : lc (Sum.inl qq) = 0 := hq
          simp only [hlc, Sum.elim_inl] at this; omega
        exact h2 ▸ J.orderEmbOfFin_mem hJI qq
      obtain ⟨i0, pp, hpp, hCemb, hflag⟩ := native_flag_left d k rfl hJI h0C
      have hqq : qq = pp := by
        apply (J.orderEmbOfFin hJI).injective
        have : lc (Sum.inl qq) = 0 := hq
        simp only [hlc, Sum.elim_inl] at this
        rw [this]; exact hflag.symm
      subst hqq
      refine ⟨Sum.inl i0, by simp [markColLab, hCemb], ?_⟩
      rw [markRW_native]
      have := nat_inv_Q0_row d hΛ hneg' k rfl hJI hB hC' (fun _ : Unit => (0 : ℕ)) t ht0 i0 qq
        hpp ()
      rw [if_pos rfl] at this
      rw [hNK, huK]
      simp [borderU, this]
      exact (neg_neg (onePortU hΛ d.hcp t i0))
    · have ht' : t = 0 := by
        have : lc (Sum.inr ()) = 0 := hq
        simp only [hlc, Sum.elim_inr] at this; omega
      refine ⟨Sum.inr (), by simp [markColLab, ht'], ?_⟩
      rw [markRW_selected]
      simp [borderU]
  obtain ⟨pm, hpm1, hpm2⟩ := hV
  obtain ⟨qm, hqm1, hqm2⟩ := hU
  refine ⟨pm, qm, hpm1, hqm1, ?_⟩
  rw [hpm2, hqm2] at h1
  set f := algebraMap Lambda K with hf
  have hsq : ((-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card)) * (-1) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) = 1 := by
    rw [← mul_pow]; simp
  have hder : dh n ((-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) * insG hh r Bp Bm Cp Cm s t k) =
      (-1) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) + (Cp.filter (· < t)).card) *
        dh n (insG hh r Bp Bm Cp Cm s t k) := by
    rw [(dh n).leibniz, dh_markSign n, smul_eq_mul, smul_eq_mul]; ring
  rw [hder, hNB] at h1
  have hsg : ((-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card)) = (-1) ^ (k * (Bp.card + Bm.card)) * markSign Bp Cp s t := by
    unfold markSign; rw [← pow_add]; congr 1; ring
  have hBk : f (jtDet hh Bp Cp ^ (k + 1) * jtDet hh Bm Cm ^ k) ≠ 0 := by
    have e : f Nn.det = (Nn.map f).det := RingHom.map_det f Nn
    rw [← hNB, e, hNK]; exact hdetne
  set sg : Lambda := (-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) with hsgdef
  set V := markLW d.hcp (s := s) pm
  set U := markRW d.hcp (t := t) qm
  set G := dh n (insG hh r Bp Bm Cp Cm s t k)
  set Bk := f (jtDet hh Bp Cp ^ (k + 1) * jtDet hh Bm Cm ^ k) with hBkdef
  rw [map_mul] at h1
  have ha : f sg * f sg = 1 := by rw [← map_mul, hsq, map_one]
  have h2 : f sg * f G = Bk * V * U := mul_left_cancel₀ hBk (by linear_combination h1)
  have h3 : f G = f sg * (Bk * V * U) := by
    linear_combination (f sg) * h2 - (f G) * ha
  rw [h3, hsg, hBkdef]
  simp only [map_mul, map_pow]
  ring

/-- **The row-`k` coefficient** (`rt:principal-star`, "Moving pivots"):
`∂_{h_{rk+v}} G_k = (-1)^{k n₀} B^{k-1} C^k (B ∂_{h_v} A - A ∂_{h_v} B)` in `Λ`, for `k ≥ 1`. -/
theorem rowk_coeff (k : ℕ) (hk : 1 ≤ k) (n w : ℕ+) (hn : (n : ℤ) = r * k + v)
    (hw : (w : ℤ) = v) (hvs : v ∈ Bp ∨ s = v) (h0t : 0 ∈ Cp ∨ t = 0)
    (hB : jtDet hΛ Bp Cp ≠ 0) (hC' : jtDet hΛ Bm Cm ≠ 0) :
    dh n (insG hh r Bp Bm Cp Cm s t k) =
      (-1) ^ (k * (Bp.card + Bm.card)) * jtDet hh Bp Cp ^ (k - 1) * jtDet hh Bm Cm ^ k *
        (jtDet hh Bp Cp * dh w (jtDet hh (insert s Bp) (insert t Cp)) -
          jtDet hh (insert s Bp) (insert t Cp) * dh w (jtDet hh Bp Cp)) := by
  obtain ⟨pm, qm, hp, hq, h⟩ := rowk_dh_G d hs0 hs hsp ht0 ht htp k hk n hn hvs h0t hB hC'
  have hrow : ∀ a, markRowLab (Bp := Bp) s a ≤ (w : ℤ) := by
    rintro (a | a)
    · have := (d.hp _ (Bp.orderEmbOfFin_mem rfl a)).2
      simp only [markRowLab, Sum.elim_inl]; omega
    · simp only [markRowLab, Sum.elim_inr]; omega
  have hcol : ∀ b, 0 ≤ markColLab d.hcp t b := by
    rintro (b | b)
    · have := (d.hp' _ (Cp.orderEmbOfFin_mem d.hcp.symm b)).1
      simp only [markColLab, Sum.elim_inl]; omega
    · simp only [markColLab, Sum.elim_inr]; omega
  have hW := mark_wronskian d.hcp w hsp htp hrow hcol pm qm (hp.trans hw.symm) hq hB
  apply IsFractionRing.injective Lambda (FractionRing Lambda)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp only [map_mul, map_pow, map_sub] at h hW ⊢
  rw [h, hW]
  ring

end deriv

end SkewRibbonRecognition
