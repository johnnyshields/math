/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricDriver
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The four actual reads at an ordinary asymmetric driver

The mate reads are obtained from the square cuts without choosing either
head. Only the two source reads are compared with the compiler's live and
zero alternatives. The two source rank receipts are taken from the same
full connected mark and its actual reflection.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

private def bounded_mark_list {r w : ℕ} (f : Fin (r + 1) → ℤ) (hf : StrictAnti f)
    (h₀ : ∀ i, 0 ≤ f i) (hW : ∀ i, f i ≤ w) : Fin (r + 1) ↪ Fin (w + 1) where
  toFun i := ⟨(f i).toNat, by have := h₀ i; have := hW i; omega⟩
  inj' := by
    intro i j h
    apply hf.injective
    have he := congrArg Fin.val h
    change (f i).toNat = (f j).toNat at he
    have := h₀ i
    have := h₀ j
    omega

private theorem mark_weak_flags {r : ℕ} (P : Profile r) (i : Fin (r + 1)) :
    P.zeta i ≤ P.xi i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [P.zeta_last]
    exact (P.xi_pos _).le
  · exact (P.zeta_le_xi_succ j).trans
      (P.xi_strictAnti (show j.castSucc < j.succ by exact Fin.lt_def.mpr (by simp))).le

private theorem range_reversed_labels {r w : ℕ} (f : Fin (r + 1) ↪ Fin (w + 1)) :
    Set.range f = Set.range (fun i : Fin (r + 1) => f i.rev) := by
  ext x
  exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, hi⟩⟩

private theorem mark_range_word {W : Diagram} (hW : IsConnectedSkew W) {w : ℕ}
    (hs : span W = w) (r c : Fin ((cellProfile W).1 + 1) ↪ Fin (w + 1))
    (hr : ∀ i, ((r i).val : ℤ) = (cellProfile W).2.xi i)
    (hc : ∀ i, ((c i).val : ℤ) = (cellProfile W).2.zeta i) (x : Fin (w + 1)) :
    (x ∈ Set.range r ↔ Xw W x.val = 1) ∧ (x ∈ Set.range c ↔ Yw W x.val = 1) := by
  have hx : (x.val : ℤ) ≤ span W := by rw [hs]; have := x.isLt; omega
  have hn := native_beta_words hW (by positivity : (0 : ℤ) ≤ x.val) hx
  refine ⟨Iff.trans ?_ hn.1, Iff.trans ?_ hn.2⟩
  · constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hr i).symm⟩
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Fin.ext (by exact_mod_cast (hr i).trans hi)⟩
  · constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hc i).symm⟩
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Fin.ext (by exact_mod_cast (hc i).trans hi)⟩

private theorem actual_word_at_window {n a w : ℕ} (S : NoTailRead n)
    (hS : IsConnectedSkew S.diagram) (h : a + (w + 1) ≤ n + 1)
    (x : Fin (w + 1)) (hx : 0 < a + x.val) :
    (strideWindow h x ∈ Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
      Xw S.diagram ((a + x.val : ℕ) : ℤ) = 1) ∧
    (strideWindow h x ∈ Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
      Yw S.diagram ((a + x.val : ℕ) : ℤ) = 1) := by
  have hs : (span S.diagram : ℤ) = ((n + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hS).trans S.top
  have hN : (a + x.val : ℕ) < n + 1 := (strideWindow h x).isLt
  have hxN : ((a + x.val : ℕ) : ℤ) ≤ span S.diagram := by rw [hs]; exact_mod_cast hN.le
  have hw := native_beta_words hS (by positivity : (0 : ℤ) ≤ (a + x.val : ℕ)) hxN
  have hh := driver_proper_flags S (strideWindow h x) hx
  exact ⟨hh.1.trans hw.1, hh.2.trans hw.2⟩

private theorem native_flag_patch {w : ℕ} (x s : Fin (w + 1)) (a b z : ℤ)
    (h : a = (if x = s then z else b)) (hs : x = s → b = 1) :
    (a = 1) ↔ (if (decide (z = 1)) then b = 1 else b = 1 ∧ x ≠ s) := by
  by_cases hz : z = 1 <;> by_cases hx : x = s <;> simp_all

private theorem native_flag_delete {w : ℕ} (x s : Fin (w + 1)) (a b : ℤ)
    (h : a = b - (if x = s then 1 else 0)) (hs : x = s → b = 1) :
    (a = 1) ↔ b = 1 ∧ x ≠ s := by
  by_cases hx : x = s <;> simp_all

/-- The compiled source supplies its connected mark, exact own cap flags,
phase seats, and selected full or doubly deleted head. The actual window
and its cap are already constructed by the square cuts. -/
theorem ordinary_native_hh_of_compiled_read {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    {s t : ℤ} (hph : ω.IsPhases s t) {n w p j m k : ℕ}
    (hw : ω.width = w) (hpN : ω.period.toNat = p)
    (hj : 0 < j) (hjM : j < span D)
    (S : NoTailRead n) (hS : S.diagram = ω.compose D)
    (h0 : 0 + (w + 1) ≤ n + 1) (h1 : j * p + (w + 1) ≤ n + 1)
    (L : BiasLocalRead w m k)
    (hCap : ∀ x : Fin (w + 1),
      (strideWindow h0 x ∈ Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
        x ∈ Set.range L.cap.rows) ∧
      (strideWindow h0 x ∈ Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
        x ∈ Set.range L.cap.cols))
    (hHead : ∀ x : Fin (w + 1),
      (strideWindow h1 x ∈ Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
        x ∈ Set.range L.head.rows) ∧
      (strideWindow h1 x ∈ Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
        x ∈ Set.range L.head.cols)) :
    Nonempty (OrdinaryNativeHH L (cellProfile ω.W).1 (ordinarySourceLiveBit D j)) := by
  subst w p
  let w := ω.width
  let P := (cellProfile ω.W).2
  have hW : IsConnectedSkew ω.W := by
    rcases hω.1.1.2 with h | h
    · exact (hω.2.ne_empty h.1).elim
    · exact h.2.1
  have hTop : P.xi 0 = (w : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hW).symm
  have hXi (i) : P.xi i ≤ w :=
    (P.xi_strictAnti.antitone (Fin.zero_le i)).trans_eq hTop
  let r := bounded_mark_list P.xi P.xi_strictAnti (fun i => (P.xi_pos i).le) hXi
  let c := bounded_mark_list P.zeta P.zeta_strictAnti P.zeta_nonneg
    (fun i => (mark_weak_flags P i).trans (hXi i))
  have hr (i) : ((r i).val : ℤ) = P.xi i := Int.toNat_of_nonneg (P.xi_pos i).le
  have hc (i) : ((c i).val : ℤ) = P.zeta i := Int.toNat_of_nonneg (P.zeta_nonneg i)
  let B : BiasBoard w ((cellProfile ω.W).1 + 1) :=
    { rows := fun i => r i.rev
      cols := fun i => c i.rev
      rows_strict := fun i k hi => by
        have hlt := P.xi_strictAnti (Fin.rev_lt_rev.mpr hi)
        apply Fin.lt_def.mpr
        change (r i.rev).val < (r k.rev).val
        have := hr i.rev
        have := hr k.rev
        omega
      cols_strict := fun i k hi => by
        have hlt := P.zeta_strictAnti (Fin.rev_lt_rev.mpr hi)
        apply Fin.lt_def.mpr
        change (c i.rev).val < (c k.rev).val
        have := hc i.rev
        have := hc k.rev
        omega
      feasible := fun i => Fin.le_def.mpr (by
        have h := mark_weak_flags P i.rev
        have := hr i.rev
        have := hc i.rev
        omega) }
  have hBR : Set.range r = Set.range B.rows := range_reversed_labels r
  have hBC : Set.range c = Set.range B.cols := range_reversed_labels c
  have hMark (x : Fin (w + 1)) : (x ∈ Set.range B.rows ↔ Xw ω.W x.val = 1) ∧
      (x ∈ Set.range B.cols ↔ Yw ω.W x.val = 1) := by
    rw [← hBR, ← hBC]
    exact mark_range_word hW rfl r c hr hc x
  have hs0 : 0 ≤ s := by have := hph.1; omega
  have ht0 : 0 ≤ t := hph.2.2.1
  have hsW : s ≤ (w : ℤ) := hph.2.1
  have htW : t ≤ (w : ℤ) := hph.2.2.2.1.le
  let u : Fin (w + 1) := ⟨s.toNat, by omega⟩
  let v : Fin (w + 1) := ⟨t.toNat, by omega⟩
  have hu : (u.val : ℤ) = s := Int.toNat_of_nonneg hs0
  have hv : (v.val : ℤ) = t := Int.toNat_of_nonneg ht0
  have hUS (x : Fin (w + 1)) : (x.val : ℤ) = s ↔ x = u := by
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h.trans hu.symm)
    · rintro rfl
      exact hu
  have hVT (x : Fin (w + 1)) : (x.val : ℤ) = t ↔ x = v := by
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h.trans hv.symm)
    · rintro rfl
      exact hv
  have hContacts := ordinary_source_hh_live_contacts hω hD ha hp hph
  have hU : Xw ω.W u.val = 1 := by rw [hu]; exact hContacts.1
  have hV : Yw ω.W v.val = 1 := by rw [hv]; exact hContacts.2
  have hConn : IsConnectedSkew S.diagram := hS.symm ▸ hω.1.isConnectedSkew_compose hD
  have hCapWords (x : Fin (w + 1)) :
      (x ∈ Set.range L.cap.rows ↔ Xw S.diagram x.val = 1) ∧
      (x ∈ Set.range L.cap.cols ↔ x ≠ 0 ∧ Yw S.diagram x.val = 1) := by
    by_cases hx : x = 0
    · subst x
      have hz : (0 : Fin (w + 1)) ∉ Set.range L.cap.rows := by
        intro he
        obtain ⟨i, hi⟩ := (hCap 0).1.mpr he
        exact whole_proper_rows_ne_zero _ S.top i (hi.trans (Fin.ext rfl))
      have hz' : (0 : Fin (w + 1)) ∉ Set.range L.cap.cols := by
        rintro ⟨i, hi⟩
        exact L.cap_no_zero i hi
      simp [hz, hz', Xw_zero]
    · have hpos : 0 < 0 + x.val := by
        have he : x.val ≠ 0 := fun h => hx (Fin.ext h)
        omega
      have h := actual_word_at_window S hConn h0 x hpos
      constructor
      · simpa only [zero_add] using ((hCap x).1.symm.trans h.1)
      · have he : x ∈ Set.range L.cap.cols ↔ Yw S.diagram x.val = 1 := by
          simpa only [zero_add] using ((hCap x).2.symm.trans h.2)
        exact he.trans ⟨fun h => ⟨hx, h⟩, And.right⟩
  have hp0 : 0 < ω.period.toNat := by have := hω.1.period_toNat_cast; omega
  have hjp : 0 < j * ω.period.toNat := Nat.mul_pos hj hp0
  have hHeadWords (x : Fin (w + 1)) :
      (x ∈ Set.range L.head.rows ↔ Xw S.diagram ((j : ℤ) * ω.period + x.val) = 1) ∧
      (x ∈ Set.range L.head.cols ↔ Yw S.diagram ((j : ℤ) * ω.period + x.val) = 1) := by
    have h := actual_word_at_window S hConn h1 x (by omega)
    have hpos : ((j * ω.period.toNat + x.val : ℕ) : ℤ) = (j : ℤ) * ω.period + x.val := by
      rw [Nat.cast_add, Nat.cast_mul, hω.1.period_toNat_cast]
    rw [hpos] at h
    exact ⟨(hHead x).1.symm.trans h.1, (hHead x).2.symm.trans h.2⟩
  have hjZ : (0 : ℤ) < j := by exact_mod_cast hj
  have hjMZ : (j : ℤ) < span D := by exact_mod_cast hjM
  have hBits : Yw D j = Xw D j := by
    rw [Xw_of_mem (by omega) hjMZ, Yw_of_mem (by omega) hjMZ]
    exact SkewRibbonPeriod.words_eq_of_ribbon hD hI (by omega) hjMZ
  refine ⟨⟨B, P, r, c, hBR, hBC, hr, hc, hTop, u, v, (hMark u).1.mpr hU,
    (hMark v).2.mpr hV, ?_, ?_, ?_, ?_⟩⟩
  · ext x
    have hx : (x.val : ℤ) ≤ ω.widthZ := by change _ ≤ (w : ℤ); have := x.isLt; omega
    have h := (ordinary_first_mark_closed_words hω ha hp hph hD (by positivity) hx).1
    simp only [hUS x] at h
    rw [Set.mem_sdiff, Set.mem_singleton_iff, (hMark x).1, (hCapWords x).1, hS]
    exact native_flag_delete x u _ _ h (fun e => e.symm ▸ hU)
  · ext x
    have hx : (x.val : ℤ) ≤ ω.widthZ := by change _ ≤ (w : ℤ); have := x.isLt; omega
    have h := (ordinary_first_mark_closed_words hω ha hp hph hD (by positivity) hx).2
    rw [Set.mem_sdiff, Set.mem_singleton_iff, (hMark x).2, (hCapWords x).2, hS, h, and_comm]
  · ext x
    have hx : (x.val : ℤ) ≤ ω.widthZ := by change _ ≤ (w : ℤ); have := x.isLt; omega
    have h := (terminal_ordinary_native_band_words hω ha hph hp hD hjZ.le hjMZ.le
      (by positivity) hx).1
    simp only [hUS x] at h
    rw [(hHeadWords x).1, hS]
    have hh := native_flag_patch x u _ _ (Xw D j) h (fun e => e.symm ▸ hU)
    by_cases hb : Xw D j = 1
    · simpa only [ordinarySourceLiveBit, hb, decide_true, ite_true, (hMark x).1] using hh
    · simpa only [ordinarySourceLiveBit, hb, decide_false, Bool.false_eq_true, ite_false,
        Set.mem_sdiff, Set.mem_singleton_iff, (hMark x).1] using hh
  · ext x
    have hx : (x.val : ℤ) ≤ ω.widthZ := by change _ ≤ (w : ℤ); have := x.isLt; omega
    have h := (terminal_ordinary_native_band_words hω ha hph hp hD hjZ.le hjMZ.le
      (by positivity) hx).2
    simp only [hVT x, hBits] at h
    rw [(hHeadWords x).2, hS]
    have hh := native_flag_patch x v _ _ (Xw D j) h (fun e => e.symm ▸ hV)
    by_cases hb : Xw D j = 1
    · simpa only [ordinarySourceLiveBit, hb, decide_true, ite_true, (hMark x).2] using hh
    · simpa only [ordinarySourceLiveBit, hb, decide_false, Bool.false_eq_true, ite_false,
        Set.mem_sdiff, Set.mem_singleton_iff, (hMark x).2] using hh

/-- The rotated native mark is a translate of the reflected original mark,
so the connected profile rank is the same in the two compiler receipts. -/
private theorem native_mark_rank_turn {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    (cellProfile ω.rotate.W).1 = (cellProfile ω.W).1 := by
  have hW : IsConnectedSkew ω.W := by
    rcases hω.1.1.2 with h | h
    · exact (hω.2.ne_empty h.1).elim
    · exact h.2.1
  change (cellProfile (rotate (translate ω.v ω.W))).1 = _
  rw [rotate_translate_eq, cellProfile_translate (isConnectedSkew_rotate hW), cellProfile_rotate hW]

/-- The two actual source ranks and both arbitrary actual mate reads come
from the original compiler and transported cuts. An asymmetric source pair
therefore gives a nonzero contrast of the actual moving driver scalars. -/
theorem ordinary_original_asymmetric_driver_contrast {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (ω.compose D) = cellSchur H)
    {s t : ℤ} (hph : ω.IsPhases s t) {n j : ℕ}
    (hSize : n + 1 = span D * ω.period.toNat + ω.width)
    (hj : 0 < j) (hjM : j < span D)
    (hAs : ordinarySourceLiveBit D j ≠ ordinarySourceLiveBit (rotate D) j)
    (hH0 : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH1 : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    noTailConnection ⟨H, hH0⟩ (j * ω.period.toNat) ω.width 0 ≠
      noTailConnection ⟨rotate H, hH1⟩ (j * ω.period.toNat) ω.width 0 := by
  let F := ω.compose D
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hD
  have hpw : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    change (ω.width : ℤ) < ω.period at h
    have hz := hω.1.period_toNat_cast
    omega
  have hw : 0 < ω.width := by have h : (1 : ℤ) ≤ (ω.width : ℤ) := hω.width_pos; omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hEq hspan hpw cF cFr
  have hTopF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hF, hspan, hSize]
  have hTopFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hF), span_rotate, hspan, hSize]
  let Fm : NoTailRead n := ⟨F, hTopF⟩
  let Fp : NoTailRead n := ⟨rotate F, hTopFr⟩
  let Hm : NoTailRead n := ⟨H, hH0⟩
  let Hp : NoTailRead n := ⟨rotate H, hH1⟩
  have hPair : Hm.Q + Hp.Q = Fm.Q + Fp.Q := no_tail_q_pair hF hH hEq hTopF hTopFr hH0 hH1
  have hBound (i : ℕ) (hi : i < span D) : i * ω.period.toNat + (ω.width + 1) ≤ n + 1 := by
    have he := Nat.mul_le_mul_right ω.period.toNat (show i + 1 ≤ span D by omega)
    rw [Nat.add_mul, one_mul] at he
    omega
  have h0 : 0 + (ω.width + 1) ≤ n + 1 := by simpa only [zero_mul] using hBound 0 (by omega)
  let hj' := hBound j hjM
  obtain ⟨mM, _, Sm, hCm, hSm, hMF⟩ := ordinary_one_tail_actual_local_read
    Fm hSize hpw cF hj hjM
  obtain ⟨mP, _, Sp, hCp, hSp, hPF⟩ := ordinary_one_tail_actual_local_read
    Fp hSize hpw cFr hj hjM
  obtain ⟨_, _, Lm, _, _, hMH⟩ := ordinary_one_tail_actual_local_read Hm hSize hpw cH hj hjM
  obtain ⟨_, _, Lp, _, _, hPH⟩ := ordinary_one_tail_actual_local_read Hp hSize hpw cHr hj hjM
  obtain ⟨hM⟩ := ordinary_native_hh_of_compiled_read hω ha hp hD hI hph rfl rfl hj hjM
    Fm rfl h0 hj' Sm hCm hSm
  have hpa : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, ha, AttachCase.rotate]
  have hIp := SkewRibbonPeriod.interior_rotate_eq_empty hI
  obtain ⟨hP₀⟩ := ordinary_native_hh_of_compiled_read hω.rotate hpa
    (by simpa only [MarkedInner.period_rotate] using hp) (isConnectedSkew_rotate hD) hIp
    (hω.isPhases_rotate hph) (MarkedInner.width_rotate ω) rfl hj
    (by simpa only [span_rotate] using hjM) Fp (MarkedInner.rotate_compose hD.2.1 ω).symm
    h0 hj' Sp hCp hSp
  have hP : OrdinaryNativeHH Sp (cellProfile ω.W).1 (ordinarySourceLiveBit (rotate D) j) :=
    native_mark_rank_turn hω ▸ hP₀
  have hmM : mM + 1 = (cellProfile ω.W).1 + 1 :=
    ordinary_flag_count_after_delete Sm.cap hM.mark hM.s hM.s_present hM.cap_rows
  have hmP : mP + 1 = (cellProfile ω.W).1 + 1 :=
    ordinary_flag_count_after_delete Sp.cap hP.mark hP.s hP.s_present hP.cap_rows
  have hCapRank : mP = mM := Nat.add_right_cancel (hmP.trans hmM.symm)
  subst mP
  have hProj (S : NoTailRead n) : oneTailBand S ω.period.toNat ω.width j =
      S.Q.submatrix (strideWindow hj') (strideWindow hj') := dite_eq_left hj'
  rw [hProj] at hMF hPF hMH hPH
  exact ordinary_asymmetric_grid_driver_contrast (w := ω.width) hw Hm Hp Fm Fp hj'
    Sm Sp Lm Lp hM hP hAs hPair hMH hPH hMF hPF

end SkewRestorationBash
