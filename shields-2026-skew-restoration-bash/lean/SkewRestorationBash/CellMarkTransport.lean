/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.Coding.Reversal
import SkewGluing.Decoder.Heights
import SkewGluing.Decoder.Ports
import SkewGluing.Decoder.Util
import SkewRestorationBash.CellMarkRefinement

/-!
# The actual lower-outer endpoint steps in the two-period band

The singleton diagonals of the supplied upper mark are read in the complete
lower compiler. On a lower private residue a singleton forces the sampled
outer height to be one. On a lower marked residue it forces the two adjacent
outer diagonal endpoints to meet. This proves the square steps and the
zero-bit part of `a26admit:outer-heads` without an assumed mate cut.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem height_on_content {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ}
    (hj : minContent A ≤ j ∧ j ≤ maxContent A) : 1 ≤ height A j := by
  have hm := (isConnectedSkew_iff_diagonal.mp hA).mem_contents_iff.mpr hj
  have he := diagLo_le_diagHi hm
  change 1 ≤ diagHi A j - diagLo A j + 1
  omega

private theorem hwd_translate_inside {A : Diagram} (hA : IsConnectedSkew A) (t : ℤ × ℤ)
    {k : ℤ} (hk : 0 ≤ k) (hkA : k < (span A : ℤ)) : hwd (translate t A) k = hwd A k := by
  have hspan := span_eq_of_isConnectedSkew hA
  have hm : minContent A + k ∈ contents A :=
    (isConnectedSkew_iff_diagonal.mp hA).mem_contents_iff.mpr ⟨by omega, by omega⟩
  rw [hwd_eq_height (isConnectedSkew_translate t hA) hk (by rwa [span_translate]),
    hwd_eq_height hA hk hkA, minContent_translate hA.2.1,
    show minContent A + content t + k = (minContent A + k) + content t by ring]
  unfold height
  rw [diagHi_translate t _ hm, diagLo_translate t _ hm]
  ring

private theorem class_height_at {η : MarkedInner} (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {j a : ℤ}
    (hj : 0 ≤ j) (hjA : j < (span A : ℤ)) (ha : 0 ≤ a) (haq : a < η.period) :
    hwd (η.compose A) (j * η.period + a) =
      height (η.compose A) (minContent η.E + ((minContent A + j) * η.period + a)) := by
  have hq := hη.period_pos
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have hle := mul_le_mul_of_nonneg_right (show j + 1 ≤ (span A : ℤ) by omega) hq.le
  rw [hwd_eq_height (hη.isConnectedSkew_compose hA)
    (by have := mul_nonneg hj hq.le; omega) (by rw [MarkedInner.span_compose_Z hη hA]; nlinarith),
    hη.minContent_compose hA]
  congr 1
  ring

private theorem private_class_height {η : MarkedInner} (hη : η.IsLegal)
    (hc : η.case ≠ .c) {A : Diagram} (hA : IsConnectedSkew A) {J a : ℤ}
    (hJ : minContent A ≤ J ∧ J ≤ maxContent A) (ha : 0 ≤ a) (haq : a < η.period)
    (hau : η.widthZ ≤ a) :
    height (η.compose A) (minContent η.E + (J * η.period + a)) =
      height η.E (minContent η.E + a) + height A J - 1 := by
  have hv : ValidClass (minContent A) (maxContent A) η.widthZ J a := Or.inl hJ
  by_cases he : η.W = ∅
  · have hEmpty : η.IsLegalEmpty := ⟨hη, he⟩
    have hcl := hEmpty.classRows hA
    unfold height
    rw [hcl.diagHi_eq ha haq hv, hcl.diagLo_eq ha haq hv]
    change η.oRowHi A J + η.hi a - (η.oRowLo A J + η.lo a) + 1 =
      η.hi a - η.lo a + 1 + (diagHi A J - diagLo A J + 1) - 1
    simp only [oRowHi, oRowLo, hEmpty.case_a]
    ring
  · have hNonempty : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.mpr he⟩
    obtain ⟨s, t, hp⟩ := hNonempty.exists_phases
    by_cases hmix : η.case.IsMixed
    · have hd : η.case = .d := hmix.resolve_left hc
      have hProfile := hNonempty.mixed_profile hA hd hp
        (hNonempty.phases_lt (Or.inr hd) hp) ha haq hv
      simpa only [profM, ite_eq_left hJ, height] using hProfile.2.1 hau
    · have hcl := ord_classRows hNonempty hA hmix
      unfold height
      rw [hcl.diagHi_eq ha haq hv, hcl.diagLo_eq ha haq hv,
        ordHi_formula hNonempty hA hmix hp ha hv, ordLo_formula hNonempty hA hmix hp ha hv]
      change J * η.rowShift + η.hi a + η.ordGHi A s t J a -
          (J * η.rowShift + η.lo a + η.ordGLo A s t J a) + 1 =
        η.hi a - η.lo a + 1 + (diagHi A J - diagLo A J + 1) - 1
      by_cases ht : η.ordT = 0 <;>
        simp only [ordGHi, ordGLo, hJ.2, ite_true, ht, ite_false, not_lt.mpr hau,
          false_and, and_false] <;> ring

private theorem private_hwd {η : MarkedInner} (hη : η.IsLegal)
    (hc : η.case ≠ .c) {A : Diagram} (hA : IsConnectedSkew A) {j a : ℤ}
    (hj : 0 ≤ j) (hjA : j < (span A : ℤ)) (ha : 0 ≤ a) (haq : a < η.period)
    (hau : η.widthZ ≤ a) :
    hwd (η.compose A) (j * η.period + a) = hwd η.E a + hwd A j - 1 := by
  have hspan := span_eq_of_isConnectedSkew hA
  have hs : (span η.E : ℤ) = η.period + η.widthZ := hη.1.span_eq
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have haE : a < (span η.E : ℤ) := by rw [hs]; omega
  have hJ : minContent A ≤ minContent A + j ∧ minContent A + j ≤ maxContent A :=
    ⟨by omega, by omega⟩
  rw [class_height_at hη hA hj hjA ha haq,
    private_class_height hη hc hA hJ ha haq hau,
    hwd_eq_height hη.1.1 ha haE, hwd_eq_height hA hj hjA]

private theorem marked_class_singleton_join {η : MarkedInner} (hη : η.IsLegalNonempty)
    (hc : η.case ≠ .c) {A : Diagram} (hA : IsConnectedSkew A) {J a : ℤ}
    (hJ₀ : minContent A + 1 ≤ J) (hJ₁ : J ≤ maxContent A)
    (ha : 0 ≤ a) (hau : a < η.widthZ)
    (hcell : height (η.compose A) (minContent η.E + (J * η.period + a)) = 1) :
    diagHi A (J - 1) = diagLo A J := by
  have hJ : minContent A ≤ J ∧ J ≤ maxContent A := ⟨by omega, hJ₁⟩
  have hpJ : minContent A ≤ J - 1 ∧ J - 1 ≤ maxContent A := ⟨by omega, by omega⟩
  have hv : ValidClass (minContent A) (maxContent A) η.widthZ J a := Or.inl hJ
  have haq := hau.trans hη.width_lt_period
  have hcur := height_on_content hA hJ
  have hprev := height_on_content hA hpJ
  change 1 ≤ diagHi A J - diagLo A J + 1 at hcur
  change 1 ≤ diagHi A (J - 1) - diagLo A (J - 1) + 1 at hprev
  obtain ⟨s, t, hph⟩ := hη.exists_phases
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ := hη.W_row ha (by omega : a ≤ η.widthZ - 1)
  by_cases hm : η.case.IsMixed
  · have hd : η.case = .d := hm.resolve_left hc
    have hW : 1 ≤ height η.W (minContent η.E + a) := by
      rw [height, hη.diagHi_W ha (by omega), hη.diagLo_W ha (by omega)]
      have hl : max (η.lo a) (η.lo (a + η.period) - η.rowShift) ≤ r := max_le h₁ (by omega)
      have hh : r ≤ min (η.hi a) (η.hi (a + η.period) - η.rowShift) := le_min h₂ (by omega)
      omega
    obtain ⟨_, _, hLt, hMid, hRt⟩ := hη.mixed_profile hA hd hph
      (hη.phases_lt (Or.inr hd) hph) ha haq hv
    by_cases hat : a < t
    · rw [hLt hat, profM, ite_eq_left hpJ] at hcell
      omega
    · by_cases has : a < s
      · rw [hMid (by omega) has, profS, ite_eq_left ⟨hJ₀, hJ₁⟩] at hcell
        have hbits := (D_bits hA hJ₀ hJ₁).2
        omega
      · rw [hRt (by omega) hau, profM, ite_eq_left hJ] at hcell
        omega
  · have hstep := D_bits hA hJ₀ hJ₁
    have hcl := ord_classRows hη hA hm
    rw [height, hcl.diagHi_eq ha haq hv, hcl.diagLo_eq ha haq hv,
      ordHi_formula hη hA hm hph ha hv, ordLo_formula hη hA hm hph ha hv] at hcell
    have hJ' : minContent A < J := by omega
    have ho := ord_offsets hη hm hph ha (by omega : a ≤ η.widthZ - 1)
    have hstrong (hs : s ≤ a) : η.lo a + 1 ≤ η.hi a := by
      rcases ordT_cases hm with ht | ht
      · have hh := (ho.1 ht).2.2.1 hs
        unfold dHi at hh
        omega
      · have hh := (ho.2 ht).2.2.1 hs
        unfold dLo at hh
        omega
    have hwidth : a < s ∨ η.lo a + 1 ≤ η.hi a := by
      by_cases hs : a < s
      · exact Or.inl hs
      · exact Or.inr (hstrong (le_of_not_gt hs))
    by_cases hat : a < t <;> by_cases has : a < s <;> by_cases hT : η.ordT = 0 <;>
      simp only [ordGHi, ordGLo, hJ₁, hJ', hau, hat, has, hT, ite_true, ite_false,
        and_self, and_false] at hcell <;> omega

private theorem step_bits_eq_of_height_one {A : Diagram} (hA : IsConnectedSkew A)
    (hM : (2 : ℤ) ≤ span A) (h₁ : hwd A 1 = 1)
    (h₂ : hwd A ((span A : ℤ) - 2) = 1) :
    Xw A 1 = Yw A 1 ∧ Xw A ((span A : ℤ) - 1) = Yw A ((span A : ℤ) - 1) := by
  have hfirst := hwd_succ A (k := 0) le_rfl
  rw [zero_add, hwd_zero, h₁] at hfirst
  have hlast := hwd_succ A (k := (span A : ℤ) - 1) (by omega)
  rw [show (span A : ℤ) - 1 + 1 = span A by ring, hwd_span hA,
    Xw_span (span_pos hA), Yw_span (span_pos hA)] at hlast
  have hpenult := hwd_succ A (k := (span A : ℤ) - 2) (by omega)
  rw [show (span A : ℤ) - 2 + 1 = (span A : ℤ) - 1 by ring, h₂] at hpenult
  exact ⟨by omega, by omega⟩

private theorem step_bits_zero_of_join {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ}
    (hj₀ : 1 ≤ j) (hj₁ : j < (span A : ℤ)) (hend : j = 1 ∨ j = (span A : ℤ) - 1)
    (hjoin : diagHi A (minContent A + j - 1) = diagLo A (minContent A + j)) :
    Xw A j = 0 ∧ Yw A j = 0 := by
  have hs := span_eq_of_isConnectedSkew hA
  have hsteps := D_bits hA (J := minContent A + j) (by omega) (by omega)
  have hcur := height_on_content hA (j := minContent A + j) ⟨by omega, by omega⟩
  have hprev := height_on_content hA (j := minContent A + j - 1) ⟨by omega, by omega⟩
  change 1 ≤ diagHi A (minContent A + j) - diagLo A (minContent A + j) + 1 at hcur
  change 1 ≤ diagHi A (minContent A + j - 1) - diagLo A (minContent A + j - 1) + 1 at hprev
  rw [Xw_of_mem hj₀ hj₁, Yw_of_mem hj₀ hj₁]
  unfold wordA wordB bitA bitB
  rcases hend with h | h
  · have hloc : minContent A + j - 1 = minContent A := by omega
    have he := D_ends hA |>.1
    rw [hloc] at hsteps hjoin hprev ⊢
    exact ⟨by omega, by omega⟩
  · have hloc : minContent A + j = maxContent A := by omega
    have he := D_ends hA |>.2
    have hp : maxContent A - 1 ∈ contents A :=
      (isConnectedSkew_iff_diagonal.mp hA).mem_contents_iff.mpr ⟨by omega, by omega⟩
    have hp' := diagLo_le_diagHi hp
    have hj' : diagHi A (maxContent A - 1) = diagLo A (maxContent A) := by
      simpa only [hloc] using hjoin
    have hb := (D_bits hA (J := maxContent A) (by omega) le_rfl).1
    change diagHi A (minContent A + j - 1) - diagHi A (minContent A + j) = 0 ∧
      diagLo A (minContent A + j - 1) - diagLo A (minContent A + j) = 0
    rw [hloc]
    exact ⟨by rw [hj', he, sub_self], by omega⟩

private theorem outer_heads_normalized {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hc : η.case ≠ .c) {A : Diagram} (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ span A)
    {v : ℤ × ℤ} (hE : ω.E = translate v (η.compose A))
    (hband₀ : η.period ≤ ω.widthZ) (hband₁ : ω.widthZ ≤ 2 * η.period - 2)
    (hnd : ¬ η.period.toNat ∣ ω.period.toNat) :
    (Xw A 1 = Yw A 1 ∧ Xw A ((span A : ℤ) - 1) = Yw A ((span A : ℤ) - 1)) ∧
    (ω.widthZ - η.period < η.widthZ →
      Xw A 1 = 0 ∧ Yw A 1 = 0 ∧ Xw A ((span A : ℤ) - 1) = 0 ∧
        Yw A ((span A : ℤ) - 1) = 0) := by
  let d := ω.widthZ - η.period
  have hd₀ : 0 ≤ d := by dsimp [d]; omega
  have hd₁ : d ≤ η.period - 2 := by dsimp [d]; omega
  have hq := hη.period_pos
  have hu : 0 ≤ η.widthZ := Int.natCast_nonneg _
  have huq : η.widthZ < η.period := hη.2.2.1.2
  have hp := hω.period_pos
  have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
  have hwp : ω.widthZ < ω.period := hω.2.2.1.2
  have hN : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
  have hNc : (span ω.E : ℤ) = (span (η.compose A) : ℤ) := by rw [hE, span_translate]
  have hsize : ω.period + ω.widthZ = (span A : ℤ) * η.period + η.widthZ := by
    rw [← hN, hNc, MarkedInner.span_compose_Z hη hA]
  have hdu : d ≠ η.widthZ := by
    intro he
    have hfac : ω.period = η.period * ((span A - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ span A)]
      change ω.period = η.period * ((span A : ℤ) - 1)
      have hrel : ω.widthZ = η.period + η.widthZ := by dsimp [d] at he; omega
      have hprod : η.period * ((span A : ℤ) - 1) =
          (span A : ℤ) * η.period - η.period := by ring
      rw [hprod]
      rw [hrel] at hsize
      omega
    apply hnd
    refine ⟨span A - 1, ?_⟩
    rw [hfac, Int.toNat_mul hq.le (Int.natCast_nonneg _), Int.toNat_natCast]
  have hcomp := hη.isConnectedSkew_compose hA
  have hsource₁ : hwd (η.compose A) ω.widthZ = 1 := by
    have hs : hwd ω.E ω.widthZ = 1 := by
      rw [hwd_eq_height hω.1.1 hw (by omega)]
      change ω.hi ω.widthZ - ω.lo ω.widthZ + 1 = 1
      rw [hω.private_singletons.1, sub_self, zero_add]
    rw [hE, hwd_translate_inside hcomp v hw (by omega)] at hs
    exact hs
  have hsource₂ : hwd (η.compose A) (ω.period - 1) = 1 := by
    have hs : hwd ω.E (ω.period - 1) = 1 := by
      rw [hwd_eq_height hω.1.1 (by omega) (by omega)]
      change ω.hi (ω.period - 1) - ω.lo (ω.period - 1) + 1 = 1
      rw [hω.private_singletons.2, sub_self, zero_add]
    rw [hE, hwd_translate_inside hcomp v (by omega) (by omega)] at hs
    exact hs
  have hfirst : (1 : ℤ) * η.period + d = ω.widthZ := by dsimp [d]; omega
  by_cases hlow : d < η.widthZ
  · have hη' : η.IsLegalNonempty := by
      refine ⟨hη, Finset.nonempty_iff_ne_empty.mpr ?_⟩
      intro h
      have hu' := (show η.IsLegalEmpty from ⟨hη, h⟩).width_zero
      omega
    let a := η.widthZ - d - 1
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hau : a < η.widthZ := by dsimp [a]; omega
    have hlast : ((span A : ℤ) - 1) * η.period + a = ω.period - 1 := by
      calc
        _ = (span A : ℤ) * η.period + η.widthZ - ω.widthZ - 1 := by dsimp [a, d]; ring
        _ = _ := by omega
    have hsA := span_eq_of_isConnectedSkew hA
    have hl := marked_class_singleton_join hη' hc hA (J := minContent A + 1) (a := d)
      (by omega) (by omega) hd₀ hlow (by
        rw [← class_height_at hη hA (j := 1) (by omega) (by omega) hd₀ (by omega), hfirst]
        exact hsource₁)
    have hr := marked_class_singleton_join hη' hc hA
      (J := minContent A + ((span A : ℤ) - 1)) (a := a) (by omega) (by omega) ha hau (by
        rw [← class_height_at hη hA (j := (span A : ℤ) - 1) (by omega) (by omega) ha
          (hau.trans huq), hlast]
        exact hsource₂)
    have hL := step_bits_zero_of_join hA (j := 1) (by omega) (by omega) (Or.inl rfl) hl
    have hR := step_bits_zero_of_join hA (j := (span A : ℤ) - 1) (by omega) (by omega)
      (Or.inr rfl) hr
    exact ⟨⟨hL.1.trans hL.2.symm, hR.1.trans hR.2.symm⟩, fun _ => ⟨hL.1, hL.2, hR⟩⟩
  · let a := η.period + η.widthZ - d - 1
    have ha : η.widthZ ≤ a := by dsimp [a]; omega
    have haq : a < η.period := by dsimp [a]; omega
    have hlast : ((span A : ℤ) - 2) * η.period + a = ω.period - 1 := by
      calc
        _ = (span A : ℤ) * η.period + η.widthZ - ω.widthZ - 1 := by dsimp [a, d]; ring
        _ = _ := by omega
    rw [← hfirst, private_hwd hη hc hA (j := 1) (a := d)
      (by omega) (by omega) hd₀ (by omega) (by omega)] at hsource₁
    rw [← hlast, private_hwd hη hc hA (j := (span A : ℤ) - 2) (a := a)
      (by omega) (by omega) (by omega) haq ha] at hsource₂
    have hηspan : (span η.E : ℤ) = η.period + η.widthZ := hη.1.span_eq
    have hL := hwd_pos hη.1.1 (k := d) hd₀ (by omega)
    have hR := hwd_pos hη.1.1 (k := a) (by omega) (by omega)
    have hAL := hwd_pos hA (k := 1) (by omega) (by omega)
    have hAR := hwd_pos hA (k := (span A : ℤ) - 2) (by omega) (by omega)
    exact ⟨step_bits_eq_of_height_one hA hM (by omega) (by omega), fun he => (hlow he).elim⟩

/-- In `a26admit:two-period-band`, each actual lower-outer end step is square.
Below the lower width in that band, both steps have zero bits. The two source
singleton diagonals and all attachments are supplied by the actual marks. -/
theorem two_period_outer_heads {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) (hM : (2 : ℤ) ≤ span A)
    {v : ℤ × ℤ} (hE : ω.E = translate v (η.compose A))
    (hband₀ : η.period ≤ ω.widthZ) (hband₁ : ω.widthZ ≤ 2 * η.period - 2)
    (hnd : ¬ η.period.toNat ∣ ω.period.toNat) :
    (Xw A 1 = Yw A 1 ∧ Xw A ((span A : ℤ) - 1) = Yw A ((span A : ℤ) - 1)) ∧
    (ω.widthZ - η.period < η.widthZ →
      Xw A 1 = 0 ∧ Yw A 1 = 0 ∧ Xw A ((span A : ℤ) - 1) = 0 ∧
        Yw A ((span A : ℤ) - 1) = 0) := by
  by_cases hc : η.case = .c
  · have hcr : η.rotate.case ≠ .c := by simp [MarkedInner.rotate, hc, AttachCase.rotate]
    have he : ω.rotate.E = translate (-v) (η.rotate.compose (SkewGluing.rotate A)) := by
      change SkewGluing.rotate ω.E = _
      rw [hE, rotate_translate_eq, ← MarkedInner.rotate_compose hA.2.1 η]
    have hs : (span (SkewGluing.rotate A) : ℤ) = span A := by rw [span_rotate]
    have h := outer_heads_normalized (isLegal_rotate hω) (isLegal_rotate hη) hcr
      (isConnectedSkew_rotate hA) (by simpa only [hs] using hM) he
      (by simpa only [period_rotate, widthZ_rotate] using hband₀)
      (by simpa only [period_rotate, widthZ_rotate] using hband₁)
      (by simpa only [period_rotate] using hnd)
    have hx {k : ℤ} (hk : 1 ≤ k) (hk' : k < (span A : ℤ)) :
        Xw (SkewGluing.rotate A) k = Yw A ((span A : ℤ) - k) := by
      rw [Xw_of_mem hk (by omega), Yw_of_mem (by omega) (by omega), wordB_rotate hA]
    have hy {k : ℤ} (hk : 1 ≤ k) (hk' : k < (span A : ℤ)) :
        Yw (SkewGluing.rotate A) k = Xw A ((span A : ℤ) - k) := by
      rw [Yw_of_mem hk (by omega), Xw_of_mem (by omega) (by omega), wordA_rotate hA]
    rw [hs, hx (k := 1) (by omega) (by omega), hy (k := 1) (by omega) (by omega),
      hx (k := (span A : ℤ) - 1) (by omega) (by omega),
      hy (k := (span A : ℤ) - 1) (by omega) (by omega),
      show (span A : ℤ) - ((span A : ℤ) - 1) = 1 by ring, period_rotate η,
      widthZ_rotate ω, widthZ_rotate η] at h
    exact ⟨⟨h.1.2.symm, h.1.1.symm⟩, fun hh =>
      let z := h.2 hh
      ⟨z.2.2.2, z.2.2.1, z.2.1, z.1⟩⟩
  · exact outer_heads_normalized hω hη hc hA hM hE hband₀ hband₁ hnd

/-- The square bits read on the actual lower chart of `a25refine:nondividing-fork`.
When the band remainder is below the lower width, the two bits are already
balanced: both are zero. -/
theorem NondividingInnerRefinement.two_period_end_bits {χ : Chart} {Y : Diagram}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsProperLegal)
    (hband₀ : C.source.period.toNat ≤ χ.ω.width)
    (hband₁ : χ.ω.width ≤ 2 * C.source.period.toNat - 2) :
    ∃ b₁ b₂ : ℤ,
      (b₁ = 0 ∨ b₁ = 1) ∧ (b₂ = 0 ∨ b₂ = 1) ∧
      Xw C.source.D 1 = b₁ ∧ Yw C.source.D 1 = b₁ ∧
      Xw C.source.D ((span C.source.D : ℤ) - 1) = b₂ ∧
      Yw C.source.D ((span C.source.D : ℤ) - 1) = b₂ ∧
      (χ.ω.widthZ - C.source.period < C.source.ω.widthZ → b₁ = 0 ∧ b₂ = 0) := by
  have hproper := C.source_minimal.1
  have hA := hproper.1
  have hM : (2 : ℤ) ≤ span C.source.D := by
    exact_mod_cast two_le_span_of_two_le_card hA hproper.2.1
  have hq₂ := C.period_ge_two
  have hbandNat : χ.ω.width + 2 ≤ 2 * C.source.period.toNat := by omega
  have hlow : (C.source.period.toNat : ℤ) ≤ χ.ω.width := by exact_mod_cast hband₀
  have hhigh : (χ.ω.width : ℤ) + 2 ≤ 2 * (C.source.period.toNat : ℤ) := by
    exact_mod_cast hbandNat
  rw [hproper.period_toNat] at hlow hhigh
  change C.source.ω.period ≤ χ.ω.widthZ at hlow
  have hhigh' : χ.ω.widthZ ≤ 2 * C.source.ω.period - 2 := by
    change χ.ω.widthZ + 2 ≤ 2 * C.source.ω.period at hhigh
    omega
  obtain ⟨v, hv⟩ := C.source_minimal.2.1
  have h := two_period_outer_heads hχ.2.2.2 hproper.2.2.2 hA hM hv hlow hhigh' C.period_not_dvd
  refine ⟨Xw C.source.D 1, Xw C.source.D ((span C.source.D : ℤ) - 1),
    Xw_bit hA (by omega) (by omega), Xw_bit hA (by omega) (by omega),
    rfl, h.1.1.symm, rfl, h.1.2.symm, ?_⟩
  intro hd
  exact ⟨(h.2 hd).1, (h.2 hd).2.2.1⟩

end SkewRestorationBash
