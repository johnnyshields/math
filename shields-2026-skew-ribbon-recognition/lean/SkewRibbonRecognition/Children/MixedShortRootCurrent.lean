/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.MixedZeroResiduesCurrent

/-!
# The literal short-width mixed root

Formalizes the short-width root flags in `ph:zero-matrix` of
`shields-2026-skew-ribbon-recognition.tex` with the original literal mark.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied Comparison

private theorem mixed_mark_words {ω : MarkedInner} (hl : ω.IsLegalNonempty) (hc : ω.case = .d)
    {s t k : ℤ} (hp : ω.IsPhases s t) (hk : 1 ≤ k) (hkv : k < ω.widthZ) :
    wordA ω.W k = wordA ω.E k - (if k = s then 1 else 0) ∧ wordB ω.W k = wordB ω.E k := by
  have hdiag (a : ℤ) (ha : 0 ≤ a) (hav : a ≤ ω.widthZ - 1) :
      diagLo ω.W (minContent ω.E + a) = ω.lo a + (if s ≤ a then 1 else 0) ∧
      diagHi ω.W (minContent ω.E + a) = ω.hi a := by
    obtain ⟨hhi, _, hle, _, _, hpos, hneg⟩ := MarkedInner.d_E_facts hl hc hp ha hav
    unfold MarkedInner.dLo at hle hpos hneg
    unfold MarkedInner.dHi at hhi
    rw [hl.diagLo_W ha hav, hl.diagHi_W ha hav]
    constructor
    · split_ifs with hs
      · rw [max_eq_right (by have := hpos hs; omega)]
        have := hpos hs
        omega
      · rw [max_eq_left (by have := hneg (by omega); omega), add_zero]
    · rw [min_eq_left (by omega)]
  unfold wordA wordB bitA bitB
  rw [hl.minContent_W, show minContent ω.E + k - 1 = minContent ω.E + (k - 1) by ring,
    (hdiag (k - 1) (by omega) (by omega)).1, (hdiag k (by omega) (by omega)).1,
    (hdiag (k - 1) (by omega) (by omega)).2, (hdiag k (by omega) (by omega)).2]
  change ω.lo (k - 1) + _ - (ω.lo k + _) = ω.lo (k - 1) - ω.lo k - _ ∧
    ω.hi (k - 1) - ω.hi k = ω.hi (k - 1) - ω.hi k
  split_ifs <;> omega

/-- Literal flags of the constructed case-(d) root. They include the terminal row and
exclude the terminal column; the translated root uses the original mark itself. -/
def MixedShortRoot (μ : MarkedInner) (r g s t : ℕ) : Prop :=
  let R := mixedRowResidues μ.E r g
  let T := mixedForeignResidues μ.E r g s t
  let v := μ.width
  ∃ K : MarkedInner, K.IsLegal ∧ K.case = .d ∧ K.period = g ∧ K.width = v ∧ K.W = μ.W ∧
    (∀ x : ℕ, (x : ℤ) ∈ betaX K.E ↔ x ≤ g + v ∧ x % g ∈ R) ∧
    (∀ x : ℕ, (x : ℤ) ∈ betaY K.E ↔
      (x < g ∧ (x ∈ T ∨ x = t ∨ x = s)) ∨ (g ≤ x ∧ x ≤ g + v ∧ x - g ∈ T))

set_option maxHeartbeats 4000000 in
/-- Construct the short-width root, keeping the original marked diagram, not an assumed root. -/
theorem mixed_short_root_of_residues {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hc : μ.case = .d)
    {s t : ℤ} (hp : μ.IsPhases s t) {g : ℕ} (hg2 : 2 ≤ g) (hgr : g ∣ μ.period.toNat)
    (hglt : g < μ.period.toNat)
    (hB : FullOrEmptyAll (mixRowSet μ.E μ.period.toNat) g μ.period.toNat)
    (hC : FullOrEmptyOff2 (mixColSet μ.E μ.period.toNat t.toNat) g μ.period.toNat t.toNat s.toNat)
    (hvg : μ.width < g) : MixedShortRoot μ μ.period.toNat g s.toNat t.toNat := by
  classical
  let r := μ.period.toNat
  let v := μ.width
  let S := s.toNat
  let U := t.toNat
  let R := mixedRowResidues μ.E r g
  let T := mixedForeignResidues μ.E r g S U
  have ctx : MixCtx (wordA μ.E) (wordB μ.E) r v S U g :=
    SkewGluing.FoldSupplied.IsLegalNonempty.mixCtx hl hc hp hg2 hgr hglt hB hC
  have hv := ctx.w.v_pos
  have hts := ctx.w.t_lt
  have hsv := ctx.w.s_le
  have hr0 : r ≠ 0 := by have := ctx.w.v_lt; omega
  have hS : S % g = S := Nat.mod_eq_of_lt (by omega)
  have hU : U % g = U := Nat.mod_eq_of_lt (by omega)
  have hsZ : (S : ℤ) = s := Int.toNat_of_nonneg (by have := hp.1; omega)
  have htZ : (U : ℤ) = t := Int.toNat_of_nonneg hp.2.2.1
  have hra := hl.1.period_toNat_cast
  have hspan : span μ.E = r + v := by
    have := hl.span_eq
    exact_mod_cast (show (span μ.E : ℤ) = ((r + v : ℕ) : ℤ) by push_cast; rw [hra]; exact this)
  have hvmod : v % g = v := Nat.mod_eq_of_lt hvg
  have hvdiv : v / g = 0 := Nat.div_eq_of_lt hvg
  let m := r / g
  have hmg : m * g = r := Nat.div_mul_cancel hgr
  have hm : 2 ≤ m := ctx.m_ge_two
  have hfd := ctx.foldData hspan
  have hmin : min U S = U := min_eq_left hts.le
  have hmax : max U S = S := max_eq_right hts.le
  rw [hvmod, hvdiv, add_zero, hU, hS, hmin, hmax, htZ, hsZ] at hfd
  let E := mixFoldInner (wordA μ.E) (wordB μ.E) g m v
  let K := mixFoldMark E g (bitsLo (mixFoldGB (wordB μ.E) g m v) g)
  have hdata := hfd.isBitData (isBitData_of_isConnectedSkew hl.isConnectedSkew_E)
  have hdiag := hfd.diag (isBitData_of_isConnectedSkew hl.isConnectedSkew_E)
  obtain ⟨hK, hpK⟩ := hdiag.legal
  have hE : IsConnectedSkew E := hdiag.conn
  have hEs : span E = g + v := span_fromBits hdata
  have hKv : K.width = v := hdiag.width_eq
  have hword (i : ℕ) (hi : 1 ≤ i) (hi' : i < g + v) :
      wordA E i = mixFoldGA (wordA μ.E) g m v i ∧ wordB E i = mixFoldGB (wordB μ.E) g m v i :=
    ⟨bitA_fromBits hdata hi hi', bitB_fromBits hdata hi hi'⟩
  have hAlow (x : ℕ) (hx : x < g) : mnA (wordA μ.E) x = 1 ↔ x ∈ T ∨ x = U ∨ x = S := by
    by_cases ht : x = U
    · subst x
      simp [ctx.mnA_t]
    · by_cases hs : x = S
      · subst x
        simp [ctx.mnA_s]
      · rw [ctx.w.mnA_eq_mem (hx.trans hglt) ht]
        simp [T, mixedForeignResidues, Finset.mem_range, hx, hU, hS, ht, hs]
  have hBlow (x : ℕ) (hx : x < g) : mnB (wordB μ.E) x = 1 ↔ x ∈ R := by
    rw [ctx.w.mnB_eq_mem (hx.trans hglt)]
    simp [R, mixedRowResidues, Finset.mem_range, hx]
  have hAhigh (x : ℕ) (hx : x < v) : mnA (wordA μ.E) (r + x) = 1 ↔ x ∈ T := by
    rw [ctx.mnA_upper hx]
    by_cases ht : x = U
    · subst x
      simp [ctx.mnA_t, show U ≠ S by omega, T, mixedForeignResidues, hU]
    · by_cases hs : x = S
      · subst x
        simp [ctx.mnA_s, show S ≠ U by omega, T, mixedForeignResidues, hS]
      · rw [ite_eq_right hs, ite_eq_right ht, sub_zero, sub_zero]
        simpa only [ht, hs, or_false] using hAlow x (hx.trans hvg)
  have hR0 : 0 ∉ R := by simp [R, mixedRowResidues, mixRowSet]
  have hvR : v ∈ R := (hBlow v hvg).mp (by
    simpa [mnB, show v ≠ 0 by omega] using ctx.w.B_v)
  have hvT : v ∉ T := by
    intro he
    have hvs : v ≠ S := by intro e; simp [T, mixedForeignResidues, hS, e] at he
    have hz := (hAlow v hvg).mpr (Or.inl he)
    rw [mnA, ite_eq_right (by omega : v ≠ 0), ctx.w.A_v, ite_eq_right (Ne.symm hvs)] at hz
    omega
  have hlast (x : ℕ) : (m - 1) * g + (g + x) = r + x := by
    have e : (m - 1) * g + g = m * g := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [← add_assoc, e, hmg]
  have hX : ∀ x : ℕ, (x : ℤ) ∈ betaX E ↔ x ≤ g + v ∧ x % g ∈ R := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have h0 : (0 : ℤ) ∉ betaX E := fun h => (lt_irrefl 0) (betaX_pos h)
      simp [h0, hR0]
    by_cases hu : x < g + v
    · rw [mem_betaX_iff_wordB hE (by omega) (by omega), and_iff_right hu.le]
      rw [(hword x hx hu).2]
      by_cases hlow : x < g
      · rw [(hfd.first_words hx (by omega)).2, Nat.mod_eq_of_lt hlow]
        simpa only [mnB, Nat.ne_of_gt hx, ite_false] using hBlow x hlow
      · obtain ⟨b, hb, rfl⟩ : ∃ b < v, x = g + b := ⟨x - g, by omega, by omega⟩
        have hmod : (g + b) % g = b := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (hb.trans hvg)]
        rw [hmod, mixFoldGB, ite_eq_right (by omega), hlast]
        have ht : r + b ≠ 0 := by omega
        have hread : wordB μ.E ((r + b : ℕ) : ℤ) = mnB (wordB μ.E) b := calc
          _ = mnB (wordB μ.E) (r + b) := by rw [mnB, ite_eq_right ht]
          _ = _ := ctx.mnB_upper hb
        rw [hread]
        exact hBlow b (hb.trans hvg)
    · by_cases htop : x = g + v
      · subst x
        have htop : ((g + v : ℕ) : ℤ) ∈ betaX E := hEs ▸ span_mem_betaX hE
        exact ⟨fun _ => ⟨le_rfl, by rw [Nat.add_mod_left, hvmod]; exact hvR⟩, fun _ => htop⟩
      · have hno : (x : ℤ) ∉ betaX E := fun h => by
          have hh := (mem_betaX_iff_Xw hE _).mp h
          omega
        simp [hno, show ¬x ≤ g + v by omega]
  have hY : ∀ x : ℕ, (x : ℤ) ∈ betaY E ↔
      (x < g ∧ (x ∈ T ∨ x = U ∨ x = S)) ∨ (g ≤ x ∧ x ≤ g + v ∧ x - g ∈ T) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have hzero := (hAlow 0 (by omega)).mp (by simp [mnA])
      simpa [zero_mem_betaY, show 0 < g by omega, show ¬g ≤ 0 by omega] using hzero
    by_cases hu : x < g + v
    · rw [mem_betaY_iff_wordA hE (by omega) (by omega), (hword x hx hu).1]
      by_cases hlow : x < g
      · rw [(hfd.first_words hx (by omega)).1]
        simpa [hlow, show ¬g ≤ x by omega, mnA, Nat.ne_of_gt hx] using hAlow x hlow
      · obtain ⟨b, hb, rfl⟩ : ∃ b < v, x = g + b := ⟨x - g, by omega, by omega⟩
        rw [mixFoldGA, ite_eq_right (by omega), hlast]
        have hrb : r + b ≠ 0 := by omega
        have hread : mnA (wordA μ.E) (r + b) = wordA μ.E ((r + b : ℕ) : ℤ) := by
          rw [mnA, ite_eq_right hrb]
        have hh := hAhigh b hb
        rw [hread] at hh
        simpa [show ¬g + b < g by omega, show g ≤ g + b by omega,
          show g + b ≤ g + v by omega] using hh
    · have hno : (x : ℤ) ∉ betaY E := fun h => by
        have hh := (mem_betaY_iff_Yw hE _).mp h
        omega
      by_cases he : x = g + v
      · subst x
        rw [iff_false_intro hno]
        simp [hvT, show ¬g + v < g by omega]
      · simp [hno, show ¬x ≤ g + v by omega, show ¬x < g by omega]
  have hsame (i : ℕ) (hi : 1 ≤ i) (hiv : i < span K.W) :
      wordA K.W i = wordA μ.W i ∧ wordB K.W i = wordB μ.W i := by
    change i < K.width at hiv
    rw [hKv] at hiv
    have e := mixed_mark_words hK (show K.case = .d from rfl) hpK (by omega : (1 : ℤ) ≤ i)
      (by change (i : ℤ) < (K.width : ℤ); rw [hKv]; omega)
    have e' := mixed_mark_words hl hc hp (by omega : (1 : ℤ) ≤ i)
      (by change (i : ℤ) < (v : ℤ); omega)
    have hroot := hword i hi (by omega)
    rw [mixFoldGA, mixFoldGB, ite_eq_left (by omega), ite_eq_left (by omega)] at hroot
    change wordA E i = _ ∧ wordB E i = _ at hroot
    change wordA K.W i = wordA E i - _ ∧ wordB K.W i = wordB E i at e
    rw [hroot.1, hroot.2] at e
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  obtain ⟨u, hu⟩ := eq_translate_of_bits hK.nonemptyMark.2.1 hl.nonemptyMark.2.1
    (show span K.W = span μ.W from hKv) (fun i hi hh => (hsame i hi hh).1)
    (fun i hi hh => (hsame i hi hh).2)
  have hperiod : K.period = (g : ℤ) := by
    change (bitsLo (mixFoldGB (wordB μ.E) g m v) g + (g : ℤ)) -
      bitsLo (mixFoldGB (wordB μ.E) g m v) g = g
    ring
  unfold MixedShortRoot
  refine ⟨K.translate u, MarkedInner.isLegal_translate u hK.1, rfl,
    (MarkedInner.period_translate u K).trans hperiod,
    (MarkedInner.width_translate u K).trans hKv, hu.symm, ?_, ?_⟩
  · intro x
    change (x : ℤ) ∈ betaX (SkewGluing.translate u E) ↔ _
    rw [betaX_translate hE u]
    exact hX x
  · intro x
    change (x : ℤ) ∈ betaY (SkewGluing.translate u E) ↔ _
    rw [betaY_translate hE u]
    exact hY x

/-- The actual mixed zero-matrix comparison supplies the literal short root. -/
theorem mixed_short_root_of_zero_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) (hw : 0 < L.w)
    (hz : ¬ landingAct L) (hshort : L.μ.width < Int.gcd (L.μ.period.toNat : ℤ) L.δ) :
    ∃ s t : ℤ, L.μ.IsPhases s t ∧ MixedShortRoot L.μ L.μ.period.toNat
      (Int.gcd (L.μ.period.toNat : ℤ) L.δ) s.toNat t.toNat := by
  obtain ⟨s, t, hp, hg2, hglt, hgr, _, _, hB, hC, _, _, _⟩ :=
    mixed_zero_residues_of_current hb hcur hc hw hz
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hc)⟩
  exact ⟨s, t, hp, mixed_short_root_of_residues hl hc hp hg2 hgr hglt hB hC hshort⟩

end SkewRibbonRecognition
