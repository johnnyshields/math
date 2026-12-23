-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointPeriodic.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointSplice
import SkewRibbonRecognition.Completion.NativeCycles

/-!
# The periodic branch of the endpoint splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the branch `T = S`).

If the two strict children agree up to translation, the words of `J` are internally `δ`-periodic
(`words_periodic_of_children`).  With the copy relations of the original endpoint mark
(`X_J(x) = X_J(x + r)`, `Y_J(x) = Y_J(x + r)` for `0 < x < v`) and the true zero seam at `r`, the
completed native sets satisfy `B₀ ∖ {v} + δ ⊆ B₀` and `C₀ ∖ {0} - δ ⊆ C₀` modulo `r`, both wrap
cases included (`nativeShift_of_periodic`).  Then `conclusion_of_nativeShift` gives the ordinary
residue fold (`d ≥ 2`) or `ge:primitive-cycle` (`d = 1`), and `endpointPeriodicExit` proves
`EndpointPeriodicExit`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

/-- The native shift conditions give the conclusion of `ge:endpoint-splice`: full marked reflection
at `gcd(δ, r) = 1` (`ge:primitive-cycle`), and a proper chart of `J` of period `gcd(δ, r)` otherwise
(the ordinary residue fold). -/
theorem conclusion_of_nativeShift (L : LandingData) {s t : ℤ} (hW : L.μ.W.Nonempty)
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t) (hsh : NativeShift L s t)
    (hpos : 0 < shiftNat L) (hlt : shiftNat L < L.μ.period.toNat) :
    EndpointSpliceConclusion L := by
  set g := Nat.gcd (shiftNat L) L.μ.period.toNat with hg
  rcases Nat.lt_or_ge g 2 with hg1 | hg2
  · have hcop : Nat.Coprime (shiftNat L) L.μ.period.toNat := by
      have := Nat.gcd_pos_of_pos_left L.μ.period.toNat hpos
      unfold Nat.Coprime; omega
    exact Or.inl (primitiveReflection L s t L.legal hW hca hph hsh hcop)
  · obtain ⟨hB', hC'⟩ := nativeCycles L s t L.legal hW hca hph hsh hg2
    have hgr : g ∣ L.μ.period.toNat := Nat.gcd_dvd_right _ _
    have hglt : g < L.μ.period.toNat :=
      lt_of_le_of_lt (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hlt
    obtain ⟨χ', h1, h2, h3, -⟩ := ordinary_fold L.legal hW hca hph hg2 hgr hglt hB' hC'
    have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
      Int.toNat_of_nonneg L.legal.period_pos.le
    refine Or.inr ⟨χ', h1, h2, ?_, ?_⟩
    · rw [h3, ← hrc]; exact_mod_cast hgr
    · rw [h3, ← hrc]; exact_mod_cast hglt

theorem Comparison.EndpointHyp.case_a {L : LandingData} (hy : EndpointHyp L) : L.μ.case = .a := by
  have := hy.finer_ordA
  unfold finerKind at this
  split_ifs at this
  cases hc : L.μ.case <;> simp_all

theorem Comparison.EndpointHyp.width_pos {L : LandingData} (hy : EndpointHyp L) :
    0 < L.μ.width := by
  have := hy.w_lt; omega

theorem Comparison.EndpointHyp.nonempty {L : LandingData} (hy : EndpointHyp L) :
    L.μ.W.Nonempty := by
  by_contra h
  have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp h)
  have := hy.width_pos; omega

/-- In the endpoint frame `0 < δ = v - w ≤ v < r`, so `δ` is its own residue. -/
theorem Comparison.EndpointHyp.shiftNat_eq {L : LandingData} (hy : EndpointHyp L) :
    (shiftNat L : ℤ) = L.δ ∧ 0 < L.δ ∧ L.δ ≤ L.μ.width ∧ (L.μ.width : ℤ) < L.μ.period := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hy.nonempty⟩
  have hv := hl.width_lt_period
  have hw := hy.w_lt
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have h0 : 0 < L.δ := by omega
  have h1 : L.δ < L.μ.period := by omega
  have hm : L.δ % L.μ.period = L.δ := Int.emod_eq_of_lt h0.le h1
  refine ⟨?_, h0, by omega, by exact_mod_cast hv⟩
  unfold shiftNat; rw [hm]; omega

/-- **The native closures of the branch `T = S`.**  If the words of `J` are internally
`δ`-periodic, the completed native row set is closed under `+δ` off `v`, and the completed native
column set under `-δ` off `0`, modulo `r`. -/
theorem nativeShift_of_periodic {L : LandingData} (hy : EndpointHyp L)
    (hper : ∀ x : ℤ, 0 < x → x + L.δ < (span L.μ.E : ℤ) →
      wordA L.μ.E (x + L.δ) = wordA L.μ.E x ∧ wordB L.μ.E (x + L.δ) = wordB L.μ.E x) :
    NativeShift L (L.μ.width : ℤ) 0 := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hy.nonempty⟩
  have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hy.case_a hy.contacts
  simp only [Int.toNat_natCast, Int.toNat_zero] at hw
  obtain ⟨hδe, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  set r := L.μ.period.toNat with hr
  set v := L.μ.width with hv
  set d := shiftNat L with hd
  have hrc : ((r : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg L.legal.period_pos.le
  have hspan : (span L.μ.E : ℤ) = (r : ℤ) + v := by
    have := hl.span_eq; rw [hrc]; exact this
  have hd0 : 0 < d := by omega
  have hdv : d ≤ v := by omega
  have hvr' : v < r := by omega
  -- the words on `ℕ`
  have perA : ∀ x : ℕ, 0 < x → x + d < r + v →
      wordA L.μ.E ((x + d : ℕ) : ℤ) = wordA L.μ.E (x : ℤ) := by
    intro x h0 h1
    have := (hper x (by exact_mod_cast h0) (by rw [hspan, ← hδe]; exact_mod_cast h1)).1
    rw [← this, ← hδe]; push_cast; rfl
  have perB : ∀ x : ℕ, 0 < x → x + d < r + v →
      wordB L.μ.E ((x + d : ℕ) : ℤ) = wordB L.μ.E (x : ℤ) := by
    intro x h0 h1
    have := (hper x (by exact_mod_cast h0) (by rw [hspan, ← hδe]; exact_mod_cast h1)).2
    rw [← this, ← hδe]; push_cast; rfl
  unfold NativeShift
  simp only [Int.toNat_natCast, Int.toNat_zero]
  rw [← hr]
  refine ⟨fun b hb hne => ?_, fun c hc hne => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hb
    unfold nativeRowSet at hk
    rcases mem_insert.1 hk with rfl | hk
    · exact absurd rfl hne
    obtain ⟨hkr, hk1, hkB⟩ := by simpa only [mem_filter, mem_range] using hk
    have hB : wordB L.μ.E ((k + d : ℕ) : ℤ) = 1 := by rw [perB k (by omega) (by omega)]; exact hkB
    by_cases hkd : k + d < r
    · refine mem_image.2 ⟨k + d, ?_, by push_cast; rfl⟩
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 hkd, by omega, hB⟩)
    · set c := k + d - r with hc
      have hcr : k + d = r + c := by omega
      have hcv : c < v := by omega
      refine mem_image.2 ⟨c, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos c with hc0 | hc0
        · exfalso
          have := hw.B_r
          rw [hcr, hc0, add_zero] at hB
          rw [this] at hB; exact absurd hB (by norm_num)
        · have h2 := hw.copyB c hc0 hcv
          simp only [show c ≠ v by omega, ↓reduceIte, add_zero] at h2
          rw [hcr] at hB
          push_cast at hB h2
          refine mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), hc0, ?_⟩)
          rw [← h2]; exact hB
      · have : ((r : ℕ) : ZMod r) = 0 := ZMod.natCast_self r
        have e : ((k + d : ℕ) : ZMod r) = ((r + c : ℕ) : ZMod r) := by rw [hcr]
        push_cast at e ⊢
        rw [this, zero_add] at e
        exact e.symm
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    unfold nativeColSet at hk
    rcases mem_insert.1 hk with rfl | hk
    · exact absurd (by push_cast; rfl) hne
    obtain ⟨hkr, hk1, hkA⟩ := by simpa only [mem_filter, mem_range] using hk
    rcases lt_trichotomy k d with hkd | hkd | hkd
    · set m := r + k - d with hm
      have hmr : m + d = r + k := by omega
      refine mem_image.2 ⟨m, ?_, ?_⟩
      · have h1 := perA m (by omega) (by omega)
        have h2 := hw.copyA k hk1 (by omega)
        simp only [show k ≠ 0 by omega, ↓reduceIte, sub_zero] at h2
        rw [hmr] at h1
        push_cast at h1 h2
        refine mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), by omega, ?_⟩)
        rw [← h1, h2]; exact hkA
      · have : ((r : ℕ) : ZMod r) = 0 := ZMod.natCast_self r
        have e : ((m + d : ℕ) : ZMod r) = ((r + k : ℕ) : ZMod r) := by rw [hmr]
        push_cast at e
        rw [this, zero_add] at e
        rw [← e]; ring
    · subst hkd
      exact mem_image.2 ⟨0, mem_insert_self _ _, by push_cast; ring⟩
    · set m := k - d with hm
      have hmk : m + d = k := by omega
      refine mem_image.2 ⟨m, ?_, ?_⟩
      · have h1 := perA m (by omega) (by omega)
        rw [hmk] at h1
        exact mem_insert_of_mem
          (mem_filter.2 ⟨mem_range.2 (by omega), by omega, by rw [← h1]; exact hkA⟩)
      · have e : ((m + d : ℕ) : ZMod r) = (k : ZMod r) := by rw [hmk]
        push_cast at e
        rw [← e]; ring

/-- **`ge:endpoint-splice`, the branch `T = S`.** -/
theorem endpointPeriodicExit {L : LandingData} {n : ℕ} (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) : EndpointPeriodicExit L := by
  intro hT
  obtain ⟨⟨hBc, hDc, hBs, hDs, -⟩, -⟩ := hph hy
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hδe, hδ0, -, -⟩ := hy.shiftNat_eq
  have hD' : (cellProfile (capD L)).2.xi 0 = L.δ := by
    rw [← hDs]; exact Endpoints.xi_zero_cellProfile hDc
  have hper := words_periodic_of_children L hJ hBc hBs hD' hδ0 hT
  have hsh := nativeShift_of_periodic hy hper
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hy.nonempty⟩
  have hv := hl.width_lt_period
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hrc : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period :=
    Int.toNat_of_nonneg L.legal.period_pos.le
  refine conclusion_of_nativeShift L hy.nonempty hy.case_a hy.contacts hsh (by omega) ?_
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have : (shiftNat L : ℤ) < L.μ.period := by have := hy.w_lt; omega
  omega

/-- **`ge:endpoint-splice`**, with the branch `T = S` discharged. -/
theorem endpoint_splice_periodic (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hnon : EndpointNonliteralExit L n) : EndpointSpliceConclusion L :=
  endpoint_splice L n hy hph hJ (endpointPeriodicExit hy hph) hnon

end SkewRibbonRecognition
