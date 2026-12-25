/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGFinal.lean
-- (`varies_of_rowPeriodic` is the proof of `rowPeriodicVaries`, the strips as the only data)
import SkewExistenceAyb.Grids.Assembly
import SkewRestorationClock.Domino.VaryGFinal

/-!
# Restoring the masks

The last step of the earlier case of `lem:smaller-grid`.  Templates on the strips give the lists of
the two strip projections the period `d`, so the two-cell composite of the mark varies at no more
than two labeled residues modulo `d` (`lem:smaller` of the companion paper), and with it the two
words.  The first `d` positions of the two words agree below the lag, and turning exchanges the
first and last positions, so the two words have the same upper and lower masks, hence a common
template.

With this, `lem:smaller-grid` follows from three statements of the companion paper.

**Differs from the paper's route.**  The paper counts the restored masks; here the two-slot count of
`lem:smaller` is applied first, and the masks are compared on the words.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction
  PowerSeries Matrix Finset

/-! ### Periodic lists of the individual projections -/

section Lists

variable {f : ℕ} (P : Matrix (Fin f) (Fin f) LambdaField⟦X⟧)

theorem cycApply_shift (f0 : 0 < f) (q : ℕ) (g : LambdaField⟦X⟧) :
    cycApply P (PowerSeries.X ^ (q * f) * g) = PowerSeries.X ^ (q * f) * cycApply P g := by
  have iff : ∀ (j : ℕ) (i : Fin f), q * f ≤ j * f + i ↔ q ≤ j := by
    intro j i
    refine ⟨fun c => ?_, fun c => (Nat.mul_le_mul_right f c).trans (Nat.le_add_right _ _)⟩
    by_contra d
    have h3 : (j + 1) * f ≤ q * f := Nat.mul_le_mul_right f (by omega)
    rw [add_mul, one_mul] at h3
    have := i.isLt
    omega
  have sub : ∀ (j : ℕ) (i : Fin f), q ≤ j → j * f + i - q * f = (j - q) * f + i := by
    intro j i c
    have : (j - q) * f + q * f = j * f := by rw [← add_mul, Nat.sub_add_cancel c]
    omega
  have ph : ∀ g : LambdaField⟦X⟧, phaseVec f (PowerSeries.X ^ (q * f) * g)
      = (PowerSeries.X : LambdaField⟦X⟧) ^ q • phaseVec f g := by
    intro g
    funext i
    ext j
    rw [Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', coeff_phaseVec_apply, coeff_X_pow_mul']
    by_cases c : q ≤ j
    · rw [ite_eq_left c, ite_eq_left ((iff j i).2 c), coeff_phaseVec_apply, sub j i c]
    · rw [ite_eq_right c, ite_eq_right (mt (iff j i).1 c)]
  have key : ∀ (w : Fin f → LambdaField⟦X⟧), phaseVec f (ofPhases f w) = w := fun w =>
    funext fun i => phase_ofPhases w i
  apply phaseVec_injective f0
  unfold cycApply
  rw [key, ph, mulVec_smul, ph, key]

theorem coeff_cycApply_eq_sLevel (f0 : 0 < f) (o x : ℕ) :
    coeff o (cycApply P (PowerSeries.X ^ x)) = sLevel P ((o : ℤ) - x) x := by
  have shift : cycApply P ((PowerSeries.X : LambdaField⟦X⟧) ^ x)
      = PowerSeries.X ^ (x / f * f) * cycApply P (PowerSeries.X ^ (x % f)) := by
    conv_lhs => rw [← Nat.div_add_mod' x f]
    rw [pow_add, cycApply_shift P f0]
  rw [shift, coeff_X_pow_mul']
  unfold sLevel
  have h1 := Nat.div_add_mod' x f
  have iff : (0 : ℤ) ≤ ((x % f : ℕ) : ℤ) + ((o : ℤ) - x) ↔ x / f * f ≤ o := by omega
  by_cases c : x / f * f ≤ o
  · rw [ite_eq_left c, ite_eq_left (iff.2 c)]
    congr 2
    omega
  · rw [ite_eq_right c, ite_eq_right (mt iff.1 c)]

/-- The coefficients of `P M_h` in terms of those of `P`. -/
theorem coeff_cycApply_mul (f0 : 0 < f) (h : LambdaField⟦X⟧) (o x : ℕ) :
    coeff o (cycApply (P * phaseMat f h) (PowerSeries.X ^ x))
      = ∑ n ∈ range (o + f), coeff n h * coeff o (cycApply P (PowerSeries.X ^ (x + n))) := by
  have e : cycApply (P * phaseMat f h) ((PowerSeries.X : LambdaField⟦X⟧) ^ x)
      = cycApply P (h * PowerSeries.X ^ x) := by
    unfold cycApply
    rw [← Matrix.mulVec_mulVec, ← phaseVec_mul]
  have add : ∀ a b : LambdaField⟦X⟧, cycApply P (a + b) = cycApply P a + cycApply P b := by
    intro a b
    have ph : phaseVec f (a + b) = phaseVec f a + phaseVec f b := by
      funext i
      ext j
      rw [Pi.add_apply, map_add, coeff_phaseVec_apply, coeff_phaseVec_apply,
        coeff_phaseVec_apply, map_add]
    have up : ∀ v w : Fin f → LambdaField⟦X⟧,
        ofPhases f (v + w) = ofPhases f v + ofPhases f w := by
      intro v w
      ext k
      simp [ofPhases, f0]
    unfold cycApply
    rw [ph, mulVec_add, up]
  have smul : ∀ (c : LambdaField) (y : LambdaField⟦X⟧),
      cycApply P (PowerSeries.C c * y) = PowerSeries.C c * cycApply P y := by
    intro c y
    have ph : phaseVec f (PowerSeries.C c * y) = PowerSeries.C c • phaseVec f y := by
      funext i
      ext j
      rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, coeff_phaseVec_apply,
        coeff_phaseVec_apply, PowerSeries.coeff_C_mul]
    have up : ∀ v : Fin f → LambdaField⟦X⟧,
        ofPhases f (PowerSeries.C c • v) = PowerSeries.C c * ofPhases f v := by
      intro v
      ext k
      rw [PowerSeries.coeff_C_mul]
      simp only [ofPhases, coeff_mk, dite_eq_left f0, Pi.smul_apply, smul_eq_mul,
        PowerSeries.coeff_C_mul]
    unfold cycApply
    rw [ph, mulVec_smul, up]
  have zero : cycApply P 0 = 0 := by
    have := smul 0 0
    rwa [map_zero, zero_mul, zero_mul] at this
  have sum : ∀ (s : Finset ℕ) (g : ℕ → LambdaField⟦X⟧),
      cycApply P (∑ n ∈ s, g n) = ∑ n ∈ s, cycApply P (g n) := by
    intro s g
    induction s using Finset.induction with
    | empty => rw [sum_empty, sum_empty, zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add, ih]
  -- truncate `h`
  set t : LambdaField⟦X⟧ := ∑ n ∈ range (o + f), PowerSeries.C (coeff n h) * PowerSeries.X ^ n
    with ht
  have hdvd : (PowerSeries.X : LambdaField⟦X⟧) ^ (o + f) ∣ h - t := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, ht, map_sum, sum_eq_single_of_mem m (mem_range.2 hm), coeff_C_mul_X_pow,
      ite_eq_left rfl, sub_self]
    intro n _ hn
    rw [coeff_C_mul_X_pow, ite_eq_right hn.symm]
  have high : ∀ g : LambdaField⟦X⟧, (PowerSeries.X : LambdaField⟦X⟧) ^ (o + f) ∣ g →
      coeff o (cycApply P g) = 0 := by
    intro g hg
    have ph : ∀ i, (PowerSeries.X : LambdaField⟦X⟧) ^ (o / f + 1) ∣ phaseVec f g i := by
      intro i
      refine dvd_phaseVec g _ (dvd_trans (pow_dvd_pow _ ?_) hg) i
      have := Nat.div_mul_le_self o f
      rw [add_mul, one_mul]
      omega
    have mv : ∀ i, (PowerSeries.X : LambdaField⟦X⟧) ^ (o / f + 1) ∣ (P *ᵥ phaseVec f g) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact dvd_sum fun j _ => (ph j).mul_left _
    unfold cycApply
    simp only [ofPhases, coeff_mk, dite_eq_left f0]
    exact X_pow_dvd_iff.1 (mv _) _ (Nat.lt_succ_self _)
  have split : h * PowerSeries.X ^ x = t * PowerSeries.X ^ x + (h - t) * PowerSeries.X ^ x := by
    ring
  rw [e, split, add, map_add, high _ (hdvd.mul_right _), add_zero, ht, sum_mul, sum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc, ← pow_add, smul, PowerSeries.coeff_C_mul, add_comm n]

/-- **The individual lists `P M_h`** of a projection `P` with period `d` off the `d`-grid are
periodic, for every series `h`. -/
theorem rowPeriodic_of_offGrid (f0 : 0 < f) {d : ℕ} (hP : ∀ N : ℤ, OffGridPeriodic N d P)
    (h : LambdaField⟦X⟧) : RowPeriodic d (P * phaseMat f h) := by
  have per : ∀ (v : ℤ) (y q : ℕ), sLevel P v (y + f * q) = sLevel P v y := by
    intro v y q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, sLevel_add_p, ih]
  -- one formula for every input
  have key : ∀ a x : ℕ, sLevel (P * phaseMat f h) (-(a : ℤ)) x
      = ∑ n ∈ range f, coeff n h * sLevel P (-(a : ℤ) - n) (x + n) := by
    intro a x
    set r := x % f with hr
    have rf : r < f := Nat.mod_lt _ f0
    have red : ∀ n : ℕ, sLevel P (-(a : ℤ) - n) (x + n) = sLevel P (-(a : ℤ) - n) (r + n) := by
      intro n
      have e : x + n = (r + n) + f * (x / f) := by
        have := Nat.mod_add_div x f
        omega
      rw [e, per]
    simp only [red]
    have lhs : sLevel (P * phaseMat f h) (-(a : ℤ)) x
        = if a ≤ r then coeff (r - a) (cycApply (P * phaseMat f h) (PowerSeries.X ^ r))
          else 0 := by
      unfold sLevel
      rw [← hr]
      have iff : (0 : ℤ) ≤ (r : ℤ) + -(a : ℤ) ↔ a ≤ r := by omega
      by_cases c : a ≤ r
      · rw [ite_eq_left c, ite_eq_left (iff.2 c),
          show ((r : ℤ) + -(a : ℤ)).toNat = r - a by omega]
      · rw [ite_eq_right c, ite_eq_right (mt iff.1 c)]
    -- the terms past the first block vanish
    have past : ∀ n, n < f → (f ≤ r + n ∨ ¬a ≤ r) → sLevel P (-(a : ℤ) - n) (r + n) = 0 := by
      intro n nf c
      unfold sLevel
      rw [ite_eq_right]
      rcases lt_or_ge (r + n) f with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]
        omega
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [lhs]
    split_ifs with c
    swap
    · rw [sum_eq_zero]
      intro n hn
      rw [mem_range] at hn
      rw [past n hn (Or.inr c), mul_zero]
    rw [coeff_cycApply_mul P f0]
    have high : ∀ n, f ≤ r + n → coeff (r - a) (cycApply P (PowerSeries.X ^ (r + n))) = 0 := by
      intro n hn
      rw [coeff_cycApply_eq_sLevel P f0]
      unfold sLevel
      rw [ite_eq_right]
      have h1 : 1 ≤ (r + n) / f := (Nat.le_div_iff_mul_le f0).2 (by omega)
      have h2 : 1 * f ≤ (r + n) / f * f := Nat.mul_le_mul_right f h1
      have h3 := Nat.div_add_mod' (r + n) f
      omega
    have l : ∑ n ∈ range (r - a + f), coeff n h * coeff (r - a)
          (cycApply P (PowerSeries.X ^ (r + n)))
        = ∑ n ∈ range (f - r), coeff n h * coeff (r - a)
          (cycApply P (PowerSeries.X ^ (r + n))) := by
      symm
      refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
      rw [mem_range, not_lt] at hn
      rw [high n (by omega), mul_zero]
    have rr : ∑ n ∈ range f, coeff n h * sLevel P (-(a : ℤ) - n) (r + n)
        = ∑ n ∈ range (f - r), coeff n h * sLevel P (-(a : ℤ) - n) (r + n) := by
      symm
      refine sum_subset (range_mono (Nat.sub_le _ _)) fun n hn hn' => ?_
      rw [mem_range] at hn
      rw [mem_range, not_lt] at hn'
      rw [past n hn (Or.inl (by omega)), mul_zero]
    rw [l, rr]
    refine sum_congr rfl fun n _ => ?_
    rw [coeff_cycApply_eq_sLevel P f0]
    congr 2
    omega
  intro a _ i hi
  rw [key, key]
  refine sum_congr rfl fun n _ => ?_
  rw [show i + d + n = i + n + d by omega, hP (-(a : ℤ) - n) _ _ le_rfl fun c => hi ?_]
  rwa [show ((i + n : ℕ) : ℤ) + (-(a : ℤ) - n) = (i : ℤ) - a by push_cast; ring] at c

end Lists

/-! ### The two-slot count -/

/-- **`lem:smaller` of the companion paper, two-slot form**, with the strips of a two-period word
and of its turn as the only data. -/
theorem varies_of_rowPeriodic {f w g : ℕ} {F : Diagram} (hF : IsConnectedSkew F) (hf : 2 ≤ f)
    (hw : w < f) (hN : span F = 2 * f + w) (hV : (diagramVariesSet F f).card ≤ 2)
    (S₁ S₂ : AnyStrip LambdaField f jtSeries) (data1 : StripData S₁ F)
    (data2 : StripData S₂ (SkewGluing.rotate F)) (hg1 : 1 < g) (hgf : g < f) (hgd : g ∣ f)
    (hr1 : RowPeriodic g (indOp S₁ S₁ S₂)) (hr2 : RowPeriodic g (indOp S₂ S₁ S₂)) :
    (diagramVariesSet F g).card ≤ 2 := by
  obtain ⟨r, PF, hcF⟩ : ∃ (r : ℕ) (PF : Profile r), cellProfile F = ⟨r, PF⟩ := ⟨_, _, rfl⟩
  have hgpos : 0 < g := by omega
  have hNF : span F = Prof.span PF := by
    have h1 := span_cellProfile hF
    rw [hcF] at h1
    exact h1.symm
  have hspanPF : Prof.span PF = 2 * f + w := hNF ▸ hN
  have hrF := isConnectedSkew_rotate hF
  have hVrF : (diagramVariesSet (SkewGluing.rotate F) f).card ≤ 2 :=
    (card_varies_rotate hF (by omega) (by omega)).trans hV
  have hNrF : span (SkewGluing.rotate F) = 2 * f + w := by rw [span_rotate]; exact hN
  have hcrF := cellProfile_rotate hF
  rw [hcF] at hcrF
  have hcutF : heightB PF.cells (f - 1) = 1 := by
    have h1 := (domino_word_facts hF hf hw hN hV).2.1
    have e := heightB_cellProfile hF (k := f - 1) (by omega)
    rw [hcF] at e
    exact e.trans h1
  have hcutR : heightB PF.rotate.cells (f - 1) = 1 := by
    have h1 := (domino_word_facts hrF hf hw hNrF hVrF).2.1
    have e := heightB_cellProfile hrF (k := f - 1) (by rw [span_rotate]; omega)
    rw [hcrF] at e
    exact e.trans h1
  obtain ⟨u1, l1⟩ := data1
  obtain ⟨u2, l2⟩ := data2
  have hSU1 : S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := by
    rw [hcF] at u1; exact u1
  have hL1 : IsPaddedInverse (phaseMat f jtSeries) S₁.L (neutralC PF f) (neutralI PF f) := by
    rw [hcF] at l1; exact l1
  have hSU2 : S₂.U = unitU (Prof.span PF.rotate) (Prof.properPaddedInverse PF.rotate)
      jtSeries := by
    rw [hcrF] at u2; exact u2
  have hL2 : IsPaddedInverse (phaseMat f jtSeries) S₂.L (neutralC PF.rotate f)
      (neutralI PF.rotate f) := by
    rw [hcrF] at l2; exact l2
  have hm1 : 2 * f ≤ Prof.span PF := by omega
  have hspR : Prof.span PF.rotate = Prof.span PF := span_rotate_eq PF
  have hm2 : 2 * f ≤ Prof.span PF.rotate := by omega
  have cut1 := height_cut_offgrid PF hgpos hgd hgf hm1 hcutF hSU1 hL1 hr1
  have cut2 := height_cut_offgrid PF.rotate hgpos hgd hgf hm2 hcutR hSU2 hL2 hr2
  have R1 : HalfResultsAll f g (wordX PF.cells) (wordY PF.cells) :=
    ⟨fun i hi => words_up_offgrid PF hgpos hgd hm1 hcutF hSU1 hL1 hr1 i hi,
      fun k hk => words_link_of_strip PF (by omega) hm1 hcutF hSU1 hL1 k hk (S₁ := S₁) (S₂ := S₂),
      block_support_count hgpos cut1⟩
  have R2 : HalfResultsAll f g (wordX PF.rotate.cells) (wordY PF.rotate.cells) :=
    ⟨fun i hi => words_up_offgrid PF.rotate hgpos hgd hm2 hcutR hSU2 hL2 hr2 i hi,
      fun k hk => words_link_of_strip PF.rotate (by omega) hm2 hcutR hSU2 hL2 k hk
        (S₁ := S₁) (S₂ := S₂),
      block_support_count hgpos cut2⟩
  have hrot := fun j (hj : j ≤ Prof.span PF) => rot_words PF hj
  have hconn := PF.isConnectedSkew_cells
  have hVB := varyBandsAll_of_halves (N := 2 * f + w) (p := f) (q := g) (w := w)
    (X := wordX PF.cells) (Y := wordY PF.cells)
    (X' := wordX PF.rotate.cells) (Y' := wordY PF.rotate.cells) hgpos hgd hgf hw rfl
    (fun i _ => wordY_01 hconn i) (fun i _ => wordX_01 hconn i)
    (fun j hj => (hrot j (by omega)).1.trans (by rw [hspanPF]))
    (fun j hj => (hrot j (by omega)).2.trans (by rw [hspanPF])) R1 R2
  have hcard := card_varies_le_two_all hVB
  have hwx : wordX F = wordX PF.cells := funext fun k => by
    have := wordX_cellProfile hF k
    rw [hcF] at this
    exact this
  have hwy : wordY F = wordY PF.cells := funext fun k => by
    have := wordY_cellProfile hF k
    rw [hcF] at this
    exact this
  unfold diagramVariesSet
  rw [hN, hwx, hwy]
  exact hcard

/-! ### The variation of the composites -/

/-- The phases of a legal mark are unique. -/
theorem hasPhases_unique {ω : MarkedInner} {s t s' t' : ℤ} (h : ω.HasPhases s t)
    (h' : ω.HasPhases s' t') : s = s' ∧ t = t' := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨hW, h⟩
  · rcases h' with ⟨-, rfl, rfl⟩ | ⟨hW', -⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hW hW'.ne_empty
  rcases h' with ⟨hW', -, -⟩ | ⟨-, h'⟩
  · exact absurd hW' hW.ne_empty
  obtain ⟨s1, sw, t0, tw, hs, ht⟩ := h
  obtain ⟨s1', sw', t0', tw', hs', ht'⟩ := h'
  constructor
  · rcases lt_trichotomy s s' with c | c | c
    · have := (hs' s (by omega) (by omega)).1 ((hs s (by omega) (by omega)).2 le_rfl)
      omega
    · exact c
    · have := (hs s' (by omega) (by omega)).1 ((hs' s' (by omega) (by omega)).2 le_rfl)
      omega
  · rcases lt_trichotomy t t' with c | c | c
    · have := (ht t (by omega) (by omega)).1 ((ht' t (by omega) (by omega)).2 c)
      omega
    · exact c
    · have := (ht' t' (by omega) (by omega)).1 ((ht t' (by omega) (by omega)).2 c)
      omega

theorem diagramVariesSet_translate {F G : Diagram} (hF : IsConnectedSkew F) (h : IsTranslate F G)
    (p : ℕ) : diagramVariesSet G p = diagramVariesSet F p := by
  obtain ⟨v, rfl⟩ := h
  have hw : ∀ (l : Label) (k : ℕ), k ≤ span F →
      word (wordX (translate v F)) (wordY (translate v F)) l k = word (wordX F) (wordY F) l k := by
    intro l k hk
    cases l
    · exact wordX_translate hF v hk
    · exact wordY_translate hF v hk
  ext a
  unfold diagramVariesSet
  rw [mem_variesSet, mem_variesSet, SkewGluing.span_translate]
  refine and_congr_right fun _ => ?_
  unfold Varies
  refine exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
    and_congr_right fun hj => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mem_range] at hi hj
  rw [hw _ _ (by omega), hw _ _ (by omega)]

/-- **The composites of a mark vary, modulo a divisor of the period, within the composite on any
one outer**: if the two words of `ω ∘ R` and `ω ∘ D` share their port slots modulo the period. -/
theorem diagramVariesSet_compose_subset (hP : PitchStatement) {χ : Chart} {A R : Diagram}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf A) {f d : ℕ} (hf : χ.period = f) (df : d ∣ f)
    (hR : IsConnectedSkew R) (sR : 2 ≤ span R) :
    diagramVariesSet A d ⊆ diagramVariesSet (χ.ω.compose R) d := by
  have hω := hχ.2.2.2
  obtain ⟨-, hM, f2, hwf⟩ := chart_numbers hχ hch hf
  have f0 : 0 < f := by omega
  set D := χ.D with hDdef
  have hD := hχ.1
  have hDc := hω.isConnectedSkew_compose hD
  have hRc := hω.isConnectedSkew_compose hR
  have hRl : (⟨R, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hR, sR.trans card_image_le, hχ.2.2.1, hω⟩
  have chD : (⟨D, χ.ω⟩ : Chart).IsChartOf (χ.ω.compose D) :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  have chR : (⟨R, χ.ω⟩ : Chart).IsChartOf (χ.ω.compose R) :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  obtain ⟨s, t, hph, -, -, -, VD, -⟩ :=
    exists_phases_of_charts (χ := ⟨D, χ.ω⟩) (χ' := ⟨D, χ.ω⟩) hP hχ hχ rfl chD chD hf hDc hDc rfl
  obtain ⟨s', t', hph', -, -, -, VR, -⟩ :=
    exists_phases_of_charts (χ := ⟨R, χ.ω⟩) (χ' := ⟨R, χ.ω⟩) hP hRl hRl rfl chR chR hf hRc hRc rfl
  obtain ⟨es, et⟩ := hasPhases_unique hph hph'
  have es' : s' = s := by exact_mod_cast es.symm
  have et' : t' = t := by exact_mod_cast et.symm
  rw [es', et'] at VR
  have eA : diagramVariesSet A d = diagramVariesSet (χ.ω.compose D) d :=
    diagramVariesSet_translate hDc (by
      obtain ⟨u, hu⟩ := hch
      exact ⟨u, hu⟩) d
  have sD : span (χ.ω.compose D) = span D * f + χ.ω.width := span_compose_nat hω hf hD
  have sRc : span (χ.ω.compose R) = span R * f + χ.ω.width := span_compose_nat hω hf hR
  have fR : f ≤ span (χ.ω.compose R) := by
    have : 1 * f ≤ span R * f := Nat.mul_le_mul_right f (by omega)
    omega
  have fD : f ≤ span (χ.ω.compose D) := by
    have : 1 * f ≤ span D * f := Nat.mul_le_mul_right f (by omega)
    omega
  have mm : ∀ k, k % f % d = k % d := fun k => Nat.mod_mod_of_dvd k df
  rw [eA]
  intro v hv
  obtain ⟨vd, i, hi, j, hj, ir, jr, ne⟩ := mem_variesSet.1 hv
  refine mem_variesSet.2 ⟨vd, ?_⟩
  by_cases port : ∃ q ∈ portSlots χ.ω.case s t, q.1 = v.1 ∧ q.2 % d = v.2
  · obtain ⟨q, hq, q1, q2⟩ := port
    rw [← VR] at hq
    obtain ⟨-, i', hi', j', hj', ir', jr', ne'⟩ := mem_variesSet.1 hq
    refine ⟨i', hi', j', hj', ?_, ?_, q1 ▸ ne'⟩
    · rw [← mm, ir', q2]
    · rw [← mm, jr', q2]
  · have off : ∀ k, k % d = v.2 → k ≤ span (χ.ω.compose D) →
        word (wordX (χ.ω.compose D)) (wordY (χ.ω.compose D)) v.1 k
          = word (wordX (χ.ω.compose R)) (wordY (χ.ω.compose R)) v.1 (k % f) := by
      intro k kr hk
      have kf : k % f < f := Nat.mod_lt _ f0
      have nv : (v.1, k % f) ∉ diagramVariesSet (χ.ω.compose D) f := by
        rw [VD]
        exact fun c => port ⟨_, c, rfl, (mm k).trans kr⟩
      have con := not_varies_iff.1 fun c => nv (mem_variesSet.2 ⟨kf, c⟩)
      rw [con k (k % f) hk ((Nat.mod_le _ _).trans hk) rfl (Nat.mod_mod _ _)]
      exact word_eq_of_lt_period hω hD hR
        (IsTranslate.symm ⟨0, SkewGluing.translate_zero.symm⟩)
        (IsTranslate.symm ⟨0, SkewGluing.translate_zero.symm⟩) hf kf (lt_of_lt_of_le kf fD)
        (lt_of_lt_of_le kf fR) _
    rw [mem_range] at hi hj
    refine ⟨i % f, mem_range.2 ?_, j % f, mem_range.2 ?_, (mm i).trans ir, (mm j).trans jr, ?_⟩
    · have := Nat.mod_lt i f0
      omega
    · have := Nat.mod_lt j f0
      omega
    · rw [← off i ir (by omega), ← off j jr (by omega)]
      exact ne

/-! ### The masks -/

/-- **Equal upper and lower masks give a common template.**  Two words of the same span which vary
at no more than two slots modulo `d`, agree on the first `d` positions, and whose turns have each
the first `d` positions of the other word. -/
theorem commonTemplate_of_masks {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hs : span A = span B) {d : ℕ} (d2 : 2 ≤ d) (dA : 2 * d ≤ span A)
    (VA : (diagramVariesSet A d).card ≤ 2) (VB : (diagramVariesSet B d).card ≤ 2)
    (agree : ∀ l, ∀ r < d, bit A l r = bit B l r)
    (turnA : ∀ l, ∀ r < d, bit (SkewGluing.rotate A) l r = bit B l r)
    (turnB : ∀ l, ∀ r < d, bit (SkewGluing.rotate B) l r = bit A l r) :
    CommonTemplate d A B := by
  have d0 : 0 < d := by omega
  set N := span A with hN
  set M := N / d with hM
  set w := N % d with hw
  have eN : N = M * d + w := (Nat.div_add_mod' N d).symm
  have wd : w < d := Nat.mod_lt _ d0
  have M2 : 2 ≤ M := (Nat.le_div_iff_mul_le d0).2 dA
  have TA := two_positions hA d2 M2 wd eN VA
  have TB := two_positions hB d2 M2 wd (hs ▸ eN) VB
  obtain ⟨⟨cA, pA, -⟩, -⟩ := TA
  obtain ⟨⟨cB, -, -⟩, -⟩ := TB
  have bw : ∀ (C : Diagram) (l : Label) (i j : ℕ), bit C l i ≠ bit C l j →
      word (wordX C) (wordY C) l i ≠ word (wordX C) (wordY C) l j := by
    intro C l i j h c
    refine h ?_
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, word] at c ⊢ <;> rw [c]
  -- the last position of a slot, read on the turn
  have last : ∀ (C : Diagram) (hC : IsConnectedSkew C), span C = N → ∀ l, ∀ r < d,
      bit C l (N - (N - r) % d) = 1 - bit (SkewGluing.rotate C) l.swap ((N - r) % d) := by
    intro C hC sC l r rd
    have h1 : (N - r) % d < d := Nat.mod_lt _ d0
    have h2 : (N - r) % d ≤ N := by omega
    rw [bit_rotate hC (by omega), sC]
    have e : l.swap.swap = l := by cases l <;> rfl
    rw [e]
    ring
  have sub : diagramVariesSet A d ⊆ diagramVariesSet B d := by
    intro v hv
    obtain ⟨vw, up, low⟩ := pA v hv
    have vd : v.2 < d := lt_of_le_of_lt vw wd
    have le : M * d + v.2 ≤ N := by omega
    have elast : N - (N - v.2) % d = M * d + v.2 := by
      have e1 : N - v.2 = (w - v.2) + d * M := by rw [mul_comm d]; omega
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : w - v.2 < d)]
      omega
    have h1 := last A hA rfl v.1 v.2 vd
    have h2 := last B hB hs.symm v.1 v.2 vd
    have md : (N - v.2) % d < d := Nat.mod_lt _ d0
    rw [turnA _ _ md, ← agree _ _ md, elast] at h1
    rw [turnB _ _ md, elast] at h2
    have Bup : bit B v.1 v.2 = 1 := (agree _ _ vd).symm.trans up
    have Blow : bit B v.1 (M * d + v.2) = 0 := h2.trans (h1.symm.trans low)
    refine mem_variesSet.2 ⟨vd, v.2, mem_range.2 (by rw [← hs]; omega), M * d + v.2,
      mem_range.2 (by rw [← hs]; omega), Nat.mod_eq_of_lt vd, ?_, bw B _ _ _ (by
        rw [Bup, Blow]
        exact one_ne_zero)⟩
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt vd]
  have eqV : diagramVariesSet A d = diagramVariesSet B d :=
    eq_of_subset_of_card_le sub (by rw [cA, cB])
  refine ⟨hs, diagramVariesSet A d, VA, fun l r rd hv => ?_⟩
  have rN : r ≤ N := by omega
  have con : ∀ (C : Diagram) (l : Label), (l, r) ∉ diagramVariesSet C d → ∀ i ≤ span C,
      r ≤ span C → i % d = r → word (wordX C) (wordY C) l i = word (wordX C) (wordY C) l r := by
    intro C l h i hi hr hir
    have := not_varies_iff.1 fun c => h (mem_variesSet.2 ⟨rd, c⟩)
    exact this i r hi hr hir (Nat.mod_eq_of_lt rd)
  have er : word (wordX A) (wordY A) l r = word (wordX B) (wordY B) l r := by
    have := agree l r rd
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, word] at this ⊢ <;> omega
  refine ⟨word (wordX A) (wordY A) l r, fun i hi hir => ⟨con A l hv i hi rN hir, ?_⟩⟩
  rw [er]
  exact con B l (eqV ▸ hv) i (hs ▸ hi) (hs ▸ rN) hir

/-! ### The restoration -/

/-- **`MaskRestoration`.**  Conditional on the reconstruction statement of the companion paper. -/
theorem maskRestoration (hP : PitchStatement) {A B : Diagram} {p f : ℕ} (hp : 2 ≤ p)
    (hfA : f ≤ span A / 2) : MaskRestoration A B p f := by
  intro hA hB hs S S' χ χ' R2 hχ hch hper hχ' hch' hω hR2 sR2 wR2 data data' resp _ _ d pd df
    hresp hT hT'
  obtain ⟨a, a0, af, agr, j, jf, hne⟩ := resp
  have da : d ∣ a := hresp a af ⟨j, jf, hne⟩
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos da a0
  have d2 : 2 ≤ d := le_trans hp (Nat.le_of_dvd d0 pd)
  have dlt : d < f := (Nat.le_of_dvd a0 da).trans_lt af
  have hωl := hχ.2.2.2
  obtain ⟨-, hM, f2, hwf⟩ := chart_numbers hχ hch hper
  have f0 : 0 < f := by omega
  have dA : 2 * d ≤ span A := by omega
  -- the two-cell composite
  set F := χ.ω.compose R2 with hF
  have hFc : IsConnectedSkew F := hωl.isConnectedSkew_compose hR2
  have sF : span F = 2 * f + χ.ω.width := by
    rw [hF, span_compose_nat hωl hper hR2, sR2]
  have hRl : (⟨R2, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hR2, (le_of_eq sR2.symm).trans card_image_le, hχ.2.2.1, hωl⟩
  have chR : (⟨R2, χ.ω⟩ : Chart).IsChartOf F := ⟨0, SkewGluing.translate_zero.symm⟩
  have VF : (diagramVariesSet F f).card ≤ 2 :=
    (commonTemplate_of_charts hP hRl hRl rfl chR chR hper hFc hFc rfl).card_variesSet_le
  have per : ∀ (T : AnyStrip LambdaField f jtSeries), StripTmpl T d →
      ∀ N : ℤ, OffGridPeriodic N d (cycProj T.L jtSeries T.û) := fun T h N =>
    offGrid_of_stripTmpl f0 T df h N
  have Vd : (diagramVariesSet F d).card ≤ 2 :=
    varies_of_rowPeriodic hFc f2 hwf sF VF S S' data data' d2 dlt df
      (rowPeriodic_of_offGrid _ f0 (per S hT) _) (rowPeriodic_of_offGrid _ f0 (per S' hT') _)
  -- the two words and their turns
  have VA : (diagramVariesSet A d).card ≤ 2 :=
    (card_le_card (diagramVariesSet_compose_subset hP hχ hch hper df hR2 sR2.ge)).trans Vd
  have hRr := isConnectedSkew_rotate hR2
  have hchB : χ'.rotate.IsChartOf B := by
    obtain ⟨t, ht⟩ := hch'
    refine ⟨-t, ?_⟩
    change B = SkewGluing.translate (-t) (χ'.ω.rotate.compose (SkewGluing.rotate χ'.D))
    have e := congrArg SkewGluing.rotate ht
    rw [SkewGluing.rotate_rotate, rotate_translate_eq] at e
    rw [MarkedInner.rotate_compose hχ'.1.2.1 χ'.ω]
    exact e
  have hperB : χ'.rotate.period = f := by
    change χ'.ω.period = f
    rw [hω]
    exact hper
  have eRF : χ'.rotate.ω.compose (SkewGluing.rotate R2) = SkewGluing.rotate F := by
    change χ'.ω.rotate.compose (SkewGluing.rotate R2) = SkewGluing.rotate F
    rw [hω]
    exact MarkedInner.rotate_compose hR2.2.1 χ.ω
  have VrF : (diagramVariesSet (SkewGluing.rotate F) d).card ≤ 2 :=
    (card_varies_rotate hFc (by omega) (by omega)).trans Vd
  have VB : (diagramVariesSet B d).card ≤ 2 := by
    have h := diagramVariesSet_compose_subset hP (R := SkewGluing.rotate R2) hχ'.rotate hchB hperB
      df hRr (by rw [span_rotate, sR2])
    rw [eRF] at h
    exact (card_le_card h).trans VrF
  -- the first positions
  have agree : ∀ l, ∀ r < d, bit A l r = bit B l r := by
    have low : ∀ r < d, uA hA r = uA hB r := fun r rd =>
      agr r (lt_of_lt_of_le rd (Nat.le_of_dvd a0 da))
    intro l r rd
    have rA : r < span A := by omega
    have rB : r < span B := by omega
    have v1 : vA hA r = vA hB r := by
      unfold vA heat
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [low i (by omega)]
    have hY : (r ∈ boundaryY A ↔ r ∈ boundaryY B) := by
      rw [← uA_ne_zero_iff hA, ← uA_ne_zero_iff hB, low r rd]
    have hX : (r ∈ boundaryX A ↔ r ∈ boundaryX B) := by
      rw [← vA_eq_zero_iff hA rA, ← vA_eq_zero_iff hB rB, v1]
    simp only [boundaryX, boundaryY, mem_filter, mem_range] at hX hY
    have bA := (closedWord_wordX_wordY hA).binary_le (k := r) rA.le
    have bB := (closedWord_wordX_wordY hB).binary_le (k := r) rB.le
    have e1 : r < span A + 1 := by omega
    have e2 : r < span B + 1 := by omega
    cases l <;> simp only [bit, SkewRestorationClock.Words.support] <;> omega
  -- composites of one mark agree on the first period
  have first : ∀ (ω : MarkedInner) (hω' : ω.IsLegal), ω.period = f → ∀ (D D' X Y : Diagram),
      IsConnectedSkew D → IsConnectedSkew D' → IsTranslate (ω.compose D) X →
      IsTranslate (ω.compose D') Y → f ≤ span X → f ≤ span Y → ∀ l, ∀ r < d,
      bit X l r = bit Y l r := by
    intro ω hω' hp' D D' X Y hD hD' hX hY sX sY l r rd
    have := word_eq_of_lt_period hω' hD hD' hX hY hp' (by omega : r < f) (by omega) (by omega) l
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, word] at this ⊢ <;> rw [this]
  have fA : f ≤ span A := by omega
  have fB : f ≤ span B := by omega
  have trA : IsTranslate (χ.ω.compose χ.D) A := by
    obtain ⟨u, hu⟩ := hch
    exact ⟨u, hu⟩
  have trB : IsTranslate (χ'.rotate.ω.compose χ'.rotate.D) B := by
    obtain ⟨u, hu⟩ := hchB
    exact ⟨u, hu.trans rfl⟩
  have trAr : IsTranslate (χ.ω.rotate.compose (SkewGluing.rotate χ.D)) (SkewGluing.rotate A) := by
    rw [MarkedInner.rotate_compose hχ.1.2.1 χ.ω]
    obtain ⟨u, hu⟩ := hch
    refine ⟨-u, ?_⟩
    rw [hu, rotate_translate_eq]
    rfl
  have trBr : IsTranslate (χ.ω.compose χ'.D) (SkewGluing.rotate B) := by
    obtain ⟨u, hu⟩ := hch'
    exact ⟨u, by rw [← hω]; exact hu⟩
  have eωr : χ'.rotate.ω = χ.ω.rotate := by
    change χ'.ω.rotate = χ.ω.rotate
    rw [hω]
  have turnA : ∀ l, ∀ r < d, bit (SkewGluing.rotate A) l r = bit B l r :=
    first χ.ω.rotate (MarkedInner.isLegal_rotate hωl) hper _ _ _ _
      (isConnectedSkew_rotate hχ.1) hχ'.rotate.1 trAr (eωr ▸ trB)
      (by rw [span_rotate]; omega) fB
  have turnB : ∀ l, ∀ r < d, bit (SkewGluing.rotate B) l r = bit A l r :=
    first χ.ω hωl hper _ _ _ _ hχ'.1 hχ.1 trBr trA (by rw [span_rotate]; omega) fA
  exact commonTemplate_of_masks hA hB hs d2 dA VA VB agree turnA turnB

/-- **`lem:smaller-grid`.**  Conditional on three statements of the companion paper. -/
theorem smallerGrid (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (N : ℕ) : SmallerGridStatement N :=
  smallerGrid_of_restoration hP hfix hfaith fun _ _ _ _ hp _ _ hfA _ _ =>
    maskRestoration hP hp hfA

end SkewExistenceAyb.Grids
