/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.TrueProjections
import SkewExistenceAyb.Grids.Transport
import SkewRestorationClock.Domino.PrivateTemplate
import SkewExistenceAyb.Grids.StripSignals
import SkewExistenceAyb.Induction.Lift
import SkewRestorationClock.Domino.AnyStripExists

/-!
# The true projection of a composite is the strip projection on the private rows

For a composite `A = ω ∘ D` through a mark of period `f`, with `D` of span `M`, the signal `U_A` is
a unit in `z ^ f` times the signal of a row-outer composite, which below `M f` is a multiple of the
cyclic signal of the neutral strip of `ω`.  Both factors other than the strip signal have their
logarithmic derivatives on the grid of `f`, so on the rows off that grid the true proper projection
of `A` is the cyclic strip projection.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction PowerSeries Matrix Finset

/-! ### Identification of a periodic signal with the cyclic signal -/

section Identify

variable {K : Type*} [Field K] {f : ℕ}

/-- A phase vector supported on the columns `C`, killed modulo `t ^ n` by the rows `I`, vanishes
modulo `t ^ n`. -/
theorem phase_unique {Mm Lm : Matrix (Fin f) (Fin f) K⟦X⟧} {C I : Finset (Fin f)}
    (hL : IsPaddedInverse Mm Lm C I) (W : Fin f → K⟦X⟧) (n : ℕ)
    (hsupp : ∀ i ∉ C, (PowerSeries.X : K⟦X⟧) ^ n ∣ W i)
    (hvan : ∀ i ∈ I, (PowerSeries.X : K⟦X⟧) ^ n ∣ (Mm *ᵥ W) i) (c : Fin f) :
    (PowerSeries.X : K⟦X⟧) ^ n ∣ W c := by
  classical
  by_cases hc : c ∈ C
  swap
  · exact hsupp c hc
  have key : ∑ i ∈ I, Lm c i * (Mm *ᵥ W) i
      = W c + ∑ i ∈ I, Lm c i * ∑ c' ∈ univ.filter (· ∉ C), Mm i c' * W c' := by
    have split : ∀ i, (Mm *ᵥ W) i
        = ∑ c' ∈ C, Mm i c' * W c' + ∑ c' ∈ univ.filter (· ∉ C), Mm i c' * W c' := by
      intro i
      rw [Matrix.mulVec, dotProduct, ← sum_filter_add_sum_filter_not univ (· ∈ C),
        filter_univ_mem]
    simp only [split, mul_add, sum_add_distrib]
    congr 1
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul]
    rw [sum_eq_single_of_mem c hc]
    · rw [hL.left c hc c hc, ite_eq_left rfl, one_mul]
    · intro c' hc' hne
      rw [hL.left c hc c' hc', ite_eq_right hne.symm, zero_mul]
  have h1 : (PowerSeries.X : K⟦X⟧) ^ n ∣ ∑ i ∈ I, Lm c i * (Mm *ᵥ W) i :=
    dvd_sum fun i hi => (hvan i hi).mul_left _
  have h2 : (PowerSeries.X : K⟦X⟧) ^ n ∣
      ∑ i ∈ I, Lm c i * ∑ c' ∈ univ.filter (· ∉ C), Mm i c' * W c' :=
    dvd_sum fun i _ => (dvd_sum fun c' hc' => (hsupp c' (mem_filter.1 hc').2).mul_left _).mul_left _
  rw [key] at h1
  exact (dvd_add_left h2).1 h1

theorem coeff_phaseVec_apply (v : K⟦X⟧) (i : Fin f) (j : ℕ) :
    coeff j (phaseVec f v i) = coeff (j * f + i) v := by
  simp [phaseVec, phase]

/-- A series agrees with another below `n f` when their phases agree modulo `t ^ n`. -/
theorem coeff_eq_of_phase (f0 : 0 < f) (v w : K⟦X⟧) (n : ℕ)
    (h : ∀ i : Fin f, (PowerSeries.X : K⟦X⟧) ^ n ∣ phaseVec f v i - phaseVec f w i) {k : ℕ}
    (hk : k < n * f) : coeff k v = coeff k w := by
  have hj : k / f < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have := X_pow_dvd_iff.1 (h ⟨k % f, Nat.mod_lt _ f0⟩) (k / f) hj
  rw [map_sub, sub_eq_zero, coeff_phaseVec_apply, coeff_phaseVec_apply] at this
  have e : k / f * f + k % f = k := Nat.div_add_mod' k f
  simpa only [e] using this

end Identify

/-! ### The bits of composites on row outers -/

/-- A row of span `n`: the outer whose internal words vanish. -/
theorem exists_row {n : ℕ} (n0 : 0 < n) : ∃ R : Diagram, IsConnectedSkew R ∧ span R = n ∧
    ∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧ wordY R k = (if k = 0 then 1 else 0) := by
  set X' : ℕ → ℤ := fun k => if k = n then 1 else 0 with hX
  set Y' : ℕ → ℤ := fun k => if k = 0 then 1 else 0 with hY
  have ht : ∀ k < n, wordHeight X' Y' k = 1 := by
    intro k
    induction k with
    | zero =>
      intro h
      simp only [wordHeight_zero, hX, hY, ite_eq_left, ite_eq_right h.ne, sub_zero]
    | succ k ih =>
      intro h
      rw [wordHeight_succ, ih (by omega)]
      simp only [hX, hY, ite_eq_right h.ne, ite_eq_right k.succ_ne_zero, sub_self, add_zero]
  have closed : ClosedWord n X' Y' := by
    refine ⟨n0, by simp [hX, hY, n0.ne], by simp [hX, hY, n0.ne'], fun k _ _ => ?_,
      fun k hk => ?_, ?_⟩
    · simp only [hX, hY]
      constructor <;> split_ifs <;> simp
    · rw [ht k hk]
      norm_num
    · have e : n = (n - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [wordHeight_succ, ht _ (by omega), ← e]
      simp only [hX, hY, ite_eq_left, ite_eq_right n0.ne']
      norm_num
  obtain ⟨R, hR, sR, w, -⟩ := exists_connectedSkew_of_closedWord closed
  exact ⟨R, hR, sR, w⟩

/-- **The bits of the row composites of a mark.**  There are two slots `y`, `x` in the first window
such that in every composite of the mark on a row, below the period starts, the slot `x` is always
occupied, the slot `y` only in the first block, and every other slot is periodic with a value which
does not depend on the length of the row. -/
theorem row_bits (hP : PitchStatement) {χ : Chart} {A : Diagram} (hχ : χ.IsProperLegal)
    (hA : χ.IsChartOf A) {f : ℕ} (hf : χ.period = f) :
    ∃ (y x : Label × ℕ) (β : Label → ℕ → ℤ), y.2 ≤ χ.ω.width ∧ x.2 ≤ χ.ω.width ∧ y ≠ x ∧
      (∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → 2 ≤ n →
        (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧
          wordY R k = (if k = 0 then 1 else 0)) →
        (∀ l k, k < n * f → bit (χ.ω.compose R) l k
          = if (l, k % f) = y then (if k / f = 0 then 1 else 0)
            else if (l, k % f) = x then 1 else β l (k % f)) ∧
        diagramVariesSet (χ.ω.compose R) f ⊆ {y, x}) := by
  have hω := hχ.2.2.2
  obtain ⟨-, -, f2, hwf⟩ := chart_numbers hχ hA hf
  have f0 : 0 < f := by omega
  obtain ⟨R2, hR2, sR2, wR2⟩ := exists_row (n := 2) two_pos
  set χ2 : Chart := ⟨R2, χ.ω⟩ with hχ2
  have h2 : χ2.IsProperLegal := by
    exact ⟨hR2, (show 2 ≤ span R2 by omega).trans card_image_le, hχ.2.2.1, hω⟩
  have ch2 : χ2.IsChartOf χ2.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have C2 := hω.isConnectedSkew_compose hR2
  obtain ⟨s, t, hph, -, -, -, -, -⟩ :=
    exists_phases_of_charts hP h2 h2 rfl ch2 ch2 hf C2 C2 rfl
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  have hwZ : (χ.ω.widthZ : ℤ) = (χ.ω.width : ℤ) := rfl
  have sf : s < f := by omega
  have tf : t < f := by omega
  have sw : s ≤ χ.ω.width := by omega
  have tw : t ≤ χ.ω.width := by omega
  obtain ⟨y, x, yw, xw, yx, ports⟩ : ∃ y x : Label × ℕ, y.2 ≤ χ.ω.width ∧
      x.2 ≤ χ.ω.width ∧ y ≠ x ∧
      ∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → 2 ≤ n →
        (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧
          wordY R k = (if k = 0 then 1 else 0)) →
        ∀ j ≤ n, bit (χ.ω.compose R) y.1 (j * f + y.2) = (if j = 0 then 1 else 0) ∧
          bit (χ.ω.compose R) x.1 (j * f + x.2) = (if j = n then 0 else 1) := by
    have mixed := (MarkedInner.HasPhases.facts hω hph).2.2.2.1
    have flip : ∀ (j n : ℕ), (1 : ℤ) - (if j = n then 1 else 0) = if j = n then 0 else 1 :=
      fun j n => by split_ifs <;> rfl
    have PE : ∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → ∀ j ≤ n,
        PortEquations χ.ω.case (wordX (χ.ω.compose R)) (wordY (χ.ω.compose R)) f s t j
          (wordX R j) (wordY R j) := fun R n hR sR j hj =>
      compose_ports_words hω hf hph hR (by omega)
    cases hc : χ.ω.case
    · refine ⟨(.Y, t), (.X, s), tw, sw, by simp, fun R n hR sR n2 h j hj => ?_⟩
      have p := PE R n hR sR j hj
      rw [hc] at p
      obtain ⟨p1, p2⟩ := p
      obtain ⟨r1, r2⟩ := h j hj
      simp only [bit, SkewRestorationClock.Words.support, p1, p2, r1, r2, flip, and_self]
    · refine ⟨(.X, t), (.Y, s), tw, sw, by simp, fun R n hR sR n2 h j hj => ?_⟩
      have p := PE R n hR sR j hj
      rw [hc] at p
      obtain ⟨p1, p2⟩ := p
      obtain ⟨r1, r2⟩ := h j hj
      simp only [bit, SkewRestorationClock.Words.support, p1, p2, r1, r2, sub_sub_cancel, flip j n,
        and_self]
    · have st : s ≠ t := fun e => by
        rw [hc] at mixed
        exact mixed (by simp [AttachCase.IsMixed]) (by exact_mod_cast e)
      refine ⟨(.X, t), (.X, s), tw, sw, by simpa using st.symm, fun R n hR sR n2 h j hj => ?_⟩
      have p := PE R n hR sR j hj
      rw [hc] at p
      obtain ⟨p1, p2⟩ := p
      obtain ⟨r1, r2⟩ := h j hj
      simp only [bit, SkewRestorationClock.Words.support, p1, p2, r1, r2, sub_sub_cancel, flip j n,
        and_self]
    · have st : s ≠ t := fun e => by
        rw [hc] at mixed
        exact mixed (by simp [AttachCase.IsMixed]) (by exact_mod_cast e)
      refine ⟨(.Y, t), (.Y, s), tw, sw, by simpa using st.symm, fun R n hR sR n2 h j hj => ?_⟩
      have p := PE R n hR sR j hj
      rw [hc] at p
      obtain ⟨p1, p2⟩ := p
      obtain ⟨r1, r2⟩ := h j hj
      simp only [bit, SkewRestorationClock.Words.support, p1, p2, r1, r2, flip, and_self]
  -- the value of the other slots
  set β : Label → ℕ → ℤ := fun l r => bit (χ.ω.compose R2) l r with hβ
  have yf : y.2 < f := lt_of_le_of_lt yw hwf
  have xf : x.2 < f := lt_of_le_of_lt xw hwf
  refine ⟨y, x, β, yw, xw, yx, fun R n hR sR n2 h => ?_⟩
  set χR : Chart := ⟨R, χ.ω⟩ with hχR
  have hRl : χR.IsProperLegal := by
    exact ⟨hR, (show 2 ≤ span R by omega).trans card_image_le, hχ.2.2.1, hω⟩
  have chR : χR.IsChartOf χR.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have CR := hω.isConnectedSkew_compose hR
  have V2 : (diagramVariesSet (χ.ω.compose R) f).card ≤ 2 := by
    have := commonTemplate_of_charts hP hRl hRl rfl chR chR hf CR CR rfl
    exact this.card_variesSet_le
  have sQ : span (χ.ω.compose R) = n * f + χ.ω.width := by
    rw [span_compose_nat hω hf hR, sR]
  -- the two slots vary
  have nf : 2 * f ≤ n * f := Nat.mul_le_mul_right f n2
  have wordne : ∀ (l : Label) (i j : ℕ), bit (χ.ω.compose R) l i ≠ bit (χ.ω.compose R) l j →
      word (wordX (χ.ω.compose R)) (wordY (χ.ω.compose R)) l i
        ≠ word (wordX (χ.ω.compose R)) (wordY (χ.ω.compose R)) l j := by
    intro l i j h c
    refine h ?_
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, word] at c ⊢ <;> rw [c]
  have slot : ∀ (v : Label × ℕ), v.2 ≤ χ.ω.width → ∀ j, j ≤ n →
      bit (χ.ω.compose R) v.1 (j * f + v.2) ≠ bit (χ.ω.compose R) v.1 (0 * f + v.2) →
      v ∈ diagramVariesSet (χ.ω.compose R) f := by
    intro v vw j hj hne
    have vf : v.2 < f := lt_of_le_of_lt vw hwf
    have hjf : j * f ≤ n * f := Nat.mul_le_mul_right f hj
    refine mem_variesSet.2 ⟨vf, 0 * f + v.2, mem_range.2 (by omega), j * f + v.2,
      mem_range.2 (by omega), ?_, ?_, wordne _ _ _ hne.symm⟩
    · rw [zero_mul, zero_add, Nat.mod_eq_of_lt vf]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt vf]
  have vy : y ∈ diagramVariesSet (χ.ω.compose R) f := by
    refine slot y yw 1 (by omega) ?_
    rw [(ports R n hR sR n2 h 1 (by omega)).1, (ports R n hR sR n2 h 0 (by omega)).1,
      ite_eq_right one_ne_zero, ite_eq_left rfl]
    decide
  have vx : x ∈ diagramVariesSet (χ.ω.compose R) f := by
    refine slot x xw n le_rfl ?_
    rw [(ports R n hR sR n2 h n le_rfl).2, (ports R n hR sR n2 h 0 (by omega)).2,
      ite_eq_left rfl, ite_eq_right (by omega : ¬0 = n)]
    decide
  have Veq : diagramVariesSet (χ.ω.compose R) f = {y, x} := by
    refine (eq_of_subset_of_card_le (fun v hv => ?_) (by rw [card_pair yx]; exact V2)).symm
    rcases mem_insert.1 hv with rfl | hv
    · exact vy
    · rw [mem_singleton.1 hv]; exact vx
  refine ⟨fun l k hk => ?_, Veq.le⟩
  have hkf : k / f < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have ek : k / f * f + k % f = k := Nat.div_add_mod' k f
  have km : k % f < f := Nat.mod_lt _ f0
  split_ifs with c1 c2 c3
  · obtain ⟨b, -⟩ := ports R n hR sR n2 h (k / f) hkf.le
    obtain ⟨e1, e2⟩ := Prod.mk.inj (c1.trans (Prod.mk.eta).symm)
    rw [ite_eq_left c2, ← e1, ← e2, ek] at b
    exact b
  · obtain ⟨b, -⟩ := ports R n hR sR n2 h (k / f) hkf.le
    obtain ⟨e1, e2⟩ := Prod.mk.inj (c1.trans (Prod.mk.eta).symm)
    rw [ite_eq_right c2, ← e1, ← e2, ek] at b
    exact b
  · obtain ⟨-, b⟩ := ports R n hR sR n2 h (k / f) hkf.le
    rw [ite_eq_right hkf.ne] at b
    obtain ⟨e1, e2⟩ := Prod.mk.inj (c3.trans (Prod.mk.eta).symm)
    rw [← e1, ← e2, ek] at b
    exact b
  · have off : (l, k % f) ∉ diagramVariesSet (χ.ω.compose R) f := by
      rw [Veq, mem_insert, mem_singleton]
      exact not_or.2 ⟨c1, c3⟩
    have con := not_varies_iff.1 fun hc => off (mem_variesSet.2 ⟨km, hc⟩)
    have hk' : k ≤ span (χ.ω.compose R) := by omega
    have r' : k % f ≤ span (χ.ω.compose R) := (Nat.mod_le _ _).trans hk'
    have w1 := con k (k % f) hk' r' rfl (Nat.mod_mod _ _)
    have f2n : f ≤ span (χ.ω.compose R2) := by
      rw [span_compose_nat hω hf hR2, sR2]
      omega
    have w2 := word_eq_of_lt_period hω hR hR2 (IsTranslate.symm ⟨0, SkewGluing.translate_zero.symm⟩)
      (IsTranslate.symm ⟨0, SkewGluing.translate_zero.symm⟩) hf km (F := χ.ω.compose R)
      (G := χ.ω.compose R2) (by omega) (by omega) l
    have w3 := w1.trans w2
    change bit (χ.ω.compose R) l k = bit (χ.ω.compose R2) l (k % f)
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, word] at w3 ⊢ <;> rw [w3]

/-! ### The signal of a row composite is the strip signal -/

section Signal

variable {f : ℕ}

theorem dvd_phaseVec {K : Type*} [Field K] (g : K⟦X⟧) (n : ℕ)
    (h : (PowerSeries.X : K⟦X⟧) ^ (n * f) ∣ g) (i : Fin f) :
    (PowerSeries.X : K⟦X⟧) ^ n ∣ phaseVec f g i := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  rw [coeff_phaseVec_apply]
  refine h _ ?_
  have : (j + 1) * f ≤ n * f := Nat.mul_le_mul_right f hj
  have := i.isLt
  rw [add_mul, one_mul] at *
  omega

theorem coeff_phaseVec_monomial {K : Type*} [Field K] (s i : Fin f) (j : ℕ) :
    coeff j (phaseVec f ((PowerSeries.X : K⟦X⟧) ^ (s : ℕ)) i)
      = if j = 0 ∧ i = s then 1 else 0 := by
  rw [coeff_phaseVec_apply, coeff_X_pow]
  refine if_congr ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
  · have f0 : 0 < f := lt_of_le_of_lt (Nat.zero_le _) s.isLt
    have j0 : j = 0 := by
      by_contra c
      have : 1 * f ≤ j * f := Nat.mul_le_mul_right f (Nat.pos_of_ne_zero c)
      have := s.isLt
      omega
    exact ⟨j0, Fin.ext (by rw [j0, zero_mul, zero_add] at h; exact h)⟩
  · rw [h1, h2, zero_mul, zero_add]

variable {Lm : Matrix (Fin f) (Fin f) LambdaField⟦X⟧} {C I : Finset (Fin f)}

/-- A signal supported on the columns `C` and on a restored input seat `s`, whose values are tested
on the rows `I`, is a multiple of the cyclic signal. -/
theorem eq_cycSig_of_supported (f0 : 0 < f) (hL : IsPaddedInverse (phaseMat f jtSeries) Lm C I)
    {s : Fin f} (_hs : s ∉ C) (v : LambdaField⟦X⟧) (n : ℕ)
    (supp : ∀ k < n * f, coeff k v ≠ 0 → (∃ c ∈ C, (c : ℕ) = k % f) ∨ k = s)
    (tests : ∀ i ∈ I, ∀ j < n, coeff (j * f + i) (jtSeries * v) = 0) :
    ∀ k < n * f, coeff k v = coeff k (PowerSeries.C (coeff s v) * cycSig Lm jtSeries s) := by
  intro k hk
  refine coeff_eq_of_phase f0 _ _ n (fun c => ?_) hk
  set a := coeff s v with ha
  set W : Fin f → LambdaField⟦X⟧ := phaseVec f v - PowerSeries.C a • phaseVec f
    (cycSig Lm jtSeries s) with hW
  have e : ∀ i, phaseVec f (PowerSeries.C a * cycSig Lm jtSeries s) i
      = PowerSeries.C a * phaseVec f (cycSig Lm jtSeries s) i := fun i => by
    ext j
    rw [coeff_phaseVec_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_phaseVec_apply]
  rw [e, show phaseVec f v c - PowerSeries.C a * phaseVec f (cycSig Lm jtSeries s) c = W c by
    simp [hW]]
  refine phase_unique hL W n (fun i hi => ?_) (fun i hi => ?_) c
  · rw [X_pow_dvd_iff]
    intro j hj
    have L0 : (Lm *ᵥ (phaseMat f jtSeries *ᵥ phaseVec f ((PowerSeries.X :
        LambdaField⟦X⟧) ^ (s : ℕ)))) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact sum_eq_zero fun m _ => by rw [hL.row_eq_zero i hi m, zero_mul]
    simp only [hW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, phaseVec_cycSig, L0, sub_zero,
      map_sub, PowerSeries.coeff_C_mul, coeff_phaseVec_monomial]
    rw [coeff_phaseVec_apply]
    have jk : j * f + (i : ℕ) < n * f := by
      have : (j + 1) * f ≤ n * f := Nat.mul_le_mul_right f hj
      have := i.isLt
      rw [add_mul, one_mul] at *
      omega
    by_cases h : j = 0 ∧ i = s
    · rw [ite_eq_left h, mul_one, h.1, h.2, zero_mul, zero_add, ha, sub_self]
    rw [ite_eq_right h, mul_zero, sub_zero]
    by_contra c0
    rcases supp _ jk c0 with ⟨c', hc', e'⟩ | e'
    · refine hi ?_
      have : c' = i := Fin.ext (by
        rw [e', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])
      exact this ▸ hc'
    · have h1 := coeff_phaseVec_monomial (K := LambdaField) s i j
      rw [coeff_phaseVec_apply, coeff_X_pow, ite_eq_left e', ite_eq_right h] at h1
      exact one_ne_zero h1
  · have hv : (phaseMat f jtSeries *ᵥ phaseVec f (cycSig Lm jtSeries s)) i = 0 := by
      rw [phaseVec_cycSig, mulVec_sub, Pi.sub_apply, ML_mulVec hL _ hi, sub_self]
    have e1 : phaseMat f jtSeries *ᵥ W = phaseVec f (jtSeries * v)
        - PowerSeries.C a • (phaseMat f jtSeries *ᵥ phaseVec f (cycSig Lm jtSeries s)) := by
      rw [hW, mulVec_sub, mulVec_smul, phaseVec_mul]
    rw [e1, Pi.sub_apply, Pi.smul_apply, hv, smul_zero, sub_zero, X_pow_dvd_iff]
    intro j hj
    rw [coeff_phaseVec_apply]
    exact tests i hi j hj

/-- The same with a restored output seat `r`: the test at the seat in the first block is missing. -/
theorem eq_cycSigOut_of_supported (f0 : 0 < f)
    (hL : IsPaddedInverse (phaseMat f jtSeries) Lm C I) {r : Fin f} (_hr : r ∈ I)
    (v : LambdaField⟦X⟧) (n : ℕ)
    (supp : ∀ k < n * f, coeff k v ≠ 0 → ∃ c ∈ C, (c : ℕ) = k % f)
    (tests : ∀ i ∈ I, ∀ j < n, ¬(j = 0 ∧ i = r) → coeff (j * f + i) (jtSeries * v) = 0) :
    ∀ k < n * f, coeff k v
      = coeff k (PowerSeries.C (coeff r (jtSeries * v)) * cycSigOut Lm r) := by
  intro k hk
  refine coeff_eq_of_phase f0 _ _ n (fun c => ?_) hk
  set a := coeff r (jtSeries * v) with ha
  set W : Fin f → LambdaField⟦X⟧ := phaseVec f v - PowerSeries.C a • phaseVec f
    (cycSigOut Lm r) with hW
  have e : ∀ i, phaseVec f (PowerSeries.C a * cycSigOut Lm r) i
      = PowerSeries.C a * phaseVec f (cycSigOut Lm r) i := fun i => by
    ext j
    rw [coeff_phaseVec_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_phaseVec_apply]
  rw [e, show phaseVec f v c - PowerSeries.C a * phaseVec f (cycSigOut Lm r) c = W c by
    simp [hW]]
  refine phase_unique hL W n (fun i hi => ?_) (fun i hi => ?_) c
  · rw [X_pow_dvd_iff]
    intro j hj
    have L0 : (Lm *ᵥ Pi.single r (1 : LambdaField⟦X⟧)) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact sum_eq_zero fun m _ => by rw [hL.row_eq_zero i hi m, zero_mul]
    simp only [hW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, phaseVec_cycSigOut, L0, mul_zero,
      sub_zero, coeff_phaseVec_apply]
    have jk : j * f + (i : ℕ) < n * f := by
      have : (j + 1) * f ≤ n * f := Nat.mul_le_mul_right f hj
      have := i.isLt
      rw [add_mul, one_mul] at *
      omega
    by_contra c0
    obtain ⟨c', hc', e'⟩ := supp _ jk c0
    refine hi ?_
    have : c' = i := Fin.ext (by
      rw [e', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])
    exact this ▸ hc'
  · have hv : (phaseMat f jtSeries *ᵥ phaseVec f (cycSigOut Lm r)) i
        = Pi.single (M := fun _ => LambdaField⟦X⟧) r 1 i := by
      rw [phaseVec_cycSigOut, ML_mulVec hL _ hi]
    have e1 : phaseMat f jtSeries *ᵥ W = phaseVec f (jtSeries * v)
        - PowerSeries.C a • (phaseMat f jtSeries *ᵥ phaseVec f (cycSigOut Lm r)) := by
      rw [hW, mulVec_sub, mulVec_smul, phaseVec_mul]
    rw [e1, Pi.sub_apply, Pi.smul_apply, hv, smul_eq_mul, X_pow_dvd_iff]
    intro j hj
    rw [map_sub, PowerSeries.coeff_C_mul, coeff_phaseVec_apply]
    by_cases h : j = 0 ∧ i = r
    · rw [h.1, h.2, Pi.single_eq_same, zero_mul, zero_add, coeff_zero_one, mul_one, ha, sub_self]
    rw [tests i hi j hj h, zero_sub, neg_eq_zero]
    by_cases ir : i = r
    · have j0 : j ≠ 0 := fun c => h ⟨c, ir⟩
      rw [ir, Pi.single_eq_same, coeff_one, ite_eq_right j0, mul_zero]
    · rw [Pi.single_eq_of_ne ir, map_zero, mul_zero]

end Signal

/-- The finite data of the strip `S` are those of the composite `F`. -/
def StripData {f : ℕ} (S : AnyStrip LambdaField f jtSeries) (F : Diagram) : Prop :=
  S.U = unitU (Prof.span (cellProfile F).2) (Prof.properPaddedInverse (cellProfile F).2)
      jtSeries ∧
    IsPaddedInverse (phaseMat f jtSeries) S.L (neutralC (cellProfile F).2 f)
      (neutralI (cellProfile F).2 f)

/-- **The strip of a mark.**  There is a strip `S` of period `f` such that every composite of the
mark on a row carries a nonzero multiple of the strip signal below its period starts. -/
theorem exists_strip_signal (hP : PitchStatement) {χ : Chart} {A : Diagram}
    (hχ : χ.IsProperLegal) (hA : χ.IsChartOf A) {f : ℕ} (hf : χ.period = f) {R2 : Diagram}
    (hR2 : IsConnectedSkew R2) (sR2 : span R2 = 2)
    (wR2 : ∀ k ≤ 2, wordX R2 k = (if k = 2 then 1 else 0) ∧
      wordY R2 k = (if k = 0 then 1 else 0)) :
    ∃ S : AnyStrip LambdaField f jtSeries, StripData S (χ.ω.compose R2) ∧
      IsCycSignal S.L jtSeries S.û ∧
      (∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → 2 ≤ n →
        (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧
          wordY R k = (if k = 0 then 1 else 0)) →
        ∀ (hQ : IsConnectedSkew (χ.ω.compose R)), ∃ c : HField, c ≠ 0 ∧
          ∀ k < n * f, uA hQ k = c * coeff k S.û) ∧
      ∀ o, ¬f ∣ o → coeff o (cycApply (cycProj S.L jtSeries S.û) 1) = 0 := by
  have hω := hχ.2.2.2
  obtain ⟨-, -, f2, hwf⟩ := chart_numbers hχ hA hf
  have f0 : 0 < f := by omega
  obtain ⟨y, x, β, yw, xw, yx, row⟩ := row_bits hP hχ hA hf
  have yf : y.2 < f := lt_of_le_of_lt yw hwf
  have hB2 := hω.isConnectedSkew_compose hR2
  have sB2 : span (χ.ω.compose R2) = 2 * f + χ.ω.width := by
    rw [span_compose_nat hω hf hR2, sR2]
  obtain ⟨bits2, V2⟩ := row R2 2 hR2 sR2 le_rfl wR2
  obtain ⟨S, SU, hL⟩ := anyStrip_exists hB2 f2 hwf sB2
    (le_trans (card_le_card V2) (by rw [card_pair yx]))
  -- the periodic values
  set γ : Label → ℕ → ℤ := fun l r => if (l, r) = y then 0
    else if (l, r) = x then 1 else β l r with hγ
  set C := neutralC (cellProfile (χ.ω.compose R2)).2 f with hC
  set I := neutralI (cellProfile (χ.ω.compose R2)).2 f with hI
  have G : ∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → 2 ≤ n →
      (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧ wordY R k = (if k = 0 then 1 else 0)) →
      ∀ l k, k < n * f → bit (χ.ω.compose R) l k
        = if (l, k % f) = y ∧ k < f then 1 else γ l (k % f) := by
    intro R n hR sR n2 wR l k hk
    rw [(row R n hR sR n2 wR).1 l k hk]
    have kf : k / f = 0 ↔ k < f := by
      rw [Nat.div_eq_zero_iff]
      exact ⟨fun h => h.resolve_left f0.ne', Or.inr⟩
    by_cases c1 : (l, k % f) = y
    · by_cases c2 : k < f
      · rw [ite_eq_left c1, ite_eq_left (kf.2 c2), ite_eq_left ⟨c1, c2⟩]
      · rw [ite_eq_left c1, ite_eq_right (mt kf.1 c2), ite_eq_right (show ¬((l, k % f) = y ∧ k <
        f) from fun h => c2 h.2)]
        simp only [hγ, ite_eq_left c1]
    · rw [ite_eq_right c1, ite_eq_right (show ¬((l, k % f) = y ∧ k < f) from fun h => c1 h.1)]
      simp only [hγ, ite_eq_right c1]
  have G2 : ∀ l (i : Fin f), bit (χ.ω.compose R2) l (f + i) = γ l i := by
    intro l i
    have hk : f + (i : ℕ) < 2 * f := by have := i.isLt; omega
    rw [G R2 2 hR2 sR2 le_rfl wR2 l _ hk, ite_eq_right (fun h => by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
  have memC : ∀ i : Fin f, i ∈ C ↔ γ .Y i = 1 := by
    intro i
    rw [← G2 .Y i, hC]
    unfold neutralC
    rw [mem_filter, ← wordY_cellProfile hB2]
    simp [bit, SkewRestorationClock.Words.support]
  have memI : ∀ i : Fin f, i ∈ I ↔ γ .X i = 0 := by
    intro i
    rw [← G2 .X i, hI]
    unfold neutralI
    rw [mem_filter, ← wordX_cellProfile hB2]
    simp only [mem_univ, true_and, bit, SkewRestorationClock.Words.support]
    omega
  -- the support and the tests of a row composite
  have facts : ∀ (R : Diagram) (n : ℕ) (hR : IsConnectedSkew R), span R = n → 2 ≤ n →
      (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧ wordY R k = (if k = 0 then 1 else 0)) →
      ∀ (hQ : IsConnectedSkew (χ.ω.compose R)),
        (∀ k < n * f, uA hQ k ≠ 0 ↔ bit (χ.ω.compose R) .Y k = 1) ∧
        (∀ k < n * f, bit (χ.ω.compose R) .X k = 0 →
          coeff k (jtSeries * PowerSeries.mk (uA hQ)) = 0) := by
    intro R n hR sR n2 wR hQ
    have sQ : span (χ.ω.compose R) = n * f + χ.ω.width := by
      rw [span_compose_nat hω hf hR, sR]
    refine ⟨fun k hk => ?_, fun k hk h0 => ?_⟩
    · rw [uA_ne_zero_iff hQ]
      simp only [boundaryY, mem_filter, mem_range, bit, SkewRestorationClock.Words.support]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    · have hX : k ∈ boundaryX (χ.ω.compose R) := by
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        simp only [bit, SkewRestorationClock.Words.support] at h0
        omega
      have h := vA_test hQ hX (by omega)
      unfold vA heat at h
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h,
        ← sum_range_reflect (fun j => hK (k - j) * uA hQ j) (k + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have c : coeff j jtSeries = hK j := by
        rw [jtSeries, coeff_mk, SkewGluing.hh_natCast]
        rfl
      rw [c, coeff_mk, show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
  -- the strip signal
  have cyc := S.isCycSignal
  have û0 := S.û_const_ne f0
  have a0 := S.a_ne f0
  have agree2 : ∀ k < 2 * f, uA hB2 k = S.a * coeff k S.û := by
    intro k hk
    rw [uA_eq_coeff_diagU hB2 (by omega), ← S.U_eq f0 k hk, SU]
    rfl
  obtain ⟨supp2, test2⟩ := facts R2 2 hR2 sR2 le_rfl wR2 hB2
  -- the seat of the strip
  set s : Fin f := ⟨y.2, yf⟩ with hs
  have ymod : ∀ k, (Label.Y, k % f) = y → y.1 = .Y ∧ k % f = y.2 := fun k h => by
    rw [← h]
    exact ⟨rfl, rfl⟩
  have kind : (y.1 = .Y ∧ s ∉ C ∧ S.û = cycSig S.L jtSeries s) ∨
      (y.1 = .X ∧ s ∈ I ∧ S.û = cycSigOut S.L s) := by
    have colzero : ∀ s' : Fin f, s' ∈ C → cycSig S.L jtSeries s' = 0 := by
      intro s' hs'
      have h : S.L *ᵥ (phaseMat f jtSeries *ᵥ phaseVec f ((PowerSeries.X :
          LambdaField⟦X⟧) ^ (s' : ℕ)))
          = phaseVec f ((PowerSeries.X : LambdaField⟦X⟧) ^ (s' : ℕ)) := by
        have e : phaseVec f ((PowerSeries.X : LambdaField⟦X⟧) ^ (s' : ℕ)) = Pi.single s' 1 := by
          funext i
          ext j
          rw [coeff_phaseVec_monomial]
          by_cases c : i = s'
          · rw [c, Pi.single_eq_same, coeff_one]
            simp
          · rw [Pi.single_eq_of_ne c, map_zero, ite_eq_right (fun h => c h.2)]
        rw [e]
        funext c
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct_single, mul_one]
        by_cases hc : c ∈ C
        · rw [Matrix.mul_apply, ← sum_subset (subset_univ I)
            (fun i _ hi => by rw [hL.col_eq_zero c i hi, zero_mul]), hL.left c hc s' hs',
            Pi.single_apply]
        · rw [Matrix.mul_apply, sum_eq_zero (fun i _ => by rw [hL.row_eq_zero c hc i, zero_mul]),
            Pi.single_eq_of_ne (fun h => hc (by rw [h]; exact hs'))]
      apply phaseVec_injective f0
      rw [phaseVec_cycSig, h, sub_self]
      funext i
      ext j
      simp [phaseVec, phase]
    have coefS : ∀ s' : Fin f, s' ∉ C → coeff s' (cycSig S.L jtSeries s') = 1 := by
      intro s' hs'
      have h := congrArg (coeff 0) (congrFun (phaseVec_cycSig S.L jtSeries s') s')
      rw [coeff_phaseVec_apply, zero_mul, zero_add, Pi.sub_apply, map_sub,
        coeff_phaseVec_monomial, ite_eq_left ⟨rfl, rfl⟩] at h
      rw [h, sub_eq_self]
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_eq_zero (fun m _ => by rw [hL.row_eq_zero s' hs' m, zero_mul]), map_zero]
    have inpcase : ∀ s' : Fin f, S.û = cycSig S.L jtSeries s' →
        s' ∉ C ∧ (γ .Y s' = 1 ∨ (Label.Y, (s' : ℕ)) = y) := by
      intro s' e
      have nC : s' ∉ C := fun c => û0 (by rw [e, colzero s' c, map_zero])
      refine ⟨nC, ?_⟩
      have lt : (s' : ℕ) < 2 * f := by have := s'.isLt; omega
      have h1 : uA hB2 s' ≠ 0 := by
        rw [agree2 _ lt, e, coefS s' nC, mul_one]
        exact a0
      have h2 := (supp2 _ lt).1 h1
      rw [G R2 2 hR2 sR2 le_rfl wR2 .Y _ lt, Nat.mod_eq_of_lt s'.isLt] at h2
      split_ifs at h2 with c
      · exact Or.inr c.1
      · exact Or.inl h2
    have out0 : ∀ r' : Fin f, ∀ s' : Fin f, s' ∉ C → coeff s' (cycSigOut S.L r') = 0 := by
      intro r' s' hs'
      have h := congrArg (coeff 0) (congrFun (phaseVec_cycSigOut S.L r') s')
      rw [coeff_phaseVec_apply, zero_mul, zero_add] at h
      rw [h]
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_eq_zero (fun m _ => by rw [hL.row_eq_zero s' hs' m, zero_mul]), map_zero]
    have outI : ∀ r' : Fin f, S.û = cycSigOut S.L r' → r' ∈ I := by
      intro r' e
      by_contra c
      refine û0 ?_
      have : cycSigOut S.L r' = 0 := by
        apply phaseVec_injective f0
        rw [phaseVec_cycSigOut]
        funext i
        have h0 : phaseVec f (0 : LambdaField⟦X⟧) i = 0 := by
          ext j
          simp [phaseVec, phase]
        rw [h0]
        simp only [Matrix.mulVec, dotProduct_single, mul_one]
        exact hL.col_eq_zero i r' c
      rw [e, this, map_zero]
    -- a case analysis on the kind of the strip
    have shape : (∃ s' : Fin f, S.û = cycSig S.L jtSeries s') ∨
        ∃ r' : Fin f, S.û = cycSigOut S.L r' := by
      cases S with
      | inp S' => exact Or.inl ⟨S'.s, rfl⟩
      | out S' => exact Or.inr ⟨S'.r, rfl⟩
    have y1 : y.1 = .Y ∨ y.1 = .X := by cases y.1 <;> simp
    rcases y1 with y1 | y1
    · have sC : s ∉ C := by
        rw [memC]
        have : (Label.Y, (s : ℕ)) = y := Prod.ext y1.symm rfl
        simp [hγ, this]
      refine Or.inl ⟨y1, sC, ?_⟩
      rcases shape with ⟨s', e⟩ | ⟨r', e⟩
      · obtain ⟨nC, h | h⟩ := inpcase s' e
        · exact absurd ((memC s').2 h) nC
        rw [e, show s' = s from Fin.ext (by rw [hs]; exact congrArg Prod.snd h)]
      · exfalso
        have lt : y.2 < 2 * f := by omega
        have h1 : uA hB2 y.2 ≠ 0 := by
          refine (supp2 _ lt).2 ?_
          rw [G R2 2 hR2 sR2 le_rfl wR2 .Y _ lt, Nat.mod_eq_of_lt yf,
            ite_eq_left ⟨Prod.ext y1.symm rfl, yf⟩]
        refine h1 ?_
        rw [agree2 _ lt, e, show y.2 = (s : ℕ) from rfl, out0 r' s sC, mul_zero]
    · have nY : ∀ k : ℕ, (Label.Y, k) ≠ y := fun k h => by
        rw [← h] at y1
        exact absurd y1 (by simp)
      rcases shape with ⟨s', e⟩ | ⟨r', e⟩
      · obtain ⟨nC, h | h⟩ := inpcase s' e
        · exact absurd ((memC s').2 h) nC
        exact absurd h (nY _)
      have rI := outI r' e
      have lt : (r' : ℕ) < 2 * f := by have := r'.isLt; omega
      have one : coeff r' (jtSeries * cycSigOut S.L r') = 1 := by
        have h : phaseVec f (jtSeries * cycSigOut S.L r') r' = 1 := by
          rw [phaseVec_mul, phaseVec_cycSigOut, ML_mulVec hL _ rI, Pi.single_eq_same]
        have := congrArg (coeff 0) h
        rwa [coeff_phaseVec_apply, zero_mul, zero_add, coeff_zero_one] at this
      have nz : coeff r' (jtSeries * PowerSeries.mk (uA hB2)) ≠ 0 := by
        have : coeff r' (jtSeries * PowerSeries.mk (uA hB2))
            = S.a * coeff r' (jtSeries * cycSigOut S.L r') := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, mul_sum]
          refine sum_congr rfl fun z hz => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hz
          rw [coeff_mk, agree2 _ (by omega), e]
          ring
        rw [this, one, mul_one]
        exact a0
      have bX : bit (χ.ω.compose R2) .X r' = 1 := by
        have : bit (χ.ω.compose R2) .X r' = 0 ∨ bit (χ.ω.compose R2) .X r' = 1 := by
          have := (closedWord_wordX_wordY hB2).binary_le (k := r') (by omega)
          simp only [bit, SkewRestorationClock.Words.support]
          omega
        rcases this with h | h
        · exact absurd (test2 _ lt h) nz
        · exact h
      have ry : (Label.X, (r' : ℕ)) = y := by
        rw [G R2 2 hR2 sR2 le_rfl wR2 .X _ lt, Nat.mod_eq_of_lt r'.isLt] at bX
        split_ifs at bX with c
        · exact c.1
        rw [(memI r').1 rI] at bX
        exact absurd bX zero_ne_one
      have rs : r' = s := Fin.ext (by rw [hs]; exact congrArg Prod.snd ry)
      exact Or.inr ⟨y1, rs ▸ rI, rs ▸ e⟩
  refine ⟨S, ⟨SU, hL⟩, cyc, fun R n hR sR n2 wR hQ => ?_, fun o ho => ?_⟩
  · obtain ⟨supp, test⟩ := facts R n hR sR n2 wR hQ
    have n0 : 0 < n * f := Nat.mul_pos (by omega) f0
    have finish : ∀ c : HField, (∀ k < n * f, uA hQ k = c * coeff k S.û) →
        ∃ c : HField, c ≠ 0 ∧ ∀ k < n * f, uA hQ k = c * coeff k S.û := by
      intro c h
      refine ⟨c, fun c0 => ?_, h⟩
      have := h 0 n0
      rw [uA_zero, c0, zero_mul] at this
      exact one_ne_zero this
    have suppC : ∀ k < n * f, coeff k (PowerSeries.mk (uA hQ)) ≠ 0 →
        (∃ c ∈ C, (c : ℕ) = k % f) ∨ ((Label.Y, k % f) = y ∧ k < f) := by
      intro k hk h
      rw [coeff_mk] at h
      have h1 := (supp k hk).1 h
      rw [G R n hR sR n2 wR .Y k hk] at h1
      split_ifs at h1 with c
      · exact Or.inr c
      · exact Or.inl ⟨⟨k % f, Nat.mod_lt _ f0⟩, (memC _).2 h1, rfl⟩
    have testI : ∀ i ∈ I, ∀ j < n, ((Label.X, (i : ℕ)) = y → j ≠ 0) →
        coeff (j * f + i) (jtSeries * PowerSeries.mk (uA hQ)) = 0 := by
      intro i hi j hj hne
      have jk : j * f + (i : ℕ) < n * f := by
        have : (j + 1) * f ≤ n * f := Nat.mul_le_mul_right f hj
        have := i.isLt
        rw [add_mul, one_mul] at *
        omega
      refine test _ jk ?_
      have m : (j * f + (i : ℕ)) % f = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      rw [G R n hR sR n2 wR .X _ jk, m, ite_eq_right, (memI i).1 hi]
      rintro ⟨h1, h2⟩
      refine hne h1 (Nat.eq_zero_of_not_pos fun c => ?_)
      have : 1 * f ≤ j * f := Nat.mul_le_mul_right f c
      omega
    rcases kind with ⟨y1, sC, e⟩ | ⟨y1, sI, e⟩
    · have h := eq_cycSig_of_supported f0 hL sC (PowerSeries.mk (uA hQ)) n
        (fun k hk h => (suppC k hk h).imp id fun c => by
          have h2 := congrArg Prod.snd c.1
          rw [Nat.mod_eq_of_lt c.2] at h2
          exact h2)
        (fun i hi j hj => testI i hi j hj fun c => by
          rw [← c] at y1
          exact absurd y1 (by simp))
      refine finish (coeff (s : ℕ) (PowerSeries.mk (uA hQ))) fun k hk => ?_
      rw [← coeff_mk k (uA hQ), h k hk, PowerSeries.coeff_C_mul, e]
    · have h := eq_cycSigOut_of_supported f0 hL sI (PowerSeries.mk (uA hQ)) n
        (fun k hk h => (suppC k hk h).resolve_right fun c => by
          have h2 := congrArg Prod.fst c.1
          rw [y1] at h2
          exact absurd h2 (by simp))
        (fun i hi j hj hne => testI i hi j hj fun c j0 => hne ⟨j0, Fin.ext (by
          rw [hs]; exact congrArg Prod.snd c)⟩)
      refine finish (coeff (s : ℕ) (jtSeries * PowerSeries.mk (uA hQ))) fun k hk => ?_
      rw [← coeff_mk k (uA hQ), h k hk, PowerSeries.coeff_C_mul, e]
  · -- the projection of the input one is scalar
    have o0 : o ≠ 0 := fun h => ho (h ▸ dvd_zero f)
    have uinv : PowerSeries.constantCoeff S.û ≠ 0 := û0
    have app : cycApply (cycProj S.L jtSeries S.û) 1
        = S.û⁻¹ * ofPhases f (S.L *ᵥ phaseVec f (jtSeries * S.û)) := by
      have key : ∀ (g : LambdaField⟦X⟧) (w : Fin f → LambdaField⟦X⟧),
          phaseMat f g *ᵥ w = phaseVec f (g * ofPhases f w) := fun g w => by
        rw [phaseVec_mul, show phaseVec f (ofPhases f w) = w from funext fun i => phase_ofPhases
          w i]
      unfold cycApply cycProj
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← phaseVec_mul, mul_one, key,
        ofPhases_phaseVec f0]
    rcases kind with ⟨-, sC, eu⟩ | ⟨-, sI, eu⟩
    · have z : S.L *ᵥ phaseVec f (jtSeries * S.û) = 0 := by
        funext c
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ I
        · have : phaseVec f (jtSeries * S.û) i = 0 := by
            rw [eu, phaseVec_mul, phaseVec_cycSig, mulVec_sub, Pi.sub_apply, ML_mulVec hL _ hi,
              sub_self]
          rw [this, mul_zero]
        · rw [hL.col_eq_zero c i hi, zero_mul]
      have z' : ofPhases f (0 : Fin f → LambdaField⟦X⟧) = 0 := by
        ext d
        simp [ofPhases]
      rw [app, z, z', mul_zero, map_zero]
    · have z : S.L *ᵥ phaseVec f (jtSeries * S.û) = phaseVec f S.û := by
        have h1 : ∀ i ∈ I, phaseVec f (jtSeries * S.û) i
            = Pi.single (M := fun _ => LambdaField⟦X⟧) s 1 i := fun i hi => by
          rw [eu, phaseVec_mul, phaseVec_cycSigOut, ML_mulVec hL _ hi]
        have e2 : phaseVec f S.û = S.L *ᵥ Pi.single s 1 := by rw [eu, phaseVec_cycSigOut]
        rw [e2]
        funext c
        simp only [Matrix.mulVec, dotProduct]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I
        · rw [h1 i hi]
        · rw [hL.col_eq_zero c i hi, zero_mul, zero_mul]
      rw [app, z, ofPhases_phaseVec f0, PowerSeries.inv_mul_cancel _ uinv, coeff_one,
        ite_eq_right o0]

end SkewExistenceAyb.Grids
