/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid
import SkewExistenceAyb.Induction.Lift
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The later case of the smaller grid

In the later case of `lem:smaller-grid` the two words are composites of outers `D`, `E` through one
mark of pitch `f`, a proper divisor of `p`.  The outers have divisor `p / f`.  Unless one is the
turn of the other, they are a shorter nonrotation, so induction on the span gives them a template
at `p / f`, which lifts to a template at `p`.  So only turned outers are left, and
`lem:smaller-grid`
follows from its earlier case and the exact grid for turns at smaller spans.  The turned
outers are treated in `Doubled.lean`.

**Differs from the paper's route.**  The paper doubles the outers in every instance; here the
induction is applied to the outers themselves whenever they are not turns of one another.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification MvPolynomial
open SkewExistenceAyb.Induction PowerSeries Finset

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem al_translate {A B : Diagram} (hA : IsConnectedSkew A) (h : IsTranslate A B) :
    ∀ l, ∀ k ≤ span A, al B l k = al A l k := by
  obtain ⟨v, rfl⟩ := h
  intro l k hk
  cases l <;> simp only [al, SkewRestorationClock.Words.support]
  · rw [wordX_translate hA v hk]
  · rw [wordY_translate hA v hk]

/-- A relation `U_G = S U_F` below the span determines the ratio below the span. -/
theorem coeff_ratio_of_mul {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (T : PowerSeries HField) (h : ∀ k < span F, uA hG k = coeff k (T * mk (uA hF))) :
    ∀ i < span F, coeff i (ratio hF hG) = coeff i T := by
  have hdvd : (X : PowerSeries HField) ^ span F ∣ ratio hF hG - T := by
    have h1 : (X : PowerSeries HField) ^ span F ∣ (ratio hF hG - T) * mk (uA hF) := by
      rw [X_pow_dvd_iff]
      intro k hk
      rw [sub_mul, ratio_mul, map_sub, coeff_mk, h k hk, sub_self]
    have h2 : mk (uA hF) * (mk (uA hF))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have := h1.mul_right (mk (uA hF))⁻¹
    rwa [mul_assoc, h2, mul_one] at this
  intro i hi
  have := X_pow_dvd_iff.1 hdvd i hi
  rwa [map_sub, sub_eq_zero] at this

/-- **The quotient of the parents is the specialized ratio of the outers.**  `U_G = S (z^f) U_F`
below the span, `S` has the zeros of the ratio of the
outers, and equal inputs of the outers give equal inputs below the span. -/
theorem outers_quotient (hP : PitchStatement) (hfaith : FaithfulCompositionStatement)
    {χ χ' : Chart} {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chF : χ.IsChartOf F)
    (chG : χ'.IsChartOf G) (h : cellSchur F = cellSchur G) {f : ℕ} (hf : χ.period = f)
    (f0 : f ≠ 0) :
    cellSchur χ.D = cellSchur χ'.D ∧ ∃ S : PowerSeries HField,
      (∀ k < span F, coeff k (ratio hF hG) = coeff k (expand f f0 S)) ∧
      (∀ j, coeff j S = 0 ↔ coeff j (ratio hχ.1 hχ'.1) = 0) ∧
      (uA hχ.1 = uA hχ'.1 → S = 1) := by
  have co := cellSchur_outer_eq hfaith hχ hχ' hω chF chG h
  obtain ⟨w, pY, pX, hwf, -, -, hspanF, -, Fr, -, -⟩ := exists_frame hP hχ chF hf
  have sD' : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 co).1.symm
  have sG : span G = span χ.D * f + w := (coequal_invariants hF hG h).1.symm.trans hspanF
  have reads : ∀ (P Q : Diagram), IsConnectedSkew Q → span Q = span χ.D →
      IsTranslate (χ.ω.compose Q) P →
      (∀ j ≤ span χ.D, al P pY.1 (j * f + pY.2) = al Q .Y j ∧
        al P pX.1 (j * f + pX.2) = al Q .X j) ∧
      ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ span χ.D * f + w, k % f = r →
        al P l k = al F l r ∧ al F l k = al F l r := by
    intro P Q hQ sQ tr
    obtain ⟨sC, hC, port, off⟩ := Fr.comp Q hQ sQ
    have t := al_translate hC tr
    refine ⟨fun j hj => ?_, fun l r hr nY nX k hk hkr => ?_⟩
    · have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose Q) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        omega
      exact ⟨(t _ _ (le pY Fr.leY)).trans (port j hj).1,
        (t _ _ (le pX Fr.leX)).trans (port j hj).2⟩
    · exact ⟨(t _ _ (by omega)).trans (off l r hr nY nX k hk hkr).1,
        (off l r hr nY nX k hk hkr).2⟩
  have rF := reads F χ.D hχ.1 rfl chF
  have chG' : IsTranslate (χ.ω.compose χ'.D) G := by
    rw [← hω]; exact chG
  have rG := reads G χ'.D hχ'.1 sD' chG'
  obtain ⟨S, -, rel, -, φ, W, W', inj, SW, hW, hW'⟩ := port_quotient hF hG hχ.1 hχ'.1 (b := f)
    (w := w) (M := span χ.D) f0 hwf hspanF sG rfl sD' co Fr.leY Fr.leX Fr.ne rF.1 rG.1
    (fun l r hr nY nX => ⟨al F l r, fun k hk hkr =>
      ⟨(rF.2 l r hr nY nX k hk hkr).2, (rG.2 l r hr nY nX k hk hkr).1⟩⟩)
  -- the representations of the inputs of the outers
  set V := supported ℚ (lettersBelow (span χ.D)) with hV
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  let Rel : HField → HField → Prop := fun x y =>
    ∃ P Q : Lambda, P ∈ V ∧ Q ∈ V ∧ Q ≠ 0 ∧ x = ι P / ι Q ∧ y = φ P / φ Q
  have ι0 : ∀ Q : Lambda, Q ≠ 0 → ι Q ≠ 0 := fun Q h => (map_ne_zero_iff ι ιinj).2 h
  have sub : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x - x') (y - y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * Q' - Q * P', Q * Q', sub_mem (mul_mem hP hQ') (mul_mem hQ hP'),
      mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (ι0 _ q0) (ι0 _ q0')]
    · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (inj _ hQ q0) (inj _ hQ' q0')]
  have mul : ∀ x y x' y', Rel x y → Rel x' y' → Rel (x * x') (y * y') := by
    rintro x y x' y' ⟨P, Q, hP, hQ, q0, rfl, rfl⟩ ⟨P', Q', hP', hQ', q0', rfl, rfl⟩
    refine ⟨P * P', Q * Q', mul_mem hP hP', mul_mem hQ hQ', mul_ne_zero q0 q0', ?_, ?_⟩
    · rw [map_mul, map_mul, div_mul_div_comm]
    · rw [map_mul, map_mul, div_mul_div_comm]
  have zero : Rel 0 0 := ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp, by simp⟩
  have sum : ∀ (s : Finset (ℕ × ℕ)) (a b : ℕ × ℕ → HField), (∀ i ∈ s, Rel (a i) (b i)) →
      Rel (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    classical
    intro s a b
    induction s using Finset.induction with
    | empty => intro _; simpa using zero
    | insert i s hi ih =>
      intro hr
      rw [sum_insert hi, sum_insert hi]
      have h1 := hr i (mem_insert_self _ _)
      have h2 := ih fun k hk => hr k (mem_insert_of_mem hk)
      have n2 := sub _ _ _ _ zero h2
      have := sub _ _ _ _ h1 n2
      simpa only [zero_sub, sub_neg_eq_add] using this
  have rep : ∀ (Q : Diagram) (hQ : IsConnectedSkew Q), span Q = span χ.D →
      ∀ j, ∃ P R : Lambda, P ∈ V ∧ R ∈ V ∧ R ≠ 0 ∧ uA hQ j = ι P / ι R := by
    intro Q hQ sQ j
    obtain ⟨T⟩ := nonempty_seats hQ
    have hVQ : supported ℚ (lettersBelow (span Q)) = V := by rw [hV, sQ]
    refine ⟨clearedNum T j, T.properDet, hVQ ▸ clearedNum_mem T j, hVQ ▸ T.properDet_mem,
      fun c => T.properDet_map_ne_zero (by rw [c, map_zero]), uA_eq_cleared hQ T j⟩
  have relW : ∀ j, Rel (uA hχ.1 j) (coeff j W) := by
    intro j
    obtain ⟨P, R, mP, mR, R0, e⟩ := rep _ hχ.1 rfl j
    exact ⟨P, R, mP, mR, R0, e, hW j P R mP mR R0 e⟩
  have relW' : ∀ j, Rel (uA hχ'.1 j) (coeff j W') := by
    intro j
    obtain ⟨P, R, mP, mR, R0, e⟩ := rep _ hχ'.1 sD' j
    exact ⟨P, R, mP, mR, R0, e, hW' j P R mP mR R0 e⟩
  have W0 : constantCoeff W = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h1 := hW 0 1 1 (one_mem _) (one_mem _) one_ne_zero (by rw [uA_zero]; simp)
    simpa using h1
  -- the coefficients of the ratio of the outers
  have relR : ∀ j, Rel (coeff j (ratio hχ.1 hχ'.1)) (coeff j S) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have split : ∀ (a b : PowerSeries HField), constantCoeff b = 1 →
          coeff j a = coeff j (a * b) -
            ∑ x ∈ (antidiagonal j).erase (j, 0), coeff x.1 a * coeff x.2 b := by
        intro a b hb
        have hm : (j, 0) ∈ antidiagonal j := by simp
        rw [PowerSeries.coeff_mul, ← add_sum_erase _ _ hm, coeff_zero_eq_constantCoeff_apply, hb,
          mul_one,
          add_sub_cancel_right]
      rw [split (ratio hχ.1 hχ'.1) (mk (uA hχ.1)) (by rw [constantCoeff_mk, uA_zero]),
        split S W W0, ratio_mul, SW, coeff_mk]
      refine sub _ _ _ _ (relW' j) (sum _ _ _ fun x hx => ?_)
      rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hx
      have hlt : x.1 < j := by
        refine lt_of_le_of_ne (by omega) fun c => hx.1 (Prod.ext c ?_)
        change x.2 = 0
        omega
      refine mul _ _ _ _ (ih x.1 hlt) ?_
      rw [coeff_mk]
      exact relW x.2
  refine ⟨co, S, ?_, fun j => ?_, fun hu => ?_⟩
  · exact coeff_ratio_of_mul hF hG _ fun k hk => rel k (hspanF ▸ hk)
  · obtain ⟨P, Q, mP, mQ, q0, e1, e2⟩ := relR j
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have hP0 : P = 0 := by
        by_contra c
        have := hj ▸ e2
        exact div_ne_zero (inj _ mP c) (inj _ mQ q0) this.symm
      rw [e1, hP0, map_zero, zero_div]
    · have hP0 : P = 0 := by
        rcases div_eq_zero_iff.1 (e1.symm.trans hj) with c | c
        · exact ιinj (by rw [c, map_zero])
        · exact absurd c (ι0 _ q0)
      rw [e2, hP0, map_zero, zero_div]
  · have WW : W = W' := by
      ext j
      obtain ⟨P, R, mP, mR, R0, e⟩ := rep _ hχ.1 rfl j
      rw [hW j P R mP mR R0 e, hW' j P R mP mR R0 (hu ▸ e)]
    have hW0 : W ≠ 0 := fun c => by
      rw [c, map_zero] at W0
      exact zero_ne_one W0
    exact mul_right_cancel₀ hW0 (by rw [one_mul, SW, WW])

/-- **The exact grid for turns at spans below `N`**, as a statement: the instance of
`prop:exact-grid` for a turn. -/
def TurnGridStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (D E : Diagram) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E),
    cellSchur D = cellSchur E → ¬IsTranslate D E → IsTranslate (rotate D) E → span D < N →
    1 < gridDivisor hD hE → CommonTemplate (gridDivisor hD hE) D E

/-- The turn statement is an instance of `prop:exact-grid`. -/
theorem ExactGridStatement.turnGrid {N : ℕ} (h : ExactGridStatement N) : TurnGridStatement N := by
  intro hN D E hD hE co hne _ hsp hp
  refine h hN D E hD hE co hne hp ?_
  calc 2 * (span D / gridDivisor hD hE) ≤ 2 * (span D / 2) :=
        Nat.mul_le_mul_left _ (Nat.div_le_div_left hp (by norm_num))
    _ ≤ span D := Nat.mul_div_le _ _
    _ ≤ N := hsp.le

/-- **The earlier case of `lem:smaller-grid`**, as a statement. -/
def EarlierCaseStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A < N →
    1 < gridDivisor h.left h.right → ∀ f, gridDivisor h.left h.right < f → f ≤ span A / 2 →
    CommonTemplate f A (rotate B) → LagLt h.left h.right f →
    CommonTemplate (gridDivisor h.left h.right) A B

/-- The treatment of turned outers in the later case of `lem:smaller-grid`: given the shorter
nonrotations, the two outers of a common mark, turns of one another, have a common template at
their divisor. -/
def TurnedOuters (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (_ : IsNonrotationPair A B), span A < N →
    (∀ (A' B' : Diagram) (h' : IsNonrotationPair A' B'), span A' < span A →
      1 < gridDivisor h'.left h'.right →
      CommonTemplate (gridDivisor h'.left h'.right) A' B') →
    ∀ (χ : Chart) (E : Diagram) (f : ℕ) (hχ : χ.IsProperLegal)
      (hχ' : (⟨E, χ.ω⟩ : Chart).IsProperLegal), χ.IsChartOf A →
      (⟨E, χ.ω⟩ : Chart).IsChartOf B → χ.period = f → 2 ≤ f → cellSchur χ.D = cellSchur E →
      ¬IsTranslate χ.D E → IsTranslate (rotate χ.D) E → 1 < gridDivisor hχ.1 hχ'.1 →
      CommonTemplate (gridDivisor hχ.1 hχ'.1) χ.D E

/-- The induction of `lem:smaller-grid`, with the treatment of turned outers in the later case left
as a hypothesis.  Conditional on three statements of the companion paper. -/
theorem smallerGrid_of_earlier_of_outers (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hearly : EarlierCaseStatement N)
    (hturned : TurnedOuters N) : SmallerGridStatement N := by
  intro hN
  suffices H : ∀ n (A B : Diagram) (h : IsNonrotationPair A B), span A = n → n < N →
      1 < gridDivisor h.left h.right → CommonTemplate (gridDivisor h.left h.right) A B from
    fun A B h hsp hp => H _ A B h rfl hsp hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B h hn hnN hp
    subst hn
    rcases smallerGrid_cases hP hfix hfaith hN h hnN with
      hdone | ⟨f, hf, hfp, hfd, hfA, ht, -⟩ | ⟨f, hpf, hfA, ht, hlag⟩
    · exact hdone
    swap
    · exact hearly hN A B h hnN hp f hpf hfA ht hlag
    set p := gridDivisor h.left h.right with hpdef
    -- the two composites through one mark
    obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart h.left hf hfA
    obtain ⟨E, -, -, -, hχ', hch'⟩ :=
      exists_outer hP hfix hfaith h.left h.right h.coequal hχ hch hper ht
    set χ' : Chart := ⟨E, χ.ω⟩ with hχ'def
    have f0 : f ≠ 0 := by omega
    obtain ⟨co, S, hR, hS, hone⟩ := outers_quotient hP hfaith h.left h.right hχ hχ' rfl hch
      hch' h.coequal hper f0
    obtain ⟨hspanA, hM, -, -⟩ := chart_numbers hχ hch hper
    have hD := hχ.1
    have hE := hχ'.1
    have hMA : span χ.D < span A := by
      have h1 : span χ.D * 2 ≤ span χ.D * f := Nat.mul_le_mul_left _ hf
      omega
    have hfM : f * span χ.D ≤ span A := by rw [mul_comm]; omega
    obtain ⟨e, he⟩ := hfd
    have e2 : 2 ≤ e := by
      by_contra c
      have : p ≤ f * 1 := by rw [he]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    -- the outers are not translates of one another
    have hne : ¬IsTranslate χ.D E := by
      intro c
      have hsD : span χ.D = span E := (coequal_invariants hD hE co).1
      have hu : uA hD = uA hE := by
        refine eq_uA hE ?_
        obtain ⟨v, hv⟩ := c
        have key : ∀ (C : Diagram) (hC : IsConnectedSkew C), C = translate v χ.D →
            IsInput C (uA hD) := by
          rintro C hC rfl
          have : uA hC = uA hD := by
            refine (eq_uA hC ?_).symm
            have hX : boundaryX (translate v χ.D) = boundaryX χ.D := by
              unfold boundaryX
              rw [span_translate]
              refine filter_congr fun k hk => ?_
              rw [mem_range] at hk
              rw [wordX_translate hD v (by omega)]
            have hY : boundaryY (translate v χ.D) = boundaryY χ.D := by
              unfold boundaryY
              rw [span_translate]
              refine filter_congr fun k hk => ?_
              rw [mem_range] at hk
              rw [wordY_translate hD v (by omega)]
            have base := isInput_uA hD
            exact
              { head := base.head
                support := by rw [hY]; exact base.support
                test := by rw [hX, span_translate]; exact base.test }
          exact this ▸ isInput_uA hC
        exact key E hE hv
      have hS1 := hone hu
      obtain ⟨D, D0, DN, hD0, -⟩ :=
        exists_first_coeff_ratio h.left h.right h.coequal h.not_same
      refine hD0 ?_
      rw [hR D DN, hS1, map_one, PowerSeries.coeff_one, ite_eq_right D0.ne']
    -- the divisor of the outers is divisible by `p / f`
    have hgrid : ∀ j < span χ.D, ¬e ∣ j → coeff j (ratio hD hE) = 0 := by
      intro j hj hej
      refine (hS j).1 ?_
      have hfj : f * j < span A := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by omega)) hfM
      have h0 : coeff (f * j) (ratio h.left h.right) = 0 := by
        by_contra c
        have hj0 : 0 < j := Nat.pos_of_ne_zero fun z => hej (z ▸ dvd_zero e)
        have := gridDivisor_dvd (hA := h.left) (hB := h.right) (Nat.mul_pos (by omega) hj0)
          hfj.le c
        rw [← hpdef, he] at this
        exact hej (Nat.dvd_of_mul_dvd_mul_left (by omega) this)
      rw [hR _ hfj, coeff_expand_mul] at h0
      exact h0
    have hed : e ∣ gridDivisor hD hE := by
      refine dvd_gridDivisor fun j hj h0 => ?_
      by_contra hej
      rcases hj.lt_or_eq with hj | rfl
      · exact h0 (hgrid j hj hej)
      · exact h0 (coeff_ratio_span_eq_zero hD hE co (by omega) hej hgrid)
    have hneDE : ¬IsTranslate χ.D E := hne
    obtain ⟨D, D0, DN, hD0, hu0, hlt⟩ := exists_first_coeff_ratio hD hE co hneDE
    have d0 := Nat.pos_of_dvd_of_pos (gridDivisor_dvd D0 DN.le hD0) D0
    have hd1 : 1 < gridDivisor hD hE := lt_of_lt_of_le (by omega) (Nat.le_of_dvd d0 hed)
    -- a template on the outers
    have hDE : CommonTemplate (gridDivisor hD hE) χ.D E := by
      by_cases hr : IsTranslate (rotate χ.D) E
      · exact hturned hN A B h hnN (fun A' B' h' hlt hp' => ih _ hlt A' B' h' rfl
          (hlt.trans hnN) hp') χ E f hχ hχ' hch hch' hper hf co hne hr hd1
      · exact ih (span χ.D) hMA χ.D E ⟨hD, hE, co, hne, hr⟩ rfl (hMA.trans hnN) hd1
    -- lift and compare
    set d := gridDivisor hD hE with hddef
    have hdM : 2 * d < span χ.D := by
      have h1 := eq_half hD hE co hne D0 (fun i hi => (hlt i hi).symm) hu0.symm
      have h2 := Nat.le_of_dvd D0 (gridDivisor_dvd D0 DN.le hD0)
      rw [← hddef] at h2
      omega
    have hlift : CommonTemplate (d * f) A B :=
      commonTemplate_lift hP (χ' := χ') (F := A) (G := B) hχ hχ' rfl hch hch' hper h.left
        h.right h.coequal.symm hDE
    have hdfA : d * f ≤ span A / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h1 : d * 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f (by omega)
      have e3 : d * f * 2 = d * 2 * f := by ring
      omega
    have h2df : 2 ≤ d * f := le_trans hf (Nat.le_mul_of_pos_left f (by omega))
    have hdiv := dvd_gridDivisor_of_commonTemplate hP hfix hfaith h.left h.right h.coequal h2df
      hdfA hlift
    rw [← hpdef, he, mul_comm f e] at hdiv
    have hde : d ∣ e := Nat.dvd_of_mul_dvd_mul_right (by omega) hdiv
    have : d = e := Nat.dvd_antisymm hde hed
    rwa [this, mul_comm, ← he] at hlift

/-- **`lem:smaller-grid` from its earlier case and the exact grid for turns.**  Conditional on
three statements of the companion paper. -/
theorem smallerGrid_of_earlier_of_turn (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hearly : EarlierCaseStatement N)
    (hturn : TurnGridStatement N) : SmallerGridStatement N := by
  refine smallerGrid_of_earlier_of_outers hP hfix hfaith hearly ?_
  intro hN A B h hsp _ χ E f hχ hχ' hch hch' hper hf co hne hr hd1
  refine hturn hN χ.D E hχ.1 hχ'.1 co hne hr ?_ hd1
  obtain ⟨hspanA, hM, -, -⟩ := chart_numbers hχ hch hper
  have h1 : span χ.D * 2 ≤ span χ.D * f := Nat.mul_le_mul_left _ hf
  omega

end SkewExistenceAyb.Grids
