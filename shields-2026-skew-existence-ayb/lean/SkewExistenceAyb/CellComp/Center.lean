/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Private
import SkewExistenceAyb.Cited.PortQuotient
import SkewExistenceAyb.Clocks.CenterCuts

/-!
# `lem:center-reading` on the data of a narrow reference

`sec:centers`.  A coequal pair `P`, `Z` of span `M ≥ 3 f` with a common template at `f` and the
measured data on the opposed reading (`Measured`, `Growth`) obeys ordered bounds at `b`, in two
cases:

* `ε = 0` and `g = b`, from `lem:two-cuts`;
* `ρ = ε > 0` with `2 ρ + 3 ≤ g`, from `TwoOffsetsLongStatement`.

The other cases of `(ρ, ε)` are not included.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.CellsSec SkewExistenceAyb.LastColumn SkewExistenceAyb.Layers
  SkewExistenceAyb.Clocks.CenterLists SkewExistenceAyb.Placements
  SkewExistenceAyb.Boxes

variable {P Z : Diagram} {M f g b ρ ε : ℕ} {h : Coequal P Z M} {B : ZMod g → HField}
  {Φ : ℕ → ZMod b → HField}

/-- Inputs which agree give equal log rows. -/
private theorem logRow_congr {A A' T T' : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (a : uA hA = uA hA') (t : uA hT = uA hT') (i : ℕ) : logRow hA hT i = logRow hA' hT' i := by
  have u : uS hA = uS hA' := by unfold uS; rw [a]
  have v : uS hT = uS hT' := by unfold uS; rw [t]
  unfold logRow zlog
  rw [u, v]

/-- Translates have the same inputs. -/
private theorem uA_translate {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (t : IsTranslate A A') : uA hA' = uA hA := by
  have s : span A' = span A := by
    obtain ⟨v, hv⟩ := t
    rw [hv, SkewGluing.span_translate]
  exact SkewExistenceAyb.uA_congr hA' hA s fun k hk => by
    have w := words_of_isTranslate hA t (k := k) (by omega)
    exact ⟨w.1.symm, w.2.symm⟩

/-- Ordered bounds pass to a translate. -/
private theorem obeys_translate {A A' : Diagram} (hA : IsConnectedSkew A) (t : IsTranslate A A')
    {lo up : Label → ℕ → ℤ} (o : Obeys b lo up A) : Obeys b lo up A' := by
  have s : span A' = span A := by
    obtain ⟨v, hv⟩ := t
    rw [hv, SkewGluing.span_translate]
  intro ℓ i hi
  have w := words_of_isTranslate hA t (k := i) (by omega)
  have e : support (wordX A') (wordY A') ℓ i = support (wordX A) (wordY A) ℓ i := by
    cases ℓ
    · simp only [SkewRestorationClock.Words.support, w.1]
    · exact w.2
  rw [e]
  exact o ℓ i (by omega)

/-- The kernels of translates agree. -/
private theorem cM_translate {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (t : IsTranslate A A') (hN : span A = M) (hN' : span A' = M) : cM hA' hN' = cM hA hN :=
  FullDiagonal.cM_congr hA' hA hN' hN fun k hk => by
    have w := words_of_isTranslate hA t (k := k) (by omega)
    exact w

/-- **Restricted growth gives the growth of `lem:two-offsets`** at equal displacement: the least
steps dividing `b` which preserve the lists strictly increase from `g` to `b`. -/
theorem offsetGrowth_of_growth (grow : Growth g b ρ ε Φ) (gb : g ∣ b) (b0 : 0 < b) :
    OffsetGrowth Φ 0 g b := by
  have step : ∀ n D, b - D = n → g ∣ D → D ∣ b → OffsetGrowth Φ 0 g D → OffsetGrowth Φ 0 g b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn gD Db og
      rcases (Nat.le_of_dvd b0 Db).lt_or_eq with lt | rfl
      swap
      · exact og
      classical
      set Keeps : ℕ → Prop := fun E => ∀ u, 0 < u → u < D → ∀ r : ZMod b,
        Φ u (r + E) = Φ u r with hK
      have ex : ∃ E, 0 < E ∧ D ∣ E ∧ Keeps E :=
        ⟨b, b0, Db, fun u _ _ r => by rw [ZMod.natCast_self, add_zero]⟩
      set E := Nat.find ex with hE
      obtain ⟨E0, DE, kE⟩ := Nat.find_spec ex
      rw [← hE] at E0 DE kE
      -- the steps which preserve are closed under remainders
      have rem : ∀ E', D ∣ E' → Keeps E' → E ∣ E' := by
        intro E' DE' k'
        have mult : ∀ m, Keeps (m * E) := by
          intro m
          induction m with
          | zero => intro u _ _ r; rw [zero_mul, Nat.cast_zero, add_zero]
          | succ m ihm =>
            intro u u0 uD r
            rw [add_mul, one_mul, Nat.cast_add, ← add_assoc, kE u u0 uD, ihm u u0 uD]
        have km : Keeps (E' % E) := by
          intro u u0 uD r
          have e : (E' : ZMod b) = ((E' % E : ℕ) : ZMod b) + ((E' / E * E : ℕ) : ZMod b) := by
            rw [← Nat.cast_add, Nat.mod_add_div']
          have := k' u u0 uD r
          rwa [e, ← add_assoc, mult (E' / E) u u0 uD] at this
        have Dm : D ∣ E' % E := (Nat.dvd_mod_iff DE).2 DE'
        refine Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos fun pos => ?_)
        exact Nat.find_min ex (Nat.mod_lt _ E0) ⟨pos, Dm, km⟩
      have Eb : E ∣ b := rem b Db fun u _ _ r => by rw [ZMod.natCast_self, add_zero]
      have next : OffsetGrowth Φ 0 g E :=
        OffsetGrowth.step og DE Eb (fun u u0 uD r _ => kE u u0 uD r)
          fun E' DE' _ k' => rem E' DE' fun u u0 uD r => k' u u0 uD r fun c => by omega
      obtain ⟨D', _, DD', D'b, grows⟩ := grow D gD Db lt
      have D'E : D' ∣ E := grows E DE fun v v0 vD i _ => kE v v0 vD i
      have : D' ≤ E := Nat.le_of_dvd E0 D'E
      have := Nat.le_of_dvd b0 Eb
      exact ih (b - E) (by omega) E rfl (gD.trans DE) Eb next
  exact step _ g rfl dvd_rfl gb OffsetGrowth.base

/-- **`lem:center-reading` on the data of a narrow reference**, in the cases `ε = 0, g = b` and
`ρ = ε > 0`: ordered bounds at `b` on both forward words. -/
theorem center_bounds (ne_span : 3 * f ≤ M) (bf : b ∣ f) (ltf : b < f)
    (template : CommonTemplate f P Z) (D : Measured h g b ρ ε B Φ) (grow : Growth g b ρ ε Φ)
    (remb : (b : ℤ) ∣ (M : ℤ) - ρ)
    (cases : (ε = 0 ∧ g = b) ∨
      (ρ = ε ∧ 0 < ρ ∧ 2 * ρ + 3 ≤ g ∧ TwoOffsetsLongStatement)) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P ∧ Obeys b lo up Z := by
  have g1 := D.one_lt
  have εg := D.width
  have ρb := D.rem_lt
  have gb : g ≤ b := Nat.le_of_dvd (by omega) D.dvd
  have b2 : 2 ≤ b := by omega
  have b0 : 0 < b := by omega
  have f2 : 2 ≤ f := by omega
  have bf2 : 2 * b ≤ f := by
    obtain ⟨k, hk⟩ := bf
    have : 2 ≤ k := by
      by_contra c
      have : b * k ≤ b * 1 := Nat.mul_le_mul_left b (by omega)
      omega
    calc 2 * b = b * 2 := by ring
      _ ≤ b * k := Nat.mul_le_mul_left b this
      _ = f := hk.symm
  have sP : span P = M := h.span_left
  have sZ : span Z = M := h.span_right
  -- the charts at `f`
  obtain ⟨χ, E, hχ, hχ', chP, chZ, per, outerco, -⟩ :=
    Cited.portQuotientTemplate h.left h.right h.schur f2 (by omega) template
  obtain ⟨sM, J2, -, wf⟩ := chart_numbers hχ chP per
  set ω := χ.ω with hωd
  have hω : ω.IsLegal := hχ.2.2.2
  set S := χ.D with hSd
  have hS : IsConnectedSkew S := hχ.1
  have hE : IsConnectedSkew E := hχ'.1
  set w := ω.width with hw
  have spanE : span E = span S := (coequal_invariants hS hE outerco).1.symm
  have J3 : 3 ≤ span S := by
    by_contra c
    have : span S * f ≤ 2 * f := Nat.mul_le_mul_right f (by omega)
    omega
  have tP : IsTranslate (ω.compose S) P := chP
  have tZ : IsTranslate (ω.compose E) Z := chZ
  have hCS := hω.isConnectedSkew_compose hS
  have hCE := hω.isConnectedSkew_compose hE
  have hr := MarkedInner.isLegal_rotate hω
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  have εf : ε < f := by omega
  have sCS : span (ω.compose S) = M := by
    obtain ⟨v, hv⟩ := tP
    rw [← sP, hv, SkewGluing.span_translate]
  have schur : cellSchur (ω.compose S) = cellSchur (ω.compose E) :=
    cellSchur_compose_eq hω hS hE outerco
  have rr : SkewGluing.rotate (SkewGluing.rotate E) = E := SkewGluing.rotate_rotate
  have orig : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate (SkewGluing.rotate E))) M := by
    rw [rr]
    exact ⟨hCS, hCE, schur, sCS⟩
  have aux : Coequal (ω.compose auxOuter) (ω.compose (SkewGluing.rotate auxOuter))
      (span (ω.compose auxOuter)) :=
    ⟨hω.isConnectedSkew_compose hA, hω.isConnectedSkew_compose hAr,
      cellSchur_compose_eq hω hA hAr (cellSchur_rotate auxOuter).symm, rfl⟩
  -- the opposed log rows of the composites are those of `P` against the turn of `Z`
  have turned : ∀ (hX : IsConnectedSkew (ω.rotate.compose (SkewGluing.rotate E))) (i : ℕ),
      logRow hCS hX i = logRow h.left (isConnectedSkew_rotate h.right) i := by
    intro hX i
    refine logRow_congr _ _ _ _ (uA_translate h.left hCS (Classification.IsTranslate.symm tP)) ?_ i
    refine uA_translate (isConnectedSkew_rotate h.right) hX ?_
    obtain ⟨v, hv⟩ := Classification.IsTranslate.symm tZ
    refine ⟨-v, ?_⟩
    rw [MarkedInner.rotate_compose hE.2.1 ω]
    rw [hv, SkewGluing.rotate_translate_eq]
  have orig0 : Original hω f ε auxOuter S (SkewGluing.rotate E) (span (ω.compose auxOuter)) M := by
    refine ⟨per, f2, hχ.2.2.1, εf, hA, hS, isConnectedSkew_rotate hE,
      by rw [span_auxOuter]; omega, J3, by rw [span_rotate, spanE]; exact J3, aux, orig,
      fun i i0 ifl j hj => ?_, fun _ j hj => ?_⟩
    · rw [turned]
      exact D.reach i i0 (by omega) j hj
    · rw [turned]
      exact D.reach f (by omega) (by omega) j hj
  -- the lists on the composites
  have xM : orig0.orig.turn.xM = h.turn.xM := by
    have eZ : IsTranslate (SkewGluing.rotate (ω.compose E)) (SkewGluing.rotate Z) := by
      obtain ⟨v, hv⟩ := tZ
      exact ⟨-v, by rw [hv, SkewGluing.rotate_translate_eq]⟩
    have key : ∀ (hL : IsConnectedSkew (SkewGluing.rotate
          (ω.compose (SkewGluing.rotate (SkewGluing.rotate E)))))
        (hn : span (SkewGluing.rotate (ω.compose (SkewGluing.rotate (SkewGluing.rotate E)))) = M),
        cM hL hn = cM h.turn.right h.turn.span_right := by
      rw [rr]
      intro hL hn
      exact (cM_translate hL h.turn.right eZ hn h.turn.span_right).symm
    have first : cM orig0.orig.turn.left orig0.orig.turn.span_left
        = cM h.turn.left h.turn.span_left :=
      (cM_translate orig0.orig.turn.left h.turn.left tP orig0.orig.turn.span_left
        h.turn.span_left).symm
    unfold Coequal.xM
    rw [first, key orig0.orig.turn.right orig0.orig.turn.span_right]
  have wρ : (w : ZMod b) = ρ := by
    have h1 : ((M : ℤ) : ZMod b) = ((ρ : ℤ) : ZMod b) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, show (ρ : ℤ) - M = -((M : ℤ) - ρ) by ring]
      exact dvd_neg.2 remb
    have f0 : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bf
    have h2 : M = span S * f + w := by rw [← sP]; exact sM
    rw [h2] at h1
    push_cast at h1
    rwa [f0, mul_zero, zero_add] at h1
  have bM : f + b ≤ M := by omega
  have data : ∀ u < b, ∀ i, 0 < i → i < f + b → (¬ f ∣ i ∨ i = f ∧ ε < w) → u ≤ ε + i →
      ¬(b ∣ i ∧ (u : ZMod b) = (ε : ZMod b) - w) →
      SkewExistenceAyb.ent orig0.orig.turn.xM i (M - (i + ε - u)) = Φ u i := by
    intro u ub i i0 ib _ ui om
    rw [xM]
    refine D.lists u ub i i0 (by omega) (by omega) (by omega) fun ⟨bi, d⟩ => om ⟨bi, ?_⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d
    push_cast at this
    rw [wρ]
    linear_combination this
  have refl : ∀ u < b, ∀ z : ZMod b, Φ u (u + w - ε - z) = -Φ u z := by
    intro u ub z
    have e : (u : ZMod b) + w - ε - z = (((ρ : ℤ) - ε + u : ℤ) : ZMod b) - z := by
      rw [wρ]
      push_cast
      ring
    rw [e]
    rcases Nat.eq_zero_or_pos u with rfl | u0
    swap
    · exact D.reflect u u0 ub z
    rw [D.zero, D.zero, map_sub, map_intCast]
    have := D.odd (ZMod.castHom D.dvd (ZMod g) z)
    rwa [show (ρ : ℤ) - ε + ((0 : ℕ) : ℤ) = (ρ : ℤ) - ε by simp]
  -- a chart of the auxiliary at `b`
  have chart : ∃ χ₀ : Chart, χ₀.IsProperLegal ∧ χ₀.IsChartOf (ω.compose auxOuter) ∧
      χ₀.period = b := by
    rcases cases with ⟨e0, gbe⟩ | ⟨ρε, ρ0, step, two⟩
    · subst e0
      have L : orig0.Lists Φ := by
        refine ⟨bf, by omega, data, refl⟩
      have cast : ∀ x : ZMod b, ZMod.castHom D.dvd (ZMod g) x = 0 → x = 0 := by
        intro x hx
        have : NeZero b := ⟨b0.ne'⟩
        have h1 : ((x.val : ℕ) : ZMod g) = 0 := by
          rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
        have h2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
        rw [gbe] at h2
        exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt x))
      have surj : Function.Surjective (ZMod.castHom D.dvd (ZMod g)) :=
        ZMod.castHom_surjective D.dvd
      have nz : Φ 0 ≠ 0 := by
        intro c
        have : Fact (1 < g) := ⟨g1⟩
        have zero : ∀ y, B y = 0 := fun y => by
          obtain ⟨x, rfl⟩ := surj y
          rw [← D.zero, c]
          rfl
        exact one_ne_zero (D.primitive 1 fun y => by rw [zero, zero])
      have least : ∀ p, Function.Periodic (Φ 0) p → p = 0 := by
        intro p hp
        refine cast p (D.primitive _ fun y => ?_)
        obtain ⟨x, rfl⟩ := surj y
        rw [← map_add, ← D.zero, ← D.zero]
        exact hp x
      exact Clocks.CenterCuts.center_reading_of_twoCuts orig0 L bf2 nz least hA
        (by rw [span_auxOuter]; norm_num)
    · subst ρε
      have hc : ρ = ω.width % b := by
        have e := (ZMod.natCast_eq_natCast_iff _ _ _).1 wρ
        change w % b = ρ % b at e
        rw [Nat.mod_eq_of_lt ρb] at e
        exact e.symm
      have reflect' : ∀ u < b, ∀ z : ZMod b, Φ u (u - (0 : ℕ) - z) = -Φ u z := by
        intro u ub z
        have e : (u : ZMod b) - ((0 : ℕ) : ZMod b) - z = u + w - ρ - z := by
          rw [wρ, Nat.cast_zero]
          ring
        rw [e]
        exact refl u ub z
      obtain ⟨reach, lists⟩ := shorterLists_entries orig0 (b := b) (H := 0) (c := ρ) bf ρb hc
        (zero_add ρ) data reflect'
      have N5 : span (ω.compose auxOuter) = 5 * f + w := by
        rw [SkewRestorationClock.Strip.span_compose_nat hω per hA, span_auxOuter]
      have castB : ∀ x : ℤ, -(ρ : ℤ) ≤ x → x ≤ ρ → B x = 0 := by
        intro x x1 x2
        have odd : ∀ y, B (-y) = -B y := fun y => by
          have := D.odd y
          rwa [sub_self, Int.cast_zero, zero_sub] at this
        have half : ∀ y : HField, y = -y → y = 0 := fun y hy => by
          have : (2 : HField) * y = 0 := by linear_combination hy
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero
        rcases lt_trichotomy x 0 with neg | rfl | pos
        · have := D.blank x.natAbs (by omega) (by omega)
          rwa [show -((x.natAbs : ℕ) : ZMod g) = (x : ZMod g) by
            rw [← Int.cast_natCast (R := ZMod g), ← Int.cast_neg]
            congr 1
            omega] at this
        · have := odd 0
          rw [neg_zero] at this
          simpa using half _ this
        · have := D.blank x.natAbs (by omega) (by omega)
          rw [show -((x.natAbs : ℕ) : ZMod g) = -(x : ZMod g) by
            rw [← Int.cast_natCast (R := ZMod g)]
            congr 2
            omega, odd] at this
          exact neg_eq_zero.1 this
      have L : ShorterLists orig0.aux 0 b ρ g Φ := by
        refine
          { width := ρ0
            step := by omega
            dvd := D.dvd
            span := ⟨by omega, ?_⟩
            reach := reach
            lists := lists
            reflect := reflect'
            lead_period := fun x => ?_
            lead_least := fun p hp => ?_
            lead_blank := fun z z1 z2 => ?_
            lower_blank := fun u uc z cond nb => ?_ }
        · have e : span (ω.compose auxOuter) - ρ = 5 * f + b * (w / b) := by
            have := Nat.mod_add_div w b
            have hc' : ρ = w % b := hc
            omega
          rw [e]
          exact dvd_add (bf.mul_left _) (dvd_mul_right _ _)
        · rw [D.zero, D.zero, map_add, map_natCast, ZMod.natCast_self, add_zero]
        · have : NeZero b := ⟨b0.ne'⟩
          have h1 : (p.val : ZMod g) = ZMod.castHom D.dvd (ZMod g) p := by
            rw [ZMod.castHom_apply, ZMod.cast_eq_val]
          refine (ZMod.natCast_eq_zero_iff _ _).1 (h1 ▸ D.primitive _ fun y => ?_)
          obtain ⟨x, rfl⟩ := ZMod.castHom_surjective D.dvd y
          rw [← map_add, ← D.zero, ← D.zero]
          exact hp x
        · rw [D.zero, map_intCast]
          exact castB z (by omega) z2
        · rcases Nat.eq_zero_or_pos u with rfl | u0
          · rw [D.zero, map_intCast]
            refine castB z ?_ ?_ <;> omega
          · refine D.lower u u0 (by omega) z ?_
            rcases cond with c1 | c2 | c3
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
            · omega
      have long := Clocks.CenterCuts.longInterval_aux hω per f2 hχ.2.2.1 (b := b) (c := ρ) (d := g)
        bf2 (hc ▸ Nat.mod_le _ _)
      rw [← hw, ← N5] at long
      obtain ⟨χ₀, c1, c2, c3, -⟩ := two _ _ _ b ρ g orig0.aux Φ orig0.aux.left L
        (offsetGrowth_of_growth grow D.dvd b0) long
      exact ⟨χ₀, c1, c2, c3⟩
  obtain ⟨χ₀, c1, c2, c3⟩ := chart
  -- the bounds pass from the auxiliary to every realization
  obtain ⟨lo, up, free, ob⟩ := Clocks.CenterAux.obeys_of_chart c1 c2 c3
  obtain ⟨s, t, hph⟩ := Clocks.CenterAux.exists_phases hω
  have all : ∀ (A : Diagram), IsConnectedSkew A → 2 ≤ span A → Obeys b lo up (ω.compose A) :=
    fun A hAc h2 => center_reading_obeys hω per hw.symm f2 wf hph bf hA hAc
      (by rw [span_auxOuter]; norm_num) h2 ob
  exact ⟨lo, up, free, obeys_translate hCS tP (all S hS (by omega)),
    obeys_translate hCE tZ (all E hE (by omega))⟩

/-- **`lem:narrow-reference` with the two-word form of `lem:center-reading` discharged**, in the
cases `c = ε = 0, g = b` and `c = ε > 0`.  The single-inner form, for the literal case, remains
the hypothesis `single`. -/
theorem narrow_reference_of_center {F G : Diagram} {N t c : ℕ} (E : Caps.EndData F G N t c)
    (b2 : 2 ≤ b) (cb : c < b) (bt : b ∣ t) (two : 2 * b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0)
    (first : FirstMarkBelow N) (grow : Growth g b c ε Φ)
    (cases : (ε = 0 ∧ g = b) ∨
      (c = ε ∧ 0 < c ∧ 2 * c + 3 ≤ g ∧ TwoOffsetsLongStatement))
    (measured : ∀ (P Zs : Diagram) (D : CapData F G P Zs N t c), ¬ IsTranslate P (rotate Zs) →
      Measured (cap_input D).1 g b c ε B Φ)
    (single : ∀ (P Zs : Diagram) (_ : CapData F G P Zs N t c), IsTranslate P (rotate Zs) →
      (∃ (L : Diagram) (χ : Chart), IsConnectedSkew L ∧ span L = 2 * t + c ∧ χ.IsProperLegal ∧
        χ.IsChartOf L ∧ χ.period = t ∧ span χ.ω.E = t + c ∧
        ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k) →
      ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P) :
    (∃ P Zs : Diagram, ∃ _ : CapData F G P Zs N t c, CommonTemplate b P (rotate Zs)) ∧
      ∀ A, (A = F ∨ A = G ∨ A = rotate F ∨ A = rotate G) →
        ∀ (hA : IsConnectedSkew A) (hN : span A = N),
          PrivateUpperRows hA hN b c 2 ∧ StationaryTransition A b c 0 := by
  refine narrow_reference E b2 cb bt two transverse response first grow
    (fun P Zs D ne => ⟨measured P Zs D ne, fun f bf ltf three template => ?_⟩) single
  have sP : span P = t + c := D.capF.span_P
  refine center_bounds (by omega) bf ltf template (measured P Zs D ne) grow ?_ cases
  rw [Nat.cast_add, add_sub_cancel_right]
  exact Int.natCast_dvd_natCast.2 bt

end SkewExistenceAyb.CellComp
