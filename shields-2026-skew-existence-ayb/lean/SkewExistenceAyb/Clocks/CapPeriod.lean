/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Maximal
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.ClosingColumn.CapCycle

/-!
# The period at a displaced boundary

`lem:cap-period`: two connected coequal words of span `l = M d + c₀` whose inputs agree through
`d - 1`, with a repeated derivative cycle of least period `d` in the comparison against the turn,
are equal or have a common ordered direct template at a multiple of `d`.

The argument of the lemma is proved here: the maximal template is direct, the pitch and `d`
divide one another, and a proper divisor `f` of `d` would give the two outers a direct common
template of proper pitch.  The inputs taken as hypotheses are listed in `CapInputs`.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.ClosingColumn

/-- `lem:maximal`, all clauses. -/
def MaximalFullStatement (N : ℕ) : Prop :=
  ∀ {A B : Diagram} (h : IsNonrotationPair A B), span A ≤ N → FirstMarkBelow N →
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) →
    ∃ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T ∧
      (∀ (T' : Diagram) (f' : ℕ), IsConnectedSkew T' → (T' = B ∨ T' = rotate B) → 2 ≤ f' →
        f' ≤ span A / 2 → CommonTemplate f' A T' → f' ≤ f) ∧
      LagLt h.left (isConnectedSkew_rotate hT) f ∧
      (∀ i, uA hT i ≠ uA h.left i → (∀ j < i, uA hT j = uA h.left j) → f ∣ i) ∧
      (∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf A ∧
        χ'.IsChartOf T ∧ χ.period = f) ∧
      ∀ χ χ' : Chart, χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω → χ.IsChartOf A →
        χ'.IsChartOf T → χ.period = f → ∀ k, 2 ≤ k → k ≤ span χ.D / 2 →
          ¬ CommonTemplate k χ.D χ'.D

private theorem uA_eq_of_eq {X Y : Diagram} (e : X = Y) (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) : uA hX = uA hY := by
  subst e
  rfl

private theorem uA_of_isTranslate {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (h : IsTranslate X Y) (hs : span X = span Y) : uA hX = uA hY :=
  uA_congr hX hY hs fun _ hk => words_of_isTranslate hX h hk

/-- **The maximum is direct.**  If the inputs of `A` and `B` agree below `d` and those of `A` and
the turn of `B` differ below `d`, a template with its opposed lag below its pitch and its direct
differences on the pitch is a template with `B` itself. -/
theorem direct_of_lags {A B T : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hT : IsConnectedSkew T) {d f : ℕ} (agree : ∀ i < d, uA hA i = uA hB i)
    (opp : ∃ i < d, uA (isConnectedSkew_rotate hB) i ≠ uA hA i)
    (lag : LagLt hA (isConnectedSkew_rotate hT) f)
    (dv : ∀ i, uA hT i ≠ uA hA i → (∀ j < i, uA hT j = uA hA j) → f ∣ i)
    (mem : T = B ∨ T = rotate B) : T = B := by
  classical
  rcases mem with h | h
  · exact h
  exfalso
  have e1 : uA hT = uA (isConnectedSkew_rotate hB) := uA_eq_of_eq h _ _
  have e2 : uA (isConnectedSkew_rotate hT) = uA hB :=
    uA_eq_of_eq (by rw [h, SkewGluing.rotate_rotate]) _ _
  have ex : ∃ j, uA hT j ≠ uA hA j := by
    obtain ⟨i, -, hi⟩ := opp
    exact ⟨i, by rwa [e1]⟩
  set j := Nat.find ex with hj
  have jne := Nat.find_spec ex
  rw [← hj] at jne
  have jd : j < d := by
    obtain ⟨i, id, hi⟩ := opp
    exact lt_of_le_of_lt (Nat.find_min' ex (by rwa [e1])) id
  have fj : f ∣ j := dv j jne fun i hi => not_not.1 (Nat.find_min ex hi)
  have j0 : j ≠ 0 := fun c => jne (by rw [c, uA_zero, uA_zero])
  have fle : f ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero j0) fj
  obtain ⟨i, if', hi⟩ := lag
  exact hi (by rw [e2]; exact (agree i (by omega)).symm)

/-- The inputs of `lem:cap-period` for the pair `A`, `B` and the cycle `b` of least period `d`. -/
structure CapInputs {K : Type*} [Field K] {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (N d e : ℕ) (r₀ : ℤ) (b : ZMod d → K) : Prop where
  /-- `lem:maximal`. -/
  maximal : MaximalFullStatement N
  /-- `thm:first-mark` at all smaller spans. -/
  smaller : FirstMarkBelow N
  /-- Reconstruction at a given pitch, from the companion paper. -/
  pitch : PitchStatement
  /-- Fixed-mark faithfulness, from the companion paper. -/
  faithful : FaithfulCompositionStatement
  /-- The inputs of the two words agree through `d - 1`. -/
  agree : ∀ i < d, uA hA i = uA hB i
  /-- A proper value of the cycle is nonzero before `d`, so the opposed lag is below `d`. -/
  opposed : ∃ i < d, uA (isConnectedSkew_rotate hB) i ≠ uA hA i
  /-- The strip and period-motion identities of the companion paper, at a common pitch: a shift by
  `f` of output and input preserves the derivative on the rows off `f` below `J f`. -/
  moves : ∀ (χ χ' : Chart) (f : ℕ), χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω →
    χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → Moves e f (span χ.D) b
  /-- `eq:coarse-leading`: at a proper divisor `f` of `d` with `f ∣ r₀` and `2 d + f ≤ J f`, a
      nonzero sampled value `b (m f)` gives
  an opposed lag of the two outers at most `m`. -/
  coarse : ∀ (χ χ' : Chart) (f : ℕ) (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal),
    χ'.ω = χ.ω → χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → f ∣ d → f ≠ d →
    2 * d + f ≤ span χ.D * f → (f : ℤ) ∣ r₀ →
    ∀ m, 0 < m → m * f < d → b ((m * f : ℕ) : ZMod d) ≠ 0 →
      ∃ j ≤ m, uA (isConnectedSkew_rotate hχ'.1) j ≠ uA hχ.1 j

/-- **`lem:cap-period`.**  `A = B` up to translation, or there is a common direct template of `A`
and `B` at a multiple `f` of `d`, with the opposed lag below `f`. -/
theorem cap_period {K : Type*} [Field K] [CharZero K] {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (co : cellSchur A = cellSchur B) {N d e : ℕ} {r₀ : ℤ}
    {b : ZMod d → K} (hN : span A < N) (cyc : CapCycle d e r₀ b)
    (I : CapInputs hA hB N d e r₀ b) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A B ∧
      LagLt hA (isConnectedSkew_rotate hB) f := by
  classical
  by_cases hAB : IsTranslate A B
  · exact Or.inl hAB
  right
  have spanAB : span A = span B := (coequal_invariants hA hB co).1
  have spanR : span (rotate B) = span A := span_rotate.trans spanAB.symm
  -- the pair is not turned
  have notTurn : ¬ IsTranslate (rotate A) B := by
    intro c
    have c' : IsTranslate A (rotate B) := by
      obtain ⟨v, hv⟩ := c
      refine ⟨-v, ?_⟩
      rw [hv, rotate_translate_eq, SkewGluing.rotate_rotate]
    obtain ⟨i, -, hi⟩ := I.opposed
    exact hi (congrFun (uA_of_isTranslate hA (isConnectedSkew_rotate hB) c' spanR.symm) i).symm
  have pair : IsNonrotationPair A B := ⟨hA, hB, co, hAB, notTurn⟩
  have chartA : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A :=
    I.smaller (span A) hN A B pair rfl
  obtain ⟨T, hT, f, mem, f2, fhalf, temp, -, lag, dv, ⟨χ, χ', hχ, hχ', hω, chA, chT, hf⟩,
    noOuter⟩ := I.maximal pair hN.le I.smaller chartA
  obtain rfl : T = B := direct_of_lags hA hB hT I.agree I.opposed lag dv mem
  refine ?_
  suffices df : d ∣ f from ⟨f, df, f2, fhalf, temp, lag⟩
  -- the outers
  have f0 : f ≠ 0 := by omega
  obtain ⟨coD, S, S0, rel, slag⟩ := portQuotient_of_charts I.pitch I.faithful hA hT hχ hχ' hω
    chA chT co hf f0
  obtain ⟨sA, J2, -, wf⟩ := chart_numbers hχ chA hf
  set J := span χ.D with hJ
  have sA' : J * f ≤ span A := by
    have w0 : (0 : ℤ) ≤ (χ.ω.width : ℤ) := by positivity
    have : (J : ℤ) * f ≤ (span A : ℤ) := by omega
    exact_mod_cast this
  have spanD : span χ'.D = J := (coequal_invariants hχ.1 hχ'.1 coD).1.symm
  have notD : ¬ IsTranslate χ.D χ'.D := by
    intro ⟨v, hv⟩
    refine hAB ?_
    obtain ⟨s, hs⟩ := chA
    obtain ⟨t, ht⟩ := chT
    have hc : χ'.parent = SkewGluing.translate (χ.ω.outerShift v) χ.parent := by
      rw [Chart.parent, Chart.parent, hω, hv,
        MarkedInner.compose_translate_outer v hχ.1.2.1 χ.ω]
    refine ⟨-s + (χ.ω.outerShift v + t), ?_⟩
    rw [ht, hc, hs]
    simp only [SkewGluing.translate_translate]
    congr 1
    abel
  obtain ⟨τ, τ0, τJ, τne, τag⟩ := exists_lag hχ.1 hχ'.1 coD notD
  have size : 2 * τ < J := eq_half hχ.1 hχ'.1 coD notD τ0 (fun i hi => (τag i hi).symm) τne.symm
  -- the direct lag of the outers is at least `d / f`
  have dτ : d ≤ τ * f := by
    by_contra hcon
    obtain ⟨zS, -⟩ := slag τ (fun j hj => (τag j hj).symm) τne.symm
    have τA : τ * f < span A := by
      have : (τ + 1) * f ≤ J * f := Nat.mul_le_mul_right f (by omega)
      rw [add_mul, one_mul] at this
      omega
    have nzS := (slag τ (fun j hj => (τag j hj).symm) τne.symm).2
    have e := rel (τ * f) τA
    rw [mul_comm τ f] at e τA hcon
    have sum : PowerSeries.coeff (f * τ) (PowerSeries.expand f f0 S * PowerSeries.mk (uA hA))
        = uA hA (f * τ) + PowerSeries.coeff τ S := by
      rw [mul_comm f τ, coeff_expand_mul_sum f0]
      have : τ * f / f = τ := Nat.mul_div_cancel _ (by omega)
      rw [this, sum_eq_add_of_mem 0 τ (by simp) (by simp) (by omega)]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, S0, one_mul, zero_mul, Nat.sub_zero,
          Nat.sub_self, PowerSeries.coeff_mk, PowerSeries.coeff_mk, uA_zero, mul_one]
      · intro j hj hne
        rw [mem_range] at hj
        rw [zS j (by omega) (by omega), zero_mul]
    rw [sum] at e
    have agr := I.agree (f * τ) (by omega)
    rw [← agr] at e
    exact nzS (by linear_combination -e)
  have size' : 2 * d + f ≤ J * f := by
    have h1 : (2 * τ + 1) * f ≤ J * f := Nat.mul_le_mul_right f (by omega)
    rw [add_mul, one_mul, mul_assoc] at h1
    omega
  have mv := I.moves χ χ' f hχ hχ' hω chA chT hf
  by_contra ndf
  have fd : f ∣ d := (dvd_or_dvd_of_moves cyc mv size').resolve_left ndf
  have fne : f ≠ d := fun c => ndf (c ▸ dvd_rfl)
  obtain ⟨fr, ⟨m₀, hm₀⟩, least⟩ := sampled_of_moves cyc mv size' fd fne
  have d0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) cyc.e_lt
  have : NeZero d := ⟨d0.ne'⟩
  set k := d / f with hk
  have kf : k * f = d := Nat.div_mul_cancel fd
  have k2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · rcases Nat.lt_or_ge k 1 with h0 | h1
      · rw [Nat.lt_one_iff.1 h0, zero_mul] at kf
        omega
      · rw [show k = 1 from le_antisymm (Nat.le_of_lt_succ h) h1, one_mul] at kf
        exact absurd kf fne
    · exact h
  -- a nonzero sampled value away from `0`
  obtain ⟨m, m0, mk, hm⟩ : ∃ m, 0 < m ∧ m < k ∧ b ((m * f : ℕ) : ZMod d) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have zero_off : ∀ n : ℕ, ¬ k ∣ n → b ((n * f : ℕ) : ZMod d) = 0 := by
      intro n hn
      have hnk : 0 < n % k := Nat.pos_of_ne_zero fun c => hn (Nat.dvd_of_mod_eq_zero c)
      have e : ((n * f : ℕ) : ZMod d) = ((n % k * f : ℕ) : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff, ← kf]
        exact ((Nat.mod_modEq n k).symm).mul_right' f
      rw [e]
      exact hcon _ hnk (Nat.mod_lt _ (by omega))
    have b0 : b 0 = 0 := by
      have half : ∀ x : K, x = -x → x = 0 := fun x hx => by
        have : (2 : K) * x = 0 := by linear_combination hx
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      have o := cyc.odd 0
      rw [sub_zero] at o
      by_cases hr : (r₀ : ZMod d) = 0
      · exact half _ (by rwa [hr] at o)
      obtain ⟨t, ht⟩ := fr
      have e : (r₀ : ZMod d) = (((t % k).toNat * f : ℕ) : ZMod d) := by
        have k0 : (0 : ℤ) < k := by omega
        have h1 := Int.emod_nonneg t k0.ne'
        have h2 : (((t % k).toNat * f : ℕ) : ℤ) = (t % k) * f := by
          push_cast
          rw [Int.toNat_of_nonneg h1]
        rw [← Int.cast_natCast (R := ZMod d) ((t % k).toNat * f), h2,
          ZMod.intCast_eq_intCast_iff_dvd_sub, ht]
        refine ⟨-(t / k), ?_⟩
        have := Int.emod_add_mul_ediv t k
        have kf' : (k : ℤ) * f = d := by exact_mod_cast kf
        linear_combination (f : ℤ) * this - (t / k : ℤ) * kf'
      have nk : ¬ k ∣ (t % k).toNat := by
        intro c
        refine hr ?_
        have k0 : (0 : ℤ) < k := by omega
        have h2 := Int.emod_lt_of_pos t k0
        have : (t % k).toNat = 0 := Nat.eq_zero_of_dvd_of_lt c (by omega)
        rw [e, this, zero_mul, Nat.cast_zero]
      rw [e, zero_off _ nk] at o
      exact neg_eq_zero.1 o.symm
    have all : ∀ n : ℕ, b ((n * f : ℕ) : ZMod d) = 0 := by
      intro n
      by_cases hn : k ∣ n
      · obtain ⟨t, rfl⟩ := hn
        rw [show k * t * f = t * (k * f) by ring, kf, Nat.cast_mul, ZMod.natCast_self, mul_zero,
          b0]
      · exact zero_off n hn
    exact hm₀ (all m₀)
  have mfd : m * f < d := by
    rw [← kf]
    exact Nat.mul_lt_mul_of_pos_right mk (by omega)
  obtain ⟨j, jm, jne⟩ := I.coarse χ χ' f hχ hχ' hω chA chT hf fd fne size' fr m m0 mfd hm
  -- the outers are a nonrotation pair, with the same two lags at `k`
  have kτ : k ≤ τ := by
    by_contra hcon
    have : (τ + 1) * f ≤ k * f := Nat.mul_le_mul_right f (by omega)
    rw [add_mul, one_mul] at this
    omega
  have agreeD : ∀ i < k, uA hχ.1 i = uA hχ'.1 i := fun i hi => (τag i (by omega)).symm
  have oppD : ∃ i < k, uA (isConnectedSkew_rotate hχ'.1) i ≠ uA hχ.1 i :=
    ⟨j, by omega, jne⟩
  have notTurnD : ¬ IsTranslate (rotate χ.D) χ'.D := by
    intro c
    have c' : IsTranslate χ.D (rotate χ'.D) := by
      obtain ⟨v, hv⟩ := c
      refine ⟨-v, ?_⟩
      rw [hv, rotate_translate_eq, SkewGluing.rotate_rotate]
    exact jne (congrFun (uA_of_isTranslate hχ.1 (isConnectedSkew_rotate hχ'.1) c'
      (hJ ▸ (span_rotate.trans spanD).symm)) j).symm
  have pairD : IsNonrotationPair χ.D χ'.D := ⟨hχ.1, hχ'.1, coD, notD, notTurnD⟩
  have JA : J < span A := by
    have : J * 2 ≤ J * f := Nat.mul_le_mul_left J f2
    omega
  have chartD : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf χ.D :=
    I.smaller J (by omega) χ.D χ'.D pairD rfl
  obtain ⟨T₂, hT₂, f₂, mem₂, g2, ghalf, temp₂, -, lag₂, dv₂, -, -⟩ :=
    I.maximal pairD (by omega) I.smaller chartD
  have e := direct_of_lags hχ.1 hχ'.1 hT₂ agreeD oppD lag₂ dv₂ mem₂
  rw [e] at temp₂
  exact noOuter χ χ' hχ hχ' hω chA chT hf f₂ g2 ghalf temp₂

end SkewExistenceAyb
