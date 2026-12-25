/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Lift
import SkewExistenceAyb.History.CenteredPair
import SkewExistenceAyb.History.LocalTransfer
import SkewExistenceAyb.History.PitchStopStep

/-!
# `subsec:lag-row`: the neutral outer term, and the stop from the centered item

The outers `(D, E)` of the centered pair at its largest pitch are turns of each other, or their
oriented reading at the smaller span uses the turned mate: a direct template would contradict
`lem:maximal`.  Its pitch `b` exceeds the lag of the outers, which is at least `s / f`, and the
template lifts to the composites through `ω^*` at the pitch `b f ≥ s + f`.  So below `s + f` the
opposed log rows of the pair are those of the comparison with equal outers.

**Differs from the paper's route.**  The outer term is removed by lifting the template of the
outers to the composites rather than by reading it in the coarse letters.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes SkewExistenceAyb.Clocks
open PowerSeries (coeff constantCoeff)

/-- Translates have the same inputs. -/
private theorem uA_of_translate {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {v : ℤ × ℤ} (e : B = SkewGluing.translate v A) : uA hB = uA hA := by
  have t : IsTranslate A B := ⟨v, e⟩
  have sp : span B = span A := by rw [e, span_translate]
  exact (uA_congr hA hB sp.symm fun k hk => words_of_isTranslate hA t hk).symm

/-- **The pitch of the centered pair with its neutral outer term.** -/
theorem neutral_of_maximal {M s : ℕ} {A B : Diagram} (h : IsNonrotationPair A B)
    (hM : span A ≤ M) (hF : FirstMarkBelow M) (hO : OrientedBelow M)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A)
    (low : ∀ i < s, uA h.right i = uA h.left i) (ne : uA h.right s ≠ uA h.left s)
    (opposed : ∃ τ < s, uA (isConnectedSkew_rotate h.right) τ ≠ uA h.left τ) :
    ∃ (f : ℕ) (f0 : f ≠ 0), 2 ≤ f ∧ f ∣ s ∧ f ≤ span A / 2 ∧
      (∃ (χ χ' : Chart) (p : χ.IsProperLegal), χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧
        χ.IsChartOf A ∧ χ'.IsChartOf B ∧ χ.period = f ∧ span χ'.D = span χ.D ∧
        ∀ i < s + f, logRow h.left (isConnectedSkew_rotate h.right) i
          = logRow (p.2.2.2.isConnectedSkew_compose p.1)
              ((MarkedInner.isLegal_rotate p.2.2.2).isConnectedSkew_compose p.1) i) ∧
      ∃ S : PowerSeries HField, ∀ k ≤ span A,
        coeff k (uS h.right * (uS h.left)⁻¹) = coeff k (PowerSeries.expand f f0 S) := by
  classical
  obtain ⟨T, hT, f, mate, f2, fhalf, template, -, lag, dvd, -, noPitch⟩ :=
    Cited.maximal h hM hF hχ
  have f0 : f ≠ 0 := by omega
  -- the maximum is in the direct reading
  have ex : ∃ τ, uA (isConnectedSkew_rotate h.right) τ ≠ uA h.left τ :=
    ⟨opposed.choose, opposed.choose_spec.2⟩
  set τ₀ := Nat.find ex with hτ₀
  have τs : τ₀ < s := lt_of_le_of_lt (Nat.find_le opposed.choose_spec.2) opposed.choose_spec.1
  have τne := Nat.find_spec ex
  have τlow : ∀ j < τ₀, uA (isConnectedSkew_rotate h.right) j = uA h.left j := fun j hj =>
    not_not.1 (Nat.find_min ex hj)
  have τ0 : τ₀ ≠ 0 := fun c => τne (by rw [← hτ₀, c, uA_zero, uA_zero])
  have rr : ∀ {Z : Diagram} (hZ : IsConnectedSkew Z),
      uA (isConnectedSkew_rotate (isConnectedSkew_rotate hZ)) = uA hZ := fun {Z} hZ => by
    refine uA_congr _ _ (by rw [span_rotate, span_rotate]) fun k hk => ?_
    rw [span_rotate, span_rotate] at hk
    have r : span (rotate Z) = span Z := span_rotate
    rw [wordX_rotate (isConnectedSkew_rotate hZ) (by rw [r]; exact hk),
      wordY_rotate (isConnectedSkew_rotate hZ) (by rw [r]; exact hk), r,
      wordX_rotate hZ (Nat.sub_le _ _), wordY_rotate hZ (Nat.sub_le _ _), Nat.sub_sub_self hk]
    exact ⟨rfl, rfl⟩
  have direct : T = B := by
    rcases mate with e | e
    · exact e
    exfalso
    subst e
    have fτ : f ∣ τ₀ := dvd τ₀ τne τlow
    have fle : f ≤ τ₀ := Nat.le_of_dvd (Nat.pos_of_ne_zero τ0) fτ
    obtain ⟨i, i_f, d⟩ := lag
    rw [rr h.right] at d
    exact d (low i (by omega))
  subst direct
  have fs : f ∣ s := dvd s ne low
  obtain ⟨χ, E, p, p', chA, chB, per, schur, S, S0, ratio, -, outerLag, -⟩ :=
    Cited.portQuotientTemplate h.left hT h.coequal f2 fhalf template
  have spanD : span E = span χ.D := (coequal_invariants p.1 p'.1 schur).1.symm
  refine ⟨f, f0, f2, fs, fhalf, ⟨χ, ⟨E, χ.ω⟩, p, p', rfl, chA, chB, per, spanD, ?_⟩, S, ratio⟩
  set ω := χ.ω with hω
  set D := χ.D with hD
  have legal : ω.IsLegal := p.2.2.2
  have legal' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate legal
  have cD : IsConnectedSkew D := p.1
  have cE : IsConnectedSkew E := p'.1
  have cE' : IsConnectedSkew (rotate E) := isConnectedSkew_rotate cE
  have s0 : 0 < s := by omega
  obtain ⟨spA, M2, -, wf⟩ := chart_numbers p chA per
  change span A = span D * f + _ at spA
  change 2 ≤ span D at M2
  have neD : D.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_two p.2.1)
  have neE : E.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_two p'.2.1)
  have fsle : f ≤ s := Nat.le_of_dvd s0 fs
  -- inputs of the pair from those of the composites
  obtain ⟨t, eA⟩ := chA
  obtain ⟨t', eB⟩ := chB
  have cAD := legal.isConnectedSkew_compose cD
  have cBE := legal.isConnectedSkew_compose cE
  have iA : uA h.left = uA cAD := uA_of_translate cAD h.left eA
  have iB : uA hT = uA cBE := uA_of_translate cBE hT eB
  have cOE := legal'.isConnectedSkew_compose cE'
  have cOD := legal'.isConnectedSkew_compose cD
  have iR : uA (isConnectedSkew_rotate hT) = uA cOE := by
    refine uA_of_translate cOE (isConnectedSkew_rotate hT) (v := -t') ?_
    have eB' : T = SkewGluing.translate t' (ω.compose E) := eB
    rw [eB', MarkedInner.rotate_compose neE, SkewGluing.rotate_translate_eq]
  -- the composites through `ω^*` agree below `s + f`
  have agree : ∀ k < s + f, uA cOE k = uA cOD k := by
    by_cases turned : IsTranslate (rotate D) E
    · obtain ⟨v, ev⟩ := turned
      have e : rotate E = SkewGluing.translate (-v) D := by
        rw [ev, SkewGluing.rotate_translate_eq, rotate_rotate]
      have e' : ω.rotate.compose (rotate E)
          = SkewGluing.translate (ω.rotate.outerShift (-v)) (ω.rotate.compose D) := by
        rw [e, MarkedInner.compose_translate_outer _ neD]
      intro k _
      rw [uA_of_translate cOD cOE e']
    by_cases same : IsTranslate D E
    · exfalso
      obtain ⟨v, ev⟩ := same
      have e' : ω.compose E = SkewGluing.translate (ω.outerShift v) (ω.compose D) := by
        rw [ev, MarkedInner.compose_translate_outer _ neD]
      exact ne (by rw [iA, iB, uA_of_translate cAD cBE e'])
    have pair : IsNonrotationPair D E := ⟨cD, cE, schur, same, turned⟩
    have small : span D < M := by
      have : span D * 2 ≤ span D * f := Nat.mul_le_mul_left _ f2
      omega
    obtain ⟨B', hB', b, mate', b2, bhalf, tmpl, lag'⟩ := hO (span D) small D E pair rfl
    rcases mate' with e | e
    · subst e
      exact absurd tmpl (noPitch χ ⟨B', ω⟩ p p' rfl ⟨t, eA⟩ ⟨t', eB⟩ per b b2 bhalf)
    subst e
    obtain ⟨i, ib, d⟩ := lag'
    rw [rr cE] at d
    have exo : ∃ τ, uA cE τ ≠ uA cD τ := ⟨i, d⟩
    set τ := Nat.find exo with hτ
    have τb : τ < b := lt_of_le_of_lt (Nat.find_le d) ib
    have τne' := Nat.find_spec exo
    have τlow' : ∀ j < τ, uA cD j = uA cE j := fun j hj =>
      (not_not.1 (Nat.find_min exo hj)).symm
    have τ0' : 0 < τ := Nat.pos_of_ne_zero fun c => τne' (by rw [← hτ, c, uA_zero, uA_zero])
    have Sτ := (outerLag τ τlow' τne'.symm).2
    have inA : τ * f ≤ span A := by
      have : τ * f ≤ span D * f := Nat.mul_le_mul_right f (by omega)
      omega
    have long : s ≤ τ * f := by
      by_contra c
      refine Sτ ?_
      have z : coeff (τ * f) (uS hT * (uS h.left)⁻¹) = 0 := by
        have dv : (PowerSeries.X : PowerSeries HField) ^ s ∣ uS hT - uS h.left := by
          refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
          rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, low k hk, sub_self]
        have u0 : constantCoeff (uS h.left) ≠ 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk,
            uA_zero]
          exact one_ne_zero
        have e : uS hT * (uS h.left)⁻¹ = 1 + (uS hT - uS h.left) * (uS h.left)⁻¹ := by
          rw [sub_mul, PowerSeries.mul_inv_cancel _ u0]
          ring
        have pos : τ * f ≠ 0 := Nat.mul_ne_zero τ0'.ne' f0
        rw [e, map_add, PowerSeries.coeff_one, ite_eq_right pos, zero_add]
        exact PowerSeries.X_pow_dvd_iff.1 (dv.mul_right _) _ (by omega)
      have r := ratio _ inA
      change coeff (τ * f) (uS hT * (uS h.left)⁻¹) = _ at r
      rwa [r, Nat.mul_comm, PowerSeries.coeff_expand_mul] at z
    have big : s + f ≤ b * f := by
      obtain ⟨q, hq⟩ := fs
      have h1 : τ * f + f ≤ b * f := by
        have := Nat.mul_le_mul_right f (show τ + 1 ≤ b by omega)
        rwa [add_mul, one_mul] at this
      omega
    -- lift the template of the outers to the composites through `ω^*`
    have χ₁ : (⟨D, ω.rotate⟩ : Chart).IsProperLegal := by
      refine ⟨cD, p.2.1, ?_, legal'⟩
      rw [MarkedInner.rotate_E, SkewGluing.Chart.card_rotate]
      exact p.2.2.1
    have χ₂ : (⟨rotate E, ω.rotate⟩ : Chart).IsProperLegal := by
      refine ⟨cE', ?_, χ₁.2.2.1, legal'⟩
      rw [SkewGluing.Chart.card_rotate]
      exact p'.2.1
    have coeq : cellSchur (ω.rotate.compose (rotate E)) = cellSchur (ω.rotate.compose D) :=
      cellSchur_compose_eq legal' cE' cD ((cellSchur_rotate E).trans schur.symm)
    have per' : (⟨D, ω.rotate⟩ : Chart).period = f := by
      change ω.rotate.period = f
      rw [MarkedInner.period_rotate]
      exact per
    have chart0 : ∀ χ : Chart, χ.IsChartOf χ.parent := fun χ => ⟨0, by
      simp [SkewGluing.translate]⟩
    have lifted := commonTemplate_lift Cited.pitch χ₁ χ₂ rfl (chart0 ⟨D, ω.rotate⟩)
      (chart0 ⟨rotate E, ω.rotate⟩) per' cOD cOE coeq tmpl
    have spanO := (chart_numbers χ₁ (chart0 ⟨D, ω.rotate⟩) per').1
    have bf2 : 2 ≤ b * f := le_trans b2 (Nat.le_mul_of_pos_right _ (by omega))
    have bfhalf : b * f ≤ span (ω.rotate.compose D) / 2 := by
      change span (ω.rotate.compose D) = span D * f + _ at spanO
      have : b * 2 * f ≤ span D * f := Nat.mul_le_mul_right f (by omega)
      rw [mul_right_comm] at this
      omega
    obtain ⟨-, -, -, -, -, -, -, -, S', S'0, -, inputs, -, -⟩ :=
      Cited.portQuotientTemplate cOD cOE coeq.symm bf2 bfhalf lifted
    intro k hk
    have kO : k ≤ span (ω.rotate.compose D) := by omega
    rw [inputs k kO, PowerSeries.coeff_mul, sum_eq_single (0, k)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_expand, S'0, one_mul, PowerSeries.coeff_mk]
    · rintro ⟨x, y⟩ hxy hne
      rw [HasAntidiagonal.mem_antidiagonal] at hxy
      have hxy : x + y = k := hxy
      have x0 : x ≠ 0 := fun c => hne (by rw [c, show y = k by omega])
      rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (fun dv => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero x0) dv
        omega), zero_mul]
    · exact fun c => absurd (HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add k)) c
  -- hence the log rows
  intro i hi
  have e₁ : logRow h.left (isConnectedSkew_rotate hT) i = logRow cAD cOE i := by
    unfold logRow zlog uS
    rw [iA, iR]
  have e₂ : logRow cAD cOE i = logRow cAD cOD i := by
    have z : logRow cOD cOE i = 0 := logRow_eq_zero cOD cOE fun j ji => agree j (by omega)
    have split : logRow cAD cOE i = logRow cAD cOD i + logRow cOD cOE i := by
      unfold logRow
      ring
    rw [split, z, add_zero]
  exact e₁.trans e₂

variable {F G D D' : Diagram} {N a l : ℕ}

/-- **`subsec:lag-row`, the branch `f ≤ κ`, from the centered item.**  As
`pitch_stable_of_centered_item`, with the oriented reading below the span of the item: there is a
pitch `f ∣ s` whose rows vanish below `min κ f`, and if `f ≤ κ` every completed cycle of `[Y]` is
stable at `f`, the least period `d` of its leading cycle divides `f`, and the restricted growth
from `d` stops at a divisor of `f`. -/
theorem pitch_stop_of_centered_item (h : Coequal F G N) {R s γ κ m : ℕ} (large : 4 ≤ R)
    (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i) (ne : uA h.left s ≠ uA h.right s)
    (turnedLag : ∃ τ < s, uA h.turn.right τ ≠ uA h.turn.left τ)
    (M : Matched (D := D) (D' := D') h a l) (centre : 2 * a + l = N)
    {H e : ℕ} (Nm : N = m + H) (width : H + 2 * s ≤ l) (long : 3 * s ≤ l)
    {n : ℕ} (Nn : N = n + e) (es : e < s) (mn : m ≤ n) (nlarge : 3 * s ≤ n)
    (belowX : ∀ i b, i + b < m → ent h.xM i b = 0)
    (belowY : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    (P : IsNonrotationPair D D') {B : ℕ} (hM : span D ≤ B) (hF : FirstMarkBelow B)
    (hO : OrientedBelow B) (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf D)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X Y : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (hY : ∀ a c, Y a c = substXY Ψ (ent h.turn.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∃ f, 2 ≤ f ∧ f ∣ s ∧
      (∀ i, 0 < i → i < min κ f → ∀ c ≤ N, X (s + i) c = 0) ∧
      (f ≤ κ → ∀ Yc : ℕ → ℤ → HField, (∀ v x, Yc v (x + s) = Yc v x) →
        (∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x) →
        (∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
          Yc v x = Y x (n + v - x)) →
        Stable Yc n f ∧ ∀ d, 0 < d → d ∣ s → (∀ x, Yc 0 (x + d) = Yc 0 x) →
          (∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u) →
          d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
            ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q) := by
  have s0 : 0 < s := by omega
  have Rs : 4 * s ≤ R * s := Nat.mul_le_mul_right s large
  have al : a + l < N := h.span_left ▸ M.left.lt_span
  have lowM := inputs_transfer M belowX (s := s) (by omega) (by omega)
    (fun i is => (low i is).symm) ne.symm
  have T := centered_turn M centre
  have opposed : ∃ τ < s, uA (isConnectedSkew_rotate P.right) τ ≠ uA P.left τ := by
    have ex := turnedLag
    set τ := Nat.find ex with hτ
    have τs : τ < s := (Nat.find_spec ex).1
    have τne : uA h.turn.right τ ≠ uA h.turn.left τ := (Nat.find_spec ex).2
    have τlow : ∀ j < τ, uA h.turn.right j = uA h.turn.left j := fun j jτ =>
      not_not.1 fun c => Nat.find_min ex jτ ⟨by omega, c⟩
    exact ⟨τ, τs, (inputs_transfer T belowY (s := τ) (by omega) (by omega) τlow τne).2⟩
  obtain ⟨f, f0, f2, fs, -, ⟨χ, χ', p, p', om, chA, chB, per, spanD, neutral⟩, S, ratio⟩ :=
    neutral_of_maximal P hM hF hO hχ lowM.1 lowM.2 opposed
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have sD : span D = l := M.left.span_eq
  have rows := rows_of_physical_rows h (by omega) γs NR (min_le_left κ f) κs low h0 h1 hX grid
    input counted fun i i0 ib c cN => by
      refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_) c cN
      rw [log_transfer M belowX (b := 2 * s) (by omega) (by omega) (by omega), sub_eq_zero]
      exact zlog_coeff_of_ratio M.left.connected M.right.connected (b := s + i + 1) f0 S
        (fun k hk => ratio k (by omega)) (by omega) fun d =>
          Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right fs).1 d)
  refine ⟨f, f2, fs, fun i i0 ib => (rows i i0 ib).2, fun fκ Yc periodic skew agree => ?_⟩
  -- at `f = s` the period is the one of the completed cycles
  rcases fle.lt_or_eq with fs' | fs'
  swap
  · have stable : Stable Yc n f := fun v _ _ x _ => by
      rw [fs']
      exact periodic v x
    refine ⟨stable, fun d d0 ds _ _ => ?_⟩
    have df : d ∣ f := fs' ▸ ds
    exact ⟨df, stopped_step_dvd_pitch d0 s0 ds periodic (by omega) df stable⟩
  have f2s : 2 * f ≤ s := by
    obtain ⟨k, hk⟩ := fs
    have : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    have := Nat.mul_le_mul_left f this
    omega
  have flat : ∀ t, 2 ≤ t → t ≤ f → coeff t Ψ = 0 := fun t t2 tf => by
    have := (rows (t - 1) (by omega) (by omega)).1
    rwa [show t - 1 + 1 = t by omega] at this
  have reach : s + 2 * f ≤ span χ.D * f := by
    obtain ⟨sp, -, -, wf⟩ := chart_numbers p chA per
    omega
  have transfer : ∀ i < s + 2 * f,
      logRow h.left (isConnectedSkew_rotate h.right) i
        = logRow P.left (isConnectedSkew_rotate P.right) i := fun i ib => by
    unfold logRow
    congr 1
    exact log_transfer T belowY (b := 2 * s) (by omega) (by omega) (by omega)
  have stable : Stable Yc n f :=
    stable_of_translation nlarge s0 fs periodic skew agree fun v vf x x0 xf vx xs =>
      pitch_translation h P.left P.right p p' om chA chB per spanD Nn nlarge fle reach
        transfer h0 h1 flat belowY hY vf x0 xf vx xs
  refine ⟨stable, fun d d0 ds leadPeriod least => ?_⟩
  have dle : d ≤ s := Nat.le_of_dvd s0 ds
  refine stop_of_translation d0 ds s0 fs periodic leadPeriod least agree stable
    fun x x0 xd => ?_
  have := translation_of_move h (f := f) (x := x) (v := 0) (T := f) Nn h0 h1 flat belowY hY
    (by omega) x0 (by omega) (by omega) fun j j' jj => by
      rw [transfer x (by omega), transfer (x + f) (by omega)]
      exact move_of_neutral P.left P.right p chA per (by omega) neutral x0 (by omega) j j' jj
  simpa only [Nat.add_zero] using this

end SkewExistenceAyb.History
