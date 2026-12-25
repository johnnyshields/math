/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.TrueStrip
import SkewExistenceAyb.Grids.Doubled
import SkewExistenceAyb.Boundary.Euler

/-!
# The assembly of the projection data

For the earlier case of `lem:smaller-grid`: the two words are composites through marks of the pitch
`f`, so their true projections are strip projections on the rows off `f`.  This gives the grid,
agreement and commutator clauses of `ProjectionData`; a responding row below `f` at the lag, by the
Euler identity; and `p ∣ f`, by translating that row.  Only the restoration of the masks is left as
a hypothesis (`MaskRestoration`).

**Differs from the paper's route.**  The responding input is bounded by the vanishing of the strip
entries from an input block to an earlier output block, not by the first cut.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewExistenceAyb.Classification SkewExistenceAyb.Induction
  PowerSeries Finset MvPolynomial

variable {f N : ℕ} {A B : Diagram}

/-- A strip entry from an input at or past the period start to a negative output vanishes. -/
theorem stripList_of_neg (S : AnyStrip LambdaField f jtSeries) (f0 : 0 < f) {t o : ℤ}
    (ho : o < 0) (hx : 0 ≤ o + t) : stripList S t o = 0 := by
  have fz : (0 : ℤ) < f := by exact_mod_cast f0
  set q : ℕ := (-o).toNat with hq
  have hqo : (0 : ℤ) ≤ o + q * f := by
    have h1 : (q : ℤ) = -o := Int.toNat_of_nonneg (by omega)
    have h2 : (q : ℤ) * 1 ≤ q * f := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  obtain ⟨o', ho'⟩ := Int.eq_ofNat_of_zero_le hqo
  have per : stripList S t o = stripList S t (o' : ℤ) := by
    have h : Function.Periodic (stripList S t) (f : ℤ) := fun x => stripList_periodic S t x
    rw [← ho', h.nat_mul q o]
  unfold stripList sLevel
  unfold stripList sLevel at per
  rw [per, ite_eq_right]
  set x : ℕ := ((o' : ℤ) + t).toNat with hxdef
  have xc : (x : ℤ) = o' + t := Int.toNat_of_nonneg (by
    have h2 : (q : ℤ) * 1 ≤ q * f := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have : (0 : ℤ) ≤ (q : ℤ) * f := by positivity
    omega)
  rw [← xc, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_mod]
  -- the output lies in an earlier block than the input
  have h1 : o' < q * f := by
    have : (o' : ℤ) < q * f := by omega
    exact_mod_cast this
  have h2 : q * f ≤ x := by
    have : ((q * f : ℕ) : ℤ) ≤ x := by
      push_cast
      omega
    exact_mod_cast this
  have h3 : q ≤ x / f := (Nat.le_div_iff_mul_le f0).2 h2
  have h4 : q * f ≤ x / f * f := Nat.mul_le_mul_right f h3
  have h5 := Nat.div_add_mod' x f
  omega

/-- A strip entry at an output in the first block from an input past that block vanishes. -/
theorem stripList_of_block (S : AnyStrip LambdaField f jtSeries) (f0 : 0 < f) {o x : ℕ}
    (ho : o < f) (hx : f ≤ x) : stripList S ((x : ℤ) - o) o = 0 := by
  unfold stripList sLevel
  rw [show (o : ℤ) + ((x : ℤ) - o) = x by ring, ← Int.natCast_mod, Int.toNat_natCast,
    Nat.mod_mod, ite_eq_right]
  have h1 : 1 ≤ x / f := (Nat.le_div_iff_mul_le f0).2 (by omega)
  have h2 : 1 * f ≤ x / f * f := Nat.mul_le_mul_right f h1
  have h3 := Nat.div_add_mod' x f
  omega

/-! ### The response at the lag -/

theorem dh_uA_last (hA : IsConnectedSkew A) (hN : span A = N) (N0 : 0 < N) (n : ℕ) :
    dh ⟨N, N0⟩ (uA hA n) = 0 := by
  obtain ⟨S⟩ := nonempty_seats hA
  have z : ∀ p ∈ supported ℚ (lettersBelow N), pderiv (⟨N, N0⟩ : ℕ+) p = 0 := by
    intro p hp
    refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
    have : (⟨N, N0⟩ : ℕ+) ∈ lettersBelow N := mem_supported.1 hp hv
    exact lt_irrefl N this
  have d0 : S.properDet ≠ 0 := fun c => S.properDet_map_ne_zero (by rw [c, map_zero])
  rw [uA_eq_cleared hA S]
  refine (dh_div _ _ d0).trans ?_
  have m1 : clearedNum S n ∈ supported ℚ (lettersBelow N) := by
    rw [← hN]
    exact clearedNum_mem S n
  have m2 : S.properDet ∈ supported ℚ (lettersBelow N) := by
    rw [← hN]
    exact S.properDet_mem
  have e1 := z _ m1
  have e2 := z _ m2
  erw [e1, e2]
  erw [zero_mul, mul_zero, sub_zero, map_zero, zero_div]

theorem coeff_ratio_rec (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (n : ℕ) :
    uA hB n = ∑ i ∈ range (n + 1), coeff i (ratio hA hB) * uA hA (n - i) := by
  have := congrArg (coeff n) (ratio_mul hA hB)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk] at this
  simp only [coeff_mk] at this
  exact this.symm

/-- The coefficient `R[n]` of the ratio is homogeneous of weight `n`. -/
theorem eul_ratio (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hsA : span A = N)
    (hsB : span B = N) (n : ℕ) :
    eul N (coeff n (ratio hA hB)) = n * coeff n (ratio hA hB) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (eul N) (coeff_ratio_rec hA hB n)
    rw [eul_uA hB hsB, eul_sum] at h
    have term : ∀ i ∈ range n, eul N (coeff i (ratio hA hB) * uA hA (n - i))
        = (n : HField) * (coeff i (ratio hA hB) * uA hA (n - i)) := by
      intro i hi
      rw [mem_range] at hi
      rw [eul_mul, ih i hi, eul_uA hA hsA, Nat.cast_sub hi.le]
      ring
    rw [sum_range_succ, sum_congr rfl term, Nat.sub_self, uA_zero, mul_one] at h
    conv_lhs at h => rw [coeff_ratio_rec hA hB n, sum_range_succ, Nat.sub_self, uA_zero, mul_one]
    rw [mul_add, mul_sum] at h
    exact (add_left_cancel h).symm

theorem dh_ratio_last (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hsA : span A = N)
    (hsB : span B = N) (N0 : 0 < N) (n : ℕ) : dh ⟨N, N0⟩ (coeff n (ratio hA hB)) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (dh ⟨N, N0⟩) (coeff_ratio_rec hA hB n)
    rw [dh_uA_last hB hsB N0] at h
    replace h := h.trans (dh_sum _ _ _)
    rw [sum_range_succ] at h
    have term : ∀ i ∈ range n, dh ⟨N, N0⟩ (coeff i (ratio hA hB) * uA hA (n - i)) = 0 := by
      intro i hi
      rw [mem_range] at hi
      refine (dh_mul _ _ _).trans ?_
      rw [ih i hi, dh_uA_last hA hsA N0, zero_mul, mul_zero, add_zero]
    rw [sum_eq_zero term, zero_add] at h
    rw [Nat.sub_self, uA_zero, mul_one] at h
    exact h.symm

/-- **The response at the lag as a derivative.**  If `R - 1` starts at `z ^ a`, the entry of
`P_A - P_B` at row `a` and input `j ≥ 1` is the derivative of `R[a]` in the direction `z ^ j`. -/
theorem lambda_at_lag (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hsA : N = span A)
    (hsB : N = span B) {a : ℕ} (a0 : 0 < a) (aN : a < N)
    (low : ∀ i, 0 < i → i < a → coeff i (ratio hA hB) = 0) {j : ℕ} (j0 : 0 < j) :
    trueEntry hA hsA a j - trueEntry hB hsB a j
      = dirK N (fun ℓ => cf ℓ (heatT N * mon N j)) (coeff a (ratio hA hB)) := by
  have N0 : 0 < N := by omega
  set W := properWord hA hsA with hW
  set W' := properWord hB hsB with hW'
  set e := mon N j with he
  have edir : e ∈ directions N := by
    refine Ideal.mem_span_singleton.2 ⟨tr N (PowerSeries.X ^ (j - 1)), ?_⟩
    rw [he, ← map_mul, ← pow_succ']
    congr 2
    omega
  set r : Trunc N := tr N (ratio hA hB) with hr
  have hu : (W'.u : Trunc N) = r * W.u := by
    change (signalT hB N : Trunc N) = r * (signalT hA N : Trunc N)
    rw [signalT_val, signalT_val, hr, ← map_mul, ratio_mul]
  have pres : ∀ (k : ℕ), k < N → ∀ x : Trunc N, cf k x = 0 → cf k (logHeat N e x) = 0 :=
    fun k hk x h => by rw [cf_logHeat _ _ hk, h, dirK_zero]
  have hZ : ∀ (C : Diagram) (hC : IsConnectedSkew C) (hsC : N = span C),
      ∀ z ∈ (properWord hC hsC).Z, logHeat N e z ∈ (properWord hC hsC).Z := by
    intro C hC hsC z hz i
    exact pres _ (hsC ▸ (Classical.choice (nonempty_seats hC)).properX_lt i) z (hz i)
  have h1 := W.signal_derivation (logHeat N e) (logHeat_heat N0 edir)
    (fun x hx k hk h => pres k hk x (hx k hk h)) (hZ A hA hsA)
  have h2 := W'.signal_derivation (logHeat N e) (logHeat_heat N0 edir)
    (fun x hx k hk h => pres k hk x (hx k hk h)) (hZ B hB hsB)
  have leib : logHeat N e (r * W.u) = r * logHeat N e W.u + W.u * logHeat N e r :=
    dirT_mul _ _ _
  rw [hu, leib, h1] at h2
  have key : (W.P e - W'.P e) * r = logHeat N e r := by
    have h3 : (W.P e - W'.P e) * r * W.u = logHeat N e r * W.u := by linear_combination -h2
    exact W.u.isUnit.mul_right_cancel h3
  have z : cf 0 (W.P e - W'.P e) = 0 := by
    have img : ∀ (C : Diagram) (hC : IsConnectedSkew C) (hsC : N = span C),
        cf 0 ((properWord hC hsC).P e) = 0 := by
      intro C hC hsC
      have h0 : cf 0 ((properWord hC hsC).proj (e * (properWord hC hsC).u)) = 0 :=
        (properWord hC hsC).mem _ 0 N0 fun c => lt_irrefl _ c.2
      rw [ProperWord.P, cf_mul N0, sum_range_one, h0, zero_mul]
    rw [cf_sub N0, hW, hW', img A hA hsA, img B hB hsB, sub_self]
  have r0 : cf 0 r = 1 := by rw [hr, cf_tr N0, constantCoeff_ratio]
  have ra : cf a r = coeff a (ratio hA hB) := by rw [hr, cf_tr aN]
  have hcf := congrArg (cf a) key
  rw [cf_logHeat _ _ aN, cf_mul aN, sum_eq_single_of_mem a (self_mem_range_succ a),
    Nat.sub_self, r0, mul_one, cf_sub aN, ra] at hcf
  · exact hcf
  · intro i hi hne
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [z, zero_mul]
    have : cf (a - i) r = 0 := by
      rw [hr, cf_tr (by omega)]
      exact low _ (by omega) (by omega)
    rw [this, mul_zero]

/-- **A responding row at the lag.**  For `0 < a < f` with `R - 1` starting at `z ^ a`, and `A`,
`B` with strips of period `f`, some input `0 < j < f` has a nonzero entry of `P_A - P_B` at
row `a`. -/
theorem exists_response (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hsA : N = span A)
    (hsB : N = span B) {a : ℕ} (a0 : 0 < a) (af : a < f) (fN : f ≤ N)
    (low : ∀ i, 0 < i → i < a → coeff i (ratio hA hB) = 0) (hne : coeff a (ratio hA hB) ≠ 0)
    (block : ∀ j, f ≤ j → trueEntry hA hsA a j = 0 ∧ trueEntry hB hsB a j = 0) :
    ∃ j, 0 < j ∧ j < f ∧ trueEntry hA hsA a j - trueEntry hB hsB a j ≠ 0 := by
  by_contra hc
  push Not at hc
  have aN : a < N := by omega
  have N0 : 0 < N := by omega
  set r := coeff a (ratio hA hB) with hr
  set d : ℕ → HField := fun ℓ => if h : 0 < ℓ then dh ⟨ℓ, h⟩ r else 0 with hd
  have vanish : ∀ j, 0 < j → ∑ ℓ ∈ range N, (if j ≤ ℓ then hK (ℓ - j) else 0) * d ℓ = 0 := by
    intro j j0
    have h1 : trueEntry hA hsA a j - trueEntry hB hsB a j = 0 := by
      rcases lt_or_ge j f with h | h
      · exact sub_eq_zero.2 (sub_eq_zero.1 (hc j j0 h))
      · rw [(block j h).1, (block j h).2, sub_self]
    rw [lambda_at_lag hA hB hsA hsB a0 aN low j0] at h1
    refine Eq.trans (sum_congr rfl fun ℓ hℓ => ?_) h1
    rw [mem_range] at hℓ
    have e : cf ℓ (heatT N * mon N j) = if j ≤ ℓ then hK (ℓ - j) else 0 := by
      rw [heatT, mon, ← map_mul, cf_tr hℓ, PowerSeries.coeff_mul_X_pow']
      split_ifs
      · rw [coeff_mk]
      · rfl
    beta_reduce
    rw [e]
  -- the system is triangular
  have dz : ∀ m ℓ, N - ℓ = m → 0 < ℓ → ℓ < N → d ℓ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro ℓ hm ℓ0 ℓN
      have h := vanish ℓ ℓ0
      rw [sum_eq_single_of_mem ℓ (mem_range.2 ℓN), ite_eq_left le_rfl, Nat.sub_self] at h
      · rwa [show (hK 0 : HField) = 1 by simp [hK], one_mul] at h
      · intro i hi hne'
        rw [mem_range] at hi
        split_ifs with c
        · rw [ih (N - i) (by omega) i rfl (by omega) hi, mul_zero]
        · rw [zero_mul]
  have all : ∀ ℓ (h : 0 < ℓ), ℓ ≤ N → dh ⟨ℓ, h⟩ r = 0 := by
    intro ℓ ℓ0 ℓN
    rcases ℓN.lt_or_eq with h | rfl
    · have := dz _ ℓ rfl ℓ0 h
      simpa only [hd, dite_eq_left ℓ0] using this
    · exact dh_ratio_last hA hB hsA.symm hsB.symm ℓ0 a
  have e0 : eul N r = 0 := by
    unfold eul
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    have : ((j + 1).toPNat' : ℕ+) = ⟨j + 1, Nat.succ_pos j⟩ := by
      apply PNat.coe_injective
      simp
    rw [this, all (j + 1) (Nat.succ_pos j) hj, mul_zero]
  rw [hr, eul_ratio hA hB hsA.symm hsB.symm a, ← hr] at e0
  have : CharZero HField := charZero_of_injective_algebraMap (algebraMap ℚ HField).injective
  exact hne ((mul_eq_zero.1 e0).resolve_left (Nat.cast_ne_zero.2 a0.ne'))

/-! ### The assembly -/

/-- **The one remaining input of the earlier case: restoring the masks.**  `S`, `S'` are the strips
of a mark of `A` of period `f` and of its turn, and their lists are the true proper projections of
`A`, `B` on the rows off `f`.  A
template on both at a `d` with `p ∣ d ∣ f`, `d` dividing every responding row below `f`, is to give
a common template of `A`, `B` at `d`. -/
def MaskRestoration (A B : Diagram) (p f : ℕ) : Prop :=
  ∀ (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hs : span A = span B)
    (S S' : AnyStrip LambdaField f jtSeries) (χ χ' : Chart) (R2 : Diagram),
    χ.IsProperLegal → χ.IsChartOf A → χ.period = f →
    χ'.IsProperLegal → χ'.IsChartOf (rotate B) → χ'.ω = χ.ω →
    IsConnectedSkew R2 → span R2 = 2 →
    (∀ k ≤ 2, wordX R2 k = (if k = 2 then 1 else 0) ∧ wordY R2 k = (if k = 0 then 1 else 0)) →
    StripData S (χ.ω.compose R2) → StripData S' (SkewGluing.rotate (χ.ω.compose R2)) →
    (∃ a, 0 < a ∧ a < f ∧ (∀ i < a, uA hA i = uA hB i) ∧
      ∃ j < f, trueEntry hA rfl a j - trueEntry hB hs a j ≠ 0) →
    (∀ o x : ℕ, o < 2 * f → ¬f ∣ o → trueEntry hA rfl o x = stripList S ((x : ℤ) - o) o) →
    (∀ o x : ℕ, o < 2 * f → ¬f ∣ o → trueEntry hB hs o x = stripList S' ((x : ℤ) - o) o) →
    ∀ d, p ∣ d → d ∣ f →
      (∀ k < f, (∃ j < f, trueEntry hA rfl k j - trueEntry hB hs k j ≠ 0) → d ∣ k) →
      StripTmpl S d → StripTmpl S' d → CommonTemplate d A B

/-- **The projection data from the restoration of the masks**, in the earlier case. -/
theorem projectionData_of_restoration (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (h : IsNonrotationPair A B)
    (hp : 1 < gridDivisor h.left h.right) {f : ℕ} (hpf : gridDivisor h.left h.right < f)
    (hfA : f ≤ span A / 2) (ht : CommonTemplate f A (rotate B)) (hlag : LagLt h.left h.right f)
    (restore : MaskRestoration A B (gridDivisor h.left h.right) f) :
    ProjectionData A B (gridDivisor h.left h.right) f := by
  classical
  set p := gridDivisor h.left h.right with hpdef
  have f2 : 2 ≤ f := by omega
  have f0 : 0 < f := by omega
  have p0 : 0 < p := by omega
  have hA := h.left
  have hB := h.right
  have hsAB : span A = span B := (coequal_invariants hA hB h.coequal).1
  set N := span A with hN
  have hB' := isConnectedSkew_rotate hB
  have coB' : cellSchur A = cellSchur (rotate B) := h.coequal.trans (cellSchur_rotate B).symm
  -- the marks
  obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart hA f2 hfA
  obtain ⟨E, -, -, coD, hχ', hch'⟩ := exists_outer hP hfix hfaith hA hB' coB' hχ hch hper ht
  set χ' : Chart := ⟨E, χ.ω⟩ with hχ'def
  obtain ⟨hspanA, -, -, hwf⟩ := chart_numbers hχ hch hper
  set M := span χ.D with hM
  have hD := hχ.1
  have hE : IsConnectedSkew E := hχ'.1
  have M3 : 3 ≤ M := by
    have hne : ¬IsTranslate χ.D E := by
      intro c
      obtain ⟨-, S, hR, -, hone⟩ := outers_quotient hP hfaith hA hB' hχ hχ' rfl hch hch' coB'
        hper (by omega : f ≠ 0)
      have hu : uA hD = uA hE := (uA_of_isTranslate hD hE c).symm
      have hS1 := hone hu
      have uu : uA hB' = uA hA := by
        funext k
        rcases lt_or_ge k N with hk | hk
        swap
        · rw [uA_of_le hB' (by rw [span_rotate]; omega), uA_of_le hA hk]
        rw [coeff_ratio_rec hA hB' k, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _)),
          constantCoeff_ratio, one_mul, Nat.sub_zero]
        intro i hi i0
        rw [mem_range] at hi
        rw [hR i (by omega), hS1, map_one, PowerSeries.coeff_one, ite_eq_right i0, zero_mul]
      have tr1 := eq_translate_of_uA_eq hA hB' (by rw [span_rotate]; omega) uu.symm
      refine h.not_turn ?_
      obtain ⟨v, hv⟩ := tr1
      have e := congrArg SkewGluing.rotate hv
      rw [SkewGluing.rotate_rotate, rotate_translate_eq] at e
      exact ⟨-v, e⟩
    obtain ⟨D0, D00, -, -, hu0, hlt⟩ := exists_first_coeff_ratio hD hE coD hne
    have := eq_half hD hE coD hne D00 (fun i hi => (hlt i hi).symm) hu0.symm
    omega
  have MfN : M * f ≤ N := by omega
  have f3N : 3 * f ≤ N := le_trans (Nat.mul_le_mul_right f M3) MfN
  have f2M : 2 * f ≤ M * f := Nat.mul_le_mul_right f (by omega)
  -- the strips of the two words
  obtain ⟨R2, hR2, sR2, wR2⟩ := exists_row (n := 2) two_pos
  obtain ⟨S, data, -, hS⟩ := trueEntry_eq_stripList hP hA hχ hch hper hR2 sR2 wR2
  rw [← hM] at hS
  have hχB : χ'.rotate.IsProperLegal := hχ'.rotate
  have hchB : χ'.rotate.IsChartOf B := by
    obtain ⟨t, ht'⟩ := hch'
    refine ⟨-t, ?_⟩
    change B = SkewGluing.translate (-t) (χ.ω.rotate.compose (SkewGluing.rotate E))
    have hne : E.Nonempty := hE.2.1
    have e := congrArg SkewGluing.rotate ht'
    rw [SkewGluing.rotate_rotate, rotate_translate_eq] at e
    rw [MarkedInner.rotate_compose hne χ.ω]
    exact e
  have hperB : χ'.rotate.period = f := hper
  have hR2r := isConnectedSkew_rotate hR2
  have wR2r : ∀ k ≤ 2, wordX (SkewGluing.rotate R2) k = (if k = 2 then 1 else 0) ∧
      wordY (SkewGluing.rotate R2) k = (if k = 0 then 1 else 0) := by
    intro k hk
    have hk' : k ≤ span R2 := by omega
    rw [wordX_rotate hR2 hk', wordY_rotate hR2 hk', sR2, (wR2 (2 - k) (by omega)).2]
    constructor
    · exact if_congr (by omega) rfl rfl
    · rw [(wR2 (2 - k) (by omega)).1]
      exact if_congr (by omega) rfl rfl
  obtain ⟨S', data', -, hS'⟩ := trueEntry_eq_stripList hP hB hχB hchB hperB hR2r
    (by rw [span_rotate, sR2]) wR2r
  have data'' : StripData S' (SkewGluing.rotate (χ.ω.compose R2)) := by
    have e : χ'.rotate.ω.compose (SkewGluing.rotate R2)
        = SkewGluing.rotate (χ.ω.compose R2) := MarkedInner.rotate_compose hR2.2.1 χ.ω
    rw [e] at data'
    exact data'
  have spanE : span χ'.rotate.D = M := by
    change span (SkewGluing.rotate E) = M
    rw [span_rotate]
    exact (coequal_invariants hD hE coD).1.symm
  rw [spanE] at hS'
  -- the two projections with the common aperture `N`
  have hsB : N = span B := hsAB
  have hS'' : ∀ o x : ℕ, o < M * f → ¬f ∣ o →
      trueEntry hB hsB o x = stripList S' ((x : ℤ) - o) o := by
    have key : ∀ (n : ℕ) (e : n = span B) o x, trueEntry hB e o x = trueEntry hB rfl o x := by
      rintro n rfl o x
      rfl
    intro o x ho hfo
    rw [key N hsB]
    exact hS' o x ho hfo
  have hgrid : ∀ k < N, ¬p ∣ k → coeff k (ratio hA hB) = 0 := fun k hk hpk =>
    coeff_ratio_of_not_dvd hA hB rfl hk hpk
  obtain ⟨g1, g2⟩ := priv_comm_entries (N := N) hA hB rfl hsB hgrid
  set Λ : ℤ → ℤ → HField := fun k j => if 0 ≤ k ∧ k < N ∧ 0 ≤ j then
    trueEntry hA rfl k.toNat j.toNat - trueEntry hB hsB k.toNat j.toNat else 0 with hΛ
  have Λnat : ∀ k j : ℕ, k < N → Λ k j = trueEntry hA rfl k j - trueEntry hB hsB k j := by
    intro k j hk
    simp only [hΛ, Int.toNat_natCast]
    rw [ite_eq_left ⟨Int.natCast_nonneg _, by exact_mod_cast hk, Int.natCast_nonneg _⟩]
  -- the response at the lag
  obtain ⟨a, a0, aN, ha, -, halt⟩ := exists_first_coeff_ratio hA hB h.coequal h.not_same
  have low : ∀ i, 0 < i → i < a → coeff i (ratio hA hB) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro i0 ia
      have e := coeff_ratio_rec hA hB i
      rw [halt i ia, sum_range_succ, Nat.sub_self, uA_zero, mul_one,
        sum_eq_single_of_mem 0 (mem_range.2 i0), constantCoeff_ratio, one_mul, Nat.sub_zero] at e
      · exact left_eq_add.1 e
      · intro x hx x0
        rw [mem_range] at hx
        rw [ih x hx (Nat.pos_of_ne_zero x0) (by omega), zero_mul]
  have pa : p ∣ a := gridDivisor_dvd a0 aN.le ha
  have af : a < f := by
    obtain ⟨i, hi, hne⟩ := hlag
    have : a ≤ i := le_of_not_gt fun c => hne (halt i c)
    omega
  have block : ∀ j, f ≤ j → trueEntry hA rfl a j = 0 ∧ trueEntry hB hsB a j = 0 := by
    intro j hj
    have fa : ¬f ∣ a := fun c => absurd (Nat.le_of_dvd a0 c) (by omega)
    constructor
    · rw [hS a j (by omega) fa, stripList_of_block S f0 af hj]
    · rw [hS'' a j (by omega) fa, stripList_of_block S' f0 af hj]
  obtain ⟨j1, j10, j1f, hj1⟩ := exists_response hA hB rfl hsB a0 af (by omega) low ha block
  -- translating the response: `p ∣ f`
  have trans : ∀ (T : AnyStrip LambdaField f jtSeries) (o x : ℕ),
      stripList T (((x + f : ℕ) : ℤ) - ((o + f : ℕ) : ℤ)) ((o + f : ℕ) : ℤ)
        = stripList T ((x : ℤ) - o) o := by
    intro T o x
    rw [show ((x + f : ℕ) : ℤ) - ((o + f : ℕ) : ℤ) = (x : ℤ) - o by push_cast; ring,
      Nat.cast_add, stripList_periodic]
  have pf : p ∣ f := by
    have fa : ¬f ∣ a := fun c => absurd (Nat.le_of_dvd a0 c) (by omega)
    have fa' : ¬f ∣ a + f := fun c => fa ((Nat.dvd_add_left dvd_rfl).1 c)
    have shifted : trueEntry hA rfl (a + f) (j1 + f) - trueEntry hB hsB (a + f) (j1 + f)
        = trueEntry hA rfl a j1 - trueEntry hB hsB a j1 := by
      rw [hS _ _ (by omega) fa', hS'' _ _ (by omega) fa', hS a j1 (by omega) fa,
        hS'' a j1 (by omega) fa, trans, trans]
    have : p ∣ a + f := by
      by_contra c
      have := g1 (a + f) (by omega) (j1 + f) c
      rw [shifted] at this
      exact hj1 this
    exact (Nat.dvd_add_right pa).1 this
  have pnf : ∀ o : ℕ, ¬p ∣ o → ¬f ∣ o := fun o ho c => ho (pf.trans c)
  obtain ⟨n, hn⟩ := pf
  have n0 : NeZero n := ⟨fun c => by rw [c, mul_zero] at hn; omega⟩
  refine ⟨n, N, n0, hn, Λ, S, S', ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ _ k hk
    simp only [hΛ] at hk
    split_ifs at hk with c
    swap
    · exact absurd rfl hk
    obtain ⟨k0, kN, -⟩ := c
    refine ⟨?_, k0, kN⟩
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le k0
    refine Int.natCast_dvd_natCast.2 (by_contra fun c => hk ?_)
    rw [Int.toNat_natCast]
    exact g1 k' (by exact_mod_cast kN) _ c
  · -- the private lists agree
    intro t x hx htf
    rcases le_or_gt (f : ℤ) t with htop | htop
    · rw [stripList_top S' f0 _ htop, stripList_top S f0 _ htop]
    have fz : (0 : ℤ) < f := by exact_mod_cast f0
    set o : ℕ := (x % f).toNat + f with ho
    have r0 := Int.emod_nonneg x fz.ne'
    have r1 := Int.emod_lt_of_pos x fz
    have oz : (o : ℤ) = x % f + f := by
      rw [ho]
      push_cast
      rw [Int.toNat_of_nonneg r0]
    have per : ∀ T : AnyStrip LambdaField f jtSeries, stripList T t x = stripList T t o := by
      intro T
      have P : Function.Periodic (stripList T t) (f : ℤ) := fun y => stripList_periodic T t y
      have e : (o : ℤ) = x + ((1 - x / f : ℤ)) * f := by
        have := Int.emod_add_mul_ediv x f
        rw [oz]
        linear_combination this
      rw [e]
      exact (P.int_mul _ x).symm
    have o2 : o < 2 * f := by omega
    have pl : ¬p ∣ o := by
      intro c
      refine hx ?_
      have h1 : (p : ℤ) ∣ (o : ℤ) := Int.natCast_dvd_natCast.2 c
      have h2 : (p : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.2 ⟨n, hn⟩
      have h3 : (p : ℤ) ∣ (o : ℤ) - x := by
        have e : (o : ℤ) - x = f * (1 - x / f) := by
          have := Int.emod_add_mul_ediv x f
          rw [oz]
          linear_combination this
        rw [e]
        exact h2.mul_right _
      have := dvd_sub h1 h3
      rwa [show (o : ℤ) - ((o : ℤ) - x) = x by ring] at this
    obtain ⟨xi, hxi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (o : ℤ) + t by omega)
    have et : t = (xi : ℤ) - o := by omega
    rw [per S', per S, et, ← hS o xi (by omega) (pnf o pl),
      ← hS'' o xi (by omega) (pnf o pl)]
    have := g1 o (by omega) xi pl
    exact (sub_eq_zero.1 this).symm
  · -- the commutator identity
    intro j l C j0 jf l0 lf hC hpv
    obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    obtain ⟨ln, rfl⟩ := Int.eq_ofNat_of_zero_le l0
    set i : ℤ := (jn : ℤ) + ln + C with hi
    have C' : ∀ k : ℤ, (ln : ℤ) - (k - jn - C) = i - k := fun k => by rw [hi]; ring
    have C'' : ∀ k : ℤ, (jn : ℤ) - (k - ln - C) = i - k := fun k => by rw [hi]; ring
    simp only [C', C'', show ∀ k : ℤ, i - k + k = i from fun k => by ring]
    rcases lt_or_ge i 0 with ineg | ipos
    · -- negative outputs: every entry vanishes
      have z : ∀ (j' l' : ℕ), i = (j' : ℤ) + l' + C → ∀ k : ℕ,
          stripList S ((k : ℤ) - j' - C) (i - k) - stripList S ((k : ℤ) - j' - C) i = 0 := by
        intro j' l' e k
        rw [stripList_of_neg S f0 (by omega) (by omega),
          stripList_of_neg S f0 ineg (by omega), sub_self]
      rw [sum_eq_zero fun k _ => by rw [z jn ln hi k, mul_zero],
        sum_eq_zero fun k _ => by rw [z ln jn (by omega) k, mul_zero], add_zero]
    obtain ⟨iN, hiN⟩ := Int.eq_ofNat_of_zero_le ipos
    have iM : iN < 2 * f + f := by omega
    have iMf : iN < M * f := lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right f M3)
    have iNN : iN < N := by omega
    have pi : ¬p ∣ iN := fun c => hpv (by
      rw [hiN]
      exact Int.natCast_dvd_natCast.2 c)
    -- one commutator
    have half : ∀ (j' l' : ℕ), (iN : ℤ) = (j' : ℤ) + l' + C →
        ∑ k ∈ range N, Λ k j' * (stripList S ((k : ℤ) - j' - C) ((iN : ℤ) - k)
            - stripList S ((k : ℤ) - j' - C) iN)
          = (∑ k ∈ range (iN + 1), (trueEntry hA rfl k j' - trueEntry hB hsB k j')
              * trueEntry hA rfl (iN - k) l')
            - ∑ k ∈ range N, (trueEntry hA rfl k j' - trueEntry hB hsB k j')
              * trueEntry hA rfl iN (l' + k) := by
      intro j' l' e
      have second : ∀ k : ℕ, stripList S ((k : ℤ) - j' - C) iN
          = trueEntry hA rfl iN (l' + k) := by
        intro k
        rw [hS iN (l' + k) iMf (pnf iN pi)]
        congr 1
        push_cast
        omega
      have split : ∀ k ∈ range N, Λ k j' * (stripList S ((k : ℤ) - j' - C) ((iN : ℤ) - k)
            - stripList S ((k : ℤ) - j' - C) iN)
          = (if k < iN + 1 then (trueEntry hA rfl k j' - trueEntry hB hsB k j')
              * trueEntry hA rfl (iN - k) l' else 0)
            - (trueEntry hA rfl k j' - trueEntry hB hsB k j')
              * trueEntry hA rfl iN (l' + k) := by
        intro k hk
        rw [mem_range] at hk
        rw [Λnat k j' hk, second, mul_sub]
        congr 1
        by_cases hz : trueEntry hA rfl k j' - trueEntry hB hsB k j' = 0
        · rw [hz, zero_mul, zero_mul, ite_self]
        have pk : p ∣ k := by_contra fun c => hz (g1 k hk _ c)
        split_ifs with hki
        swap
        · rw [stripList_of_neg S f0 (by omega) (by omega), mul_zero]
        congr 1
        have pik : ¬p ∣ iN - k := fun c => pi (by
          have := Nat.dvd_add c pk
          rwa [Nat.sub_add_cancel (by omega)] at this)
        rw [hS (iN - k) l' (by omega) (pnf _ pik),
          show ((iN : ℤ) - k) = ((iN - k : ℕ) : ℤ) by omega]
        congr 1
        omega
      rw [sum_congr rfl split, sum_sub_distrib]
      congr 1
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_range]
      omega
    rw [hiN, half jn ln (by omega), half ln jn (by omega)]
    exact g2 jn ln iN iNN pi
  · -- the responding row
    refine ⟨a, a0, af, j1, by omega, by exact_mod_cast j1f, ?_⟩
    rw [Λnat a j1 aN]
    exact hj1
  · -- the restoration of the masks
    intro d pd df hresp hT hT'
    have halt' : ∀ i < a, uA hA i = uA hB i := fun i hi => (halt i hi).symm
    refine restore hA hB hsAB S S' χ χ' R2 hχ hch hper hχ' hch' rfl hR2 sR2 wR2 data data''
      ⟨a, a0, af, halt', j1, j1f, hj1⟩ (fun o x ho hfo => hS o x (by omega) hfo)
      (fun o x ho hfo => ?_) d pd df (fun k kf ⟨j, jf, hj⟩ => ?_) hT hT'
    · exact hS'' o x (by omega) hfo
    · refine hresp k kf ⟨j, by omega, by exact_mod_cast jf, ?_⟩
      rw [Λnat k j (by omega)]
      exact hj

/-- **`lem:smaller-grid` from the restoration of the masks.**  Conditional on three statements of
the companion paper and on `MaskRestoration` in the earlier case. -/
theorem smallerGrid_of_restoration (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ}
    (restore : ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A < N →
      1 < gridDivisor h.left h.right → ∀ f, gridDivisor h.left h.right < f → f ≤ span A / 2 →
      CommonTemplate f A (rotate B) → LagLt h.left h.right f →
      MaskRestoration A B (gridDivisor h.left h.right) f) :
    SmallerGridStatement N :=
  smallerGrid_of_earlier hP hfix hfaith <| earlierCase_of_projectionData hP hfix hfaith
    fun A B h hs hp f hpf hfA ht hlag =>
      projectionData_of_restoration hP hfix hfaith h hp hpf hfA ht hlag
        (restore A B h hs hp f hpf hfA ht hlag)

end SkewExistenceAyb.Grids
