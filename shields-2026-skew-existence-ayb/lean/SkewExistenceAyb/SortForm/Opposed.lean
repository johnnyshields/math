/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Directions

/-!
# The opposed coordinates on the second label

`subsec:phase-coordinates`.  In the padding of `subsec:reverse-sort` the receivers of a sort are in
the first label, so the opposed signal paired with them is the second one, `V` on `B^*`.

* `exists_opposed_phases`: one series `Φ v` for each residue, not depending on the direction, with
  `phase v V_G = Φ v · phase 0 U_G` modulo `T ^ L`, value `V_P[v]` at `T = 0`, and obeying the rule
  of `eq:instantaneous` in every family of directions in which the static series do.
* `exists_odd_signal_coordinate`: the dilation argument for a signal of either label.
* `exists_static_argument_second`: a static slot at an odd phase in whose directions `Φ v` has a
  nonzero instantaneous derivative.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewRestorationClock.Domino
open MvPolynomial (supported)
open private num num_mem input_eq_num from SkewExistenceAyb.Induction.Quotient

variable {A : Diagram}

/-- The rule of `eq:instantaneous` names its series: the derivative at age zero. -/
theorem _root_.SkewExistenceAyb.PhaseCoords.Retimed.self {R : Type*} [CommRing R] {n : ℕ}
    {δ : ℕ → Derivation ℤ R R} {φ ψ : R⟦X⟧} (h : Retimed n δ φ ψ) (n0 : 0 < n) :
    Retimed n δ φ (D (δ 0) φ) := by
  have e : D (δ 0) φ = ψ := by rw [h 0 n0, pow_zero, one_mul]
  rwa [e]

theorem _root_.SkewExistenceAyb.PhaseCoords.Retimed.sum {R : Type*} [CommRing R] {n : ℕ}
    {δ : ℕ → Derivation ℤ R R} {ι : Type*} (s : Finset ι) {φ ψ : ι → R⟦X⟧}
    (h : ∀ i ∈ s, Retimed n δ (φ i) (ψ i)) :
    Retimed n δ (∑ i ∈ s, φ i) (∑ i ∈ s, ψ i) := fun l hl => by
  rw [D_sum, mul_sum]
  exact sum_congr rfl fun i hi => h i hi l hl

/-- A derivation which kills the letters below `f` kills both signals of `P` below `f`. -/
theorem deriv_signal_of_hK {P : Diagram} (hP : IsConnectedSkew P) {f : ℕ} (sP : span P = f)
    (d : IntDeriv HField) (h : ∀ k < f, d (hK k) = 0) (lab : Label) {y : ℕ} (yf : y < f) :
    d (signal hP lab y) = 0 := by
  cases lab
  · change d (vA hP y) = 0
    rw [vA, heat, map_sum]
    exact sum_eq_zero fun j _ => deriv_mul_zero d (h _ (by omega)) (deriv_uA_of_hK hP sP d h j)
  · exact deriv_uA_of_hK hP sP d h y

/-! ### The dilation argument -/

theorem exists_odd_signal_coordinate {A P : Diagram} (hA : IsConnectedSkew A)
    (hP : IsConnectedSkew P) {f : ℕ} (sP : span P = f) (fA : f ≤ span A) (lab : Label) {y : ℕ}
    (yf : y < f) (odd : Odd y) (ne : signal hP lab y ≠ 0) :
    ∃ l r, r < f ∧ Odd r ∧ IsCoord A l r ∧ nativeDeriv hA l r (signal hP lab y) ≠ 0 := by
  classical
  set c := coords hA with hc
  set ev : MvPolynomial (inPos A ⊕ outPos A) ℚ →ₐ[ℚ] HField := MvPolynomial.aeval c with hev
  have inj : Function.Injective ev := coords_algebraicIndependent hA
  set R := Algebra.adjoin ℚ (Set.range c) with hR
  -- the letters below the span of `P` are polynomials in the coordinates
  have sig : ∀ l, ∀ k < f, signal hA l k ∈ R := by
    intro l k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [signal_zero]
      exact one_mem _
    rcases bit_binary hA l (k := k) (by omega) with h | h
    · rw [signal_eq_zero_of_bit hA (by omega) h]
      exact zero_mem _
    refine Algebra.subset_adjoin ?_
    cases l
    · have mem : k ∈ outPos A := by
        refine mem_sdiff.2 ⟨mem_Ioo.2 ⟨k0, by omega⟩, fun m => ?_⟩
        have := (mem_filter.1 m).2
        simp only [bit, SkewRestorationClock.Words.support] at h
        omega
      exact ⟨Sum.inr ⟨k, mem⟩, rfl⟩
    · have mem : k ∈ inPos A := by
        refine mem_erase.2 ⟨k0.ne', mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩⟩
        simpa [bit, SkewRestorationClock.Words.support] using h
      exact ⟨Sum.inl ⟨k, mem⟩, rfl⟩
  have letters := hK_mem_of_signals hA R sig
  obtain ⟨S⟩ := nonempty_seats hP
  have poly : ∀ q ∈ supported ℚ (lettersBelow f), algebraMap Lambda HField q ∈ R := by
    intro q hq
    rw [MvPolynomial.supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      have kf : (k : ℕ) < f := by simpa [lettersBelow] using hk
      have e : (MvPolynomial.X k : Lambda) = hPos k := by
        rw [hPos, dite_eq_left k.pos]
        congr 1
      rw [e]
      exact letters k kf
    | algebraMap r =>
      rw [show algebraMap Lambda HField (algebraMap ℚ Lambda r) = algebraMap ℚ HField r from
        RingHom.congr_fun (RingHom.ext_rat
          ((algebraMap Lambda HField).comp (algebraMap ℚ Lambda)) (algebraMap ℚ HField)) r]
      exact R.algebraMap_mem r
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have range : ∀ z ∈ R, ∃ p, ev p = z := fun z hz => by
    rw [hR, Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  have det0 : algebraMap Lambda HField S.properDet ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).2 S.properDet_ne_zero
  have mnum : ∀ j, ∃ a, ev a = algebraMap Lambda HField (num S j) := fun j =>
    range _ (poly _ (sP ▸ num_mem S j))
  choose nm hnum using mnum
  have uval : ∀ j, uA hP j = algebraMap Lambda HField (num S j)
      / algebraMap Lambda HField S.properDet := fun j => by
    rw [uA_eq_input hP S, input_eq_num S j]
  obtain ⟨b, hb⟩ := range _ (poly _ (sP ▸ S.properDet_mem))
  have value : ∃ a, signal hP lab y = ev a / ev b := by
    cases lab
    · have lett : ∀ j ∈ Finset.range (y + 1), ∃ c, ev c = hK (y - j) := fun j _ =>
        range _ (letters _ (by omega))
      choose! c hc using lett
      refine ⟨∑ j ∈ Finset.range (y + 1), c j * nm j, ?_⟩
      change vA hP y = _
      rw [vA, heat, map_sum, sum_div]
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul, hc j hj, hnum, hb, uval, mul_div_assoc]
    · refine ⟨nm y, ?_⟩
      change uA hP y = _
      rw [hnum, hb, uval]
  obtain ⟨a, val⟩ := value
  have b0 : b ≠ 0 := fun h => det0 (by rw [← hb, h, map_zero])
  obtain ⟨p, q, m, cop, ea, eb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a b b0
  have m0 : m ≠ 0 := fun h => b0 (by rw [← eb, h, zero_mul])
  have q0 : q ≠ 0 := fun h => b0 (by rw [← eb, h, mul_zero])
  have eq0 : ev q ≠ 0 := fun h => q0 (inj (by rw [h, map_zero]))
  have em0 : ev m ≠ 0 := fun h => m0 (inj (by rw [h, map_zero]))
  have frac : signal hP lab y = ev p / ev q := by
    rw [val, ← ea, ← eb, map_mul, map_mul, mul_div_mul_left _ _ em0]
  have p0 : p ≠ 0 := by
    intro h
    exact ne (by rw [frac, h, map_zero, zero_div])
  -- the dilation changes the sign
  set Sodd : Set (inPos A ⊕ outPos A) := {j | Odd (coordPos A j)} with hS
  have dil : ∀ g : MvPolynomial (inPos A ⊕ outPos A) ℚ, dilate (ev g) = ev (flip Sodd g) := by
    intro g
    have : dilate.comp ev.toRingHom = (ev.comp (flip Sodd)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
      · exact RingHom.congr_fun (RingHom.ext_rat
          ((dilate.comp ev.toRingHom).comp MvPolynomial.C)
          ((ev.comp (flip Sodd)).toRingHom.comp MvPolynomial.C)) r
      change dilate (ev (MvPolynomial.X j)) = ev (flip Sodd (MvPolynomial.X j))
      have h1 : ev (MvPolynomial.X j) = c j := MvPolynomial.aeval_X _ _
      have h2 : flip Sodd (MvPolynomial.X (R := ℚ) j)
          = if j ∈ Sodd then -MvPolynomial.X j else MvPolynomial.X j := MvPolynomial.aeval_X _ _
      rw [h1, h2, hc, coords_eq_signal, dilate_signal, ← coords_eq_signal, ← hc]
      split_ifs with h
      · rw [map_neg, h1, Odd.neg_one_pow (show Odd (coordPos A j) from h), neg_one_mul]
      · rw [h1, Even.neg_one_pow (Nat.not_odd_iff_even.1 h), one_mul]
    exact RingHom.congr_fun this g
  have sign : dilate (signal hP lab y) = -signal hP lab y := by
    have := dilate_signal hP lab y
    rwa [odd.neg_one_pow, neg_one_mul] at this
  have oddpq : flip Sodd p * q = -(p * flip Sodd q) := by
    have fq0 : ev (flip Sodd q) ≠ 0 := by
      rw [← dil]
      exact (map_ne_zero dilate).2 eq0
    refine inj ?_
    rw [frac, map_div₀, dil, dil, ← neg_div, div_eq_div_iff fq0 eq0] at sign
    rw [map_neg, map_mul, map_mul, sign, neg_mul]
  obtain ⟨i, hi, hne⟩ := exists_pderiv_of_odd p0 q0 cop oddpq
  set l := coordLabel A i with hl
  set r := coordPos A i with hr
  have coord : IsCoord A l r := isCoord_coord hA i
  have dc : ∀ j, nativeDeriv hA l r (c j) = if j = i then 1 else 0 := by
    intro j
    have rle : coordPos A j ≤ span A := (isCoord_coord hA j).2.1.le
    rw [hc, coords_eq_signal, nativeDeriv_signal hA coord _ rle]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩ rfl rfl
    exact coordPos_label_injective A (Prod.ext h.1 h.2)
  have deriv : nativeDeriv hA l r (signal hP lab y) ≠ 0 := by
    have key : nativeDeriv hA l r (ev p)
        = signal hP lab y * nativeDeriv hA l r (ev q)
            + ev q * nativeDeriv hA l r (signal hP lab y) :=
      by
      have : ev p = signal hP lab y * ev q := by rw [frac, div_mul_cancel₀ _ eq0]
      rw [this, deriv_mul]
    intro h
    rw [h, mul_zero, add_zero, hev, deriv_aeval_coords _ c i dc,
      deriv_aeval_coords _ c i dc, ← hev, frac, div_mul_eq_mul_div, eq_div_iff eq0,
      ← map_mul, ← map_mul] at key
    exact hne (sub_eq_zero.2 (inj key))
  refine ⟨l, r, ?_, hi, coord, deriv⟩
  -- a coordinate at a position from `f` on does not occur in `U_P[y]`
  by_contra hrf
  refine deriv (deriv_signal_of_hK hP sP _ (deriv_hK_of_signals hA _ fun l' k hk => ?_) lab yf)
  rw [nativeDeriv_signal hA coord l' (by omega),
    ite_eq_right fun h => hrf (by rw [← h.2]; exact hk)]


/-! ### The opposed phases -/

variable {f : ℕ}

/-- **The opposed coordinates on the second label.**  With the selected slot `(l₁, r₁)` having a
nonzero head, `G` a word whose first period is `P` and in which positions empty or full in the
first period stay so: there are series `Φ v`, `v < f`, with `phase v V_G = Φ v · phase 0 U_G` modulo
`T ^ L` and `Φ v (0) = V_P[v]`, obeying `eq:instantaneous` under every family of directions under
which the static series do. -/
theorem exists_opposed_phases (hA : IsConnectedSkew A) {L r₁ : ℕ} {l₁ : Label}
    (rf₁ : r₁ < f) (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L)
    {P : Diagram} (hP : IsConnectedSkew P) (sP : span P = f) (S : Seats P)
    {G : Diagram} (hG : IsConnectedSkew G) (hLG : L * f ≤ span G)
    (pre : ∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k)
    (eX : ∀ j < f, wordX G j = 1 → ∀ a, a * f + j < span G → wordX G (a * f + j) = 1)
    (eY : ∀ s < f, wordY G s = 0 → ∀ a, a * f + s ≤ span G → wordY G (a * f + s) = 0) :
    ∃ Φ : Fin f → HField⟦X⟧,
      (∀ v : Fin f, (X : HField⟦X⟧) ^ L ∣
        phase f (mk (vA hG)) v - Φ v * phase f (mk (uA hG)) 0) ∧
      (∀ v : Fin f, constantCoeff (Φ v) = vA hP v) ∧
      ∀ δ : ℕ → IntDeriv HField,
        (∀ l' r', r' < f → ∃ ψ, Retimed L δ (staticSlot hA f L l₁ r₁ l' r') ψ) →
          ∃ Φψ : Fin f → HField⟦X⟧, ∀ v, Retimed L δ (Φ v) (Φψ v) := by
  have f0 : 0 < f := by omega
  have fne : f ≠ 0 := f0.ne'
  set F := staticSlot hA f L l₁ r₁ with hF
  set g := slotSeries hA f L l₁ r₁ with hg
  -- the two direct signals with the selected series divided out
  set U' := ∑ s ∈ range f, X ^ s * expand f fne (F .Y s) with hU'
  set V' := ∑ s ∈ range f, X ^ s * expand f fne (F .X s) with hV'
  have pU : ∀ s < f, phase f U' s = F .Y s := fun s hs => phase_sum fne _ hs
  have pV : ∀ s < f, phase f V' s = F .X s := fun s hs => phase_sum fne _ hs
  have g0 : constantCoeff g ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hg, slotSeries, coeff_mk, ite_eq_left L0,
      zero_mul, zero_add]
    exact head
  -- each rebuilt signal is the true one divided by the selected series
  have near : ∀ (lab : Label) (W : HField⟦X⟧), (∀ s < f, phase f W s = F lab s) →
      (X : HField⟦X⟧) ^ (L * f) ∣ W - expand f fne g⁻¹ * mk (signal hA lab) := by
    intro lab W hW
    rw [X_pow_dvd_iff]
    intro m hm
    have hs : m % f < f := Nat.mod_lt _ f0
    have ha : m / f < L := (Nat.div_lt_iff_lt_mul f0).2 hm
    have hm' : m / f * f + m % f = m := Nat.div_add_mod' m f
    have key : coeff (m / f) (phase f W (m % f))
        = coeff (m / f) (phase f (expand f fne g⁻¹ * mk (signal hA lab)) (m % f)) := by
      rw [hW _ hs, coeff_phase_expand_mul fne _ _ hs, hF, staticSlot, coeff_mk, ite_eq_left ha,
        mul_comm g⁻¹, ← hg, coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_phase, coeff_mk, slotSeries, coeff_mk, ite_eq_left (by omega : p.1 < L)]
    rw [coeff_phase, coeff_phase, hm'] at key
    rw [map_sub, key, sub_self]
  have nU := near .Y U' pU
  have nV := near .X V' pV
  have U0 : constantCoeff U' ≠ 0 := by
    have h1 := X_pow_dvd_iff.1 nU 0 (Nat.mul_pos L0 f0)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_expand, constantCoeff_inv] at h1
    rw [h1, constantCoeff_mk]
    refine mul_ne_zero (inv_ne_zero g0) ?_
    rw [signal_zero]
    exact one_ne_zero
  set H' := V' * U'⁻¹ with hH'
  have VH : V' = H' * U' := by
    rw [hH', mul_assoc, PowerSeries.inv_mul_cancel _ U0, mul_one]
  have HH : (X : HField⟦X⟧) ^ (L * f) ∣ H' - heatSeries := by
    have h1 : (X : HField⟦X⟧) ^ (L * f) ∣ (H' - heatSeries) * U' := by
      have e : (H' - heatSeries) * U'
          = (V' - expand f fne g⁻¹ * mk (signal hA .X))
            - heatSeries * (U' - expand f fne g⁻¹ * mk (signal hA .Y)) := by
        have vh : mk (signal hA .X) = heatSeries * mk (signal hA .Y) := mk_vA_eq hA
        rw [sub_mul, ← VH, vh]
        ring
      rw [e]
      exact dvd_sub nV (nU.mul_left _)
    have := h1.mul_right U'⁻¹
    rwa [mul_assoc, PowerSeries.mul_inv_cancel _ U0, mul_one] at this
  obtain ⟨det0, val0, sol⟩ := exists_opposed_solution hP sP S
  set x : Fin S.rows → Fin f := fun k => ⟨S.x k.castSucc, by
    have h := S.x_mono (Fin.castSucc_lt_last k)
    rwa [S.x_last, sP] at h⟩ with hx
  set y : Fin S.rows → Fin f := fun k => ⟨S.y k.succ, (S.y_lt _).trans_eq sP⟩ with hy
  set z : Fin f := ⟨0, f0⟩ with hz
  set Q : Matrix (Fin S.rows) (Fin S.rows) HField⟦X⟧ :=
    Matrix.of fun i k => phaseMat f heatSeries (x i) (y k) with hQ
  set c : Fin S.rows → HField⟦X⟧ := fun i => phaseMat f heatSeries (x i) z with hc
  set Q' : Matrix (Fin S.rows) (Fin S.rows) HField⟦X⟧ :=
    Matrix.of fun i k => phaseMat f H' (x i) (y k) with hQ'
  set c' : Fin S.rows → HField⟦X⟧ := fun i => phaseMat f H' (x i) z with hc'
  have det0' : (Q.map (constantCoeff (R := HField))).det ≠ 0 := det0
  have close : ∀ j i : Fin f, (X : HField⟦X⟧) ^ L ∣
      phaseMat f H' j i - phaseMat f heatSeries j i := dvd_phaseMat_sub HH
  have at0 : Q'.map (constantCoeff (R := HField)) = Q.map (constantCoeff (R := HField)) := by
    ext i k
    have := X_pow_dvd_iff.1 (close (x i) (y k)) 0 L0
    rwa [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
  have det1 : (Q'.map (constantCoeff (R := HField))).det ≠ 0 := by
    rw [at0]
    exact det0'
  have unit1 : IsUnit (Q'.map (constantCoeff (R := HField))).det := isUnit_iff_ne_zero.2 det1
  have detQ : IsUnit Q'.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    exact unit1
  set Z' := Q'⁻¹ *ᵥ (-c') with hZ'
  have sys : Q' *ᵥ Z' = -c' := by
    rw [hZ', mulVec_mulVec, mul_nonsing_inv _ detQ, one_mulVec]
  have congr0 : ∀ k, (X : HField⟦X⟧) ^ L ∣ (Q⁻¹ *ᵥ (-c)) k - Z' k := by
    intro k
    refine dvd_sub_of_dvd Q det0' _ _ L (fun i => ?_) k |> fun h => (dvd_sub_comm.1 h)
    have e : (Q *ᵥ Z' - -c) i = (∑ j, (Q i j - Q' i j) * Z' j) - (c' i - c i) := by
      have h1 := congrFun sys i
      simp only [mulVec, dotProduct, Pi.neg_apply] at h1
      simp only [mulVec, dotProduct, Pi.sub_apply, Pi.neg_apply, sub_mul, sum_sub_distrib, h1]
      ring
    rw [e]
    refine dvd_sub (dvd_sum fun j _ => Dvd.dvd.mul_right ?_ _) (close _ _)
    exact dvd_sub_comm.1 (close _ _)
  have Zval : ∀ k, constantCoeff (Z' k) = uA hP (S.y k.succ) := fun k => by
    have h1 := X_pow_dvd_iff.1 (congr0 k) 0 L0
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at h1
    exact h1.symm.trans (val0 k)
  have Zcong : ∀ k, (X : HField⟦X⟧) ^ L ∣ phase f (mk (uA hG)) (S.y k.succ)
      - Z' k * phase f (mk (uA hG)) 0 := fun k => by
    have h1 := sol G hG L hLG pre eX eY k
    have h2 := (congr0 k).mul_right (phase f (mk (uA hG)) 0)
    have := dvd_add h1 h2
    rwa [sub_mul, sub_add_sub_cancel] at this
  -- the opposed values on all phases: head, seats of the first period, and empty positions
  set ζ : Fin f → HField⟦X⟧ := fun s =>
    if (s : ℕ) = 0 then 1 else ∑ k, if S.y k.succ = (s : ℕ) then Z' k else 0 with hζ
  have ypos : ∀ k : Fin S.rows, S.y k.succ ≠ 0 := fun k h => by
    have : S.y 0 < S.y k.succ := S.y_mono (Fin.succ_pos k)
    omega
  have seat : ∀ (k : Fin S.rows) (s : Fin f), S.y k.succ = (s : ℕ) → ζ s = Z' k := by
    intro k s h
    have s0 : (s : ℕ) ≠ 0 := h ▸ ypos k
    simp only [hζ, ite_eq_right s0]
    rw [sum_eq_single k]
    · rw [ite_eq_left h]
    · intro j _ hj
      rw [ite_eq_right]
      intro c
      exact hj (Fin.succ_injective _ (S.y_mono.injective (c.trans h.symm)))
    · exact fun c => (c (mem_univ _)).elim
  have empty : ∀ s : Fin f, (s : ℕ) ≠ 0 → (∀ k : Fin S.rows, S.y k.succ ≠ (s : ℕ)) →
      ζ s = 0 ∧ uA hP s = 0 ∧ (X : HField⟦X⟧) ^ L ∣ phase f (mk (uA hG)) s := by
    intro s s0 h
    have nb : (s : ℕ) ∉ boundaryY P := by
      intro c
      obtain ⟨i, hi⟩ := S.mem_boundaryY.1 c
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · rw [S.y_zero] at hi
        exact s0 hi.symm
      · exact h k hi
    have P0 : wordY P s = 0 := by
      have b := bit_binary hP .Y (k := s) (by have := s.isLt; omega)
      refine b.resolve_right fun c => nb (mem_filter.2 ⟨mem_range.2 (by have := s.isLt; omega), ?_⟩)
      simpa [bit, SkewRestorationClock.Words.support] using c
    refine ⟨?_, ?_, X_pow_dvd_iff.2 fun a ha => ?_⟩
    · simp only [hζ, ite_eq_right s0]
      exact sum_eq_zero fun k _ => ite_eq_right (h k)
    · exact not_not.1 fun c => nb ((uA_ne_zero_iff hP).1 c)
    · rw [coeff_phase, coeff_mk]
      have lt : a * f + s < span G := by
        have : (a + 1) * f ≤ L * f := Nat.mul_le_mul_right f ha
        rw [add_mul, one_mul] at this
        have := s.isLt
        omega
      have z : wordY G (a * f + s) = 0 :=
        eY s s.isLt ((pre s s.isLt).2.symm.trans P0) a lt.le
      refine signal_eq_zero_of_bit hG (l := .Y) lt ?_
      exact z
  have ζval : ∀ s : Fin f, constantCoeff (ζ s) = uA hP s := fun s => by
    by_cases s0 : (s : ℕ) = 0
    · simp only [hζ, ite_eq_left s0, map_one, s0, uA_zero]
    by_cases h : ∃ k : Fin S.rows, S.y k.succ = (s : ℕ)
    · obtain ⟨k, hk⟩ := h
      rw [seat k s hk, Zval, hk]
    · obtain ⟨h1, h2, -⟩ := empty s s0 (not_exists.1 h)
      rw [h1, h2, map_zero]
  have ζcong : ∀ s : Fin f, (X : HField⟦X⟧) ^ L ∣
      phase f (mk (uA hG)) s - ζ s * phase f (mk (uA hG)) 0 := fun s => by
    by_cases s0 : (s : ℕ) = 0
    · simp only [hζ, ite_eq_left s0, one_mul, s0, sub_self, dvd_zero]
    by_cases h : ∃ k : Fin S.rows, S.y k.succ = (s : ℕ)
    · obtain ⟨k, hk⟩ := h
      rw [seat k s hk, ← hk]
      exact Zcong k
    · obtain ⟨h1, -, h3⟩ := empty s s0 (not_exists.1 h)
      rwa [h1, zero_mul, sub_zero]
  set Φ : Fin f → HField⟦X⟧ := fun v => ∑ s, phaseMat f H' v s * ζ s with hΦ
  have Vphase : ∀ v : Fin f, phase f (mk (vA hG)) v
      = ∑ s : Fin f, phaseMat f heatSeries v s * phase f (mk (uA hG)) s := fun v => by
    have vh : mk (vA hG) = heatSeries * mk (uA hG) := mk_vA_eq hG
    exact (congrFun (phaseMat_mulVec_heat (f := f) (H := mk (uA hG)) (U := heatSeries)
      (V := mk (vA hG)) (by rw [vh, mul_comm])) v).symm
  refine ⟨Φ, fun v => ?_, fun v => ?_, fun δ dF => ?_⟩
  · have e : phase f (mk (vA hG)) v - Φ v * phase f (mk (uA hG)) 0
        = ∑ s : Fin f, ((phaseMat f heatSeries v s - phaseMat f H' v s) * phase f (mk (uA hG)) s
          + phaseMat f H' v s * (phase f (mk (uA hG)) s - ζ s * phase f (mk (uA hG)) 0)) := by
      rw [Vphase, hΦ]
      simp only [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e]
    refine dvd_sum fun s _ => dvd_add (Dvd.dvd.mul_right ?_ _) ((ζcong s).mul_left _)
    exact dvd_sub_comm.1 (close _ _)
  · have h0 : ∀ s : Fin f, constantCoeff (phaseMat f H' v s)
        = if (s : ℕ) ≤ v then hK (v - s) else 0 := fun s => by
      have h1 := X_pow_dvd_iff.1 (close v s) 0 L0
      rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply] at h1
      rw [h1, ← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat, zero_mul, zero_add,
        heatSeries, coeff_mk]
    have e : constantCoeff (Φ v)
        = ∑ s ∈ range f, if s ≤ (v : ℕ) then hK (v - s) * uA hP s else 0 := by
      rw [hΦ]
      simp only [map_sum, map_mul]
      rw [← Fin.sum_univ_eq_sum_range (fun s => if s ≤ (v : ℕ) then hK (v - s) * uA hP s else 0)]
      refine sum_congr rfl fun s _ => ?_
      rw [h0, ζval]
      split_ifs
      · rfl
      · exact zero_mul _
    rw [e, ← sum_filter]
    have rg : (range f).filter (fun s => s ≤ (v : ℕ)) = range (v + 1) := by
      ext s
      have := v.isLt
      simp only [mem_filter, mem_range]
      omega
    rw [rg]
    rfl
  · obtain ⟨Mψ, dM⟩ := retimed_phaseMat_heat (N := L) (δ := δ) (f := f) VH U0
      (Uψ := fun s => D (δ 0) (phase f U' s)) (Vψ := fun s => D (δ 0) (phase f V' s))
      (fun s => by
        rw [pU _ s.isLt]
        exact (dF .Y s s.isLt).choose_spec.self L0)
      (fun s => by
        rw [pV _ s.isLt]
        exact (dF .X s s.isLt).choose_spec.self L0)
    have dQ : ∀ i k, Retimed L δ (Q' i k) (Mψ (x i) (y k)) := fun i k => dM _ _
    have dc : ∀ i, Retimed L δ ((-c') i) (-Mψ (x i) z) := fun i => by
      have h0 : Retimed L δ (0 : HField⟦X⟧) 0 := Retimed.const fun _ _ => by simp
      have := h0.sub (dM (x i) z)
      rwa [zero_sub, zero_sub] at this
    have dZ := retimed_solution (δ := δ) (M := Q') (Mψ := Matrix.of fun i k => Mψ (x i) (y k))
      (x := Z') (y := -c') (yψ := fun i => -Mψ (x i) z) unit1 sys dQ dc
    have dζ : ∀ s : Fin f, ∃ ψ, Retimed L δ (ζ s) ψ := fun s => by
      have h0 : ∀ c : HField⟦X⟧, (∀ l i, δ l (coeff i c) = 0) → Retimed L δ c 0 :=
        fun c h => Retimed.const h
      by_cases s0 : (s : ℕ) = 0
      · refine ⟨0, h0 _ fun l i => ?_⟩
        simp only [hζ, ite_eq_left s0, coeff_one]
        split_ifs <;> simp
      by_cases h : ∃ k : Fin S.rows, S.y k.succ = (s : ℕ)
      · obtain ⟨k, hk⟩ := h
        rw [seat k s hk]
        exact ⟨_, dZ k⟩
      · exact ⟨0, h0 _ fun l i => by rw [(empty s s0 (not_exists.1 h)).1, map_zero, map_zero]⟩
    choose ζψ dζ using dζ
    refine ⟨_, fun v => Retimed.sum univ fun s _ => (dM v s).mul (dζ s)⟩
/-- **`Φ` has a nonzero instantaneous derivative off the donors**, on the second label.  Let the
slots at odd phases be constant, the selected slot at an even phase, and `v` an odd residue with
`V_P[v] ≠ 0`.  Then a static slot `(l, r)` at an odd phase has directions under which the opposed
coordinate at `v` has a nonzero derivative at `T = 0`. -/
theorem exists_static_argument_second (hA : IsConnectedSkew A) {L r₁ : ℕ} {l₁ : Label}
    (hL : L * f ≤ span A) (rf₁ : r₁ < f) (even : Even r₁) (head : signal hA l₁ r₁ ≠ 0)
    (L0 : 0 < L) (fixed : ∀ l r, r < f → Odd r → FixedSlot A f l r)
    {P : Diagram} (hP : IsConnectedSkew P) (sP : span P = f) {v : Fin f} (odd : Odd (v : ℕ))
    (ne : vA hP v ≠ 0) {Φ : Fin f → HField⟦X⟧} (val : constantCoeff (Φ v) = vA hP v) :
    ∃ (l : Label) (r : ℕ), 0 < r ∧ r < f ∧ Odd r ∧ (l, r) ≠ (l₁, r₁) ∧
      (∀ c < L, bit A l (c * f + r) = 1) ∧
      ∀ Φψ : HField⟦X⟧, Retimed L (staticDir hA f L l₁ r₁ l r) (Φ v) Φψ →
        constantCoeff Φψ ≠ 0 := by
  have f0 : 0 < f := by omega
  have fA : f ≤ span A := le_trans (Nat.le_mul_of_pos_left f L0) hL
  obtain ⟨l, r, rf, rodd, coord, deriv⟩ :=
    exists_odd_signal_coordinate hA hP sP fA .X v.isLt odd ne
  have r0 : 0 < r := coord.1
  have nesel : (l, r) ≠ (l₁, r₁) := by
    intro h
    obtain ⟨-, e⟩ := Prod.ext_iff.1 h
    simp only at e
    exact Nat.not_even_iff_odd.2 rodd (e ▸ even)
  have lt : ∀ c < L, c * f + r < span A := by
    intro c hc
    have : (c + 1) * f ≤ L * f := Nat.mul_le_mul_right f hc
    rw [add_mul, one_mul] at this
    omega
  have occ : ∀ c < L, bit A l (c * f + r) = 1 := by
    intro c hc
    obtain ⟨w, hw⟩ := fixed l r rf rodd
    have h0 := hw r coord.2.1.le (Nat.mod_eq_of_lt rf)
    rw [coord.2.2] at h0
    rw [hw _ (lt c hc).le (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rf]), ← h0]
  refine ⟨l, r, r0, rf, rodd, nesel, occ, fun Φψ dΦ hz => ?_⟩
  set δ := staticDir hA f L l₁ r₁ l r with hδ
  have dF := (staticDir_spec hA hL r0 rf rf₁ nesel occ head L0).2
  -- at age zero the direction is the native coordinate at `r`, times the selected head
  have zero : δ 0 (vA hP v) = 0 := by
    have h1 := congrArg (coeff 0) (dΦ 0 L0)
    rw [coeff_D, coeff_zero_eq_constantCoeff_apply, val, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hz] at h1
    exact h1
  set g := signal hA l₁ r₁ with hg
  -- the derivative of every signal of `A` below `f`
  have slot0 : ∀ l' r', coeff 0 (slotSeries hA f L l' r') = signal hA l' r' := fun l' r' => by
    rw [slotSeries, coeff_mk, ite_eq_left L0, zero_mul, zero_add]
  have G0 : constantCoeff (slotSeries hA f L l₁ r₁) = g := by
    rw [← coeff_zero_eq_constantCoeff_apply, slot0]
  have F0 : ∀ l' r', coeff 0 (staticSlot hA f L l₁ r₁ l' r') = signal hA l' r' * g⁻¹ :=
    fun l' r' => by
      rw [staticSlot, coeff_mk, ite_eq_left L0, coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_inv, G0, ← coeff_zero_eq_constantCoeff_apply, slot0]
  have dF0 : ∀ l' r', r' < f → δ 0 (signal hA l' r' * g⁻¹)
      = if (l', r') = (l, r) then 1 else 0 := by
    intro l' r' hr'
    have h1 := congrArg (coeff 0) (dF l' r' hr' 0 L0)
    rw [coeff_D, F0, pow_zero, one_mul] at h1
    rw [h1]
    split_ifs <;> simp
  have dg : δ 0 g = 0 := by
    have h1 := dF0 l₁ r₁ rf₁
    rw [← hg, mul_inv_cancel₀ head, ite_eq_right nesel.symm] at h1
    -- the head is a constant of the directions of another slot
    have sel := dF0 .Y 0 f0
    rw [show signal hA .Y 0 = 1 from signal_zero hA .Y, one_mul,
      ite_eq_right (fun h => by
        obtain ⟨-, e⟩ := Prod.ext_iff.1 h
        simp only at e
        omega)] at sel
    have h2 := congrArg (δ 0) (inv_mul_cancel₀ head)
    rw [deriv_one, deriv_mul, sel, mul_zero, add_zero, mul_eq_zero] at h2
    exact h2.resolve_left (inv_ne_zero head)
  have dsig : ∀ l', ∀ r' < f, δ 0 (signal hA l' r') = g * if (l', r') = (l, r) then 1 else 0 := by
    intro l' r' hr'
    have e : signal hA l' r' = (signal hA l' r' * g⁻¹) * g := by
      rw [mul_assoc, inv_mul_cancel₀ head, mul_one]
    conv_lhs => rw [e]
    rw [deriv_mul, dg, mul_zero, zero_add, dF0 l' r' hr']
  set E : IntDeriv HField := δ 0 - g • nativeDeriv hA l r with hE
  have Ev : ∀ x, E x = δ 0 x - g * nativeDeriv hA l r x := fun x => rfl
  have Esig : ∀ l', ∀ r' < f, E (signal hA l' r') = 0 := by
    intro l' r' hr'
    rw [Ev, dsig l' r' hr', nativeDeriv_signal hA coord l' (by omega)]
    simp only [Prod.mk.injEq, sub_self]
  have := deriv_signal_of_hK hP sP E (deriv_hK_of_signals hA E Esig) .X v.isLt
  change E (vA hP v) = 0 at this
  rw [Ev, zero, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim head deriv

end SkewExistenceAyb.PhaseCoords.SortForm
