/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Assembly

/-!
# The opposed coordinates normalized at the second selected slot

`subsec:phase-coordinates`: "on the opposed upper mask normalize at the reflected interchange of
the second slot."  With both selected slots in the first label, the normalizing series is the
second-signal phase of `B^*` at the reflected residue.  The quotient of two instantaneous
coordinates is instantaneous, and the dilation argument applies to it since the two residues have
opposite parities.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction SkewRestorationClock.Domino
open MvPolynomial (supported)
open private num num_mem input_eq_num from SkewExistenceAyb.Induction.Quotient

/-- The inverse of an instantaneous series is instantaneous. -/
theorem retimed_inv {n : ℕ} {δ : ℕ → IntDeriv HField} {φ ψ : HField⟦X⟧} (h : Retimed n δ φ ψ)
    (h0 : constantCoeff φ ≠ 0) : Retimed n δ φ⁻¹ (-(φ⁻¹ * φ⁻¹ * ψ)) := by
  intro l hl
  have e : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h0
  have d1 : PhaseCoords.D (δ l) (1 : HField⟦X⟧) = 0 := by
    ext m
    rw [coeff_D, coeff_one, map_zero]
    split_ifs <;> simp
  have d := congrArg (PhaseCoords.D (δ l)) e
  rw [D_mul, h l hl, d1] at d
  have : PhaseCoords.D (δ l) φ⁻¹ = φ⁻¹ * (φ * PhaseCoords.D (δ l) φ⁻¹) := by
    rw [← mul_assoc, mul_comm φ⁻¹ φ, e, one_mul]
  rw [this, eq_neg_of_add_eq_zero_left d]
  ring

theorem exists_odd_ratio_coordinate {A P : Diagram} (hA : IsConnectedSkew A)
    (hP : IsConnectedSkew P) {f : ℕ} (sP : span P = f) (fA : f ≤ span A) {y u : ℕ}
    (yf : y < f) (uf : u < f) (odd : Odd y) (even : Even u) (ne : vA hP y ≠ 0)
    (ne' : vA hP u ≠ 0) :
    ∃ l r, r < f ∧ Odd r ∧ IsCoord A l r ∧ nativeDeriv hA l r (vA hP y / vA hP u) ≠ 0 := by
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
  have value : ∀ z < f, ∃ a, vA hP z = ev a / ev b := by
    intro z zf
    have lett : ∀ j ∈ Finset.range (z + 1), ∃ c, ev c = hK (z - j) := fun j _ =>
      range _ (letters _ (by omega))
    choose! c hc using lett
    refine ⟨∑ j ∈ Finset.range (z + 1), c j * nm j, ?_⟩
    rw [vA, heat, map_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [map_mul, hc j hj, hnum, hb, uval, mul_div_assoc]
  obtain ⟨a, va⟩ := value y yf
  obtain ⟨a', vb⟩ := value u uf
  have b0 : b ≠ 0 := fun h => det0 (by rw [← hb, h, map_zero])
  have eb0 : ev b ≠ 0 := fun h => b0 (inj (by rw [h, map_zero]))
  have a0 : a' ≠ 0 := fun h => ne' (by rw [vb, h, map_zero, zero_div])
  have val : vA hP y / vA hP u = ev a / ev a' := by
    rw [va, vb, div_div_div_cancel_right₀ eb0]
  set z := vA hP y / vA hP u with hz
  obtain ⟨p, q, m, cop, ea, eb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a a' a0
  have m0 : m ≠ 0 := fun h => a0 (by rw [← eb, h, zero_mul])
  have q0 : q ≠ 0 := fun h => a0 (by rw [← eb, h, mul_zero])
  have eq0 : ev q ≠ 0 := fun h => q0 (inj (by rw [h, map_zero]))
  have em0 : ev m ≠ 0 := fun h => m0 (inj (by rw [h, map_zero]))
  have frac : z = ev p / ev q := by
    rw [val, ← ea, ← eb, map_mul, map_mul, mul_div_mul_left _ _ em0]
  have p0 : p ≠ 0 := by
    intro h
    exact div_ne_zero ne ne' (show z = 0 by rw [frac, h, map_zero, zero_div])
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
  have sign : dilate z = -z := by
    have h1 := dilate_signal hP .X y
    have h2 := dilate_signal hP .X u
    change dilate (vA hP y) = _ at h1
    change dilate (vA hP u) = _ at h2
    rw [odd.neg_one_pow, neg_one_mul] at h1
    rw [even.neg_one_pow, one_mul] at h2
    rw [hz, map_div₀, h1, h2, neg_div]
    rfl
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
  have deriv : nativeDeriv hA l r (z) ≠ 0 := by
    have key : nativeDeriv hA l r (ev p)
        = z * nativeDeriv hA l r (ev q)
            + ev q * nativeDeriv hA l r (z) :=
      by
      have : ev p = z * ev q := by rw [frac, div_mul_cancel₀ _ eq0]
      rw [this, deriv_mul]
    intro h
    rw [h, mul_zero, add_zero, hev, deriv_aeval_coords _ c i dc,
      deriv_aeval_coords _ c i dc, ← hev, frac, div_mul_eq_mul_div, eq_div_iff eq0,
      ← map_mul, ← map_mul] at key
    exact hne (sub_eq_zero.2 (inj key))
  refine ⟨l, r, ?_, hi, coord, deriv⟩
  -- a coordinate at a position from `f` on does not occur in `U_P[y]`
  by_contra hrf
  have low := deriv_hK_of_signals hA (nativeDeriv hA l r) (n := f) fun l' k hk => by
    rw [nativeDeriv_signal hA coord l' (by omega),
      ite_eq_right fun h => hrf (by rw [← h.2]; exact hk)]
  refine deriv ?_
  rw [hz]
  exact deriv_div_zero _ (deriv_signal_of_hK hP sP _ low .X yf)
    (deriv_signal_of_hK hP sP _ low .X uf)

/-- At age zero a static direction is the native derivative times the selected head, on the
quotient of two signals of the first period. -/
theorem staticDir_zero_ratio {A : Diagram} (hA : IsConnectedSkew A) {f L r r₁ : ℕ}
    {l l₁ : Label} (hL : L * f ≤ span A) (r0 : 0 < r) (rf : r < f) (rf₁ : r₁ < f)
    (nesel : (l, r) ≠ (l₁, r₁)) (occ : ∀ c < L, bit A l (c * f + r) = 1)
    (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L) {P : Diagram} (hP : IsConnectedSkew P)
    (sP : span P = f) {y u : ℕ} (yf : y < f) (uf : u < f) :
    staticDir hA f L l₁ r₁ l r 0 (vA hP y / vA hP u)
      = signal hA l₁ r₁ * nativeDeriv hA l r (vA hP y / vA hP u) := by
  have f0 : 0 < f := by omega
  have fA : f ≤ span A := le_trans (Nat.le_mul_of_pos_left f L0) hL
  have coord : IsCoord A l r := by
    have h1 := occ 0 L0
    rw [zero_mul, zero_add] at h1
    exact ⟨r0, by omega, h1⟩
  set δ := staticDir hA f L l₁ r₁ l r with hδ
  have dF := (staticDir_spec hA hL r0 rf rf₁ nesel occ head L0).2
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
  have low := deriv_hK_of_signals hA E Esig
  have z : E (vA hP y / vA hP u) = 0 :=
    deriv_div_zero _ (deriv_signal_of_hK hP sP E low .X yf)
      (deriv_signal_of_hK hP sP E low .X uf)
  rwa [Ev, sub_eq_zero] at z

/-- **The static form with the opposed coordinates normalized at the second selected slot.**
`pX` is a selected slot of the first label at an even phase; the opposed coordinate at `v` is the
quotient of the two second-signal coordinates at `v` and at the reflected residue `w - pX.2`. -/
theorem exists_staticForm_normalized {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) {f w M : ℕ} (hf : f ≠ 0) (hw : w < f)
    (sA : span A = M * f + w) (sB : span B = M * f + w) (sD : span D = M) (sE : span E = M)
    (hco : cellSchur D = cellSchur E) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (labX : pX.1 = .Y) (evenw : Even w)
    (hne : pY ≠ pX) (evenY : Even pY.2) (evenX : Even pX.2)
    (portA : ∀ j ≤ M, bit A pY.1 (j * f + pY.2) = bit D .Y j ∧
      bit A pX.1 (j * f + pX.2) = bit D .X j)
    (portB : ∀ j ≤ M, bit B pY.1 (j * f + pY.2) = bit E .Y j ∧
      bit B pX.1 (j * f + pX.2) = bit E .X j)
    (off : ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * f + w, k % f = r → bit A l k = c ∧ bit B l k = c)
    (fixed : ∀ l r, r < f → Odd r → FixedSlot A f l r)
    {P' : Diagram} (hP : IsConnectedSkew P') (sP : span P' = f)
    (pre : ∀ k < f, wordX P' k = wordX (rotate B) k ∧ wordY P' k = wordY (rotate B) k)
    (eX : ∀ j < f, wordX (rotate B) j = 1 → ∀ a, a * f + j < span (rotate B) →
      wordX (rotate B) (a * f + j) = 1)
    (eY : ∀ s < f, wordY (rotate B) s = 0 → ∀ a, a * f + s ≤ span (rotate B) →
      wordY (rotate B) (a * f + s) = 0)
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι} {γ₀ : ι} (mem : γ₀ ∈ Γ)
    (q : ι → Label × ℕ) (inj : Set.InjOn q Γ)
    (donor : ∀ γ ∈ Γ, 0 < (q γ).2 ∧ (q γ).2 < f ∧ Even (q γ).2 ∧ q γ ≠ pY ∧ q γ ≠ pX)
    (occ : ∀ c < M, bit A (q γ₀).1 (c * f + (q γ₀).2) = 1)
    (v : ι → Fin f) (vs : Fin f) (odd : Odd (v γ₀ : ℕ)) (ne : vA hP (v γ₀) ≠ 0)
    {ps : Label × ℕ} (hps : ps = pY ∨ ps = pX)
    (wA wB : ι → ℕ → ℤ) (h : ι → ℕ) (hn : h γ₀ + 1 ≤ M) (wAs wBs : ℕ → ℤ) (hs : ℕ) :
    ∃ (S Q : HField⟦X⟧) (Φ : Fin f → HField⟦X⟧),
      (∀ k ≤ M * f + w, uA hB k = coeff k (expand f hf S * mk (uA hA))) ∧
      (∀ j < M, coeff j Q = coeff j (stream (isConnectedSkew_rotate hB) f
        (pX.1.swap, w - pX.2))) ∧
      (∀ u : Fin f, (X : HField⟦X⟧) ^ M ∣ phase f (mk (vA (isConnectedSkew_rotate hB))) u
        - Φ u * phase f (mk (uA (isConnectedSkew_rotate hB))) 0) ∧
      (∀ u : Fin f, constantCoeff (Φ u) = vA hP u) ∧
      (∀ u0 : Fin f, (u0 : ℕ) = w - pX.2 →
        vA hP u0 ≠ 0 ∧ (X : HField⟦X⟧) ^ M ∣ PowerSeries.C (vA hP u0) * Q
          - phase f (mk (vA (isConnectedSkew_rotate hB))) u0) ∧
      (∀ γ ∈ Γ, (X : HField⟦X⟧) ^ M ∣
        slotSeries hA f M pY.1 pY.2 * staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2
          - slotSeries hA f M (q γ).1 (q γ).2) ∧
      (inverseSum Γ S (slotSeries hA f M pY.1 pY.2) Q
          (fun γ => staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2)
          (fun γ => Φ (v γ) * (Φ ⟨w - pX.2, by omega⟩)⁻¹) (Φ vs * (Φ ⟨w - pX.2, by omega⟩)⁻¹)
          (slotSeries hA f M ps.1 ps.2) wA wB h wAs wBs hs = 0 →
        Nonempty (StaticForm Γ γ₀ S wA wB h wAs wBs hs)) := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  have fpos : 0 < f := Nat.pos_of_ne_zero hf
  have pY2 : pY.2 < f := by omega
  have pX2 : pX.2 < f := by omega
  have hL : M * f ≤ span A := by omega
  have fM : 1 * f ≤ M * f := Nat.mul_le_mul_right f M0
  have head : signal hA pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hA (by omega) ?_
    have h1 := (portA 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add] at h1
    rw [h1]
    exact bit_zero D .Y
  have hB' := isConnectedSkew_rotate hB
  have sB' : span (rotate B) = M * f + w := span_rotate.trans sB
  obtain ⟨S, Q, rel, Q0, Qs, dSQ⟩ := exists_selected_data hA hB hD hE co hf hw sA sB sD sE hco
    hpY hpX hne portA portB off
  obtain ⟨Seat⟩ := nonempty_seats hP
  obtain ⟨Φ, Φcong, Φval, Φret⟩ := exists_opposed_phases hA pY2 head M0 hP sP Seat hB'
    (by omega) pre eX eY
  set u0 : Fin f := ⟨w - pX.2, by omega⟩ with hu0
  have evenu : Even (w - pX.2) := (Nat.even_sub hpX).2 (iff_of_true evenw evenX)
  have sB'' : span (rotate B) = M * f + w := sB'
  -- the head of the normalizing port
  have headX : signal hB' .X (w - pX.2) ≠ 0 := by
    refine signal_ne_zero_of_bit hB' (by omega) ?_
    have h2 := (portB M le_rfl).2
    have z : bit B Label.Y (M * f + pX.2) = 0 := by
      rw [labX] at h2
      rw [h2, ← sE]
      exact bit_span hE .X
    have e : M * f + w - (w - pX.2) = M * f + pX.2 := by omega
    rw [bit_rotate hB (by omega), sB, e]
    change 1 - bit B Label.Y (M * f + pX.2) = 1
    rw [z, sub_zero]
  have V0 : signal hB' .X (w - pX.2) = vA hP u0 := by
    have h1 := X_pow_dvd_iff.1 (Φcong u0) 0 M0
    rw [map_sub, sub_eq_zero, coeff_phase, coeff_mk, zero_mul, zero_add,
      coeff_zero_eq_constantCoeff_apply, map_mul, Φval, ← coeff_zero_eq_constantCoeff_apply,
      coeff_phase, coeff_mk, zero_mul, zero_add, Fin.val_mk, uA_zero, mul_one] at h1
    exact h1
  have nu : vA hP u0 ≠ 0 := V0 ▸ headX
  obtain ⟨l, r, rf, rodd, coord, deriv⟩ := exists_odd_ratio_coordinate hA hP sP
    (le_trans (Nat.le_mul_of_pos_left f M0) hL) (v γ₀).isLt u0.isLt odd evenu ne nu
  have r0 : 0 < r := coord.1
  have nej : (l, r) ≠ (pY.1, pY.2) := fun h => by
    have : r = pY.2 := (Prod.ext_iff.1 h).2
    exact Nat.not_even_iff_odd.2 rodd (this ▸ evenY)
  have occj : ∀ c < M, bit A l (c * f + r) = 1 := by
    intro c hc
    obtain ⟨cst, hw'⟩ := fixed l r rf rodd
    have h0 := hw' r coord.2.1.le (Nat.mod_eq_of_lt rf)
    rw [coord.2.2] at h0
    have : (c + 1) * f ≤ M * f := Nat.mul_le_mul_right f hc
    rw [add_mul, one_mul] at this
    rw [hw' _ (by omega) (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt rf]), ← h0]
  obtain ⟨d0, df, -, dY, dX⟩ := donor γ₀ mem
  set δd := staticDir hA f M pY.1 pY.2 (q γ₀).1 (q γ₀).2 with hδd
  set δj := staticDir hA f M pY.1 pY.2 l r with hδj
  have specd := staticDir_spec hA hL d0 df pY2 dY occ head M0
  have specj := staticDir_spec hA hL r0 rf pY2 nej occj head M0
  have jX : (l, r) ≠ pX := fun c => by
    have : r = pX.2 := (Prod.ext_iff.1 c).2
    exact Nat.not_even_iff_odd.2 rodd (this ▸ evenX)
  -- the port signals are constants of both families
  have kill : ∀ (δ : ℕ → IntDeriv HField) (t : Label × ℕ),
      (∀ a l' r', r' < f → (l', r') ≠ t → ∀ n,
        δ a (coeff n (slotSeries hA f M l' r')) = 0) → pY ≠ t → pX ≠ t →
      ∀ a, ∀ p : Label × ℕ, p = pY ∨ p = pX → ∀ j < M,
        δ a (signal hA p.1 (j * f + p.2)) = 0 := by
    intro δ t spec nY nX a p hp j hj
    have pf : p.2 < f := by rcases hp with rfl | rfl <;> assumption
    have np : (p.1, p.2) ≠ t := by
      rcases hp with rfl | rfl
      exacts [nY, nX]
    have := spec a p.1 p.2 pf np j
    rwa [slotSeries, coeff_mk, ite_eq_left hj] at this
  have kd := fun a => dSQ (δd a) (kill δd (q γ₀) specd.1 dY.symm dX.symm a)
  have kj := fun a => dSQ (δj a) (kill δj (l, r) specj.1 nej.symm jX.symm a)
  obtain ⟨Φd, hΦd⟩ := Φret δd fun l' r' hr' => ⟨_, specd.2 l' r' hr'⟩
  obtain ⟨Φj, hΦj⟩ := Φret δj fun l' r' hr' => ⟨_, specj.2 l' r' hr'⟩
  have inv0 : constantCoeff (Φ u0) ≠ 0 := by
    rw [Φval]
    exact nu
  set Ψ : Fin f → HField⟦X⟧ := fun u => Φ u * (Φ u0)⁻¹ with hΨ
  obtain ⟨Ψd, hΨd⟩ : ∃ Ψd : Fin f → HField⟦X⟧, ∀ u, Retimed M δd (Ψ u) (Ψd u) :=
    ⟨_, fun u => (hΦd u).mul (retimed_inv (hΦd u0) inv0)⟩
  obtain ⟨Ψj, hΨj⟩ : ∃ Ψj : Fin f → HField⟦X⟧, ∀ u, Retimed M δj (Ψ u) (Ψj u) :=
    ⟨_, fun u => (hΦj u).mul (retimed_inv (hΦj u0) inv0)⟩
  -- the nonzero instantaneous derivative
  have Φ0 : constantCoeff (Ψj (v γ₀)) ≠ 0 := by
    have zv : constantCoeff (Ψ (v γ₀)) = vA hP (v γ₀) / vA hP u0 := by
      rw [hΨ, map_mul, constantCoeff_inv, Φval, Φval, div_eq_mul_inv]
    have h1 := congrArg (coeff 0) (hΨj (v γ₀) 0 M0)
    rw [coeff_D, coeff_zero_eq_constantCoeff_apply, zv, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, hδj, staticDir_zero_ratio hA hL r0 rf pY2 nej occj head M0 hP sP (v γ₀).isLt
      u0.isLt]
    exact mul_ne_zero head deriv
  have comm : ∀ b x, δd 0 (δj b x) = δj b (δd 0 x) := fun b x =>
    staticDir_comm hA hL d0 df r0 rf pY2 dY nej occ occj head M0 0 b x
  have mixed : ∀ u, Retimed M δj (Ψd u) (PhaseCoords.D (δd 0) (Ψj u)) := fun u =>
    retimed_mixed M0 comm (hΨd u) (hΨj u)
  have low : ∀ {δ : ℕ → IntDeriv HField} {φ ψ : HField⟦X⟧}, Retimed M δ φ ψ →
      Retimed (h γ₀ + 1) δ φ ψ := fun r a ha => r a (by omega)
  have port : ∀ u1 : Fin f, (u1 : ℕ) = w - pX.2 →
      vA hP u1 ≠ 0 ∧ (X : HField⟦X⟧) ^ M ∣ PowerSeries.C (vA hP u1) * Q
        - phase f (mk (vA hB')) u1 := by
    intro u1 h1
    obtain rfl : u1 = u0 := Fin.ext h1
    refine ⟨nu, X_pow_dvd_iff.2 fun j hj => ?_⟩
    have s : pX.1.swap = .X := by rw [labX]; rfl
    rw [map_sub, sub_eq_zero, coeff_C_mul, Qs j hj, stream, coeff_mk, s, coeff_phase, coeff_mk]
    change vA hP u0 * (signal hB' .X (j * f + (w - pX.2)) / signal hB' .X (w - pX.2))
      = vA hB' (j * f + (w - pX.2))
    rw [V0, mul_div_cancel₀ _ nu]
    rfl
  refine ⟨S, Q, Φ, rel, Qs, Φcong, Φval, port, fun γ _ => slot_mul_static hA M0 head,
    fun zero => ?_⟩
  have ps2 : ps.2 < f := by rcases hps with rfl | rfl <;> assumption
  have nd : (ps.1, ps.2) ≠ q γ₀ := by
    rcases hps with rfl | rfl
    exacts [dY.symm, dX.symm]
  have nj : (ps.1, ps.2) ≠ (l, r) := by
    rcases hps with rfl | rfl
    exacts [nej.symm, jX.symm]
  refine ⟨
    { P := slotSeries hA f M pY.1 pY.2
      Q := Q
      Φs := Ψ vs
      Ps := slotSeries hA f M ps.1 ps.2
      Φs1 := Ψd vs
      Φs2 := PhaseCoords.D (δd 0) (Ψj vs)
      F := fun γ => staticSlot hA f M pY.1 pY.2 (q γ).1 (q γ).2
      Φ := fun γ => Ψ (v γ)
      Φ1 := fun γ => Ψd (v γ)
      Φj := fun γ => Ψj (v γ)
      Φ2 := fun γ => PhaseCoords.D (δd 0) (Ψj (v γ))
      δd := δd
      δj := δj
      mem := mem
      zero := zero
      db := fun a i => (kd a).1 i
      jb := fun a i => (kj a).1 i
      dP := fun a i => specd.1 a pY.1 pY.2 pY2 dY.symm i
      jP := fun a i => specj.1 a pY.1 pY.2 pY2 nej.symm i
      dQ := fun a i => (kd a).2 i
      jQ := fun a i => (kj a).2 i
      dPs := fun a i => specd.1 a ps.1 ps.2 ps2 nd i
      jPs := fun a i => specj.1 a ps.1 ps.2 ps2 nj i
      dF := fun γ hγ => ?_
      jF := fun γ hγ => ?_
      dΦ := fun γ _ => low (hΨd (v γ))
      jΦ := fun γ _ => low (hΨj (v γ))
      jΦ1 := fun γ _ => low (mixed (v γ))
      dΦs := low (hΨd vs)
      jΦs1 := low (mixed vs)
      P0 := ?_
      Q0 := by rw [Q0]; exact one_ne_zero
      Φ0 := Φ0 }⟩
  · have r := specd.2 (q γ).1 (q γ).2 (donor γ hγ).2.1
    have e : ((q γ).1, (q γ).2) = ((q γ₀).1, (q γ₀).2) ↔ γ = γ₀ :=
      ⟨fun c => inj hγ mem c, fun c => by rw [c]⟩
    simp only [e] at r
    exact low r
  · have r' := specj.2 (q γ).1 (q γ).2 (donor γ hγ).2.1
    have e : ((q γ).1, (q γ).2) ≠ (l, r) := fun c => by
      have : (q γ).2 = r := (Prod.ext_iff.1 c).2
      exact Nat.not_even_iff_odd.2 rodd (this ▸ (donor γ hγ).2.2.1)
    rw [ite_eq_right e] at r'
    exact low r'
  · rw [← coeff_zero_eq_constantCoeff_apply, slotSeries, coeff_mk, ite_eq_left M0, zero_mul,
      zero_add]
    exact head

end SkewExistenceAyb.PhaseCoords.SortForm
