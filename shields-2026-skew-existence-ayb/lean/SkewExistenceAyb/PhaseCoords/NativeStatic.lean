/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Native
import SkewExistenceAyb.PhaseCoords.PhaseSeries
import SkewExistenceAyb.PhaseCoords.OpposedPorts

/-!
# Derivatives in the native coordinates, and the static coefficients

`subsec:phase-coordinates`.

* `nativeDeriv`: the derivation of `ℚ(h_1, h_2, …)` in one native coordinate of a word; on the
  signals of the word it is the partial derivative in that coordinate.
* `staticSlot`: a slot series divided by the series on a selected slot.
* `exists_static_directions`: the derivatives in the coefficients of one static slot, the selected
  slot held fixed: a derivative at age `a` of that slot is `T ^ a`, every other slot is constant.
* `opposed_instantaneous`: the phases of the opposed signal, over the head phase, agree through the
  horizon with series obeying `eq:instantaneous` in these directions.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids

variable {A : Diagram}

/-- A position of the slot `l` which is a native coordinate: interior and occupied. -/
def IsCoord (A : Diagram) (l : Label) (c : ℕ) : Prop := 0 < c ∧ c < span A ∧ bit A l c = 1

/-- The direction in `δH` of the native coordinate at position `c` of the label `l`. -/
noncomputable def nativeDir (hA : IsConnectedSkew A) : Label → ℕ → ℕ → HField
  | .Y, c => dirU hA c
  | .X, c => dirV hA c

/-- An additive map with the Leibniz rule, as a derivation. -/
noncomputable def ofLeibniz {R : Type*} [CommRing R] (g : R → R)
    (add : ∀ a b, g (a + b) = g a + g b) (mul : ∀ a b, g (a * b) = g a * b + a * g b) :
    Derivation ℤ R R :=
  Derivation.mk' (AddMonoidHom.mk' g add).toIntLinearMap fun a b => by
    change g (a * b) = a • g b + b • g a
    rw [mul, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]

/-- Derivations of a ring, with the instances of its ring structure. -/
abbrev IntDeriv (R : Type*) [CommRing R] : Type _ := Derivation ℤ R R

/-- The derivation `∑ δ_j ∂_{h_j}` as a derivation. -/
noncomputable def dvDeriv (N : ℕ) (δ : ℕ → HField) : IntDeriv HField :=
  ofLeibniz (dv N δ) (dv_add δ) (dv_mul δ)

/-- The derivative in the native coordinate at position `c` of the label `l`. -/
noncomputable def nativeDeriv (hA : IsConnectedSkew A) (l : Label) (c : ℕ) :
    IntDeriv HField :=
  dvDeriv (span A) (nativeDir hA l c)

/-- **The native coordinates are dual to these derivations**: through the span, on both signals. -/
theorem nativeDeriv_signal (hA : IsConnectedSkew A) {l : Label} {c : ℕ} (hc : IsCoord A l c)
    (l' : Label) {n : ℕ} (hn : n ≤ span A) :
    nativeDeriv hA l c (signal hA l' n) = if l' = l ∧ n = c then 1 else 0 := by
  obtain ⟨c0, cN, occ⟩ := hc
  have cw := closedWord_wordX_wordY hA
  set δ := nativeDir hA l c with hδ
  have δ0 : δ 0 = 0 := by
    cases l
    exacts [dirV_zero hA c0, dirU_zero hA c0]
  have dU : ∀ m, dv (span A) δ (uA hA m) = if l = .Y ∧ m = c then 1 else 0 := by
    intro m
    cases l
    · have cX : c ∉ boundaryX A := by
        intro h
        have := (mem_filter.1 h).2
        simp only [bit, SkewRestorationClock.Words.support] at occ
        omega
      rw [hδ, nativeDir, dv_dirV hA rfl c0 cX]
      simp
    · have cY : c ∈ boundaryY A := by
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        simpa [bit, SkewRestorationClock.Words.support] using occ
      rw [hδ, nativeDir, dv_dirU hA rfl c0 cY]
      simp
  change dv (span A) δ (signal hA l' n) = _
  cases l'
  swap
  · rw [show signal hA .Y n = uA hA n from rfl, dU]
    cases l <;> simp
  -- the second signal
  have dH : ∀ m ≤ n, dv (span A) δ (hK m) = δ m := fun m hm => dv_hK δ δ0 (by omega)
  have e : dv (span A) δ (vA hA n)
      = (∑ j ∈ range (n + 1), δ (n - j) * uA hA j)
        + ∑ j ∈ range (n + 1), hK (n - j) * dv (span A) δ (uA hA j) := by
    rw [vA, heat, dv_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [dv_mul, dH _ (Nat.sub_le _ _)]
  have conv : ∀ W : HField⟦X⟧, (∀ m, δ m = coeff m W) →
      ∑ j ∈ range (n + 1), δ (n - j) * uA hA j = coeff n (W * uS hA) := by
    intro W hW
    rw [mul_comm W, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j _ => ?_
    rw [hW, uS, coeff_mk, mul_comm]
  have inv : (uS hA)⁻¹ * uS hA = 1 := PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA)
  change dv (span A) δ (vA hA n) = _
  rw [e]
  cases l
  · have h1 := conv (X ^ c * (uS hA)⁻¹) fun m => rfl
    rw [h1, mul_assoc, inv, mul_one, coeff_X_pow,
      sum_eq_zero fun j _ => by rw [dU]; simp, add_zero]
    simp
  · have h1 := conv (-(X ^ c * hS * (uS hA)⁻¹)) fun m => by rw [map_neg]; rfl
    have h2 : ∑ j ∈ range (n + 1), hK (n - j) * dv (span A) δ (uA hA j)
        = coeff n (X ^ c * hS) := by
      simp only [dU, true_and, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq', coeff_X_pow_mul']
      simp only [mem_range, Nat.lt_succ_iff, hS, coeff_mk]
    rw [h1, h2, neg_mul, map_neg, mul_assoc (X ^ c * hS), inv, mul_one, neg_add_cancel]
    simp

/-! ### The static coefficients -/

variable {f : ℕ}

/-- The series of the slot `(l, r)` on the first `L` ages. -/
noncomputable def slotSeries (hA : IsConnectedSkew A) (f L : ℕ) (l : Label) (r : ℕ) : HField⟦X⟧ :=
  mk fun a => if a < L then signal hA l (a * f + r) else 0

/-- **The static coefficient series**: a slot divided by the selected slot `(l₁, r₁)`. -/
noncomputable def staticSlot (hA : IsConnectedSkew A) (f L : ℕ) (l₁ : Label) (r₁ : ℕ) (l : Label)
    (r : ℕ) : HField⟦X⟧ :=
  mk fun a => if a < L then
    coeff a (slotSeries hA f L l r * (slotSeries hA f L l₁ r₁)⁻¹) else 0

/-- **The derivatives in the static coefficients of one slot.**  Let `(l, r)`, `0 < r`, be a slot
occupied through the horizon `L`, and `(l₁, r₁)` another slot with a nonzero head.  There are
derivations `δ a`, `a < L`, which kill every other slot, and under which a derivative at age `a` of
the static series of `(l, r)` is `T ^ a`, all other static series being constants. -/
theorem exists_static_directions (hA : IsConnectedSkew A) {L r r₁ : ℕ} {l l₁ : Label}
    (hL : L * f ≤ span A) (r0 : 0 < r) (rf : r < f) (rf₁ : r₁ < f) (ne : (l, r) ≠ (l₁, r₁))
    (occ : ∀ c < L, bit A l (c * f + r) = 1) (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L) :
    ∃ δ : ℕ → IntDeriv HField,
      (∀ a l' r', r' < f → (l', r') ≠ (l, r) → ∀ n,
        δ a (coeff n (slotSeries hA f L l' r')) = 0) ∧
      ∀ l' r', r' < f → Retimed L δ (staticSlot hA f L l₁ r₁ l' r')
        (if (l', r') = (l, r) then 1 else 0) := by
  have f0 : 0 < f := by omega
  set G := slotSeries hA f L l₁ r₁ with hG
  have lt : ∀ c < L, ∀ s < f, c * f + s < span A := by
    intro c hc s hs
    have : (c + 1) * f ≤ L * f := Nat.mul_le_mul_right f hc
    rw [add_mul, one_mul] at this
    omega
  have coord : ∀ c < L, IsCoord A l (c * f + r) := fun c hc =>
    ⟨by omega, lt c hc r rf, occ c hc⟩
  set δ : ℕ → IntDeriv HField := fun a => dvDeriv (span A)
    (fun k => ∑ c ∈ Ico a L, coeff (c - a) G * nativeDir hA l (c * f + r) k) with hδ
  have lin : ∀ a x, δ a x = ∑ c ∈ Ico a L, coeff (c - a) G * nativeDeriv hA l (c * f + r) x := by
    intro a x
    change dv (span A) (fun k => ∑ c ∈ Ico a L, coeff (c - a) G * nativeDir hA l (c * f + r) k) x
      = ∑ c ∈ Ico a L, coeff (c - a) G * dv (span A) (nativeDir hA l (c * f + r)) x
    simp only [dv, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have act : ∀ a l' r', r' < f → ∀ n, δ a (coeff n (slotSeries hA f L l' r'))
      = if (l', r') = (l, r) ∧ a ≤ n ∧ n < L then coeff (n - a) G else 0 := by
    intro a l' r' hr' n
    rw [slotSeries, coeff_mk]
    by_cases hn : n < L
    swap
    · rw [ite_eq_right hn, map_zero, ite_eq_right (fun h => hn h.2.2)]
    rw [ite_eq_left hn]
    have each : ∀ c ∈ Ico a L,
        coeff (c - a) G * nativeDeriv hA l (c * f + r) (signal hA l' (n * f + r'))
          = if c = n then (if (l', r') = (l, r) then coeff (n - a) G else 0) else 0 := by
      intro c hc
      rw [mem_Ico] at hc
      rw [nativeDeriv_signal hA (coord c hc.2) l' (lt n hn r' hr').le]
      have key : n * f + r' = c * f + r ↔ n = c ∧ r' = r := by
        constructor
        · intro h
          have h2 := congrArg (· % f) h
          simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt rf] at h2
          subst h2
          exact ⟨Nat.eq_of_mul_eq_mul_right f0 (by omega), rfl⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      simp only [key, Prod.mk.injEq]
      by_cases e : c = n
      · subst e
        by_cases e' : l' = l ∧ r' = r
        · simp [e'.1, e'.2]
        · rw [ite_eq_left rfl, ite_eq_right e', ite_eq_right fun h => e' ⟨h.1, h.2.2⟩, mul_zero]
      · rw [ite_eq_right e, ite_eq_right fun h => e h.2.1.symm, mul_zero]
    rw [lin, sum_congr rfl each, sum_ite_eq']
    by_cases e : (l', r') = (l, r)
    · by_cases e' : a ≤ n <;> simp [e, e', hn, mem_Ico]
    · simp [e]
  refine ⟨δ, fun a l' r' hr' hne n => ?_, fun l' r' hr' a ha => ?_⟩
  · rw [act a l' r' hr', ite_eq_right fun h => hne h.1]
  have DG : D (δ a) G = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_D, hG, act a l₁ r₁ rf₁, ite_eq_right fun h => ne h.1.symm, map_zero]
  have G0 : constantCoeff G ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hG, slotSeries, coeff_mk, ite_eq_left L0,
      zero_mul, zero_add]
    exact head
  have inv : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ G0
  have DGi : D (δ a) G⁻¹ = 0 := by
    have h1 : D (δ a) (G * G⁻¹) = 0 := by rw [inv, D_one]
    rw [D_mul, DG, zero_mul, add_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun c => G0 ?_
    rw [c, map_zero]
  refine PowerSeries.ext fun n => ?_
  have rhs : coeff n (X ^ a * if (l', r') = (l, r) then (1 : HField⟦X⟧) else 0)
      = if (l', r') = (l, r) ∧ n = a then 1 else 0 := by
    by_cases e : (l', r') = (l, r)
    · rw [ite_eq_left e, mul_one, coeff_X_pow]
      simp [e]
    · rw [ite_eq_right e, mul_zero, map_zero, ite_eq_right fun h => e h.1]
  rw [rhs, coeff_D, staticSlot, coeff_mk, ← hG]
  by_cases hn : n < L
  swap
  · rw [ite_eq_right hn, map_zero, ite_eq_right fun h => hn (by rw [h.2]; exact ha)]
  rw [ite_eq_left hn, ← coeff_D, D_mul, DGi, mul_zero, zero_add]
  have DS : ∀ m < L, coeff m (D (δ a) (slotSeries hA f L l' r'))
      = coeff m (if (l', r') = (l, r) then X ^ a * G else 0) := by
    intro m hm
    rw [coeff_D, act a l' r' hr']
    by_cases e : (l', r') = (l, r)
    · rw [ite_eq_left e, coeff_X_pow_mul']
      simp [e, hm]
    · rw [ite_eq_right e, map_zero, ite_eq_right fun h => e h.1]
  have trunc : coeff n (D (δ a) (slotSeries hA f L l' r') * G⁻¹)
      = coeff n ((if (l', r') = (l, r) then X ^ a * G else 0) * G⁻¹) := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [DS p.1 (by omega)]
  rw [trunc]
  by_cases e : (l', r') = (l, r)
  · rw [ite_eq_left e, mul_assoc, inv, mul_one, coeff_X_pow]
    simp [e]
  · rw [ite_eq_right e, zero_mul, map_zero, ite_eq_right fun h => e h.1]

/-! ### The opposed coordinates -/

/-- Multiplication matrices of series agreeing modulo `z ^ (L f)` agree modulo `T ^ L`. -/
theorem dvd_phaseMat_sub {g g' : HField⟦X⟧} {L : ℕ} (h : (X : HField⟦X⟧) ^ (L * f) ∣ g - g')
    (j i : Fin f) : (X : HField⟦X⟧) ^ L ∣ phaseMat f g j i - phaseMat f g' j i := by
  rw [X_pow_dvd_iff] at h ⊢
  intro a ha
  have : (a + 1) * f ≤ L * f := Nat.mul_le_mul_right f ha
  rw [add_mul, one_mul] at this
  have := j.isLt
  rw [map_sub, coeff_phaseMat, coeff_phaseMat]
  split_ifs with c
  · rw [← map_sub]
    exact h _ (by omega)
  · rw [sub_self]

/-- **The opposed coordinates are instantaneous.**  In the directions of one static slot of the
direct word `A`, the opposed phases over the head phase are, modulo `T ^ L`, series which obey
`eq:instantaneous`: a derivative at age `a` is `T ^ a` times one series. -/
theorem opposed_instantaneous (hA : IsConnectedSkew A) {L r r₁ : ℕ} {l l₁ : Label}
    (hL : L * f ≤ span A) (r0 : 0 < r) (rf : r < f) (rf₁ : r₁ < f) (ne : (l, r) ≠ (l₁, r₁))
    (occ : ∀ c < L, bit A l (c * f + r) = 1) (head : signal hA l₁ r₁ ≠ 0) (L0 : 0 < L)
    {P : Diagram} (hP : IsConnectedSkew P) (sP : span P = f) (S : Seats P)
    {G : Diagram} (hG : IsConnectedSkew G) (hLG : L * f ≤ span G)
    (pre : ∀ k < f, wordX P k = wordX G k ∧ wordY P k = wordY G k)
    (eX : ∀ j < f, wordX G j = 1 → ∀ a, a * f + j < span G → wordX G (a * f + j) = 1)
    (eY : ∀ s < f, wordY G s = 0 → ∀ a, a * f + s ≤ span G → wordY G (a * f + s) = 0) :
    ∃ (δ : ℕ → IntDeriv HField) (Z Zψ : Fin S.rows → HField⟦X⟧),
      (∀ l' r', r' < f → Retimed L δ (staticSlot hA f L l₁ r₁ l' r')
        (if (l', r') = (l, r) then 1 else 0)) ∧
      (∀ k, Retimed L δ (Z k) (Zψ k)) ∧
      (∀ k, constantCoeff (Z k) = uA hP (S.y k.succ)) ∧
      ∀ k, (X : HField⟦X⟧) ^ L ∣ phase f (mk (uA hG)) (S.y k.succ)
        - Z k * phase f (mk (uA hG)) 0 := by
  have f0 : 0 < f := by omega
  have fne : f ≠ 0 := f0.ne'
  obtain ⟨δ, -, dF⟩ := exists_static_directions hA hL r0 rf rf₁ ne occ head L0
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
  obtain ⟨Mψ, dM⟩ := retimed_phaseMat_heat (N := L) (δ := δ) (f := f) VH U0
    (Uψ := fun s => if (Label.Y, (s : ℕ)) = (l, r) then 1 else 0)
    (Vψ := fun s => if (Label.X, (s : ℕ)) = (l, r) then 1 else 0)
    (fun s => by rw [pU _ s.isLt]; exact dF .Y s s.isLt)
    (fun s => by rw [pV _ s.isLt]; exact dF .X s s.isLt)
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
  have dQ : ∀ i k, Retimed L δ (Q' i k) (Mψ (x i) (y k)) := fun i k => dM _ _
  have dc : ∀ i, Retimed L δ ((-c') i) (-Mψ (x i) z) := fun i => by
    have h0 : Retimed L δ (0 : HField⟦X⟧) 0 := Retimed.const fun _ _ => by simp
    have := h0.sub (dM (x i) z)
    rwa [zero_sub, zero_sub] at this
  have dZ := retimed_solution (δ := δ) (M := Q') (Mψ := Matrix.of fun i k => Mψ (x i) (y k))
    (x := Z') (y := -c') (yψ := fun i => -Mψ (x i) z) unit1 sys dQ dc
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
  refine ⟨δ, Z', _, dF, dZ, fun k => ?_, fun k => ?_⟩
  · have h1 := X_pow_dvd_iff.1 (congr0 k) 0 L0
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at h1
    exact h1.symm.trans (val0 k)
  · have h1 := sol G hG L hLG pre eX eY k
    have h2 := (congr0 k).mul_right (phase f (mk (uA hG)) 0)
    have := dvd_add h1 h2
    rwa [sub_mul, sub_add_sub_cancel] at this

end SkewExistenceAyb.PhaseCoords
