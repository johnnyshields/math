/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.CellCross2
import SkewExistenceAyb.Caps.Labels

/-!
# The end cells from the two end caps

`subsec:empty-colors`, `q = p` and `g < p`: with `P` the initial cap of span `q` and `Z` the last
cap read forward, `U_Z = U_P` through `g - 1` identifies the labels of the first cell with those
of the cell `M - q/g`, and, since `P` and `Z` are coequal, those of the last cell with those of the
cell `q/g - 1`.
-/

namespace SkewExistenceAyb.Placements

open SkewExistenceAyb SkewExistenceAyb.Induction SkewGluing SkewRestorationClock
  SkewRestorationClock.Words SkewExistenceAyb.Caps Finset
open PowerSeries (coeff)

/-- Words whose inputs agree through `c` have the same labels on `(0, c]`. -/
theorem words_of_uA {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {c : ℕ}
    (ha : c < SkewGluing.span A) (hb : c < SkewGluing.span B)
    (h : ∀ k ≤ c, uA hA k = uA hB k) {i : ℕ} (i0 : 0 < i) (ic : i ≤ c) :
    wordX A i = wordX B i ∧ wordY A i = wordY B i := by
  have l := labels_eq_iff.1 (labels_of_uA_eq hA hB ha hb h) i ic
  rw [Nat.zero_add] at l
  have bA := (closedWord_wordX_wordY hA).binary i i0 (by omega)
  have bB := (closedWord_wordX_wordY hB).binary i i0 (by omega)
  have my : (wordY A i = 1 ↔ wordY B i = 1) := by
    have := l.1
    simp only [boundaryY, mem_filter, mem_range] at this
    exact ⟨fun e => (this.1 ⟨by omega, e⟩).2, fun e => (this.2 ⟨by omega, e⟩).2⟩
  have mx : (wordX A i = 1 ↔ wordX B i = 1) := by
    have := l.2
    simp only [boundaryX, mem_filter, mem_range] at this
    exact ⟨fun e => (this.1 ⟨by omega, e⟩).2, fun e => (this.2 ⟨by omega, e⟩).2⟩
  have bits : ∀ {a b : ℤ}, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  exact ⟨bits bA.1 bB.1 mx, bits bA.2 bB.2 my⟩

/-- The inputs agree below `g` when the ratio is one there. -/
theorem uA_of_ratio {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {g : ℕ}
    (dvd : (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hB * (uS hA)⁻¹ - 1) :
    ∀ k < g, uA hB k = uA hA k := by
  intro k hk
  have e : uS hB = (uS hB * (uS hA)⁻¹ - 1) * uS hA + uS hA := by
    rw [sub_mul, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one, one_mul,
      sub_add_cancel]
  have z : coeff k ((uS hB * (uS hA)⁻¹ - 1) * uS hA) = 0 :=
    PowerSeries.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left dvd _) k hk
  have := congrArg (coeff k) e
  rw [map_add, z, zero_add] at this
  simpa only [uS, PowerSeries.coeff_mk] using this

variable {N g q M : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
  {φ : PowerSeries HField}

/-- **The labels of the end cells** from the two end caps: cell `M - q/g` carries those of cell
`0`, and cell `M - 1` those of cell `q/g - 1`. -/
theorem end_labels_of_caps (S : AtStable g 0 q M h hr)
    (caps : ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      SkewGluing.span P = q → SkewGluing.span Z = q → (∀ i < q, uA hP i = uA h.left i) →
      (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
      (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < M ∧ k₂ + 2 ≤ M ∧
      (∀ a, 0 < a → a < g → wordX F (k₁ * g + a) = wordX F a ∧
        wordY F (k₁ * g + a) = wordY F a) ∧
      ∀ a, 0 < a → a < g → wordX F ((M - 1) * g + a) = wordX F (k₂ * g + a) ∧
        wordY F ((M - 1) * g + a) = wordY F (k₂ * g + a) := by
  have g2 := S.two
  have room := S.site.lag.1
  have hF := h.span_left
  obtain ⟨j, hj⟩ := S.dvd
  have j1 : 0 < j := Nat.pos_of_ne_zero fun c => by
    have := S.site.pos
    rw [c, Nat.mul_zero] at hj
    omega
  have gq : g ≤ q := hj ▸ Nat.le_mul_of_pos_right g j1
  have jM : 2 * j < M := by
    refine Nat.lt_of_mul_lt_mul_right (a := g) ?_
    rw [← S.span]
    have : 2 * j * g = 2 * q := by rw [hj]; ring
    omega
  obtain ⟨P, Z, hP, hZ, sP, sZ, uP, uZ⟩ := S.site.exists_caps
  have dvd := caps P Z hP hZ sP sZ uP uZ
  have zp := uA_of_ratio hP hZ dvd
  -- the turned caps agree below `g` as well, the two caps being coequal
  have co := (S.site.cap_row hP hZ sP sZ uP uZ).1
  have rot : ∀ k < g, uA (isConnectedSkew_rotate hP) k = uA (isConnectedSkew_rotate hZ) k := by
    have wsEq : toep q (wS hP) = toep q (wS hZ) := toep_wS_eq hP hZ co sP
    have ag : ∀ k < g, coeff k (wS hP) = coeff k (wS hZ) := by
      intro k hk
      have := congrFun (congrFun wsEq ⟨k, by omega⟩) 0
      simpa [toep] using this
    have us : ∀ k < g, coeff k (uS hZ) = coeff k (uS hP) := fun k hk => by
      simpa only [uS, PowerSeries.coeff_mk] using zp k hk
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro hk
      have a := ag k hk
      rw [wS, wS, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        ← Finset.Nat.sum_antidiagonal_swap (f := fun p => coeff p.1 (uS hP)
          * coeff p.2 (uS (isConnectedSkew_rotate hP))),
        ← Finset.Nat.sum_antidiagonal_swap (f := fun p => coeff p.1 (uS hZ)
          * coeff p.2 (uS (isConnectedSkew_rotate hZ)))] at a
      have mem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
      rw [← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem] at a
      have rest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0), coeff p.swap.1 (uS hP)
            * coeff p.swap.2 (uS (isConnectedSkew_rotate hP))
          = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0), coeff p.swap.1 (uS hZ)
            * coeff p.swap.2 (uS (isConnectedSkew_rotate hZ)) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨ne, mp⟩ := mem_erase.1 hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at mp
        have lt : p.1 < k := by
          refine lt_of_le_of_ne (by omega) fun e => ne (Prod.ext e ?_)
          change p.2 = 0
          omega
        rw [Prod.fst_swap, Prod.snd_swap, us p.2 (by omega),
          show coeff p.1 (uS (isConnectedSkew_rotate hP))
              = coeff p.1 (uS (isConnectedSkew_rotate hZ)) by
            simpa only [uS, PowerSeries.coeff_mk] using IH p.1 lt (by omega)]
      rw [rest, Prod.fst_swap, Prod.snd_swap] at a
      have one : ∀ {E : Diagram} (hE : IsConnectedSkew E), coeff 0 (uS hE) = 1 := fun hE => by
        rw [uS, PowerSeries.coeff_mk, uA_zero]
      have := add_right_cancel a
      rw [one hP, one hZ, one_mul, one_mul] at this
      simpa only [uS, PowerSeries.coeff_mk] using this
  -- the words of the caps
  have qN : q < N := by omega
  have low : ∀ {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') (c : ℕ),
      c < SkewGluing.span A → c < SkewGluing.span A' → (∀ k ≤ c, uA hA k = uA hA' k) →
      ∀ i, 0 < i → i ≤ c → wordX A i = wordX A' i ∧ wordY A i = wordY A' i :=
    fun hA hA' c a b e i i0 ic => words_of_uA hA hA' a b e i0 ic
  have PF : ∀ i, 0 < i → i < q → wordX P i = wordX F i ∧ wordY P i = wordY F i :=
    fun i i0 iq => low hP h.left (q - 1) (by omega) (by omega)
      (fun k hk => uP k (by omega)) i i0 (by omega)
  have ZP : ∀ i, 0 < i → i < g → wordX Z i = wordX P i ∧ wordY Z i = wordY P i :=
    fun i i0 ig => low hZ hP (g - 1) (by omega) (by omega)
      (fun k hk => zp k (by omega)) i i0 (by omega)
  have sZr : SkewGluing.span (rotate Z) = q := span_rotate.trans sZ
  have sPr : SkewGluing.span (rotate P) = q := span_rotate.trans sP
  have sFr : SkewGluing.span (rotate F) = N := span_rotate.trans hF
  have ZF : ∀ i, 0 < i → i < q → wordX (rotate Z) i = wordX (rotate F) i ∧
      wordY (rotate Z) i = wordY (rotate F) i := fun i i0 iq =>
    low (isConnectedSkew_rotate hZ) (isConnectedSkew_rotate h.left) (q - 1) (by omega)
      (by omega) (fun k hk => uZ k (by omega)) i i0 (by omega)
  have PZr : ∀ i, 0 < i → i < g → wordX (rotate P) i = wordX (rotate Z) i ∧
      wordY (rotate P) i = wordY (rotate Z) i := fun i i0 ig =>
    low (isConnectedSkew_rotate hP) (isConnectedSkew_rotate hZ) (g - 1) (by omega) (by omega)
      (fun k hk => rot k (by omega)) i i0 (by omega)
  refine ⟨M - j, j - 1, by omega, by omega, by omega, fun a a0 ag => ?_, fun a a0 ag => ?_⟩
  · have e : (M - j) * g + a = N - (q - a) := by
      have h1 : (M - j) * g + j * g = M * g := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : j * g = q := by rw [hj, Nat.mul_comm]
      have := S.span
      omega
    have z := ZF (q - a) (by omega) (by omega)
    rw [wordX_rotate hZ (by omega), wordY_rotate hZ (by omega),
      wordX_rotate h.left (by omega), wordY_rotate h.left (by omega), sZ, hF,
      show q - (q - a) = a by omega] at z
    rw [e, ← z.2, ← z.1, (ZP a a0 ag).1, (ZP a a0 ag).2]
    exact PF a a0 (by omega)
  · have e1 : (M - 1) * g + a = N - (g - a) := by
      have h1 : (M - 1) * g + g = M * g := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have := S.span
      omega
    have e2 : (j - 1) * g + a = q - (g - a) := by
      have h1 : (j - 1) * g + g = j * g := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have h2 : j * g = q := by rw [hj, Nat.mul_comm]
      omega
    have p := PZr (g - a) (by omega) (by omega)
    have z := ZF (g - a) (by omega) (by omega)
    rw [z.1, z.2, wordX_rotate hP (by omega), wordY_rotate hP (by omega),
      wordX_rotate h.left (by omega), wordY_rotate h.left (by omega), sP, hF] at p
    have f := PF (q - (g - a)) (by omega) (by omega)
    rw [e1, e2, ← f.1, ← f.2]
    exact ⟨p.2.symm, p.1.symm⟩

/-- **Stationary labels at `n = N` with `q = p` and `g < p`** (`subsec:empty-colors`), from the
ratio of the two end caps and the growth of the lists. -/
theorem stationary_of_caps [NeZero g] (S : AtStable g 0 q M h hr)
    (T : Stable N g 0 h hr φ) (M3 : 3 ≤ M)
    (grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val)
    (full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0)
    (caps : ∀ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      SkewGluing.span P = q → SkewGluing.span Z = q → (∀ i < q, uA hP i = uA h.left i) →
      (∀ i < q, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) →
      (PowerSeries.X : PowerSeries HField) ^ g ∣ uS hZ * (uS hP)⁻¹ - 1) :
    StationaryPrivate F g := by
  obtain ⟨k₁, k₂, k10, k1M, k2, first, last⟩ := end_labels_of_caps S caps
  exact stationary_of_end_labels S T M3 grow full k10 k1M k2 first last

end SkewExistenceAyb.Placements
